import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69745
open scoped Classical
abbrev Cell := Fin 5 × Fin 5
abbrev Tab := Set Cell
abbrev G := Tab × Tab × Bool
def value (g : G) : Tab := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
def step (A : Set Tab) (g : G) : Set Tab :=
  A ∪ {u | g.1 ∈ A ∧ g.2.1 ∈ A ∧ u = value g}
def free : Set Tab := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
  (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
private theorem extract (gs : List (G)) (A : Set (Tab)) (D : Finset (Tab))
    (hd : ∀ u ∈ D, u ∈ gs.foldl step A) :
    ∃ P : Finset (Tab), (∀ u ∈ P, u ∈ A) ∧ P.card ≤ D.card + gs.length ∧
      ∀ B : Set (Tab), (∀ u ∈ P, u ∈ B) → ∀ u ∈ D, u ∈ gs.foldl step B := by
  classical
  induction gs generalizing A D with
  | nil => exact ⟨D, hd, by simp, fun _ h => h⟩
  | cons g gs ih =>
    obtain ⟨P,hP,hc,run⟩ := ih (step A g) D hd
    by_cases h : ∀ u ∈ P, u ∈ A
    · refine ⟨P,h,by simp only [List.length_cons]; omega,?_⟩
      intro B hB
      exact run (step B g) (fun u hu => Or.inl (hB u hu))
    · obtain ⟨u,hu,hbad⟩ : ∃ u ∈ P, u ∉ A := by simpa using h
      obtain ⟨h1,h2,hv⟩ := (hP u hu).resolve_left hbad
      subst u
      let Q := insert g.1 (insert g.2.1 (P.erase (value g)))
      refine ⟨Q,?_,?_,?_⟩
      · intro v hv
        simp only [Q,Finset.mem_insert,Finset.mem_erase] at hv
        rcases hv with rfl | rfl | ⟨hn,hv⟩
        · exact h1
        · exact h2
        · rcases hP v hv with ha | ha
          · exact ha
          · exact (hn ha.2.2).elim
      · have a := Finset.card_insert_le g.1 (insert g.2.1 (P.erase (value g)))
        have b := Finset.card_insert_le g.2.1 (P.erase (value g))
        have c := Finset.card_erase_add_one hu
        simp only [Q,List.length_cons]
        omega
      · intro B hB
        apply run (step B g)
        intro v hv
        by_cases eq : v = value g
        · exact Or.inr ⟨hB _ (by simp [Q]),hB _ (by simp [Q]),eq⟩
        · exact Or.inl (hB _ (by simp [Q,hv,eq]))
private theorem inherits (gs : List (G)) {A : Set (Tab)} {p q : Cell}
    (h : ∀ u ∈ A, p ∈ u → q ∈ u) : ∀ u ∈ gs.foldl step A, p ∈ u → q ∈ u := by
  induction gs generalizing A with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    intro u hu hp
    rcases hu with hu | ⟨h1,h2,rfl⟩
    · exact h u hu hp
    · cases b : g.2.2 <;> simp only [value,b, if_true, if_false, Bool.false_eq_true,
        Set.mem_inter_iff, Set.mem_union] at hp ⊢
      · exact hp.imp (h _ h1) (h _ h2)
      · exact ⟨h _ h1 hp.1,h _ h2 hp.2⟩

inductive Tr where
  | leaf (a : Tab) : Tr
  | node (op : Bool) (a b : Tr) : Tr

noncomputable def tv : Tr → Tab := Tr.rec id (fun op _ _ a b => if op then a ∩ b else a ∪ b)
noncomputable def leaves : Tr → List Tab := Tr.rec (fun a => [a]) (fun _ _ _ a b => a ++ b)
noncomputable def rep (u : Tab) (s : Tr) : Tr → Tr := Tr.rec
  (fun a => if a = u then s else Tr.leaf a) (fun op _ _ a b => Tr.node op a b)
private theorem rep_val (t s : Tr) (u : Tab) (h : tv s = u) : tv (rep u s t) = tv t := by
  induction t with
  | leaf a => by_cases e : a = u <;> simp [rep,tv,e,h] <;> exact h
  | node op a b ia ib => cases op <;> change _ = _ <;> simp only [rep,tv] at * <;> simp_all
private lemma leaf_mono (t : Tr) (p q : Cell)
    (h : ∀ u ∈ leaves t, p ∈ u → q ∈ u) : p ∈ tv t → q ∈ tv t := by
  induction t with
  | leaf a => exact h a (by simp [leaves])
  | node op a b ia ib =>
    have ha := ia (fun u hu => h u (List.mem_append_left _ hu))
    have hb := ib (fun u hu => h u (List.mem_append_right _ hu))
    cases op
    · exact fun h => h.imp ha hb
    · exact fun h => ⟨ha h.1,hb h.2⟩
def separates (P : Finset Tab) (R : Tab) :=
  ∀ p q : Cell, (∀ u ∈ P, p ∈ u → q ∈ u) → p ∈ R → q ∈ R
private lemma bound (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (t : Tr) (v : tv t = R) (h : ∀ u ∈ leaves t, u ∈ gs.foldl step free) :
    8 ≤ (leaves t).toFinset.card + gs.length := by
  classical
  obtain ⟨P,hP,hc,run⟩ := extract gs free (leaves t).toFinset (by simpa using h)
  apply le_trans (lb P hP _) hc
  intro p q hp
  rw [← v]
  apply leaf_mono t p q
  intro u hu
  apply inherits gs (A := ↑P) hp u
  exact run _ (fun _ ht => ht) u (List.mem_toFinset.mpr hu)

private lemma repl_len (t s : Tr) (u : Tab) :
    (leaves (rep u s t)).length + (leaves t).count u =
    (leaves t).length + (leaves t).count u * (leaves s).length := by
  classical
  induction t with
  | leaf a => by_cases h : a = u <;> simp [rep,leaves,h,Ne.symm,eq_comm,Nat.add_comm]
  | node op a b ia ib =>
    simp only [rep,leaves,List.length_append,List.count_append,Nat.add_mul] at *
    omega
private lemma repl_mem (t s : Tr) (u v : Tab) (h : v ∈ leaves (rep u s t)) :
    (v ∈ leaves t ∧ v ≠ u) ∨ v ∈ leaves s := by
  classical
  induction t with
  | leaf a => by_cases e : a = u
              · right;simpa [rep,e] using h
              · left;have hv : v = a := by simpa [rep,leaves,e] using h
                exact ⟨by simp [leaves,hv],hv ▸ e⟩
  | node op a b ia ib =>
    rcases List.mem_append.mp h with ha | hb
    · exact (ia ha).imp_left (fun h => ⟨List.mem_append_left _ h.1,h.2⟩)
    · exact (ib hb).imp_left (fun h => ⟨List.mem_append_right _ h.1,h.2⟩)

private lemma nodup_of_le (l : List Tab) (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  apply (Multiset.dedup_card_eq_card_iff_nodup (m := (l : Multiset Tab))).mp
  exact Nat.le_antisymm (List.toFinset_card_le l) h

private theorem flatten (R : Tab) (lb : ∀ P : Finset Tab, (∀ u ∈ P, u ∈ free) → separates P R → 8 ≤ P.card)
    (gs : List G) (t : Tr) (v : tv t = R) (h : ∀ u ∈ leaves t, u ∈ gs.foldl step free)
    (budget : (leaves t).length + gs.length ≤ 8) :
    ∃ z : Tr, tv z = R ∧ (∀ u ∈ leaves z, u ∈ free) ∧ (leaves z).Nodup ∧ (leaves z).length ≤ 8 := by
  classical
  have hc := bound R lb gs t v h
  have nodup : (leaves t).Nodup := nodup_of_le _ (by omega)
  induction gs using List.reverseRecOn generalizing t with
  | nil => exact ⟨t,v,h,nodup,by simpa using budget⟩
  | append_singleton pre g ih =>
    have hb : (leaves t).length+1+pre.length ≤ 8 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using budget
    by_cases ok : ∀ u ∈ leaves t, u ∈ pre.foldl step free
    · exact ih t v ok (by omega) (bound R lb pre t v ok) nodup
    · obtain ⟨u,hu,hn⟩ : ∃ u ∈ leaves t, u ∉ pre.foldl step free := by simpa using ok
      have hz : u ∈ step (pre.foldl step free) g := by simpa using h u hu
      obtain ⟨ha,hb',he⟩ := hz.resolve_left hn
      let s := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
      have vs : tv s = u := he.symm
      let z := rep u s t
      have vz : tv z = R := (rep_val t s u vs).trans v
      have cnt : (leaves t).count u = 1 := (List.nodup_iff_count_eq_one.mp nodup) _ hu
      have length := repl_len t s u
      have sl : (leaves s).length = 2 := rfl
      rw [cnt,sl] at length
      have small : (leaves z).length+pre.length ≤ 8 := by dsimp only [z]; omega
      have hz' : ∀ w ∈ leaves z, w ∈ pre.foldl step free := by
        intro w hw
        rcases repl_mem t s u w hw with ⟨hmem,ne⟩ | hs
        · have hw' : w ∈ step (pre.foldl step free) g := by simpa using h w hmem
          exact hw'.resolve_right (fun h => ne (h.2.2.trans he.symm))
        · rcases (show w = g.1 ∨ w = g.2.1 by simpa [s,leaves] using hs) with e|e
          · exact e ▸ ha
          · exact e ▸ hb'
      have c := bound R lb pre z vz hz'
      exact ih z vz hz' small c (nodup_of_le _ (by omega))
noncomputable def cert (s : Bool) (p : Cell) : Tr → Finset Tab := Tr.rec
  (fun a => {a}) (fun op a _ l r => if s = op then l ∪ r else if decide (p ∈ tv a) = s then l else r)
private lemma cert_sub (t : Tr) (s : Bool) (p : Cell) {u : Tab} (h : u ∈ cert s p t) : u ∈ leaves t := by
  induction t with
  | leaf a => simpa [cert,leaves] using h
  | node op a b ia ib =>
    change u ∈ leaves a ++ leaves b
    change u ∈ (if s = op then cert s p a ∪ cert s p b else if _ then cert s p a else cert s p b) at h
    split_ifs at h
    · exact List.mem_append.mpr ((Finset.mem_union.mp h).imp ia ib)
    · exact List.mem_append_left _ (ia h)
    · exact List.mem_append_right _ (ib h)

private lemma positive (t : Tr) (p q : Cell) (hp : p ∈ tv t) (hn : q ∉ tv t) :
    ∃ u ∈ cert true p t, p ∈ u ∧ q ∉ u := by
  classical
  induction t with
  | leaf a => exact ⟨a,Finset.mem_singleton_self _,hp,hn⟩
  | node op a b ia ib =>
    cases op
    · change p ∈ tv a ∨ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∨ q ∈ tv b) at hn
      by_cases ha : p ∈ tv a
      · simpa only [cert,decide_eq_true ha,ite_true,Bool.true_eq_false,if_false] using ia ha (fun h => hn (Or.inl h))
      · simpa only [cert,decide_eq_false ha,Bool.false_eq_true,Bool.true_eq_false,if_false] using ib (hp.resolve_left ha) (fun h => hn (Or.inr h))
    · change p ∈ tv a ∧ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∧ q ∈ tv b) at hn
      by_cases hq : q ∈ tv a
      · obtain ⟨u,hu,h⟩ := ib hp.2 (fun h => hn ⟨hq,h⟩)
        exact ⟨u,Finset.mem_union_right _ hu,h⟩
      · obtain ⟨u,hu,h⟩ := ia hp.1 hq
        exact ⟨u,Finset.mem_union_left _ hu,h⟩
private lemma negative (t : Tr) (p q : Cell) (hp : p ∈ tv t) (hn : q ∉ tv t) :
    ∃ u ∈ cert false q t, p ∈ u ∧ q ∉ u := by
  classical
  induction t with
  | leaf a => exact ⟨a,Finset.mem_singleton_self _,hp,hn⟩
  | node op a b ia ib =>
    cases op
    · change p ∈ tv a ∨ p ∈ tv b at hp
      change ¬ (q ∈ tv a ∨ q ∈ tv b) at hn
      rcases hp with hp|hp
      · obtain ⟨u,hu,h⟩ := ia hp (fun h => hn (Or.inl h))
        exact ⟨u,Finset.mem_union_left _ hu,h⟩
      · obtain ⟨u,hu,h⟩ := ib hp (fun h => hn (Or.inr h))
        exact ⟨u,Finset.mem_union_right _ hu,h⟩
    · change p ∈ tv a ∧ p ∈ tv b at hp
      change ¬(q ∈ tv a ∧ q ∈ tv b) at hn
      by_cases ha : q ∈ tv a
      · simpa only [cert,decide_eq_true ha,Bool.true_eq_false,Bool.false_eq_true,if_false] using ib hp.2 (fun h => hn ⟨ha,h⟩)
      · simpa only [cert,decide_eq_false ha,Bool.false_eq_true,if_false,ite_true] using ia hp.1 ha

private lemma cross_unique (t : Tr) (p q : Cell) (distinct : (leaves t).Nodup) {u v : Tab}
    (up : u ∈ cert true p t) (un : u ∈ cert false q t)
    (vp : v ∈ cert true p t) (vn : v ∈ cert false q t) : u = v := by
  classical
  induction t with
  | leaf a => simpa [cert] using ((Finset.mem_singleton.mp up).trans (Finset.mem_singleton.mp vp).symm)
  | node op a b ia ib =>
    obtain ⟨da,db,dj⟩ := List.nodup_append'.mp distinct
    have dis (w : Tab) {s₁ s₂ : Bool} {p₁ p₂ : Cell} (l : w ∈ cert s₁ p₁ a) (r : w ∈ cert s₂ p₂ b) :
        False := dj (cert_sub _ _ _ l) (cert_sub _ _ _ r)
    have node_cert (s o : Bool) (z : Cell) : cert s z (.node o a b) =
        (if s = o then cert s z a ∪ cert s z b else if decide (z ∈ tv a) = s then cert s z a else cert s z b) := rfl
    cases op
    · simp only [node_cert,Bool.true_eq_false,if_false,if_true,Finset.mem_union,decide_eq_true_eq] at up un vp vn
      by_cases h : p ∈ tv a
      · rw [if_pos h] at up vp
        exact ia da up (un.resolve_right (dis u up)) vp (vn.resolve_right (dis v vp))
      · rw [if_neg h] at up vp
        exact ib db up (un.resolve_left (fun l => dis u l up)) vp (vn.resolve_left (fun l => dis v l vp))
    · simp only [node_cert,Bool.false_eq_true,if_false,if_true,Finset.mem_union,decide_eq_false_iff_not] at up un vp vn
      by_cases h : q ∉ tv a
      · rw [if_pos h] at un vn
        exact ia da (up.resolve_right (dis u un)) un (vp.resolve_right (dis v vn)) vn
      · rw [if_neg h] at un vn
        exact ib db (up.resolve_left (fun l => dis u l un)) un (vp.resolve_left (fun l => dis v l vn)) vn
abbrev M := Fin 32
def bit (m : M) (i : Fin 5) : Bool := m.val.testBit i.val
def den (ax : Bool) (m : M) : Tab := {p | bit m (if ax then p.2 else p.1) = true}
private lemma representSet (a : Set (Fin 5)) : ∃ m : M, ∀ i, bit m i = true ↔ i ∈ a := by
  classical
  have all : ∀ f : Fin 5 → Bool, ∃ m : M, ∀ i, bit m i = f i := by decide +kernel
  obtain ⟨m,hm⟩ := all (fun i => decide (i ∈ a))
  exact ⟨m, fun i => by simp [hm]⟩
def covers (P : Finset Tab) (A B : Finset M) :=
  ∀ u ∈ P, (∃ m ∈ A, u = den false m) ∨ (∃ m ∈ B, u = den true m)
private lemma get_families (P : Finset Tab) (f : ∀ u ∈ P, u ∈ free) :
    ∃ A B : Finset M, A.card+B.card ≤ P.card ∧ covers P A B := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp [covers]⟩
  | @insert u P hu ih =>
    obtain ⟨A,B,hc,h⟩ := ih (fun w hw => f w (Finset.mem_insert_of_mem hw))
    rcases f u (Finset.mem_insert_self ..) with ⟨a,ha⟩ | ⟨a,ha⟩
    · obtain ⟨m,hm⟩ := representSet a
      have eu : u = den false m := by rw [ha]; ext x; exact (hm x.1).symm
      refine ⟨insert m A,B,?_,?_⟩
      · have hh := Finset.card_insert_le m A; rw [Finset.card_insert_of_notMem hu]; omega
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inl ⟨m,Finset.mem_insert_self ..,eu⟩
        · exact (h w hw).imp_left (fun ⟨k,hk,e⟩ => ⟨k,Finset.mem_insert_of_mem hk,e⟩)
    · obtain ⟨m,hm⟩ := representSet a
      have eu : u = den true m := by rw [ha]; ext x; exact (hm x.2).symm
      refine ⟨A,insert m B,?_,?_⟩
      · have hh := Finset.card_insert_le m B; rw [Finset.card_insert_of_notMem hu]; omega
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr ⟨m,Finset.mem_insert_self ..,eu⟩
        · exact (h w hw).imp_right (fun ⟨k,hk,e⟩ => ⟨k,Finset.mem_insert_of_mem hk,e⟩)

def atCell (axis : Bool) (i k : Fin 5) : Cell := if axis then (k,i) else (i,k)
def table (n : Nat) (p : Cell) : Bool := n.testBit (5*p.1.val+p.2.val)
def clauses (n : Nat) (axis : Bool) : List (List M) := (List.finRange 5).flatMap fun i =>
  ((List.finRange 5).filter fun j => (List.finRange 5).any fun k =>
    table n (atCell axis i k) && !(table n (atCell axis j k))).map fun j =>
      (List.finRange 32).filter fun m => bit m i && !bit m j
def hits (A : Finset M) (cs : List (List M)) := ∀ c ∈ cs, ∃ m ∈ c, m ∈ A
private lemma forces_hits {P : Finset Tab} {A B : Finset M} {n : Nat}
    (h : covers P A B) (sep : separates P {p | table n p = true}) (axis : Bool) :
    hits (if axis then B else A) (clauses n axis) := by
  classical
  intro c hc
  simp only [clauses,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,List.mem_filter,
    List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hc
  obtain ⟨i,j,⟨k,hpos,hneg⟩,rfl⟩ := hc
  have bad : ¬ (∀ u ∈ P, atCell axis i k ∈ u → atCell axis j k ∈ u) := by
    intro hh
    exact Bool.noConfusion (hneg.symm.trans (sep _ _ hh hpos))
  push_neg at bad
  obtain ⟨u,hu,h1,h2⟩ := bad
  rcases h _ hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩ <;> cases axis <;>
    simp_all [atCell,den] <;> exact ⟨m,by simp_all⟩

def missing (cs : List (List M)) (s : List M) : Option (List M) :=
  cs.find? (fun c => !(c.any fun x => s.contains x))
def accepted (can : List (List M)) (s : List M) : Bool :=
  can.any fun v => v.all fun x => s.contains x
def scan (cs can : List (List M)) : Nat → List M → Bool
  | 0,s => (missing cs s).isSome || accepted can s
  | d+1,s => (missing cs s).elim (accepted can s) (fun c => c.all fun x => scan cs can d (x::s))
private lemma found {cs : List (List M)} {v : List M} {seen : List M}
    (h : missing cs seen = some v) : v ∈ cs ∧ ∀ x ∈ v, x ∉ seen := by
  have hp := List.find?_some (by exact h : cs.find? _ = some v)
  exact ⟨List.mem_of_find?_eq_some h,by simpa using hp⟩
private lemma finish_scan {can : List (List M)} {seen : List M} {A : Finset M} (hs : ∀ x ∈ seen, x ∈ A)
    (ok : accepted can seen = true) : ∃ v ∈ can, ∀ x ∈ v, x ∈ A := by
  obtain ⟨v,hv,hh⟩ := List.any_eq_true.mp ok
  exact ⟨v,hv,fun x hx => hs x (by simpa using List.all_eq_true.mp hh x hx)⟩
private lemma completeness (cs can : List (List M)) (A : Finset M) (hit : hits A cs)
    (d : Nat) (seen : List M) (hs : ∀ x ∈ seen, x ∈ A)
    (bound : A.card ≤ seen.toFinset.card+d) (ok : scan cs can d seen = true) :
    ∃ v ∈ can, ∀ x ∈ v, x ∈ A := by
  classical
  induction d generalizing seen with
  | zero =>
    cases e : missing cs seen with
    | none => exact finish_scan hs (by simpa [scan,e] using ok)
    | some c =>
      obtain ⟨hc,hn⟩ := found e
      obtain ⟨x,hx,ha⟩ := hit c hc
      have sub : seen.toFinset ⊆ A := fun x hx => hs x (List.mem_toFinset.mp hx)
      have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      have : x ∈ seen.toFinset := eq ▸ ha
      exact (hn x hx (by simpa using this)).elim
  | succ d ih =>
    cases e : missing cs seen with
    | none => exact finish_scan hs (by simpa [scan,e] using ok)
    | some c =>
      obtain ⟨hc,hn⟩ := found e
      obtain ⟨x,hx,ha⟩ := hit c hc
      have xn : x ∉ seen.toFinset := by simpa using hn x hx
      have hscan : c.all (fun x => scan cs can d (x::seen)) = true := by simpa [scan,e] using ok
      apply ih (x::seen) _ _ (List.all_eq_true.mp hscan x hx)
      · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · exact ha
        · exact hs y hy
      · simp only [List.toFinset_cons,Finset.card_insert_of_notMem xn]; omega

def allFour (can : List (List M)) : Bool := can.all fun v => decide (v.toFinset.card = 4)
private lemma pick_small {cs can : List (List M)} {A : Finset M} (hit : hits A cs)
    (hs : scan cs can 4 [] = true) (hf : allFour can = true) (ha : A.card ≤ 4) :
    ∃ v ∈ can, v.toFinset = A ∧ A.card = 4 := by
  obtain ⟨v,hv,sub⟩ := completeness cs can A hit 4 [] (by simp) (by simpa using ha) hs
  have h4 : v.toFinset.card = 4 := of_decide_eq_true (List.all_eq_true.mp hf v hv)
  have hsub : v.toFinset ⊆ A := fun x hx => sub x (List.mem_toFinset.mp hx)
  have e := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨v,hv,e,e ▸ h4⟩
private lemma min_four {cs can : List (List M)} {A : Finset M} (hit : hits A cs)
    (hs : scan cs can 4 [] = true) (hf : allFour can = true) : 4 ≤ A.card := by
  by_contra! h
  obtain ⟨_,_,_,e⟩ := pick_small hit hs hf (by omega)
  omega
def pt (x : Nat) : Cell := (Fin.ofNat 5 ((x % 25) / 5), Fin.ofNat 5 x)
def onlySep (v : List M) (i j : Fin 5) (m : M) : Bool :=
  v.all fun a => !(bit a i && !bit a j) || a == m
private lemma only_mem {v : List M} {i j : Fin 5} {m a : M} (h : onlySep v i j m = true)
    (ha : a ∈ v.toFinset) (hi : bit a i = true) (hj : ¬ bit a j = true) : a = m := by
  have := List.all_eq_true.mp h a (List.mem_toFinset.mp ha)
  simpa [hi,Bool.eq_false_iff.mpr hj] using this
private lemma row_force {P : Finset Tab} {r c : List M} (h : covers P r.toFinset c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep r i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (i,k) ∈ u) (hj : (j,k) ∉ u) : u = den false m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · rw [only_mem hs ha hi hj]
  · exact False.elim (hj hi)
private lemma col_force {P : Finset Tab} {r c : List M} (h : covers P r.toFinset c.toFinset)
    {i j k : Fin 5} {m : M} (hs : onlySep c i j m = true) {u : Tab} (hu : u ∈ P)
    (hi : (k,i) ∈ u) (hj : (k,j) ∉ u) : u = den true m := by
  rcases h _ hu with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
  · exact False.elim (hj hi)
  · rw [only_mem hs ha hi hj]

def validAt (n : Nat) (r c : List M) (p q : Cell) (rp rn cp cn : Fin 5) (m k : M) : Bool :=
  table n p && (!table n q && (!table n (rp,p.2) && (table n (rn,q.2) &&
  (!table n (p.1,cp) && (table n (q.1,cn) && (onlySep r p.1 rp m &&
  (onlySep r rn q.1 m && (onlySep c p.2 cp k && onlySep c cn q.2 k))))))))
def valid (n : Nat) (r c : List M) (x : Nat) : Bool :=
  validAt n r c (pt x) (pt (x/25)) (Fin.ofNat 5 (x/625)) (Fin.ofNat 5 (x/3125))
    (Fin.ofNat 5 (x/15625)) (Fin.ofNat 5 (x/78125)) (Fin.ofNat 32 (x/390625)) (Fin.ofNat 32 (x/12500000))
private lemma impossible_at {n : Nat} {r c : List M} {t : Tr}
    (v : tv t = {p | table n p = true}) (nd : (leaves t).Nodup)
    (h : covers (leaves t).toFinset r.toFinset c.toFinset)
    {p q : Cell} {rp rn cp cn : Fin 5} {m k : M}
    (ok : validAt n r c p q rp rn cp cn m k = true) : False := by
  classical
  simp only [validAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨pp,nn,pr,nr,pc,nc,spr,snr,spc,snc⟩ := ok
  have po (j : Cell) (e : table n j = true) : j ∈ tv t := v ▸ e
  have ne (j : Cell) (e : table n j = false) : j ∉ tv t := by
    rw [v]; exact fun e' => Bool.noConfusion (e.symm.trans e')
  obtain ⟨u,hu,up,ub⟩ := positive t p (rp,p.2) (po _ pp) (ne _ pr)
  obtain ⟨w,hw,wp,wb⟩ := negative t (rn,q.2) q (po _ nr) (ne _ nn)
  obtain ⟨y,hy,yp,yb⟩ := positive t p (p.1,cp) (po _ pp) (ne _ pc)
  obtain ⟨z,hz,zp,zb⟩ := negative t (q.1,cn) q (po _ nc) (ne _ nn)
  have ueq := row_force h spr (List.mem_toFinset.mpr (cert_sub _ _ _ hu)) up ub
  have weq := row_force h snr (List.mem_toFinset.mpr (cert_sub _ _ _ hw)) wp wb
  have yeq := col_force h spc (List.mem_toFinset.mpr (cert_sub _ _ _ hy)) yp yb
  have zeq := col_force h snc (List.mem_toFinset.mpr (cert_sub _ _ _ hz)) zp zb
  rw [weq,← ueq] at hw
  rw [zeq,← yeq] at hz
  have uy := cross_unique t p q nd hu hw hy hz
  rw [uy,yeq] at up ub
  exact ub up

def zipOK (f : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => f a b && zipOK f as bs
  | _,_ => false
private lemma zip_sound {f : α → β → Bool} {xs : List α} {ys : List β} (h : zipOK f xs ys = true) :
    ∀ a ∈ xs, ∃ b ∈ ys, f a b = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hh : f x y = true ∧ zipOK f xs ys = true := by simpa only [zipOK,Bool.and_eq_true] using h
      obtain ⟨hf,ht⟩ := hh
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h'
      · exact ⟨y,List.mem_cons_self ..,hf⟩
      · obtain ⟨b,hb,hf⟩ := ih ht a h'
        exact ⟨b,List.mem_cons_of_mem _ hb,hf⟩
def gridOK (n : Nat) (rows cols : List (List M)) (grid : List (List Nat)) :=
  zipOK (fun r g => zipOK (valid n r) cols g) rows grid

private theorem exclude (n : Nat) (rows cols : List (List M)) (grid : List (List Nat))
    (sr : scan (clauses n false) rows 4 [] = true) (sc : scan (clauses n true) cols 4 [] = true)
    (fr : allFour rows = true) (fc : allFour cols = true) (ok : gridOK n rows cols grid = true)
    (gs : List G) (budget : gs.length ≤ 7) (out : {p | table n p = true} ∈ gs.foldl step free) : False := by
  classical
  let R : Tab := {p | table n p = true}
  have lb (P : Finset Tab) (F : ∀ u ∈ P, u ∈ free) (S : separates P R) : 8 ≤ P.card := by
    obtain ⟨A,B,hc,h⟩ := get_families P F
    have aa := min_four (forces_hits h S false) sr fr
    have bb := min_four (forces_hits h S true) sc fc
    change 4 ≤ A.card at aa
    change 4 ≤ B.card at bb
    omega
  obtain ⟨t,v,f,nd,sz⟩ := flatten R lb gs (.leaf R) rfl (by simpa [leaves,R] using out) (by change 1 + gs.length ≤ 8; omega)
  let P := (leaves t).toFinset
  obtain ⟨A,B,hc,h⟩ := get_families P (fun u hu => f u (List.mem_toFinset.mp hu))
  have hs : separates P R := fun p q h => v ▸ leaf_mono t p q (fun u hu => h u (List.mem_toFinset.mpr hu))
  have ar : hits A (clauses n false) := forces_hits h hs false
  have ac : hits B (clauses n true) := forces_hits h hs true
  have aa := min_four ar sr fr
  have bb := min_four ac sc fc
  have pc : P.card ≤ (leaves t).length := List.toFinset_card_le _
  obtain ⟨r,hr,er,_⟩ := pick_small ar sr fr (by omega)
  obtain ⟨c,hc',ec,_⟩ := pick_small ac sc fc (by omega)
  obtain ⟨g,_,hg⟩ := zip_sound ok r hr
  obtain ⟨x,_,hx⟩ := zip_sound hg c hc'
  rw [← er,← ec] at h
  exact impossible_at v nd h hx

abbrev PtI := Fin 25
def tblMask (axis : Bool) (m : M) : Nat :=
  ((List.finRange 25).filter (fun i => bit m (if axis then (pt i.val).2 else (pt i.val).1))).foldl
    (fun a i => a + 2^i.val) 0
private theorem tblMask_ok : ∀ b : Bool, ∀ m : M, ∀ i : PtI,
    (tblMask b m).testBit i.val = bit m (if b then (pt i.val).2 else (pt i.val).1) := by decide +kernel
def tags (r c : List M) : List Nat := (r.map (tblMask false)) ++ (c.map (tblMask true))
def positivePts (n : Nat) := (List.finRange 25).filter (fun i => table n (pt i.val))
def negativePts (n : Nat) := (List.finRange 25).filter (fun i => !(table n (pt i.val)))
def survives (l : List Nat) (i j : PtI) := l.all fun m => !(m.testBit i.val) || m.testBit j.val
def forceP (l : List Nat) (ps ns : List PtI) := ps.filter fun p => ns.any (survives l p)
def forceN (l : List Nat) (ps ns : List PtI) := ns.filter fun q => ps.any (fun p => survives l p q)
def parts : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | x::xs => (parts xs).flatMap fun (a,b) => [(x::a,b),(a,x::b)]
def mayFit : Nat → List Nat → List PtI → List PtI → Bool
  | 0,l,ps,ns => (forceP l ps ns).isEmpty
  | d+1,l,ps,ns =>
    if ps.isEmpty || ns.isEmpty then true
    else if !(forceP l ps ns).isEmpty then false
    else if l.any (fun m => ps.all (fun p => m.testBit p.val) && ns.all (fun q => !(m.testBit q.val))) then true
    else (parts l).any fun (a,b) =>
      !a.isEmpty && !b.isEmpty &&
      ((mayFit d a (forceP b ps ns) ns && mayFit d b (forceP a ps ns) ns) ||
       (mayFit d a ps (forceN b ps ns) && mayFit d b ps (forceN a ps ns)))

def decode (m : Nat) : Tab := {p | m.testBit (5*p.1.val+p.2.val) = true}
private theorem pt_index : ∀ i : PtI, 5*(pt i.val).1.val+(pt i.val).2.val = i.val := by decide +kernel
private theorem pt_surj : ∀ p : Cell, ∃ i : PtI, pt i.val = p := by decide +kernel
private lemma dm (m : Nat) (i : PtI) : pt i.val ∈ decode m ↔ m.testBit i.val = true := by
  change m.testBit _ = true ↔ _
  rw [pt_index i]
private lemma dm_den (b : Bool) (m : M) : den b m = decode (tblMask b m) := by
  ext p
  obtain ⟨i,rfl⟩ := pt_surj p
  rw [dm,tblMask_ok]
  rfl
def coversTr (l : List Nat) (t : Tr) := ∀ u ∈ leaves t, ∃ m ∈ l, u = decode m
def fits (t : Tr) (ps ns : List PtI) := (∀ p ∈ ps, pt p.val ∈ tv t) ∧ (∀ q ∈ ns, pt q.val ∉ tv t)
private lemma coversTags {r c : List M} {t : Tr} (h : covers (leaves t).toFinset r.toFinset c.toFinset) :
    coversTr (tags r c) t := by
  intro u hu
  rcases h u (List.mem_toFinset.mpr hu) with ⟨m,hm,e⟩|⟨m,hm,e⟩
  · exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),e.trans (dm_den false m)⟩
  · exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),e.trans (dm_den true m)⟩
private lemma inheritsMask {l : List Nat} {t : Tr} (c : coversTr l t) {p q : PtI}
    (h : survives l p q = true) : pt p.val ∈ tv t → pt q.val ∈ tv t := by
  apply leaf_mono
  intro u hu hp
  obtain ⟨m,hm,rfl⟩ := c u hu
  have good := List.all_eq_true.mp h m hm
  exact (dm m q).mpr (by simpa [(dm m p).mp hp] using good)
private lemma forcedP {l : List Nat} {ps ns : List PtI} {t : Tr} (c : coversTr l t)
    (hn : ∀ q ∈ ns, pt q.val ∉ tv t) {p : PtI} (hp : p ∈ forceP l ps ns) : p ∈ ps ∧ pt p.val ∉ tv t := by
  obtain ⟨hp,h⟩ := List.mem_filter.mp hp
  obtain ⟨q,hq,h⟩ := List.any_eq_true.mp h
  exact ⟨hp,fun hpos => hn q hq (inheritsMask c h hpos)⟩
private lemma forcedN {l : List Nat} {ps ns : List PtI} {t : Tr} (c : coversTr l t)
    (hp : ∀ p ∈ ps, pt p.val ∈ tv t) {q : PtI} (hq : q ∈ forceN l ps ns) : q ∈ ns ∧ pt q.val ∈ tv t := by
  obtain ⟨hq,h⟩ := List.mem_filter.mp hq
  obtain ⟨p,hi,h⟩ := List.any_eq_true.mp h
  exact ⟨hq,inheritsMask c h (hp p hi)⟩
private lemma noForced {l : List Nat} {t : Tr} {ps ns : List PtI} (c : coversTr l t) (f : fits t ps ns) :
    (forceP l ps ns).isEmpty = true := by
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨hi,h⟩ := forcedP c f.2 hp
  exact h (f.1 p hi)
private lemma parts_filter (l : List Nat) (p : Nat → Bool) :
    (l.filter p,l.filter (fun x => !(p x))) ∈ parts l := by
  induction l with
  | nil => simp [parts]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨_,ih,?_⟩
    cases e : p x <;> simp [List.filter,e]
private lemma leaf_exists (t : Tr) : ∃ u, u ∈ leaves t := by
  induction t with
  | leaf u => exact ⟨u, List.mem_singleton_self _⟩
  | node _ a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨u,List.mem_append_left _ hu⟩
private lemma hasTags {l : List Nat} {t : Tr} (c : coversTr l t) : l.isEmpty = false := by
  obtain ⟨u,hu⟩ := leaf_exists t
  obtain ⟨m,hm,_⟩ := c u hu
  cases l <;> simp_all
private lemma split_cover {l : List Nat} {b : Bool} {t s : Tr} (c : coversTr l (.node b t s))
    (nd : (leaves (.node b t s)).Nodup) :
    ∃ a b, (a,b) ∈ parts l ∧ coversTr a t ∧ coversTr b s := by
  classical
  let pre := fun m => decide (decode m ∈ leaves t)
  refine ⟨l.filter pre,l.filter (fun m => !pre m),parts_filter l pre,?_,?_⟩
  · intro u hu
    obtain ⟨m,hm,rfl⟩ := c u (List.mem_append_left _ hu)
    exact ⟨m,List.mem_filter.mpr ⟨hm,by simpa [pre] using hu⟩,rfl⟩
  · intro u hu
    obtain ⟨m,hm,rfl⟩ := c u (List.mem_append_right _ hu)
    have dis := (List.nodup_append'.mp nd).2.2
    have hi : decode m ∉ leaves t := fun h => dis h hu
    exact ⟨m,List.mem_filter.mpr ⟨hm,by simp [pre,hi]⟩,rfl⟩
private theorem may_sound (d : Nat) {t : Tr} {l : List Nat} {ps ns : List PtI}
    (c : coversTr l t) (f : fits t ps ns) (nd : (leaves t).Nodup) : mayFit d l ps ns = true := by
  induction d generalizing t l ps ns with
  | zero => exact noForced c f
  | succ d ih =>
    simp only [mayFit,noForced c f, Bool.not_true, Bool.false_eq_true, if_false]
    split
    · rfl
    split
    · rfl
    next hn =>
      cases t with
      | leaf u =>
        obtain ⟨m,hm,rfl⟩ := c u (List.mem_singleton_self _)
        exfalso
        apply hn
        apply List.any_eq_true.mpr
        refine ⟨m,hm,?_⟩
        simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
        exact ⟨fun p hp => (dm m p).mp (f.1 _ hp),
          fun q hq => Bool.eq_false_iff.mpr (fun h => f.2 _ hq ((dm m q).mpr h))⟩
      | node op t s =>
        obtain ⟨a,b,hab,ca,cb⟩ := split_cover c nd
        obtain ⟨da,db,_⟩ := List.nodup_append'.mp nd
        apply List.any_eq_true.mpr
        refine ⟨(a,b),hab,?_⟩
        simp only [hasTags ca,hasTags cb,Bool.not_false,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true]
        cases op
        · left
          have na (q) (h : q ∈ ns) : pt q.val ∉ tv t := fun hh => f.2 q h (Or.inl hh)
          have nb (q) (h : q ∈ ns) : pt q.val ∉ tv s := fun hh => f.2 q h (Or.inr hh)
          constructor
          · apply ih ca _ da
            exact ⟨fun p hp => (show _ ∨ _ from f.1 p (forcedP cb nb hp).1).resolve_right (forcedP cb nb hp).2,na⟩
          · apply ih cb _ db
            exact ⟨fun p hp => (show _ ∨ _ from f.1 p (forcedP ca na hp).1).resolve_left (forcedP ca na hp).2,nb⟩
        · right
          have pa (p) (h : p ∈ ps) : pt p.val ∈ tv t := (show _ ∧ _ from f.1 p h).1
          have pb (p) (h : p ∈ ps) : pt p.val ∈ tv s := (show _ ∧ _ from f.1 p h).2
          constructor
          · apply ih ca _ da
            exact ⟨pa,fun q hq hh => f.2 _ (forcedN cb pb hq).1 ⟨hh,(forcedN cb pb hq).2⟩⟩
          · apply ih cb _ db
            exact ⟨pb,fun q hq hh => f.2 _ (forcedN ca pa hq).1 ⟨(forcedN ca pa hq).2,hh⟩⟩
private theorem fit_table {t : Tr} {n : Nat} (v : tv t = {p | table n p = true}) :
    fits t (positivePts n) (negativePts n) := by
  constructor
  · intro p hp; rw [v]; exact (List.mem_filter.mp hp).2
  · intro q hq; rw [v]; have h := (List.mem_filter.mp hq).2
    simpa using h

noncomputable def before (g : G) (w : Finset Tab) :=
  insert g.1 (insert g.2.1 (w.erase (value g)))
inductive Route (R : Tab) : Nat → Finset Tab → Prop where
  | goal : Route R 0 {R}
  | skip {s w} : Route R s w → Route R (s+1) w
  | gate {s w} (g : G) (use : value g ∈ w) (fresh : value g ∉ before g w) :
      Route R s w → Route R (s+1) (before g w)
private theorem recover {R : Tab} (gs : List G) (A : Set Tab) (h : R ∈ gs.foldl step A) :
    ∃ w : Finset Tab, (∀ u ∈ w, u ∈ A) ∧ Route R gs.length w := by
  classical
  induction gs generalizing A with
  | nil => exact ⟨{R},by simpa using h,Route.goal⟩
  | cons g gs ih =>
    obtain ⟨w,hw,rt⟩ := ih (step A g) h
    by_cases all : ∀ u ∈ w, u ∈ A
    · exact ⟨w,all,rt.skip⟩
    · obtain ⟨u,hu,bad⟩ : ∃ u ∈ w, u ∉ A := by simpa using all
      obtain ⟨ha,hb,rfl⟩ := (hw u hu).resolve_left bad
      have pre : ∀ u ∈ before g w, u ∈ A := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl|h2
        · exact ha
        rcases Finset.mem_insert.mp h2 with rfl|h3
        · exact hb
        obtain ⟨hne,mem⟩ := Finset.mem_erase.mp h3
        exact (hw v mem).resolve_right (fun h => hne h.2.2)
      exact ⟨_,pre,Route.gate g hu (fun hh => bad (pre _ hh)) rt⟩
private theorem route_size {R : Tab} {s : Nat} {w : Finset Tab} (rt : Route R s w) : w.card ≤ s+1 := by
  induction rt with
  | goal => simp
  | skip h ih => omega
  | gate g use fresh h ih =>
    rename_i s w
    have e := Finset.card_erase_add_one use
    have f := Finset.card_insert_le g.2.1 (w.erase (value g))
    have k := Finset.card_insert_le g.1 (insert g.2.1 (w.erase (value g)))
    unfold before
    omega
private theorem route_sep {R : Tab} {s : Nat} {w : Finset Tab} (rt : Route R s w) : separates w R := by
  induction rt with
  | goal => intro p q hh; exact hh _ (Finset.mem_singleton_self _)
  | skip h ih => exact ih
  | gate g use fresh h ih =>
    intro p q hh
    apply ih p q
    intro u hu
    by_cases he : u = value g
    · subst u
      have ha := hh g.1 (Finset.mem_insert_self ..)
      have hb := hh g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      cases e : g.2.2 <;> simp only [value,e,if_true,if_false,Bool.false_eq_true,Set.mem_inter_iff,Set.mem_union]
      · exact fun hp => hp.imp ha hb
      · exact fun hp => ⟨ha hp.1,hb hp.2⟩
    · exact hh u (by simp [before,he,hu])

def wrVal (op : Bool) (a b : Nat) := if op then a &&& b else a ||| b
private theorem wr_eval (op : Bool) (a b : Nat) :
    decode (wrVal op a b) = (if op then decode a ∩ decode b else decode a ∪ decode b) := by
  ext p
  cases op <;> simp [decode,wrVal,Nat.testBit_and,Nat.testBit_or]
noncomputable def reps (l : List Nat) : Finset Tab := l.toFinset.image decode
private lemma mem_reps {u : Tab} {l : List Nat} : u ∈ reps l ↔ ∃ x ∈ l, decode x = u := by
  simp [reps]
def keepRest (l : List Nat) (a b : Nat) := l.filter (fun x => x != a && x != b)
def inserted (v a b : Nat) (rest : List Nat) (ka kb : Bool) :=
  v :: (if ka then [a] else []) ++ (if kb then [b] else []) ++ rest
private theorem simulate_undo {g : G} {w : Finset Tab} {l : List Nat} (e : before g w = reps l)
    (nd : (l.map decode).Nodup) (hu : value g ∈ w) (fresh : value g ∉ before g w) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ ∃ ka kb : Bool,
      let n := inserted (wrVal g.2.2 a b) a b (keepRest l a b) ka kb
      w = reps n ∧ (n.map decode).Nodup := by
  classical
  obtain ⟨a,ha,ea⟩ := mem_reps.mp (by rw [← e]; exact Finset.mem_insert_self ..)
  obtain ⟨b,hb,eb⟩ := mem_reps.mp (by rw [← e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have ev : decode (wrVal g.2.2 a b) = value g := by rw [wr_eval,ea,eb]; rfl
  have ne : g.1 ≠ g.2.1 := by
    intro h
    have h' : value g = g.1 := by cases h0 : g.2.2 <;> simp [value,h0,h]
    exact fresh (h' ▸ Finset.mem_insert_self ..)
  have nab : a ≠ b := fun h => ne (ea.symm.trans (h ▸ eb))
  have inj : ∀ x ∈ l, ∀ y ∈ l, decode x = decode y → x = y := by
    exact (List.nodup_map_iff_inj_on (d := (List.Nodup.of_map _ nd))).mp nd
  let rest := keepRest l a b
  have restSub (x) (hx : x ∈ rest) : x ∈ l := (List.mem_filter.mp hx).1
  have restNe (x) (hx : x ∈ rest) : x ≠ a ∧ x ≠ b := by simpa [keepRest,rest] using (List.mem_filter.mp hx).2
  have restmem (u : Tab) : u ∈ reps rest ↔ u ∈ w ∧ u ≠ g.1 ∧ u ≠ g.2.1 ∧ u ≠ value g := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_reps.mp h
      have hi : decode x ∈ before g w := e ▸ mem_reps.mpr ⟨x,restSub x hx,rfl⟩
      have xa : decode x ≠ g.1 := fun h => (restNe x hx).1 (inj _ (restSub _ hx) _ ha (h.trans ea.symm))
      have xb : decode x ≠ g.2.1 := fun h => (restNe x hx).2 (inj _ (restSub _ hx) _ hb (h.trans eb.symm))
      have hv := (Finset.mem_erase.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp hi).resolve_left xa)).resolve_left xb))
      exact ⟨hv.2,xa,xb,hv.1⟩
    · rintro ⟨h,xa,xb,xv⟩
      have pre : u ∈ before g w := by simp [before,xv,h]
      obtain ⟨x,hx,rfl⟩ := mem_reps.mp (e ▸ pre)
      exact mem_reps.mpr ⟨x,List.mem_filter.mpr ⟨hx,by
        have hxa : x ≠ a := fun h => xa (h ▸ ea)
        have hxb : x ≠ b := fun h => xb (h ▸ eb)
        simp [hxa,hxb]⟩,rfl⟩
  have restNd : (rest.map decode).Nodup := (List.Sublist.map _ (List.filter_sublist ..)).nodup nd
  have remN (v : Tab) : v ∈ rest.map decode ↔ v ∈ reps rest := by simp [reps]
  refine ⟨a,ha,b,hb,nab,decide (g.1 ∈ w),decide (g.2.1 ∈ w),?_⟩
  have imp1 : value g ≠ g.1 := fun he => fresh (he ▸ Finset.mem_insert_self ..)
  have imp2 : value g ≠ g.2.1 := fun he => fresh (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have rA : g.1 ∉ rest.map decode := fun hh => (restmem _ |>.mp ((remN _).mp hh)).2.1 rfl
  have rB : g.2.1 ∉ rest.map decode := fun hh => (restmem _ |>.mp ((remN _).mp hh)).2.2.1 rfl
  have rV : value g ∉ rest.map decode := fun hh => (restmem _ |>.mp ((remN _).mp hh)).2.2.2 rfl
  have rep_cons (x : Nat) (xs : List Nat) : reps (x::xs) = insert (decode x) (reps xs) := by simp [reps]
  by_cases h1 : g.1 ∈ w <;> by_cases h2 : g.2.1 ∈ w
  all_goals
    constructor
    · ext u
      simp only [inserted, h1,h2,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,List.nil_append,List.cons_append,
        rep_cons,ev,ea,eb,Finset.mem_insert]
      change _ ↔ _
      rw [show keepRest l a b = rest from rfl,restmem]
      grind only
    · simp [inserted,h1,h2,show keepRest l a b = rest from rfl,ev,ea,eb,restNd,rA,rB,rV,ne,imp1,imp2]

private theorem repl_both (t z : Tr) (u v : Tab) : v ∈ leaves (rep u z t) ↔
    (v ∈ leaves t ∧ v ≠ u) ∨ (u ∈ leaves t ∧ v ∈ leaves z) := by
  classical
  induction t with
  | leaf a =>
    by_cases e : a = u
    · subst a; simp [leaves,rep]
    · simp [leaves,rep,e,Ne.symm e]; rintro rfl; exact e
  | node op a b ha hb =>
    change v ∈ leaves (rep u z a) ++ leaves (rep u z b) ↔ _
    simp only [List.mem_append,ha,hb]
    change _ ↔ (v ∈ leaves a ++ leaves b ∧ _) ∨ (u ∈ leaves a ++ leaves b ∧ _)
    simp only [List.mem_append]
    tauto
private theorem tight_tree {R : Tab} {s : Nat} {w : Finset Tab} (rt : Route R s w) (tight : s+1 ≤ w.card) :
    ∃ t : Tr, tv t = R ∧ (leaves t).toFinset = w ∧ (leaves t).Nodup := by
  classical
  induction rt with
  | goal => exact ⟨.leaf R,rfl,by simp [leaves],by simp [leaves]⟩
  | skip h ih => have := route_size h; omega
  | gate g use fresh h ih =>
    rename_i s w
    have q := Finset.card_erase_add_one use
    have a := Finset.card_insert_le g.2.1 (w.erase (value g))
    have b := Finset.card_insert_le g.1 (insert g.2.1 (w.erase (value g)))
    change s+1+1 ≤ (insert g.1 (insert g.2.1 (w.erase (value g)))).card at tight
    obtain ⟨t,val,eq,nd⟩ := ih (by omega)
    let u := value g
    let z := Tr.node g.2.2 (.leaf g.1) (.leaf g.2.1)
    have zu : tv z = u := rfl
    have mem : u ∈ leaves t := List.mem_toFinset.mp (eq ▸ use)
    have count := List.nodup_iff_count_eq_one.mp nd u mem
    have leq : (leaves (rep u z t)).toFinset = before g w := by
      ext x
      simp only [List.mem_toFinset,repl_both,mem,true_and]
      have ew : x ∈ leaves t ↔ x ∈ w := by rw [← eq,List.mem_toFinset]
      simp only [ew, before, Finset.mem_insert,Finset.mem_erase]
      change (_ ∧ _) ∨ x ∈ [g.1,g.2.1] ↔ _
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      tauto
    refine ⟨rep u z t,(rep_val t z u zu).trans val,leq,nodup_of_le _ ?_⟩
    have length := repl_len t z u
    have zl : (leaves z).length = 2 := rfl
    rw [count,zl] at length
    have lc : (leaves t).length = w.card := by rw [← eq,List.toFinset_card_of_nodup nd]
    have cap := route_size h
    rw [leq]; unfold before;omega

abbrev fullPairs : Nat := 2^625-1
def fieldsOK (x : Nat) := ∀ p q : PtI,
  x.testBit (25*p.val+q.val) = x.testBit q.val ∧ x.testBit (625+(25*p.val+q.val)) = x.testBit p.val
def oneCov (v : Nat) := (v >>> 625) &&& (fullPairs ^^^ v)
def unions : List Nat → Nat | [] => 0 | x::xs => oneCov x ||| unions xs
private theorem field_op {a b : Nat} (ha : fieldsOK a) (hb : fieldsOK b) (op : Bool) : fieldsOK (wrVal op a b) := by
  intro p q
  cases op <;> simp [wrVal,Nat.testBit_and,Nat.testBit_or,(ha p q).1,(ha p q).2,(hb p q).1,(hb p q).2]
private lemma ins_fields {l : List Nat} (h : ∀ x ∈ l, fieldsOK x) {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (op ka kb) :
    ∀ x ∈ inserted (wrVal op a b) a b (keepRest l a b) ka kb, fieldsOK x := by
  intro x hx
  cases ka <;> cases kb <;> simp [inserted,keepRest] at hx <;>
    first | grind only [field_op] | aesop
private theorem bit_unions (l : List Nat) (j : Nat) :
    (unions l).testBit j = true ↔ ∃ x ∈ l, (oneCov x).testBit j = true := by
  induction l with
  | nil => simp [unions]
  | cons x xs ih => simp [unions,Nat.testBit_or,ih]
private lemma cov_survives {R : Tab} {D : Nat} (small : D < 2^625)
    (domain : ∀ p q : PtI, D.testBit (25*p.val+q.val) = true → pt p.val ∈ R ∧ pt q.val ∉ R)
    {l : List Nat} (f : ∀ x ∈ l, fieldsOK x) (sep : separates (reps l) R) : D &&& unions l = D := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : D.testBit j = true
  · have lt : j < 625 := by
      by_contra! ge
      have z := Nat.testBit_lt_two_pow (i := j) (x := D) (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) ge))
      simp_all
    let p : PtI := ⟨j/25,by omega⟩
    let q : PtI := ⟨j%25,by omega⟩
    have key : 25*p.val+q.val = j := by dsimp [p,q];omega
    obtain ⟨yes,no⟩ := domain p q (key ▸ hj)
    have fail : ¬ (∀ u ∈ reps l, pt p.val ∈ u → pt q.val ∈ u) := fun h => no (sep _ _ h yes)
    classical
    push_neg at fail
    obtain ⟨u,hu,hp,hq⟩ := fail
    obtain ⟨x,hx,rfl⟩ := mem_reps.mp hu
    have aa := (f _ hx p q).1
    have bb := (f _ hx p q).2
    rw [key] at aa bb
    have yp := (dm x p).mp hp
    have nq := Bool.eq_false_iff.mpr (fun h => hq ((dm x q).mpr h))
    have bit : (unions l).testBit j = true := (bit_unions l j).mpr ⟨x,hx,by
      simp [oneCov,fullPairs,Nat.testBit_and,Nat.testBit_xor,aa,bb,yp,nq,lt]⟩
    simp [hj,bit]
  · simp [Bool.eq_false_iff.mpr hj]
def testGoal (n x : Nat) := (List.finRange 25).all (fun i => x.testBit i.val == table n (pt i.val))
def live : Nat → Nat → Nat → List Nat → Bool
  | n,_,0,l => l.any (testGoal n)
  | n,D,d+1,l => decide (l.length ≤ d+2) && ((D &&& unions l) == D) &&
    ((decide (l.length ≤ d+1) && live n D d l) || l.any (fun a => l.any (fun b =>
      a != b && [false,true].any (fun op =>
        let v := wrVal op a b
        let rest := keepRest l a b
        [false,true].any (fun ka => [false,true].any (fun kb =>
          let next := inserted v a b rest ka kb
          decide (next.length ≤ d+1) && live n D d next))))))
private lemma ls_card (l : List Nat) (nd : (l.map decode).Nodup) : (reps l).card = l.length := by
  have he : reps l = (l.map decode).toFinset := by ext u;simp [reps]
  simpa [he] using List.toFinset_card_of_nodup nd
private theorem live_sound (n D : Nat) (small : D < 2^625) (domain : ∀ p q : PtI, D.testBit (25*p.val+q.val) = true →
    pt p.val ∈ decode n ∧ pt q.val ∉ decode n) {s : Nat} {w : Finset Tab} (rt : Route (decode n) s w)
    (l : List Nat) (e : w = reps l) (nd : (l.map decode).Nodup) (ok : ∀ x ∈ l, fieldsOK x) : live n D s l = true := by
  induction rt generalizing l with
  | goal =>
    have mem : decode n ∈ reps l := e ▸ Finset.mem_singleton_self _
    obtain ⟨x,hx,eq⟩ := mem_reps.mp mem
    refine List.any_eq_true.mpr ⟨x,hx,List.all_eq_true.mpr ?_⟩
    intro i hi
    have hi' := Set.ext_iff.mp eq (pt i.val)
    simpa [dm,table,pt_index] using hi'
  | skip rt ih =>
    have sz := route_size rt
    rw [e,ls_card _ nd] at sz
    have sep := cov_survives small domain ok (e ▸ route_sep rt)
    change (_ && _ && (_ || _)) = true
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at *
    exact ⟨⟨by omega,sep⟩,Or.inl ⟨sz,ih l e nd ok⟩⟩
  | gate g use fresh rt ih =>
    rename_i d w
    have entire := Route.gate g use fresh rt
    have sz := route_size entire
    rw [e,ls_card _ nd] at sz
    have sep := cov_survives small domain ok (e ▸ route_sep entire)
    obtain ⟨a,ha,b,hb,ne,ka,kb,eq,nd'⟩ := simulate_undo e nd use fresh
    let next := inserted (wrVal g.2.2 a b) a b (keepRest l a b) ka kb
    have cap := route_size rt
    rw [eq,ls_card _ nd'] at cap
    have result :=  ih next eq nd' (ins_fields ok ha hb _ _ _)
    have memB (v : Bool) : v ∈ [false,true] := by cases v <;> simp
    change (_ && _ && (_ || _)) = true
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.any_eq_true,bne_iff_ne]
    exact ⟨⟨sz,sep⟩,Or.inr ⟨a,ha,b,hb,ne,g.2.2,memB _,ka,memB _,kb,memB _,cap,result⟩⟩

def maskKey : List M → Nat | [] => 0 | x::xs => 2^x.val ||| maskKey xs
private lemma bit_key (l : List M) (x : M) : (maskKey l).testBit x.val = true ↔ x ∈ l := by
  induction l with
  | nil => simp [maskKey]
  | cons y ys ih => simp only [maskKey,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]; grind only [Fin.ext]
private lemma key_eq {a b : List M} (e : maskKey a = maskKey b) : a.toFinset = b.toFinset := by
  ext m
  simp only [List.mem_toFinset,← bit_key,e]
def exactScan (cs : List (List M)) (keys : List Nat) : Nat → List M → Bool
  | d,s =>
    let miss := missing cs s
    (miss.isSome || keys.contains (maskKey s)) &&
    (match d with
     | 0 => true
     | k+1 => (miss.getD ((List.finRange 32).filter (fun x => !s.contains x))).all (fun x => exactScan cs keys k (x::s)))
private lemma scan_exact (cs can : List (List M)) (A : Finset M) (hit : hits A cs) (d : Nat) (seen : List M)
    (hs : ∀ x ∈ seen, x ∈ A) (cap : A.card ≤ seen.toFinset.card+d)
    (ok : exactScan cs (can.map maskKey) d seen = true) : ∃ v ∈ can, v.toFinset = A := by
  classical
  have sub : seen.toFinset ⊆ A := fun x hx => hs x (List.mem_toFinset.mp hx)
  by_cases eq : seen.toFinset = A
  · have miss : missing cs seen = none := by
      cases h : missing cs seen with
      | none => rfl
      | some v =>
        obtain ⟨hc,no⟩ := found h
        obtain ⟨x,hx,ha⟩ := hit v hc
        exact False.elim (no x hx (List.mem_toFinset.mp (eq ▸ ha)))
    have has : (can.map maskKey).contains (maskKey seen) = true := by
      unfold exactScan at ok
      have h := (Bool.and_eq_true_iff.mp ok).1
      simpa [miss] using h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp has)
    exact ⟨v,hv,(key_eq e).trans eq⟩
  · cases d with
    | zero =>
      have := Finset.eq_of_subset_of_card_le sub (by omega)
      contradiction
    | succ d =>
      let m := missing cs seen
      have step : (m.getD ((List.finRange 32).filter (fun x => !seen.contains x))).all
          (fun x => exactScan cs (can.map maskKey) d (x::seen)) = true := by
        unfold exactScan at ok; exact (Bool.and_eq_true_iff.mp ok).2
      have pick : ∃ x ∈ m.getD ((List.finRange 32).filter (fun x => !seen.contains x)), x ∈ A ∧ x ∉ seen := by
        cases h : missing cs seen with
        | none =>
          obtain ⟨x,ha,hx⟩ : ∃ x ∈ A, x ∉ seen.toFinset := by
            by_contra! bad
            exact eq (Finset.Subset.antisymm sub bad)
          exact ⟨x,by simp_all [m],ha,by simpa using hx⟩
        | some v =>
          obtain ⟨hv,miss⟩ := found h
          obtain ⟨x,hx,ha⟩ := hit v hv
          exact ⟨x,by simpa [m,h] using hx,ha,miss x hx⟩
      obtain ⟨x,hx,ha,hn⟩ := pick
      have hs' : ∀ y ∈ x::seen, y ∈ A := by simpa [ha] using hs
      have hn' : x ∉ seen.toFinset := by simpa using hn
      have cap' : A.card ≤ (x::seen).toFinset.card+d := by simp only [List.toFinset_cons,Finset.card_insert_of_notMem hn']; omega
      exact scan_exact cs can A hit d (x::seen) hs' cap' (List.all_eq_true.mp step x hx)
termination_by d

def leafCodes (f : Bool → M → Nat) (r c : List M) := r.map (f false) ++ c.map (f true)
private theorem root_repr {P : Finset Tab} {r c : List M} {f : Bool → M → Nat}
    (spec : ∀ b m, decode (f b m) = den b m) (cov : covers P r.toFinset c.toFinset)
    (hr : r.Nodup) (hc : c.Nodup) (cap : r.toFinset.card+c.toFinset.card ≤ P.card) :
    P = reps (leafCodes f r c) ∧ ((leafCodes f r c).map decode).Nodup ∧ P.card = r.length+c.length := by
  classical
  let l := leafCodes f r c
  have sub : P ⊆ reps l := by
    intro u hu
    rcases cov u hu with ⟨m,hm,rfl⟩|⟨m,hm,rfl⟩
    · exact mem_reps.mpr ⟨f false m,List.mem_append_left _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),spec ..⟩
    · exact mem_reps.mpr ⟨f true m,List.mem_append_right _ (List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩),spec ..⟩
  have size := Finset.card_image_le (f := decode) (s := l.toFinset)
  have lens : l.length = r.length+c.length := by simp [l,leafCodes]
  rw [List.toFinset_card_of_nodup hr,List.toFinset_card_of_nodup hc] at cap
  have hl := List.toFinset_card_le l
  change (reps l).card ≤ _ at size
  have e : P = reps l := Finset.eq_of_subset_of_card_le sub (by omega)
  have eq : (l.map decode).toFinset = reps l := by ext;simp [reps]
  have m : (l.map decode).Nodup := nodup_of_le _ (by rw [eq,← e,List.length_map];omega)
  have same := congrArg Finset.card e
  exact ⟨e,m,by omega⟩
private lemma route_pad {s : Nat} {P : Finset Tab} {R : Tab} (rt : Route R s P) (k : Nat) : Route R (s+k) P := by
  induction k with
  | zero => exact rt
  | succ k h => exact h.skip
def verifyPair (n D : Nat) (f : Bool → M → Nat) (r c : List M) (x : Nat) : Bool :=
  if r.length+c.length > 7 then true else if r.length+c.length < 7 then !(live n D 6 (leafCodes f r c))
  else if x=0 then !(mayFit 4 (tags r c) (positivePts n) (negativePts n)) else valid n r c x
private theorem finish_six (n D : Nat) (f : Bool → M → Nat) (rows cols : List (List M))
    (small : D < 2^625)
    (domain : ∀ p q : PtI, D.testBit (25*p.val+q.val) = true → pt p.val ∈ decode n ∧ pt q.val ∉ decode n)
    (goodf : ∀ b m, fieldsOK (f b m)) (spec : ∀ b m, decode (f b m) = den b m)
    (rmin : scan (clauses n false) [] 2 [] = true) (cmin : scan (clauses n true) [] 2 [] = true)
    (rall : exactScan (clauses n false) (rows.map maskKey) 4 [] = true)
    (call : exactScan (clauses n true) (cols.map maskKey) 4 [] = true)
    (rn : ∀ v ∈ rows, List.Nodup v) (cn : ∀ v ∈ cols, List.Nodup v)
    (ok : ∀ r ∈ rows, ∀ c ∈ cols, ∃ x, verifyPair n D f r c x = true)
    (gs : List G) (len : gs.length ≤ 6) (out : decode n ∈ gs.foldl step free) : False := by
  classical
  obtain ⟨P,freeP,rt₀⟩ := recover gs free out
  have rt : Route (decode n) 6 P := by simpa only [Nat.add_sub_of_le len] using route_pad rt₀ (6-gs.length)
  obtain ⟨A,B,hc,cov⟩ := get_families P freeP
  have sep := route_sep rt
  have hitA : hits A (clauses n false) := forces_hits cov sep false
  have hitB : hits B (clauses n true) := forces_hits cov sep true
  have min3 {cs : List (List M)} {U : Finset M} (hit : hits U cs) (ss : scan cs [] 2 []=true) : 3 ≤ U.card := by
    by_contra! h
    obtain ⟨v,X,_⟩ := completeness cs [] U hit 2 [] (by simp) (by simp;omega) ss
    exact List.not_mem_nil X
  have a := min3 hitA rmin
  have b := min3 hitB cmin
  have sz := route_size rt
  obtain ⟨r,hr,er⟩ := scan_exact _ rows A hitA 4 [] (by simp) (by simp;omega) rall
  obtain ⟨c,hm,ec⟩ := scan_exact _ cols B hitB 4 [] (by simp) (by simp;omega) call
  rw [← er,← ec] at cov hc
  obtain ⟨eq,nd,card⟩ := root_repr spec cov (rn r hr) (cn c hm) hc
  obtain ⟨x,hx⟩ := ok r hr c hm
  have cap : ¬ r.length+c.length>7 := by omega
  simp only [verifyPair,if_neg cap] at hx
  by_cases loose : r.length+c.length<7
  · rw [if_pos loose] at hx
    have validF : ∀ v ∈ leafCodes f r c, fieldsOK v := by
      intro v hv
      rcases List.mem_append.mp hv with hv|hv <;> obtain ⟨m,_,rfl⟩ := List.mem_map.mp hv <;> exact goodf _ _
    have yes := live_sound n D small domain rt _ eq nd validF
    simp [yes] at hx
  · obtain ⟨t,vt,leaf,dt⟩ := tight_tree rt (by omega)
    rw [← leaf] at cov
    rw [if_neg loose] at hx
    by_cases z : x=0
    · have yes := may_sound 4 (coversTags cov) (fit_table vt) dt
      simp [z,yes] at hx
    · have v : valid n r c x = true := by simpa [z] using hx
      exact impossible_at vt dt cov v

inductive AxisTree where
  | nil
  | leaf (x : Nat)
  | fork (op : Bool) (a b : AxisTree)
def axisShapes : Nat → List Nat → List AxisTree
  | 0,l => .nil :: l.map AxisTree.leaf
  | d+1,l => .nil :: l.map AxisTree.leaf ++ (parts l).flatMap (fun (a,b) =>
      if a.isEmpty || b.isEmpty then [] else (axisShapes d a).flatMap fun s =>
        (axisShapes d b).flatMap fun t => [AxisTree.fork false s t, AxisTree.fork true s t])
private lemma nil_shape (d : Nat) (l : List Nat) : AxisTree.nil ∈ axisShapes d l := by
  cases d <;> simp [axisShapes]
private lemma leaf_shape (d : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) :
    AxisTree.leaf x ∈ axisShapes d l := by
  cases d <;> simp [axisShapes,h]
def combineMask (op : Bool) (x y : Nat) : Nat := if op then x &&& y else x ||| y
def menu : AxisTree → List Nat
  | .nil => [0,31]
  | .leaf x => [0,31,(Fin.ofNat 32 x).val]
  | .fork op s t => 0 :: 31 :: ((menu s).flatMap fun x => (menu t).map (combineMask op x)).eraseDups
private lemma menu_consts (s : AxisTree) : 0 ∈ menu s ∧ 31 ∈ menu s := by cases s <;> simp [menu]
private lemma fullbit : ∀ i : Fin 5, (31:Nat).testBit i.val = true := by decide +kernel
def realizesAxis (axis : Bool) (t : Tr) (s : AxisTree) := ∀ j : Fin 5,
  ∃ x ∈ menu s, ∀ i : Fin 5, atCell axis i j ∈ tv t ↔ x.testBit i.val = true
def axisCovers (axis : Bool) (l : List Nat) (t : Tr) := ∀ u ∈ leaves t,
  (∃ x ∈ l, u = den axis (Fin.ofNat 32 x)) ∨ (∃ m, u = den (!axis) m)
private lemma one_axis {axis : Bool} {u : Tab} {m : M} (e : u = den (!axis) m) :
    realizesAxis axis (.leaf u) .nil := by
  subst u
  intro j
  cases h : bit m j
  · refine ⟨0,by simp [menu],?_⟩
    intro i; cases axis <;> simp [tv,den,atCell,h]
  · refine ⟨31,by simp [menu],?_⟩
    intro i; cases axis <;> simp [tv,den,atCell,h,fullbit]
private lemma tvUnion (a b : Tr) (p : Cell) : p ∈ tv (.node false a b) ↔ p ∈ tv a ∨ p ∈ tv b := Iff.rfl
private lemma tvInter (a b : Tr) (p : Cell) : p ∈ tv (.node true a b) ↔ p ∈ tv a ∧ p ∈ tv b := Iff.rfl
private lemma merge_menu {axis op : Bool} {t u : Tr} {s z : AxisTree}
    (a : realizesAxis axis t s) (b : realizesAxis axis u z) :
    realizesAxis axis (.node op t u) (.fork op s z) := by
  intro j
  obtain ⟨x,hx,e⟩ := a j
  obtain ⟨y,hy,f⟩ := b j
  refine ⟨combineMask op x y,?_,?_⟩
  · apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
    apply List.mem_eraseDups.mpr
    exact List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩
  · intro i
    cases op <;> simp [tvUnion,tvInter,combineMask,Nat.testBit_or,Nat.testBit_and,e i,f i]
private lemma collapse_left {axis op : Bool} {t u : Tr} {s : AxisTree}
    (a : realizesAxis axis t .nil) (b : realizesAxis axis u s) :
    realizesAxis axis (.node op t u) s := by
  intro j
  obtain ⟨x,hx,e⟩ := a j
  obtain ⟨y,hy,f⟩ := b j
  have h : x=0 ∨ x=31 := by simpa [menu] using hx
  rcases h with rfl|rfl <;> cases op
  · exact ⟨y,hy,fun i => by simp [tvUnion,tvInter,e i,f i]⟩
  · exact ⟨0,(menu_consts s).1,fun i => by simp [tvUnion,tvInter,e i]⟩
  · exact ⟨31,(menu_consts s).2,fun i => by simp [tvUnion,tvInter,e i,fullbit]⟩
  · exact ⟨y,hy,fun i => by simp [tvUnion,tvInter,e i,f i,fullbit]⟩
private lemma collapse_right {axis op : Bool} {t u : Tr} {s : AxisTree}
    (a : realizesAxis axis t s) (b : realizesAxis axis u .nil) :
    realizesAxis axis (.node op t u) s := by
  intro j
  obtain ⟨x,hx,f⟩ := collapse_left (op:=op) b a j
  exact ⟨x,hx,fun i => by
    rw [← f i]; cases op <;> simp [tv,or_comm,and_comm]⟩
private lemma no_axis {axis : Bool} (t : Tr) (h : axisCovers axis [] t) : realizesAxis axis t .nil := by
  induction t with
  | leaf u =>
    rcases h u (by simp [leaves]) with ⟨_,hm,_⟩ | ⟨m,e⟩
    · simp at hm
    · exact one_axis e
  | node op a b ia ib =>
    exact collapse_left (ia (fun u hu => h u (List.mem_append_left _ hu)))
      (ib (fun u hu => h u (List.mem_append_right _ hu)))
private lemma part_sizes {a b l : List Nat} (e : (a,b) ∈ parts l) :
    a.length+b.length=l.length ∧ (a=[] → b=l) ∧ (b=[] → a=l) := by
  induction l generalizing a b with
  | nil => simp [parts] at e; obtain ⟨rfl,rfl⟩ := e; simp
  | cons x xs ih =>
    obtain ⟨⟨r,s⟩,h,mem⟩ := List.mem_flatMap.mp e
    obtain ⟨hsize,hleft,hright⟩ := ih h
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨av,bv⟩|⟨av,bv⟩
    · subst a; subst b
      exact ⟨by simp; omega,by simp,fun z => by rw [hright z]⟩
    · subst a; subst b
      exact ⟨by simp; omega,fun z => by rw [hleft z],by simp⟩
private lemma axis_split {axis op : Bool} {l : List Nat} {t u : Tr}
    (h : axisCovers axis l (.node op t u)) (nd : (leaves (.node op t u)).Nodup) :
    ∃ a b, (a,b) ∈ parts l ∧ axisCovers axis a t ∧ axisCovers axis b u := by
  classical
  let p := fun x => decide (den axis (Fin.ofNat 32 x) ∈ leaves t)
  refine ⟨l.filter p,l.filter (fun x => !(p x)),parts_filter l p,?_,?_⟩
  · intro v hv
    rcases h v (List.mem_append_left _ hv) with ⟨x,hx,rfl⟩|hh
    · exact Or.inl ⟨x,List.mem_filter.mpr ⟨hx,by simpa [p] using hv⟩,rfl⟩
    · exact Or.inr hh
  · intro v hv
    rcases h v (List.mem_append_right _ hv) with ⟨x,hx,rfl⟩|hh
    · have no : den axis (Fin.ofNat 32 x) ∉ leaves t := fun hh => (List.nodup_append'.mp nd).2.2 hh hv
      exact Or.inl ⟨x,List.mem_filter.mpr ⟨hx,by simpa only [p,Bool.not_eq_true',decide_eq_false_iff_not] using no⟩,rfl⟩
    · exact Or.inr hh
private theorem axis_project (axis : Bool) (t : Tr) (l : List Nat) (d : Nat)
    (size : l.length ≤ d) (c : axisCovers axis l t) (nd : (leaves t).Nodup) :
    ∃ s ∈ axisShapes d l, realizesAxis axis t s := by
  induction t generalizing l d with
  | leaf v =>
    rcases c v (by simp [leaves]) with ⟨x,hx,rfl⟩|⟨m,e⟩
    · refine ⟨.leaf x,leaf_shape d l x hx,?_⟩
      intro j
      refine ⟨(Fin.ofNat 32 x).val,by simp [menu],?_⟩
      intro i; cases axis <;> rfl
    · exact ⟨.nil,nil_shape d l,one_axis e⟩
  | node op t u it iu =>
    obtain ⟨a,b,ab,ha,hb⟩ := axis_split c nd
    obtain ⟨da,db,_⟩ := List.nodup_append'.mp nd
    obtain ⟨lens,emptyA,emptyB⟩ := part_sizes ab
    by_cases ea : a=[]
    · have el := emptyA ea
      subst a; subst b
      obtain ⟨s,hs,ok⟩ := iu _ _ size hb db
      exact ⟨s,hs,collapse_left (no_axis t ha) ok⟩
    by_cases eb : b=[]
    · have el := emptyB eb
      subst b; subst a
      obtain ⟨s,hs,ok⟩ := it _ _ size ha da
      exact ⟨s,hs,collapse_right ok (no_axis u hb)⟩
    have za : 0<a.length := List.length_pos_iff.mpr ea
    have zb : 0<b.length := List.length_pos_iff.mpr eb
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨s,hs,st⟩ := it a d (by omega) ha da
      obtain ⟨z,hz,zt⟩ := iu b d (by omega) hb db
      refine ⟨.fork op s z,?_,merge_menu st zt⟩
      apply List.mem_cons_of_mem
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨(a,b),ab,?_⟩
      simp only [List.isEmpty_iff, Bool.or_eq_true,ea,eb,false_or,if_false]
      apply List.mem_flatMap.mpr
      refine ⟨s,hs,List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩
      cases op <;> simp

def maskCode : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| maskCode xs
private lemma memMask (l : List Nat) (x : Nat) : (maskCode l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [maskCode]
  | cons a l ih => simp only [maskCode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]; tauto
def included (v w : Nat) := (v &&& w) == v
private lemma bit_included {v w x : Nat} (h : included v w = true) (hx : v.testBit x = true) :
    w.testBit x = true := by
  have eq : v &&& w = v := beq_iff_eq.mp h
  have z := congrArg (fun k : Nat => k.testBit x) eq
  simpa only [Nat.testBit_and,hx,Bool.true_and] using z
abbrev Pool := List (List Nat)
def poolHas (w : Pool) (need : Nat) := w.any fun v => included need (maskCode v)
def unionVals (op : Bool) (x y : List Nat) := 0 :: 31 :: (x.flatMap (fun u => y.map (combineMask op u)))
def poolStep (f : List Nat → Pool) (l : List Nat) :=
  (poolHas (f l) (maskCode [0,31]) && (l.all (fun x => poolHas (f l) (maskCode [0,31,(Fin.ofNat 32 x).val])))) &&
    (parts l).all fun (a,b) => (a.isEmpty || b.isEmpty) ||
      (f a).all fun x => (f b).all fun y =>
        poolHas (f l) (maskCode (unionVals false x y)) && poolHas (f l) (maskCode (unionVals true x y))
private lemma pool_witness {v : Pool} {l : List Nat} (h : poolHas v (maskCode l) = true) :
    ∃ c ∈ v, ∀ x ∈ l, x ∈ c := by
  obtain ⟨c,hc,e⟩ := List.any_eq_true.mp h
  exact ⟨c,hc,fun x hx => (memMask c x).mp (bit_included e ((memMask l x).mpr hx))⟩
private lemma subParts {a b l : List Nat} (e : (a,b) ∈ parts l) : a.Sublist l ∧ b.Sublist l := by
  induction l generalizing a b with
  | nil => simp [parts] at e; obtain ⟨rfl,rfl⟩ := e; simp
  | cons x xs ih =>
    obtain ⟨⟨r,s⟩,h,mem⟩ := List.mem_flatMap.mp e
    obtain ⟨one,two⟩ := ih h
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨av,bv⟩|⟨av,bv⟩
    · subst a; subst b; exact ⟨one.cons_cons x,two.cons x⟩
    · subst a; subst b; exact ⟨one.cons x,two.cons_cons x⟩
private theorem pool_bound {f : List Nat → Pool} {base : List Nat}
    (ok : ∀ v, v.Sublist base → poolStep f v = true)
    (d : Nat) {l : List Nat} (sub : l.Sublist base) {s : AxisTree} (hs : s ∈ axisShapes d l) :
    ∃ w ∈ f l, ∀ x ∈ menu s, x ∈ w := by
  induction d generalizing l s with
  | zero =>
    obtain ⟨start,steps⟩ := Bool.and_eq_true_iff.mp (ok l sub)
    obtain ⟨empty,atoms⟩ := Bool.and_eq_true_iff.mp start
    have onLeaf (x : Nat) (h : x ∈ l) := pool_witness (List.all_eq_true.mp atoms x h)
    simp only [axisShapes,List.mem_cons,List.mem_map] at hs
    rcases hs with rfl|⟨x,hx,rfl⟩
    · exact pool_witness empty
    · exact onLeaf x hx
  | succ d ih =>
    obtain ⟨start,steps⟩ := Bool.and_eq_true_iff.mp (ok l sub)
    obtain ⟨empty,atoms⟩ := Bool.and_eq_true_iff.mp start
    have onLeaf (x : Nat) (h : x ∈ l) := pool_witness (List.all_eq_true.mp atoms x h)
    simp only [axisShapes,List.mem_cons,List.mem_append,List.mem_map] at hs
    rcases hs with (rfl|⟨x,hx,rfl⟩)|h
    · exact pool_witness empty
    · exact onLeaf x hx
    obtain ⟨⟨a,b⟩,hp,h⟩ := List.mem_flatMap.mp h
    dsimp only at h
    split at h
    · simp at h
    next proper =>
      obtain ⟨s₁,h₁,h⟩ := List.mem_flatMap.mp h
      obtain ⟨s₂,h₂,h⟩ := List.mem_flatMap.mp h
      obtain ⟨sa,sb⟩ := subParts hp
      obtain ⟨v,hv,vv⟩ := ih (sa.trans sub) h₁
      obtain ⟨w,hw,ww⟩ := ih (sb.trans sub) h₂
      have st := List.all_eq_true.mp steps (a,b) hp
      dsimp only at st
      have both := (Bool.or_eq_true_iff.mp st).resolve_left proper
      have comb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp both v hv) w hw)
      have join (op : Bool) (cert : poolHas (f l) (maskCode (unionVals op v w)) = true) :
          ∃ c ∈ f l, ∀ x ∈ menu (.fork op s₁ s₂), x ∈ c := by
        obtain ⟨c,hc,cv⟩ := pool_witness cert
        refine ⟨c,hc,fun x hx => cv x ?_⟩
        simp only [menu,List.mem_cons,List.mem_eraseDups,List.mem_flatMap,List.mem_map] at hx
        rcases hx with rfl|rfl|⟨u,hu,y,hy,rfl⟩
        · simp [unionVals]
        · simp [unionVals]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨u,vv u hu,List.mem_map.mpr ⟨y,ww y hy,rfl⟩⟩))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact join false comb.1
      · exact join true comb.2

def axisFits (n : Nat) (axis : Bool) (w : List Nat) := (List.finRange 5).all fun j =>
  w.any fun x => (List.finRange 5).all fun i => x.testBit i.val == table n (atCell axis i j)
private theorem axis_impossible (n : Nat) (axis : Bool) (base : List Nat) (f : List Nat → Pool)
    (steps : base.sublists.all (poolStep f) = true)
    (reject : (f base).all (fun w => !(axisFits n axis w)) = true)
    {t : Tr} (v : tv t = {p | table n p = true}) (c : axisCovers axis base t)
    (nd : (leaves t).Nodup) : False := by
  obtain ⟨s,hs,cert⟩ := axis_project axis t base base.length (by omega) c nd
  have step (w : List Nat) (ww : w.Sublist base) : poolStep f w = true :=
    List.all_eq_true.mp steps w (List.mem_sublists.mpr ww)
  obtain ⟨w,hw,cv⟩ := pool_bound step base.length (List.Sublist.refl base) hs
  have no := List.all_eq_true.mp reject w hw
  have fits : axisFits n axis w = true := by
    apply List.all_eq_true.mpr
    intro j _
    obtain ⟨x,hx,sem⟩ := cert j
    apply List.any_eq_true.mpr
    refine ⟨x,cv x hx,List.all_eq_true.mpr ?_⟩
    intro i _
    apply beq_iff_eq.mpr
    have eq := sem i
    rw [v] at eq
    change (table n (atCell axis i j) = true ↔ x.testBit i.val = true) at eq
    exact Bool.eq_iff_iff.mpr eq.symm
  simp [fits] at no
def excludesAxis (n : Nat) (axis : Bool) (r : List M) : Prop := ∀ t : Tr,
    tv t = {p | table n p = true} → axisCovers axis (r.map Fin.val) t → (leaves t).Nodup → False
private lemma axis_from_cover {r c : List M} {t : Tr} (h : covers (leaves t).toFinset r.toFinset c.toFinset)
    (ax : Bool) : axisCovers ax ((if ax then c else r).map Fin.val) t := by
  intro u hu
  have H := h u (List.mem_toFinset.mpr hu)
  cases ax <;> rcases H with ⟨m,hm,e⟩|⟨m,hm,e⟩
  · exact Or.inl ⟨m.val,List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩,by simpa using e⟩
  · exact Or.inr ⟨m,e⟩
  · exact Or.inr ⟨m,e⟩
  · exact Or.inl ⟨m.val,List.mem_map.mpr ⟨m,List.mem_toFinset.mp hm,rfl⟩,by simpa using e⟩

def deniesQuartets (n : Nat) (r c : List M) : Prop := ∀ P : Finset Tab,
    Route (decode n) 8 P → covers P r.toFinset c.toFinset → r.toFinset.card+c.toFinset.card ≤ P.card → False
private theorem route_program {R : Tab} {s : Nat} {P : Finset Tab} (rt : Route R s P)
    (A : Set Tab) (src : ∀ u ∈ P, u ∈ A) : ∃ gs : List G, gs.length ≤ s ∧ R ∈ gs.foldl step A := by
  classical
  induction rt generalizing A with
  | goal => exact ⟨[],by simp,src R (Finset.mem_singleton_self R)⟩
  | skip h ih =>
    obtain ⟨gs,b,ok⟩ := ih A src
    exact ⟨gs,by omega,ok⟩
  | gate g use fresh h ih =>
    rename_i s w
    have post (u : Tab) (hu : u ∈ w) : u ∈ step A g := by
      by_cases ex : u=value g
      · exact Or.inr ⟨src _ (Finset.mem_insert_self ..),
          src _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),ex⟩
      · exact Or.inl (src _ (by simp [before,hu,ex]))
    obtain ⟨gs,b,ok⟩ := ih _ post
    exact ⟨g::gs,by simp; omega,ok⟩
private theorem close_eight (n : Nat) (rows cols : List (List M))
    (rs : scan (clauses n false) rows 4 [] = true) (cs : scan (clauses n true) cols 4 [] = true)
    (rf : allFour rows = true) (cf : allFour cols = true)
    (rowNo : ∀ r ∈ rows, excludesAxis n false r)
    (colNo : ∀ c ∈ cols, excludesAxis n true c)
    (denied : ∀ r ∈ rows, ∀ c ∈ cols, deniesQuartets n r c)
    (gs : List G) (len : gs.length ≤ 8) (h : decode n ∈ gs.foldl step free) : False := by
  classical
  obtain ⟨P,fre,route⟩ := recover gs free h
  have rt : Route (decode n) 8 P := by simpa only [Nat.add_sub_of_le len] using route_pad route (8-gs.length)
  obtain ⟨A,B,hc,cov⟩ := get_families P fre
  have hitA := forces_hits cov (route_sep rt) false
  have hitB := forces_hits cov (route_sep rt) true
  change hits A (clauses n false) at hitA
  change hits B (clauses n true) at hitB
  have aa := min_four hitA rs rf
  have bb := min_four hitB cs cf
  have sz := route_size rt
  by_cases small : P.card ≤ 8
  · obtain ⟨r,hr,er,_⟩ := pick_small hitA rs rf (by omega)
    obtain ⟨c,hm,ec,_⟩ := pick_small hitB cs cf (by omega)
    apply denied r hr c hm P rt <;> simpa only [er,ec] using ‹_›
  · obtain ⟨t,vt,leaf,nd⟩ := tight_tree rt (by omega)
    rw [← leaf] at cov
    by_cases low : A.card ≤ 4
    · obtain ⟨r,hr,er,_⟩ := pick_small hitA rs rf low
      have cv : covers (leaves t).toFinset r.toFinset B.toList.toFinset := by simpa [er] using cov
      exact rowNo r hr t vt (axis_from_cover cv false) nd
    · obtain ⟨c,hm,ec,_⟩ := pick_small hitB cs cf (by omega)
      have cv : covers (leaves t).toFinset A.toList.toFinset c.toFinset := by simpa [ec] using cov
      exact colNo c hm t vt (axis_from_cover cv true) nd

def moveAxis (ax : Bool) (p : Fin 5 → Fin 5) (z : Cell) : Cell :=
  if ax then (z.1,p z.2) else (p z.1,z.2)
def reindexed (h : Cell → Cell) (A : Tab) : Tab := {z | h z ∈ A}
noncomputable def pullAxis (h : Cell → Cell) : Tr → Tr
  | .leaf A => .leaf (reindexed h A)
  | .node op a b => .node op (pullAxis h a) (pullAxis h b)
private lemma pull_leaves (h : Cell → Cell) (t : Tr) :
    leaves (pullAxis h t) = (leaves t).map (reindexed h) := by
  induction t with
  | leaf A => rfl
  | node op a b ia ib =>
    change leaves (pullAxis h a) ++ leaves (pullAxis h b) = (leaves a ++ leaves b).map _
    rw [List.map_append,ia,ib]
private lemma pull_value (h : Cell → Cell) (t : Tr) (z : Cell) : z ∈ tv (pullAxis h t) ↔ h z ∈ tv t := by
  induction t with
  | leaf A => rfl
  | node op a b ia ib =>
    cases op <;> simp only [pullAxis,tvUnion,tvInter,ia,ib]
private lemma move_surj (ax : Bool) {p : Fin 5 → Fin 5} (surj : Function.Surjective p) :
    Function.Surjective (moveAxis ax p) := by
  rintro ⟨i,j⟩
  cases ax
  · obtain ⟨k,h⟩ := surj i; exact ⟨(k,j),by simp [moveAxis,h]⟩
  · obtain ⟨k,h⟩ := surj j; exact ⟨(i,k),by simp [moveAxis,h]⟩
private lemma idx_inj {h : Cell → Cell} (surj : Function.Surjective h) : Function.Injective (reindexed h) := by
  intro a b eq
  ext z
  obtain ⟨w,rfl⟩ := surj z
  exact show w ∈ reindexed h a ↔ w ∈ reindexed h b from eq ▸ Iff.rfl
def bankChange (p : Fin 5 → Fin 5) (a b : List M) := a.all fun x => b.any fun y =>
  (List.finRange 5).all fun i => bit x (p i) == bit y i
private lemma transferred {n m : Nat} {ax : Bool} {a b : List M} (p : Fin 5 → Fin 5)
    (surj : Function.Surjective p) (banks : bankChange p a b = true)
    (tables : ∀ z : Cell, table n (moveAxis ax p z) = table m z)
    {t : Tr} (v : tv t = {z | table n z = true}) (cover : axisCovers ax (a.map Fin.val) t) (nd : (leaves t).Nodup) :
    tv (pullAxis (moveAxis ax p) t) = {z | table m z = true} ∧
    axisCovers ax (b.map Fin.val) (pullAxis (moveAxis ax p) t) ∧ (leaves (pullAxis (moveAxis ax p) t)).Nodup := by
  let f := moveAxis ax p
  constructor
  · ext z; rw [pull_value,v]; change table n (moveAxis ax p z) = true ↔ table m z = true; rw [tables z]
  constructor
  · intro u hu; rw [pull_leaves] at hu
    obtain ⟨src,hs,rfl⟩ := List.mem_map.mp hu
    rcases cover src hs with ⟨x,hx,rfl⟩|⟨mask,rfl⟩
    · obtain ⟨mask,hin,eq⟩ := List.mem_map.mp hx
      subst x
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp banks mask hin)
      have sem i := beq_iff_eq.mp (List.all_eq_true.mp e i (List.mem_finRange i))
      refine Or.inl ⟨y.val,List.mem_map.mpr ⟨y,hy,rfl⟩,?_⟩
      ext z; cases ax <;> simp [reindexed,moveAxis,den,sem]
    · refine Or.inr ⟨mask,?_⟩
      cases ax <;> rfl
  · rw [pull_leaves]
    exact nd.map (idx_inj (move_surj ax surj))
private lemma reindexAxis {n m : Nat} {ax : Bool} {a b : List M} (p : Fin 5 → Fin 5)
    (surj : Function.Surjective p) (banks : bankChange p a b = true)
    (tables : ∀ z : Cell, table n (moveAxis ax p z) = table m z) (no : excludesAxis m ax b) : excludesAxis n ax a := by
  intro t v c nd
  obtain ⟨v',c',nd'⟩ := transferred p surj banks tables v c nd
  exact no _ v' c' nd'
private theorem bankCons {P : List M → Prop} {v : List M} {t : List (List M)}
    (h : P v) (r : ∀ z ∈ t, P z) : ∀ z ∈ v::t, P z := by
  intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exact h; exact r z hz
private theorem bankScanFirst {cs can : List (List M)} {cl : List M}
    (h : missing cs [] = some cl) (s : cl.all (fun m => scan cs can 3 [m]) = true) :
    scan cs can 4 [] = true := by simpa [scan,h] using s
private def indexPool : Nat → Pool
  | 0 => [[0,31]]
  | 2 => [[0,1,31]]
  | 66 => [[0,1,6,7,31]]
  | 1090 => [[0,1,2,3,6,7,10,11,31],[0,1,6,7,10,11,14,15,31]]
  | 1049666 => [[0,1,2,3,4,5,6,7,10,11,20,21,30,31],[0,1,2,3,6,7,10,11,20,21,22,23,30,31],[0,1,4,5,6,7,10,11,14,15,20,21,30,31],[0,1,6,7,10,11,14,15,20,21,22,23,30,31]]
  | 2114 => [[0,1,2,3,6,7,11,31],[0,1,6,7,11,15,31]]
  | 16779330 => [[0,1,2,3,6,7,8,9,10,11,24,25,30,31],[0,1,2,3,6,7,11,24,25,26,27,30,31],[0,1,6,7,8,9,11,14,15,24,25,30,31],[0,1,6,7,11,15,24,25,27,30,31]]
  | 1048642 => [[0,1,4,5,6,7,20,21,31],[0,1,6,7,20,21,22,23,31]]
  | 16777282 => [[0,1,6,7,24,25,30,31]]
  | 1026 => [[0,1,10,11,31]]
  | 1049602 => [[0,1,10,11,20,21,30,31]]
  | 2050 => [[0,1,11,31]]
  | 16779266 => [[0,1,8,9,11,24,25,31],[0,1,11,24,25,27,31]]
  | 1048578 => [[0,1,20,21,31]]
  | 16777218 => [[0,1,24,25,31]]
  | 8 => [[0,3,31]]
  | 40 => [[0,1,3,5,31],[0,3,5,7,31]]
  | 1064 => [[0,1,2,3,5,10,15,31],[0,1,3,5,10,11,15,31],[0,2,3,5,7,10,15,31],[0,3,5,7,10,11,15,31]]
  | 1049640 => [[0,1,2,3,4,5,7,10,15,20,23,31],[0,1,2,3,4,5,10,14,15,20,30,31],[0,1,2,3,4,5,10,20,22,23,30,31],[0,1,2,3,5,10,15,20,21,22,23,30,31],[0,1,3,4,5,10,11,14,15,20,23,30,31],[0,1,3,5,10,11,15,20,21,23,30,31],[0,2,3,4,5,6,7,10,14,15,20,22,23,30,31],[0,2,3,5,7,10,15,20,21,22,23,30,31],[0,3,4,5,7,10,11,14,15,20,23,30,31],[0,3,5,7,10,11,15,20,21,23,30,31]]
  | 16424 => [[0,1,2,3,4,5,14,31],[0,1,2,3,5,14,15,31],[0,1,3,4,5,14,15,31],[0,2,3,4,5,6,7,14,31],[0,2,3,5,7,14,15,31],[0,3,4,5,7,14,15,31]]
  | 16793640 => [[0,1,2,3,4,5,8,10,12,14,24,25,27,29,31],[0,1,2,3,4,5,14,24,25,26,27,28,29,30,31],[0,1,2,3,5,8,10,11,14,15,24,27,31],[0,1,2,3,5,8,13,14,15,24,29,31],[0,1,2,3,5,14,15,24,25,26,27,29,30,31],[0,1,3,4,5,8,11,14,15,24,27,31],[0,1,3,4,5,8,12,13,14,15,24,29,31],[0,1,3,4,5,14,15,24,25,27,28,29,30,31],[0,1,3,5,8,9,11,13,14,15,24,25,27,29,31],[0,2,3,4,5,6,7,8,10,12,14,24,27,29,31],[0,2,3,4,5,6,7,14,24,26,27,28,29,30,31],[0,2,3,5,7,8,10,13,14,15,24,27,29,31],[0,2,3,5,7,14,15,24,26,27,29,30,31],[0,3,4,5,7,8,11,12,14,15,24,27,29,31],[0,3,4,5,7,14,15,24,27,28,29,30,31],[0,3,5,7,8,11,13,14,15,24,27,29,31]]
  | 1048616 => [[0,1,3,4,5,20,23,31],[0,1,3,5,20,21,23,31],[0,3,4,5,7,20,23,31],[0,3,5,7,20,21,23,31]]
  | 16777256 => [[0,1,3,5,24,25,27,29,31],[0,3,5,7,24,27,29,31]]
  | 1032 => [[0,2,3,10,31],[0,3,10,11,31]]
  | 1049608 => [[0,2,3,10,20,22,23,30,31],[0,3,10,11,20,23,30,31]]
  | 4104 => [[0,3,12,15,31]]
  | 2101256 => [[0,1,3,4,5,12,15,21,31],[0,1,3,12,13,15,21,29,31],[0,3,4,7,12,15,21,23,31],[0,3,12,15,21,23,29,31]]
  | 69210120 => [[0,1,2,3,4,5,8,10,12,15,16,21,26,31],[0,1,2,3,4,5,12,14,15,16,20,21,26,30,31],[0,1,2,3,8,10,12,13,15,16,21,24,26,29,31],[0,1,2,3,12,13,14,15,16,21,26,28,29,30,31],[0,1,3,4,5,8,11,12,15,16,17,21,26,27,31],[0,1,3,4,5,12,15,16,17,20,21,26,27,30,31],[0,1,3,8,9,11,12,13,15,21,26,27,29,31],[0,1,3,8,12,16,17,21,24,25,26,27,29,31],[0,1,3,12,13,15,16,17,21,26,27,28,29,30,31],[0,2,3,4,6,7,12,14,15,21,23,26,30,31],[0,2,3,4,7,8,10,12,15,16,18,21,23,26,31],[0,2,3,4,12,16,18,20,21,22,23,26,30,31],[0,2,3,8,10,12,15,16,18,21,23,24,26,29,31],[0,2,3,12,14,15,16,18,21,23,26,28,29,30,31],[0,3,4,7,8,11,12,15,16,19,21,23,26,27,31],[0,3,4,7,12,15,16,19,20,21,23,26,27,30,31],[0,3,8,11,12,15,16,19,21,23,24,26,27,29,31],[0,3,12,15,16,19,21,23,26,27,28,29,30,31]]
  | 67112968 => [[0,2,3,8,10,12,15,26,31],[0,2,3,12,14,15,26,30,31],[0,3,8,11,12,15,26,27,31],[0,3,12,15,26,27,30,31]]
  | 8200 => [[0,1,3,13,31],[0,3,13,15,31]]
  | 2105352 => [[0,1,3,5,13,15,21,31],[0,1,3,5,13,21,23,31],[0,1,3,13,15,21,29,31],[0,1,3,13,21,23,29,31],[0,3,5,7,13,15,21,23,31],[0,3,13,15,21,23,29,31]]
  | 69214216 => [[0,1,2,3,5,8,10,13,15,16,21,26,31],[0,1,2,3,5,8,13,16,18,21,23,26,31],[0,1,2,3,8,10,13,15,16,21,24,26,29,31],[0,1,2,3,8,13,16,18,21,23,24,26,29,31],[0,1,3,5,8,9,13,16,17,21,26,27,31],[0,1,3,5,8,9,13,16,19,21,23,26,27,31],[0,1,3,5,8,11,13,15,16,17,21,26,27,31],[0,1,3,8,9,11,13,15,21,26,27,29,31],[0,1,3,8,9,13,16,17,21,24,25,26,27,29,31],[0,1,3,8,9,13,21,23,26,27,29,31],[0,1,3,13,15,16,17,21,26,27,29,31],[0,1,3,13,16,17,19,21,23,26,27,29,31],[0,2,3,5,7,8,10,13,15,16,18,21,23,26,31],[0,2,3,8,10,13,15,16,18,21,23,24,26,29,31],[0,3,5,7,8,11,13,15,16,19,21,23,26,27,31],[0,3,8,11,13,15,16,19,21,23,24,26,27,29,31]]
  | 4202504 => [[0,1,2,3,4,13,22,31],[0,1,3,4,5,13,22,23,31],[0,2,3,4,6,13,15,22,31],[0,3,4,7,13,15,22,23,31]]
  | 138420232 => [[0,1,2,3,4,9,13,18,22,27,31],[0,1,3,4,5,9,13,18,19,22,23,27,31],[0,2,3,4,6,9,11,13,15,18,22,27,31],[0,3,4,7,9,11,13,15,18,19,22,23,27,31]]
  | 67117064 => [[0,1,2,3,8,13,26,31],[0,1,3,8,9,13,26,27,31],[0,2,3,8,10,13,15,26,31],[0,3,8,11,13,15,26,27,31]]
  | 134225928 => [[0,1,3,9,13,27,31],[0,3,9,11,13,15,27,31]]
  | 16392 => [[0,2,3,14,31],[0,3,14,15,31]]
  | 16793608 => [[0,2,3,8,10,14,24,27,31],[0,2,3,14,24,26,27,30,31],[0,3,8,11,14,15,24,27,31],[0,3,14,15,24,27,30,31]]
  | 1048584 => [[0,3,20,23,31]]
  | 2097160 => [[0,1,3,21,31],[0,3,21,23,31]]
  | 69206024 => [[0,1,2,3,16,21,26,31],[0,1,3,16,17,21,26,27,31],[0,2,3,16,18,21,23,26,31],[0,3,16,19,21,23,26,27,31]]
  | 4194312 => [[0,2,3,22,31],[0,3,22,23,31]]
  | 138412040 => [[0,2,3,18,22,27,31],[0,3,18,19,22,23,27,31]]
  | 16777224 => [[0,3,24,27,31]]
  | 67108872 => [[0,2,3,26,31],[0,3,26,27,31]]
  | 134217736 => [[0,3,27,31]]
  | 32 => [[0,5,31]]
  | 1056 => [[0,5,10,15,31]]
  | 1049632 => [[0,4,5,10,14,15,20,30,31],[0,5,10,15,20,21,30,31]]
  | 16416 => [[0,4,5,14,31],[0,5,14,15,31]]
  | 16793632 => [[0,4,5,8,12,14,24,29,31],[0,4,5,14,24,28,29,30,31],[0,5,8,13,14,15,24,29,31],[0,5,14,15,24,29,30,31]]
  | 1048608 => [[0,4,5,20,31],[0,5,20,21,31]]
  | 16777248 => [[0,5,24,29,31]]
  | 64 => [[0,6,31]]
  | 1088 => [[0,2,6,10,31],[0,6,10,14,31]]
  | 1049664 => [[0,2,4,6,10,20,30,31],[0,2,6,10,20,22,30,31],[0,4,6,10,14,20,30,31],[0,6,10,14,20,22,30,31]]
  | 2112 => [[0,2,6,11,31],[0,6,11,15,31]]
  | 16779328 => [[0,2,6,8,10,11,24,30,31],[0,2,6,11,24,26,27,30,31],[0,6,8,11,14,15,24,30,31],[0,6,11,15,24,27,30,31]]
  | 1048640 => [[0,4,6,20,31],[0,6,20,22,31]]
  | 16777280 => [[0,6,24,30,31]]
  | 128 => [[0,7,31]]
  | 2176 => [[0,3,7,11,31],[0,7,11,15,31]]
  | 2099328 => [[0,1,3,5,7,11,21,31],[0,1,3,7,11,21,23,31],[0,1,5,7,11,15,21,31],[0,1,7,11,15,21,23,31]]
  | 69208192 => [[0,1,2,3,5,7,10,11,16,21,26,31],[0,1,2,3,5,7,11,16,17,21,26,27,31],[0,1,2,3,7,10,11,16,18,21,23,26,31],[0,1,2,3,7,11,15,21,23,26,27,31],[0,1,2,3,7,11,16,17,18,19,21,23,26,27,31],[0,1,2,5,7,10,11,15,16,21,26,31],[0,1,2,5,7,11,15,16,17,21,26,27,31],[0,1,2,7,10,11,15,16,18,21,23,26,31],[0,1,7,11,15,16,17,21,23,26,27,31],[0,2,7,11,15,16,18,21,23,26,27,31]]
  | 1075841152 => [[0,1,2,3,4,5,6,7,10,11,20,21,30,31],[0,1,2,3,6,7,10,11,20,21,22,23,30,31],[0,1,4,5,6,7,10,11,14,15,20,21,30,31],[0,1,6,7,10,11,14,15,20,21,22,23,30,31]]
  | 67111040 => [[0,2,3,7,10,11,26,31],[0,2,3,7,11,26,27,31],[0,2,7,10,11,15,26,31],[0,2,7,11,15,26,27,31]]
  | 1073744000 => [[0,2,3,6,7,10,11,30,31],[0,6,7,10,11,14,15,30,31]]
  | 2097280 => [[0,5,7,21,31],[0,7,21,23,31]]
  | 69206144 => [[0,2,5,7,16,21,26,31],[0,2,7,16,18,21,23,26,31]]
  | 1075839104 => [[0,4,5,6,7,20,21,30,31],[0,6,7,20,21,22,23,30,31]]
  | 67108992 => [[0,2,7,26,31]]
  | 1073741952 => [[0,6,7,30,31]]
  | 1024 => [[0,10,31]]
  | 1049600 => [[0,10,20,30,31]]
  | 2048 => [[0,11,31]]
  | 2099200 => [[0,1,11,21,31]]
  | 69208064 => [[0,1,10,11,16,21,26,31],[0,1,11,16,17,21,26,27,31]]
  | 1075841024 => [[0,1,10,11,20,21,30,31]]
  | 16779264 => [[0,8,11,24,31],[0,11,24,27,31]]
  | 67110912 => [[0,10,11,26,31],[0,11,26,27,31]]
  | 1073743872 => [[0,10,11,30,31]]
  | 4096 => [[0,12,31]]
  | 2101248 => [[0,4,12,21,31],[0,12,21,29,31]]
  | 69210112 => [[0,4,8,12,16,21,26,31],[0,4,12,16,20,21,26,30,31],[0,8,12,16,21,24,26,29,31],[0,12,16,21,26,28,29,30,31]]
  | 67112960 => [[0,8,12,26,31],[0,12,26,30,31]]
  | 8192 => [[0,13,31]]
  | 2105344 => [[0,5,13,21,31],[0,13,21,29,31]]
  | 69214208 => [[0,5,8,13,16,21,26,31],[0,8,13,16,21,24,26,29,31]]
  | 4202496 => [[0,4,13,22,31]]
  | 138420224 => [[0,4,9,13,18,22,27,31]]
  | 67117056 => [[0,8,13,26,31]]
  | 134225920 => [[0,9,13,27,31]]
  | 16384 => [[0,14,31]]
  | 16793600 => [[0,8,14,24,31],[0,14,24,30,31]]
  | 1048576 => [[0,20,31]]
  | 2097152 => [[0,21,31]]
  | 69206016 => [[0,16,21,26,31]]
  | 1075838976 => [[0,20,21,30,31]]
  | 4194304 => [[0,22,31]]
  | 138412032 => [[0,18,22,27,31]]
  | 16777216 => [[0,24,31]]
  | 67108864 => [[0,26,31]]
  | 134217728 => [[0,27,31]]
  | 1073741824 => [[0,30,31]]
  | _ => []
private def pool (l : List Nat) := indexPool (maskCode l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps1049666 : ([1,6,10,20] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps16779330 : ([1,6,11,24] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps1049640 : ([3,5,10,20] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps16793640 : ([3,5,14,24] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps69210120 : ([3,12,21,26] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps69214216 : ([3,13,21,26] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps138420232 : ([3,13,22,27] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps69208192 : ([7,11,21,26] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem steps1075841152 : ([7,11,21,30] : List Nat).sublists.all (poolStep pool) = true := by decide +kernel
private def p01234 (i : Fin 5) : Fin 5 := ([0,1,2,3,4] : List (Fin 5))[i.val]!
private theorem p01234s : Function.Surjective p01234 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p01234 i = j
  decide +kernel
private def p01243 (i : Fin 5) : Fin 5 := ([0,1,2,4,3] : List (Fin 5))[i.val]!
private theorem p01243s : Function.Surjective p01243 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p01243 i = j
  decide +kernel
private def p01324 (i : Fin 5) : Fin 5 := ([0,1,3,2,4] : List (Fin 5))[i.val]!
private theorem p01324s : Function.Surjective p01324 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p01324 i = j
  decide +kernel
private def p01342 (i : Fin 5) : Fin 5 := ([0,1,3,4,2] : List (Fin 5))[i.val]!
private theorem p01342s : Function.Surjective p01342 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p01342 i = j
  decide +kernel
private def p01423 (i : Fin 5) : Fin 5 := ([0,1,4,2,3] : List (Fin 5))[i.val]!
private theorem p01423s : Function.Surjective p01423 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p01423 i = j
  decide +kernel
private def p01432 (i : Fin 5) : Fin 5 := ([0,1,4,3,2] : List (Fin 5))[i.val]!
private theorem p01432s : Function.Surjective p01432 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p01432 i = j
  decide +kernel
private def p02134 (i : Fin 5) : Fin 5 := ([0,2,1,3,4] : List (Fin 5))[i.val]!
private theorem p02134s : Function.Surjective p02134 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p02134 i = j
  decide +kernel
private def p02143 (i : Fin 5) : Fin 5 := ([0,2,1,4,3] : List (Fin 5))[i.val]!
private theorem p02143s : Function.Surjective p02143 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p02143 i = j
  decide +kernel
private def p02314 (i : Fin 5) : Fin 5 := ([0,2,3,1,4] : List (Fin 5))[i.val]!
private theorem p02314s : Function.Surjective p02314 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p02314 i = j
  decide +kernel
private def p02341 (i : Fin 5) : Fin 5 := ([0,2,3,4,1] : List (Fin 5))[i.val]!
private theorem p02341s : Function.Surjective p02341 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p02341 i = j
  decide +kernel
private def p02413 (i : Fin 5) : Fin 5 := ([0,2,4,1,3] : List (Fin 5))[i.val]!
private theorem p02413s : Function.Surjective p02413 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p02413 i = j
  decide +kernel
private def p02431 (i : Fin 5) : Fin 5 := ([0,2,4,3,1] : List (Fin 5))[i.val]!
private theorem p02431s : Function.Surjective p02431 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p02431 i = j
  decide +kernel
private def p03124 (i : Fin 5) : Fin 5 := ([0,3,1,2,4] : List (Fin 5))[i.val]!
private theorem p03124s : Function.Surjective p03124 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p03124 i = j
  decide +kernel
private def p03142 (i : Fin 5) : Fin 5 := ([0,3,1,4,2] : List (Fin 5))[i.val]!
private theorem p03142s : Function.Surjective p03142 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p03142 i = j
  decide +kernel
private def p03214 (i : Fin 5) : Fin 5 := ([0,3,2,1,4] : List (Fin 5))[i.val]!
private theorem p03214s : Function.Surjective p03214 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p03214 i = j
  decide +kernel
private def p03241 (i : Fin 5) : Fin 5 := ([0,3,2,4,1] : List (Fin 5))[i.val]!
private theorem p03241s : Function.Surjective p03241 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p03241 i = j
  decide +kernel
private def p03412 (i : Fin 5) : Fin 5 := ([0,3,4,1,2] : List (Fin 5))[i.val]!
private theorem p03412s : Function.Surjective p03412 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p03412 i = j
  decide +kernel
private def p03421 (i : Fin 5) : Fin 5 := ([0,3,4,2,1] : List (Fin 5))[i.val]!
private theorem p03421s : Function.Surjective p03421 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p03421 i = j
  decide +kernel
private def p04123 (i : Fin 5) : Fin 5 := ([0,4,1,2,3] : List (Fin 5))[i.val]!
private theorem p04123s : Function.Surjective p04123 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p04123 i = j
  decide +kernel
private def p04132 (i : Fin 5) : Fin 5 := ([0,4,1,3,2] : List (Fin 5))[i.val]!
private theorem p04132s : Function.Surjective p04132 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p04132 i = j
  decide +kernel
private def p04213 (i : Fin 5) : Fin 5 := ([0,4,2,1,3] : List (Fin 5))[i.val]!
private theorem p04213s : Function.Surjective p04213 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p04213 i = j
  decide +kernel
private def p04231 (i : Fin 5) : Fin 5 := ([0,4,2,3,1] : List (Fin 5))[i.val]!
private theorem p04231s : Function.Surjective p04231 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p04231 i = j
  decide +kernel
private def p04312 (i : Fin 5) : Fin 5 := ([0,4,3,1,2] : List (Fin 5))[i.val]!
private theorem p04312s : Function.Surjective p04312 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p04312 i = j
  decide +kernel
private def p04321 (i : Fin 5) : Fin 5 := ([0,4,3,2,1] : List (Fin 5))[i.val]!
private theorem p04321s : Function.Surjective p04321 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p04321 i = j
  decide +kernel
private def p10234 (i : Fin 5) : Fin 5 := ([1,0,2,3,4] : List (Fin 5))[i.val]!
private theorem p10234s : Function.Surjective p10234 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p10234 i = j
  decide +kernel
private def p10243 (i : Fin 5) : Fin 5 := ([1,0,2,4,3] : List (Fin 5))[i.val]!
private theorem p10243s : Function.Surjective p10243 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p10243 i = j
  decide +kernel
private def p12043 (i : Fin 5) : Fin 5 := ([1,2,0,4,3] : List (Fin 5))[i.val]!
private theorem p12043s : Function.Surjective p12043 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p12043 i = j
  decide +kernel
private def p12340 (i : Fin 5) : Fin 5 := ([1,2,3,4,0] : List (Fin 5))[i.val]!
private theorem p12340s : Function.Surjective p12340 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p12340 i = j
  decide +kernel
private def p12403 (i : Fin 5) : Fin 5 := ([1,2,4,0,3] : List (Fin 5))[i.val]!
private theorem p12403s : Function.Surjective p12403 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p12403 i = j
  decide +kernel
private def p12430 (i : Fin 5) : Fin 5 := ([1,2,4,3,0] : List (Fin 5))[i.val]!
private theorem p12430s : Function.Surjective p12430 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p12430 i = j
  decide +kernel
private def p13240 (i : Fin 5) : Fin 5 := ([1,3,2,4,0] : List (Fin 5))[i.val]!
private theorem p13240s : Function.Surjective p13240 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p13240 i = j
  decide +kernel
private def p13420 (i : Fin 5) : Fin 5 := ([1,3,4,2,0] : List (Fin 5))[i.val]!
private theorem p13420s : Function.Surjective p13420 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p13420 i = j
  decide +kernel
private def p14230 (i : Fin 5) : Fin 5 := ([1,4,2,3,0] : List (Fin 5))[i.val]!
private theorem p14230s : Function.Surjective p14230 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p14230 i = j
  decide +kernel
private def p14320 (i : Fin 5) : Fin 5 := ([1,4,3,2,0] : List (Fin 5))[i.val]!
private theorem p14320s : Function.Surjective p14320 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p14320 i = j
  decide +kernel
private def p20134 (i : Fin 5) : Fin 5 := ([2,0,1,3,4] : List (Fin 5))[i.val]!
private theorem p20134s : Function.Surjective p20134 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p20134 i = j
  decide +kernel
private def p20143 (i : Fin 5) : Fin 5 := ([2,0,1,4,3] : List (Fin 5))[i.val]!
private theorem p20143s : Function.Surjective p20143 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p20143 i = j
  decide +kernel
private def p20314 (i : Fin 5) : Fin 5 := ([2,0,3,1,4] : List (Fin 5))[i.val]!
private theorem p20314s : Function.Surjective p20314 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p20314 i = j
  decide +kernel
private def p21034 (i : Fin 5) : Fin 5 := ([2,1,0,3,4] : List (Fin 5))[i.val]!
private theorem p21034s : Function.Surjective p21034 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p21034 i = j
  decide +kernel
private def p23014 (i : Fin 5) : Fin 5 := ([2,3,0,1,4] : List (Fin 5))[i.val]!
private theorem p23014s : Function.Surjective p23014 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p23014 i = j
  decide +kernel
private def p23401 (i : Fin 5) : Fin 5 := ([2,3,4,0,1] : List (Fin 5))[i.val]!
private theorem p23401s : Function.Surjective p23401 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p23401 i = j
  decide +kernel
private def p24013 (i : Fin 5) : Fin 5 := ([2,4,0,1,3] : List (Fin 5))[i.val]!
private theorem p24013s : Function.Surjective p24013 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p24013 i = j
  decide +kernel
private def p24031 (i : Fin 5) : Fin 5 := ([2,4,0,3,1] : List (Fin 5))[i.val]!
private theorem p24031s : Function.Surjective p24031 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p24031 i = j
  decide +kernel
private def p24103 (i : Fin 5) : Fin 5 := ([2,4,1,0,3] : List (Fin 5))[i.val]!
private theorem p24103s : Function.Surjective p24103 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p24103 i = j
  decide +kernel
private def p30412 (i : Fin 5) : Fin 5 := ([3,0,4,1,2] : List (Fin 5))[i.val]!
private theorem p30412s : Function.Surjective p30412 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p30412 i = j
  decide +kernel
private def p31402 (i : Fin 5) : Fin 5 := ([3,1,4,0,2] : List (Fin 5))[i.val]!
private theorem p31402s : Function.Surjective p31402 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p31402 i = j
  decide +kernel
private def p31420 (i : Fin 5) : Fin 5 := ([3,1,4,2,0] : List (Fin 5))[i.val]!
private theorem p31420s : Function.Surjective p31420 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p31420 i = j
  decide +kernel
private def p32401 (i : Fin 5) : Fin 5 := ([3,2,4,0,1] : List (Fin 5))[i.val]!
private theorem p32401s : Function.Surjective p32401 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p32401 i = j
  decide +kernel
private def p40312 (i : Fin 5) : Fin 5 := ([4,0,3,1,2] : List (Fin 5))[i.val]!
private theorem p40312s : Function.Surjective p40312 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p40312 i = j
  decide +kernel
private def p41302 (i : Fin 5) : Fin 5 := ([4,1,3,0,2] : List (Fin 5))[i.val]!
private theorem p41302s : Function.Surjective p41302 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p41302 i = j
  decide +kernel
private def p41320 (i : Fin 5) : Fin 5 := ([4,1,3,2,0] : List (Fin 5))[i.val]!
private theorem p41320s : Function.Surjective p41320 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p41320 i = j
  decide +kernel
private def p42301 (i : Fin 5) : Fin 5 := ([4,2,3,0,1] : List (Fin 5))[i.val]!
private theorem p42301s : Function.Surjective p42301 := by
  change ∀ j : Fin 5, ∃ i : Fin 5, p42301 i = j
  decide +kernel
private def rowBanks : List (List M) := [[2,5,20,24],[2,5,22,24],[3,5,22,24],[3,6,21,24],[3,12,21,26],[3,12,22,25],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,6,18,24],[5,6,19,24],[5,10,18,28],[5,10,19,28],[5,10,22,24],[5,10,22,25],[5,11,18,28],[5,11,22,24],[5,14,18,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[6,13,21,26],[7,9,18,28],[7,9,20,26],[7,10,17,28],[7,10,20,25],[7,12,17,26],[7,12,18,25],[7,12,21,26],[7,13,20,26],[7,17,26,28],[7,18,25,28],[7,20,25,26],[7,20,26,29],[7,21,26,28],[7,22,26,29],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[11,12,17,22],[11,12,18,21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA0 : excludesAxis 30157987 false [2,5,20,24] :=
  reindexAxis p12403 p12403s (by decide +kernel) (m := 25293157) (b := [1,6,10,20]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25293157 false [1,6,10,20] pool steps1049666 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA1 : excludesAxis 30157987 false [2,5,22,24] :=
  reindexAxis p12043 p12043s (by decide +kernel) (m := 26086757) (b := [1,6,11,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 26086757 false [1,6,11,24] pool steps16779330 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA2 : excludesAxis 30157987 false [3,5,22,24] :=
  reindexAxis p01243 p01243s (by decide +kernel) (m := 26094755) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 26094755 false [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA3 : excludesAxis 30157987 false [3,6,21,24] :=
  reindexAxis p10243 p10243s (by decide +kernel) (m := 26094693) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 26094693 false [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA4 : excludesAxis 30157987 false [3,12,21,26] :=
  reindexAxis p01234 p01234s (by decide +kernel) (m := 30157987) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30157987 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA5 : excludesAxis 30157987 false [3,12,22,25] :=
  reindexAxis p01324 p01324s (by decide +kernel) (m := 29745315) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 29745315 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA6 : excludesAxis 30157987 false [3,13,20,26] :=
  reindexAxis p01243 p01243s (by decide +kernel) (m := 26094755) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 26094755 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA7 : excludesAxis 30157987 false [3,13,22,24] :=
  reindexAxis p01342 p01342s (by decide +kernel) (m := 12476579) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 12476579 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA8 : excludesAxis 30157987 false [3,14,20,25] :=
  reindexAxis p01423 p01423s (by decide +kernel) (m := 25555107) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25555107 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA9 : excludesAxis 30157987 false [3,14,21,24] :=
  reindexAxis p01432 p01432s (by decide +kernel) (m := 12349603) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 12349603 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA10 : excludesAxis 30157987 false [5,6,18,24] :=
  reindexAxis p12403 p12403s (by decide +kernel) (m := 25293157) (b := [3,5,10,20]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25293157 false [3,5,10,20] pool steps1049640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA11 : excludesAxis 30157987 false [5,6,19,24] :=
  reindexAxis p20143 p20143s (by decide +kernel) (m := 26088555) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 26088555 false [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA12 : excludesAxis 30157987 false [5,10,18,28] :=
  reindexAxis p13420 p13420s (by decide +kernel) (m := 3535621) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 3535621 false [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA13 : excludesAxis 30157987 false [5,10,19,28] :=
  reindexAxis p02134 p02134s (by decide +kernel) (m := 30152035) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30152035 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA14 : excludesAxis 30157987 false [5,10,22,24] :=
  reindexAxis p31420 p31420s (by decide +kernel) (m := 3535032) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 3535032 false [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA15 : excludesAxis 30157987 false [5,10,22,25] :=
  reindexAxis p02314 p02314s (by decide +kernel) (m := 29548899) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 29548899 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA16 : excludesAxis 30157987 false [5,11,18,28] :=
  reindexAxis p02143 p02143s (by decide +kernel) (m := 26088803) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 26088803 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA17 : excludesAxis 30157987 false [5,11,22,24] :=
  reindexAxis p02341 p02341s (by decide +kernel) (m := 6185315) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 6185315 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA18 : excludesAxis 30157987 false [5,14,18,24] :=
  reindexAxis p41320 p41320s (by decide +kernel) (m := 3530940) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 3530940 false [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA19 : excludesAxis 30157987 false [5,14,18,25] :=
  reindexAxis p02413 p02413s (by decide +kernel) (m := 25358691) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25358691 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA20 : excludesAxis 30157987 false [5,14,19,24] :=
  reindexAxis p02431 p02431s (by decide +kernel) (m := 6058339) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 6058339 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA21 : excludesAxis 30157987 false [6,9,19,28] :=
  reindexAxis p03124 p03124s (by decide +kernel) (m := 29726467) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 29726467 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA22 : excludesAxis 30157987 false [6,9,21,26] :=
  reindexAxis p03214 p03214s (by decide +kernel) (m := 29536003) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 29536003 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA23 : excludesAxis 30157987 false [6,11,17,28] :=
  reindexAxis p04123 p04123s (by decide +kernel) (m := 25532291) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25532291 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA24 : excludesAxis 30157987 false [6,11,21,24] :=
  reindexAxis p12340 p12340s (by decide +kernel) (m := 4088165) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 4088165 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA25 : excludesAxis 30157987 false [6,13,17,26] :=
  reindexAxis p04213 p04213s (by decide +kernel) (m := 25341827) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25341827 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA26 : excludesAxis 30157987 false [6,13,19,24] :=
  reindexAxis p12430 p12430s (by decide +kernel) (m := 3961189) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 3961189 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA27 : excludesAxis 30157987 false [6,13,21,26] :=
  reindexAxis p21034 p21034s (by decide +kernel) (m := 30149803) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30149803 false [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA28 : excludesAxis 30157987 false [7,9,18,28] :=
  reindexAxis p03142 p03142s (by decide +kernel) (m := 12457731) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 12457731 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA29 : excludesAxis 30157987 false [7,9,20,26] :=
  reindexAxis p03241 p03241s (by decide +kernel) (m := 6172419) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 6172419 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA30 : excludesAxis 30157987 false [7,10,17,28] :=
  reindexAxis p04132 p04132s (by decide +kernel) (m := 12326787) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 12326787 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA31 : excludesAxis 30157987 false [7,10,20,25] :=
  reindexAxis p13240 p13240s (by decide +kernel) (m := 4075269) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 4075269 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA32 : excludesAxis 30157987 false [7,12,17,26] :=
  reindexAxis p04231 p04231s (by decide +kernel) (m := 6041475) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 6041475 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA33 : excludesAxis 30157987 false [7,12,18,25] :=
  reindexAxis p14230 p14230s (by decide +kernel) (m := 3944325) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 3944325 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA34 : excludesAxis 30157987 false [7,12,21,26] :=
  reindexAxis p23014 p23014s (by decide +kernel) (m := 29527819) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 29527819 false [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA35 : excludesAxis 30157987 false [7,13,20,26] :=
  reindexAxis p24013 p24013s (by decide +kernel) (m := 25333643) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25333643 false [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA36 : excludesAxis 30157987 false [7,17,26,28] :=
  reindexAxis p40312 p40312s (by decide +kernel) (m := 11722876) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 11722876 false [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA37 : excludesAxis 30157987 false [7,18,25,28] :=
  reindexAxis p41302 p41302s (by decide +kernel) (m := 11657404) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 11657404 false [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA38 : excludesAxis 30157987 false [7,20,25,26] :=
  reindexAxis p42301 p42301s (by decide +kernel) (m := 5366140) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 5366140 false [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA39 : excludesAxis 30157987 false [7,20,26,29] :=
  reindexAxis p24103 p24103s (by decide +kernel) (m := 25270155) (b := [3,13,22,27]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25270155 false [3,13,22,27] pool steps138420232 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA40 : excludesAxis 30157987 false [7,21,26,28] :=
  reindexAxis p24031 p24031s (by decide +kernel) (m := 6033291) (b := [7,11,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 6033291 false [7,11,21,26] pool steps69208192 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA41 : excludesAxis 30157987 false [7,22,26,29] :=
  reindexAxis p12403 p12403s (by decide +kernel) (m := 25293157) (b := [7,11,21,30]) (by decide +kernel) (fun t vt cv nd => axis_impossible 25293157 false [7,11,21,30] pool steps1075841152 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA42 : excludesAxis 30157987 false [9,14,18,21] :=
  reindexAxis p03412 p03412s (by decide +kernel) (m := 11727619) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 11727619 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA43 : excludesAxis 30157987 false [9,14,19,20] :=
  reindexAxis p03421 p03421s (by decide +kernel) (m := 5632771) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 5632771 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA44 : excludesAxis 30157987 false [10,13,17,22] :=
  reindexAxis p04312 p04312s (by decide +kernel) (m := 11723651) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 11723651 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA45 : excludesAxis 30157987 false [10,13,19,20] :=
  reindexAxis p13420 p13420s (by decide +kernel) (m := 3535621) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 3535621 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA46 : excludesAxis 30157987 false [11,12,17,22] :=
  reindexAxis p04321 p04321s (by decide +kernel) (m := 5628803) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 5628803 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowA47 : excludesAxis 30157987 false [11,12,18,21] :=
  reindexAxis p14320 p14320s (by decide +kernel) (m := 3531653) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 3531653 false [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowAll : ∀ v ∈ rowBanks, excludesAxis 30157987 false v := (bankCons rowA0 (bankCons rowA1 (bankCons rowA2 (bankCons rowA3 (bankCons rowA4 (bankCons rowA5 (bankCons rowA6 (bankCons rowA7 (bankCons rowA8 (bankCons rowA9 (bankCons rowA10 (bankCons rowA11 (bankCons rowA12 (bankCons rowA13 (bankCons rowA14 (bankCons rowA15 (bankCons rowA16 (bankCons rowA17 (bankCons rowA18 (bankCons rowA19 (bankCons rowA20 (bankCons rowA21 (bankCons rowA22 (bankCons rowA23 (bankCons rowA24 (bankCons rowA25 (bankCons rowA26 (bankCons rowA27 (bankCons rowA28 (bankCons rowA29 (bankCons rowA30 (bankCons rowA31 (bankCons rowA32 (bankCons rowA33 (bankCons rowA34 (bankCons rowA35 (bankCons rowA36 (bankCons rowA37 (bankCons rowA38 (bankCons rowA39 (bankCons rowA40 (bankCons rowA41 (bankCons rowA42 (bankCons rowA43 (bankCons rowA44 (bankCons rowA45 (bankCons rowA46 (bankCons rowA47 (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowFour : allFour rowBanks = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS1 : scan (clauses 30157987 false) rowBanks 3 [1] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS5 : scan (clauses 30157987 false) rowBanks 3 [5] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS9 : scan (clauses 30157987 false) rowBanks 3 [9] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS13 : scan (clauses 30157987 false) rowBanks 3 [13] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS17 : scan (clauses 30157987 false) rowBanks 3 [17] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS21 : scan (clauses 30157987 false) rowBanks 3 [21] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS25 : scan (clauses 30157987 false) rowBanks 3 [25] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rowS29 : scan (clauses 30157987 false) rowBanks 3 [29] = true := by decide +kernel
private theorem rowScan : scan (clauses 30157987 false) rowBanks 4 [] = true := by
  apply bankScanFirst (cl := [1,5,9,13,17,21,25,29]) (by decide +kernel)
  simp only [List.all_cons,List.all_nil,Bool.true_and,rowS1,rowS5,rowS9,rowS13,rowS17,rowS21,rowS25,rowS29]
private def colBanks : List (List M) := [[3,4,9,24],[3,4,13,24],[3,5,12,24],[3,5,14,24],[3,6,13,24],[3,12,20,25],[3,12,21,24],[3,12,21,26],[3,12,22,25],[3,13,20,24],[3,13,20,26],[3,13,22,24],[3,14,20,25],[3,14,21,24],[5,6,11,24],[5,10,19,28],[5,10,22,25],[5,11,18,28],[5,11,19,28],[5,11,22,24],[5,14,18,25],[5,14,19,24],[6,9,19,28],[6,9,21,26],[6,11,17,28],[6,11,21,24],[6,13,17,26],[6,13,19,24],[7,9,18,28],[7,9,19,28],[7,9,20,26],[7,9,26,28],[7,9,27,28],[7,10,17,28],[7,10,20,25],[7,10,25,28],[7,11,17,28],[7,11,25,28],[7,12,17,26],[7,12,18,25],[7,12,25,26],[7,13,27,28],[9,14,18,21],[9,14,19,20],[10,13,17,22],[10,13,19,20],[11,12,17,22],[11,12,18,21]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA0 : excludesAxis 30157987 true [3,4,9,24] :=
  reindexAxis p20314 p20314s (by decide +kernel) (m := 22689898) (b := [1,6,10,20]) (by decide +kernel) (fun t vt cv nd => axis_impossible 22689898 true [1,6,10,20] pool steps1049666 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA1 : excludesAxis 30157987 true [3,4,13,24] :=
  reindexAxis p20134 p20134s (by decide +kernel) (m := 27015270) (b := [1,6,11,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27015270 true [1,6,11,24] pool steps16779330 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA2 : excludesAxis 30157987 true [3,5,12,24] :=
  reindexAxis p20314 p20314s (by decide +kernel) (m := 22689898) (b := [3,5,10,20]) (by decide +kernel) (fun t vt cv nd => axis_impossible 22689898 true [3,5,10,20] pool steps1049640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA3 : excludesAxis 30157987 true [3,5,14,24] :=
  reindexAxis p01234 p01234s (by decide +kernel) (m := 30157987) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30157987 true [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA4 : excludesAxis 30157987 true [3,6,13,24] :=
  reindexAxis p10234 p10234s (by decide +kernel) (m := 30158019) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30158019 true [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA5 : excludesAxis 30157987 true [3,12,20,25] :=
  reindexAxis p23401 p23401s (by decide +kernel) (m := 7563576) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 7563576 true [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA6 : excludesAxis 30157987 true [3,12,21,24] :=
  reindexAxis p32401 p32401s (by decide +kernel) (m := 7529816) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 7529816 true [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA7 : excludesAxis 30157987 true [3,12,21,26] :=
  reindexAxis p01234 p01234s (by decide +kernel) (m := 30157987) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30157987 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA8 : excludesAxis 30157987 true [3,12,22,25] :=
  reindexAxis p01324 p01324s (by decide +kernel) (m := 30022947) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30022947 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA9 : excludesAxis 30157987 true [3,13,20,24] :=
  reindexAxis p42301 p42301s (by decide +kernel) (m := 7532888) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 7532888 true [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA10 : excludesAxis 30157987 true [3,13,20,26] :=
  reindexAxis p01243 p01243s (by decide +kernel) (m := 30166179) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30166179 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA11 : excludesAxis 30157987 true [3,13,22,24] :=
  reindexAxis p01342 p01342s (by decide +kernel) (m := 29761059) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 29761059 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA12 : excludesAxis 30157987 true [3,14,20,25] :=
  reindexAxis p01423 p01423s (by decide +kernel) (m := 30035235) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 30035235 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA13 : excludesAxis 30157987 true [3,14,21,24] :=
  reindexAxis p01432 p01432s (by decide +kernel) (m := 29765155) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 29765155 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA14 : excludesAxis 30157987 true [5,6,11,24] :=
  reindexAxis p20134 p20134s (by decide +kernel) (m := 27015270) (b := [3,5,14,24]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27015270 true [3,5,14,24] pool steps16793640 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA15 : excludesAxis 30157987 true [5,10,19,28] :=
  reindexAxis p02134 p02134s (by decide +kernel) (m := 28062821) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 28062821 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA16 : excludesAxis 30157987 true [5,10,22,25] :=
  reindexAxis p02314 p02314s (by decide +kernel) (m := 23737449) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 23737449 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA17 : excludesAxis 30157987 true [5,11,18,28] :=
  reindexAxis p02143 p02143s (by decide +kernel) (m := 28071013) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 28071013 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA18 : excludesAxis 30157987 true [5,11,19,28] :=
  reindexAxis p02134 p02134s (by decide +kernel) (m := 28062821) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 28062821 true [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA19 : excludesAxis 30157987 true [5,11,22,24] :=
  reindexAxis p02341 p02341s (by decide +kernel) (m := 15094897) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15094897 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA20 : excludesAxis 30157987 true [5,14,18,25] :=
  reindexAxis p02413 p02413s (by decide +kernel) (m := 23749737) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 23749737 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA21 : excludesAxis 30157987 true [5,14,19,24] :=
  reindexAxis p02431 p02431s (by decide +kernel) (m := 15098993) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15098993 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA22 : excludesAxis 30157987 true [6,9,19,28] :=
  reindexAxis p03124 p03124s (by decide +kernel) (m := 27860261) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27860261 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA23 : excludesAxis 30157987 true [6,9,21,26] :=
  reindexAxis p03214 p03214s (by decide +kernel) (m := 23669929) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 23669929 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA24 : excludesAxis 30157987 true [6,11,17,28] :=
  reindexAxis p04123 p04123s (by decide +kernel) (m := 27874597) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27874597 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA25 : excludesAxis 30157987 true [6,11,21,24] :=
  reindexAxis p12340 p12340s (by decide +kernel) (m := 15095377) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15095377 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA26 : excludesAxis 30157987 true [6,13,17,26] :=
  reindexAxis p04213 p04213s (by decide +kernel) (m := 23684265) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 23684265 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA27 : excludesAxis 30157987 true [6,13,19,24] :=
  reindexAxis p12430 p12430s (by decide +kernel) (m := 15099473) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15099473 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA28 : excludesAxis 30157987 true [7,9,18,28] :=
  reindexAxis p03142 p03142s (by decide +kernel) (m := 27598373) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27598373 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA29 : excludesAxis 30157987 true [7,9,19,28] :=
  reindexAxis p03124 p03124s (by decide +kernel) (m := 27860261) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27860261 true [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA30 : excludesAxis 30157987 true [7,9,20,26] :=
  reindexAxis p03241 p03241s (by decide +kernel) (m := 15027377) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15027377 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA31 : excludesAxis 30157987 true [7,9,26,28] :=
  reindexAxis p30412 p30412s (by decide +kernel) (m := 22195786) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 22195786 true [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA32 : excludesAxis 30157987 true [7,9,27,28] :=
  reindexAxis p03214 p03214s (by decide +kernel) (m := 23669929) (b := [3,13,22,27]) (by decide +kernel) (fun t vt cv nd => axis_impossible 23669929 true [3,13,22,27] pool steps138420232 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA33 : excludesAxis 30157987 true [7,10,17,28] :=
  reindexAxis p04132 p04132s (by decide +kernel) (m := 27604517) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27604517 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA34 : excludesAxis 30157987 true [7,10,20,25] :=
  reindexAxis p13240 p13240s (by decide +kernel) (m := 15027857) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15027857 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA35 : excludesAxis 30157987 true [7,10,25,28] :=
  reindexAxis p31402 p31402s (by decide +kernel) (m := 22195978) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 22195978 true [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA36 : excludesAxis 30157987 true [7,11,17,28] :=
  reindexAxis p04123 p04123s (by decide +kernel) (m := 27874597) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27874597 true [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA37 : excludesAxis 30157987 true [7,11,25,28] :=
  reindexAxis p03142 p03142s (by decide +kernel) (m := 27598373) (b := [7,11,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 27598373 true [7,11,21,26] pool steps69208192 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA38 : excludesAxis 30157987 true [7,12,17,26] :=
  reindexAxis p04231 p04231s (by decide +kernel) (m := 15033521) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15033521 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA39 : excludesAxis 30157987 true [7,12,18,25] :=
  reindexAxis p14230 p14230s (by decide +kernel) (m := 15034001) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 15034001 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA40 : excludesAxis 30157987 true [7,12,25,26] :=
  reindexAxis p32401 p32401s (by decide +kernel) (m := 7529816) (b := [3,13,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 7529816 true [3,13,21,26] pool steps69214216 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA41 : excludesAxis 30157987 true [7,13,27,28] :=
  reindexAxis p20314 p20314s (by decide +kernel) (m := 22689898) (b := [7,11,21,30]) (by decide +kernel) (fun t vt cv nd => axis_impossible 22689898 true [7,11,21,30] pool steps1075841152 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA42 : excludesAxis 30157987 true [9,14,18,21] :=
  reindexAxis p03412 p03412s (by decide +kernel) (m := 23277097) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 23277097 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA43 : excludesAxis 30157987 true [9,14,19,20] :=
  reindexAxis p03421 p03421s (by decide +kernel) (m := 14896433) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 14896433 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA44 : excludesAxis 30157987 true [10,13,17,22] :=
  reindexAxis p04312 p04312s (by decide +kernel) (m := 23279145) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 23279145 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA45 : excludesAxis 30157987 true [10,13,19,20] :=
  reindexAxis p13420 p13420s (by decide +kernel) (m := 14896913) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 14896913 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA46 : excludesAxis 30157987 true [11,12,17,22] :=
  reindexAxis p04321 p04321s (by decide +kernel) (m := 14898481) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 14898481 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colA47 : excludesAxis 30157987 true [11,12,18,21] :=
  reindexAxis p14320 p14320s (by decide +kernel) (m := 14898961) (b := [3,12,21,26]) (by decide +kernel) (fun t vt cv nd => axis_impossible 14898961 true [3,12,21,26] pool steps69210120 (by decide +kernel) vt cv nd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colAll : ∀ v ∈ colBanks, excludesAxis 30157987 true v := (bankCons colA0 (bankCons colA1 (bankCons colA2 (bankCons colA3 (bankCons colA4 (bankCons colA5 (bankCons colA6 (bankCons colA7 (bankCons colA8 (bankCons colA9 (bankCons colA10 (bankCons colA11 (bankCons colA12 (bankCons colA13 (bankCons colA14 (bankCons colA15 (bankCons colA16 (bankCons colA17 (bankCons colA18 (bankCons colA19 (bankCons colA20 (bankCons colA21 (bankCons colA22 (bankCons colA23 (bankCons colA24 (bankCons colA25 (bankCons colA26 (bankCons colA27 (bankCons colA28 (bankCons colA29 (bankCons colA30 (bankCons colA31 (bankCons colA32 (bankCons colA33 (bankCons colA34 (bankCons colA35 (bankCons colA36 (bankCons colA37 (bankCons colA38 (bankCons colA39 (bankCons colA40 (bankCons colA41 (bankCons colA42 (bankCons colA43 (bankCons colA44 (bankCons colA45 (bankCons colA46 (bankCons colA47 (fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colFour : allFour colBanks = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS1 : scan (clauses 30157987 true) colBanks 3 [1] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS5 : scan (clauses 30157987 true) colBanks 3 [5] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS9 : scan (clauses 30157987 true) colBanks 3 [9] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS13 : scan (clauses 30157987 true) colBanks 3 [13] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS17 : scan (clauses 30157987 true) colBanks 3 [17] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS21 : scan (clauses 30157987 true) colBanks 3 [21] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS25 : scan (clauses 30157987 true) colBanks 3 [25] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem colS29 : scan (clauses 30157987 true) colBanks 3 [29] = true := by decide +kernel
private theorem colScan : scan (clauses 30157987 true) colBanks 4 [] = true := by
  apply bankScanFirst (cl := [1,5,9,13,17,21,25,29]) (by decide +kernel)
  simp only [List.all_cons,List.all_nil,Bool.true_and,colS1,colS5,colS9,colS13,colS17,colS21,colS25,colS29]
namespace SlackWork
def mask256:Nat:=2 ^ 256 - 1
def negD (d w:Nat):Nat:=(w^^^mask256)&&&d
def andD (d a b:Nat):Nat:=(a&&&b)&&&d
def orD (d a b:Nat):Nat:=(a|||b)&&&d
def opD (d:Nat) (op:Nat) (a b:Nat):Nat :=
  if op==0 then andD d a b
  else if op==1 then orD d a b
  else if op==2 then andD d a (negD d b)
  else andD d (negD d a) b
def allowedB (u:Bool) (op:Nat):Bool :=
  decide (op < 2)||(u&&decide (op < 4))
def flipOp (op:Nat):Nat :=
  if op==2 then 3 else if op==3 then 2 else op
def nrmD (u:Bool) (d w:Nat):Nat :=
  if u&&w.testBit 0 then negD d w else w&&&d
def kept {α : Type} (b:Bool) (x : α) (xs:List α):List α :=
  if b then x :: xs else xs
def RunD (u:Bool) (d y:Nat) (t : ℕ) (ws:List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op:Nat) (ka kb:Bool),
      allowedB u op = true →
      opD d op a b ≠ 0 →
      opD d op a b ≠ d →
      opD d op a b ∉ (a :: b :: r) →
      P s (opD d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {u:Bool} {d y:Nat}
theorem Run.done : RunD u d y 0 [y]:=fun _ dn _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD u d y s xs) :
    RunD u d y s zs:=fun P dn q b=>q p (h P dn q b)
theorem Run.two {s a b r} (op:Nat) (ka kb:Bool)
    (hop : allowedB u op = true)
    (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
    (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))) :
    RunD u d y (s + 1) (a :: b :: r):=fun P dn q v=>v op ka kb hop h0 hd hm (h P dn q v)
theorem Run.fold {P : ∀ t ws,RunD u d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD u d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (two : ∀ {s a b r} (op:Nat) (ka kb:Bool)
      (hop : allowedB u op = true)
      (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
      (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunD u d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD u d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h',ih⟩=>⟨Run.two op ka kb hop h0 hd hm h',two op ka kb hop h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem allowed_cases {u:Bool} {op:Nat} (h : allowedB u op = true) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3):=by
  simp only [allowedB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,rfl⟩))
theorem opD_comm {u:Bool} (d:Nat) {op:Nat} (hop : allowedB u op = true) (a b:Nat) :
    opD d op a b = opD d (flipOp op) b a:=by
  rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [opD,flipOp,andD,orD,Nat.and_comm,Nat.or_comm]
theorem flipOp_allowed {u:Bool} {op:Nat} (hop : allowedB u op = true) :
    allowedB u (flipOp op) = true:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [allowedB,flipOp]
theorem kept_map {α β : Type} (e : α → β) (b:Bool) (x : α) (xs:List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b:Bool) (x a : α) (xs:List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b:Bool) (x : α) (xs:List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys:List α} (p : xs.Perm ys) (b:Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {u d y s xs} (h : RunD u d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {u d y t ws} (h : RunD u d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two=>simp
def IsConst (d w:Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def isConstB (d w:Nat):Bool:=(w&&&d==0)||(w&&&d==d)
theorem isConstB_iff (d w:Nat) : isConstB d w = true ↔ IsConst d w:=by
  simp [isConstB,IsConst]
def Avail (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) : Prop :=
  IsConst d w ∨ (∃ v ∈ bank,(v&&&d) = (w&&&d)) ∨ (u = true ∧ ∃ v ∈ bank,(v&&&d) = negD d w)
def availB (u:Bool) (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  m==0||m==d||bank.any (fun v=>(v&&&d)==m) ||
    (u&&bank.any (fun v=>(v&&&d)==negD d w))
theorem availB_iff (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) :
    availB u d bank w = true ↔ Avail u d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (u:Bool) (d:Nat) (roots:List Nat):Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    ∃ b a c op,allowedB u op = true ∧ bank = opD d op a c :: b ∧
      NatReach u d roots p b ∧ Avail u d b a ∧ Avail u d b c
def Lower (u:Bool) (d:Nat) (roots:List Nat) (T:Nat) (L:Nat) : Prop :=
  ∀ p bank,NatReach u d roots p bank → Avail u d bank T → L ≤ p
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 256):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem opD_and_sub {d d1:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (op a b:Nat) :
    opD d1 op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  unfold opD
  split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at * <;>
    cases hi : d.testBit i <;> simp_all
theorem negD_invol {d:Nat} (hd : d&&&mask256 = d) (a:Nat) :
    negD d (negD d a) = a&&&d:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem negD_mask (d a:Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b:Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b:Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem opD_mask_self (d op a b:Nat) : opD d op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  unfold opD; split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases d.testBit i <;> simp
theorem negD_const {d:Nat} (hd : d&&&mask256 = d) {a:Nat} (hc : IsConst d a) :
    IsConst d (negD d a):=by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i:=congrArg (fun v=>v.testBit i) h0
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i:=congrArg (fun v=>v.testBit i) h1
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem avail_cons {u:Bool} {d:Nat} {bank:List Nat} (z w:Nat) (h : Avail u d bank w) :
    Avail u d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ hv,he⟩)
  · exact Or.inr (Or.inr ⟨hu,v,List.mem_cons_of_mem _ hv,he⟩)
theorem avail_of_eq {u:Bool} {d:Nat} {bank:List Nat} {v w:Nat}
    (he : v&&&d = w&&&d) (h : Avail u d bank v) : Avail u d bank w:=by
  rcases h with (h0 | h1) | ⟨x,hx,hxe⟩ | ⟨hu,x,hx,hxe⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr (Or.inl ⟨x,hx,hxe.trans he⟩)
  · exact Or.inr (Or.inr ⟨hu,x,hx,hxe.trans (by rw [← negD_mask,he,negD_mask])⟩)
theorem avail_neg {d:Nat} (hd : d&&&mask256 = d) {bank:List Nat} {w:Nat}
    (h : Avail true d bank w) : Avail true d bank (negD d w):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨_,v,hv,he⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr (Or.inr ⟨rfl,v,hv,?_⟩)
    rw [negD_invol hd,he]
  · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
    rw [he]; simp [negD,Nat.and_assoc,Nat.and_self]
theorem opD_const_left {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {op:Nat}
    (hop : allowedB u op = true) {a b:Nat} (hc : IsConst d a) :
    (opD d op a b&&&d = 0) ∨ (opD d op a b&&&d = d) ∨
      (opD d op a b&&&d = b&&&d) ∨ (u = true ∧ opD d op a b&&&d = negD d b):=by
  rcases allowed_cases hop with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,Nat.testBit_and,Nat.zero_testBit,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,andD,Nat.testBit_and,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; right; refine ⟨hu,?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem countP_kept_ge {α : Type} (p : α → Bool) (b:Bool) (a : α) (xs:List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b
  · simp [kept]
  · simp [kept,List.countP_cons]
theorem contraction {u:Bool} {d d1 T:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD u d1 T s ws) {roots p bank}
    (hp:NatReach u d roots p bank) (hs : ∀ w ∈ ws,Avail u d bank w) :
    ∃ q next,NatReach u d roots q next ∧ Avail u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false:=by
      cases hc : isConstB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=opD d1 op a b
    set z0:=opD d op a b
    have hz_eq : z1&&&d = z0&&&d:=by
      rw [opD_and_sub hd hsub,opD_mask_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail u d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd hb)
        · dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd ha)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true:=(isConstB_iff _ _).2 hca
          rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b:=by simp only [isConstB,hz_eq.trans he]
            simp [ha1,hzb]
          · have hzb : isConstB d z1 = isConstB d b:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d b&&&d = negD d b:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hnb : IsConst d (negD d b):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq.symm.trans h1)))
                have h2:=negD_const hd hnb
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro hb'; have hnb:=negD_const hd hb'
                rcases hnb with h0 | h1
                · exact Or.inl (hz_eq.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq.trans (hn.trans (hnm.symm.trans h1)))
            simp [ha1,hzb]
        · have hb1 : isConstB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = opD d (flipOp op) b a&&&d:=by rw [hz_eq]; dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a:=by simp only [isConstB,hz_eq'.trans he]
            simp [hb1,hza]
          · have hza : isConstB d z1 = isConstB d a:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d a&&&d = negD d a:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hna : IsConst d (negD d a):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h1)))
                have h2:=negD_const hd hna
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro ha'; have hna:=negD_const hd ha'
                rcases hna with h0 | h1
                · exact Or.inl (hz_eq'.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq'.trans (hn.trans (hnm.symm.trans h1)))
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : isConstB d a = false:=by
        cases h : isConstB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false:=by
        cases h : isConstB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach':NatReach u d roots (p + 1) (z0 :: bank):=⟨bank,a,b,op,hop,rfl,hp,ha,hb⟩
      have hz_av : Avail u d (z0 :: bank) z1:=Or.inr (Or.inl ⟨z0,List.mem_cons_self,hz_eq.symm⟩)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem nrmD_mask (u:Bool) (d w:Nat) : nrmD u d w&&&d = nrmD u d w:=by
  unfold nrmD; split <;> simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_of_bit0_false (u:Bool) (d w:Nat) (hw : w.testBit 0 = false) :
    nrmD u d w = w&&&d:=by
  simp [nrmD,hw]
theorem nrmD_and_d {d:Nat} (hd0 : d.testBit 0 = true) (u:Bool) (w:Nat) :
    nrmD u d (w&&&d) = nrmD u d w:=by
  unfold nrmD
  rw [Nat.testBit_and,hd0,Bool.and_true,negD_mask,Nat.and_assoc,Nat.and_self]
theorem nrmD_neg {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true) (w:Nat) :
    nrmD true d (negD d w) = nrmD true d w:=by
  have hm0 : mask256.testBit 0 = true:=by decide
  unfold nrmD
  have hnb : (negD d w).testBit 0 = !w.testBit 0:=by
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,hd0,hm0,Bool.and_true,Bool.xor_true]
  rw [hnb]
  cases hw : w.testBit 0
  · simp [negD_invol hd]
  · simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff {d:Nat} (hd : d&&&mask256 = d) (u:Bool) (w:Nat) :
    (nrmD u d w ≠ 0 ∧ nrmD u d w ≠ d) ↔ ¬ IsConst d w:=by
  unfold nrmD
  have hnm : negD d w&&&d = negD d w:=by simp [negD,Nat.and_assoc,Nat.and_self]
  split
  · constructor
    · rintro ⟨h0,h1⟩ hc
      rcases negD_const hd hc with hn0 | hn1
      · exact h0 (hnm.symm.trans hn0)
      · exact h1 (hnm.symm.trans hn1)
    · intro hnc; refine ⟨fun h0=>?_,fun h1=>?_⟩
      · have:=negD_const hd (a:=negD d w) (Or.inl (hnm.trans h0))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
      · have:=negD_const hd (a:=negD d w) (Or.inr (hnm.trans h1))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
  · simp [IsConst,not_or]
theorem opD_bit {d:Nat} (hd : d&&&mask256 = d) (op a b i:Nat) (hdi : d.testBit i = true) :
    (opD d op a b).testBit i =
      if op==0 then a.testBit i&&b.testBit i
      else if op==1 then a.testBit i||b.testBit i
      else if op==2 then a.testBit i&&!(b.testBit i)
      else !(a.testBit i)&&b.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold opD; split_ifs <;>
    simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_bit {d:Nat} (hd : d&&&mask256 = d) (w i:Nat) (hdi : d.testBit i = true) :
    (nrmD true d w).testBit i = if w.testBit 0 then !(w.testBit i) else w.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold nrmD
  cases hw0 : w.testBit 0 <;>
    simp only [hw0,Bool.true_and,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,
      negD,Nat.testBit_and,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_opD {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (u:Bool) (op:Nat) (hop : allowedB u op = true) (a b:Nat) :
    ∃ op',allowedB u op' = true ∧
      nrmD u d (opD d op a b) = opD d op' (nrmD u d a) (nrmD u d b):=by
  cases u with
  | false =>
    rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,andD,Bool.false_and,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,Nat.testBit_and]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,orD,Bool.false_and,Bool.false_eq_true,ite_false]
        simp only [show (1==0) = false from rfl,show (1==1) = true from rfl,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · contradiction
    · contradiction
  | true =>
    have h4 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by
      rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have hbit : ∀ (e:Nat),
        (∀ i,d.testBit i = true →
          (nrmD true d (opD d op a b)).testBit i =
          (opD d e (nrmD true d a) (nrmD true d b)).testBit i) →
        nrmD true d (opD d op a b) = opD d e (nrmD true d a) (nrmD true d b):=by
      intro e h; apply Nat.eq_of_testBit_eq; intro i
      by_cases hdi : d.testBit i = true
      · exact h i hdi
      · have hf : d.testBit i = false:=Bool.eq_false_iff.2 hdi
        have h1:=congrArg (fun v=>v.testBit i) (nrmD_mask true d (opD d op a b))
        have h2:=congrArg (fun v=>v.testBit i) (opD_mask_self d e (nrmD true d a) (nrmD true d b))
        simp only [Nat.testBit_and,hf,Bool.and_false] at h1 h2; exact h1.symm.trans h2
    rcases h4 with rfl | rfl | rfl | rfl <;>
      cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
theorem avail_nrm_mem {u:Bool} {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    {b:List Nat} {w:Nat} (h : Avail u d b w) (hnc : ¬ IsConst d w) :
    nrmD u d w ∈ b.map (nrmD u d):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact absurd hc hnc
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_and_d hd0]
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_neg hd hd0]
theorem perm_erase_two {α : Type} [DecidableEq α] {rest:List α} {a' c' : α}
    (hnd : rest.Nodup) (hne : a' ≠ c') :
    rest.Perm (kept (decide (a' ∈ rest)) a' (kept (decide (c' ∈ rest)) c' ((rest.erase a').erase c'))):=by
  refine (List.perm_ext_iff_of_nodup hnd (nodup_kept _ a' _ (nodup_kept _ c' _ ((hnd.erase a').erase c')
    ((hnd.erase a').not_mem_erase)) (by
      rw [mem_kept]; rintro (⟨_,h⟩ | h)
      · exact hne h
      · exact hnd.not_mem_erase (List.mem_of_mem_erase h)))).2 ?_
  intro x
  rw [mem_kept,mem_kept,(hnd.erase a').mem_erase_iff,hnd.mem_erase_iff]
  by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;> simp_all
theorem pull_two {u:Bool} {d Y k ws} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD u d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB u op = true)
    (ha : Avail u d b a) (hc : Avail u d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  set z:=nrmD u d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD u d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD hd hd0 u op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨rfl,en⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD u d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),ec,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by
            rcases negD_const hd hcc with e | e
            · exact Or.inl (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e))
            · exact Or.inr (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e)))
          have hz_eq : z = nrmD true d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨rfl,en⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD u d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),hcm,ea,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
        · have hz_eq : z = nrmD true d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),hcm,en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
      set a':=nrmD u d a
      set c':=nrmD u d c
      have ha'_mem : a' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff hd u a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff hd u c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
        have hez' : z = opD d op' a' a':=by
          have : z = opD d op' a' c':=hez
          rw [← heq] at this; exact this
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD u d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD u d Y k (opD d op' a' c' :: rest):=by
        rw [← hez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail:=by
        rw [mem_kept]; rintro (⟨_,h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) :=
        perm_erase_two hrest_nd hne_ac
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD u d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac,hna_tail],List.nodup_cons.2 ⟨hnc_tail,htail_nd⟩⟩
      refine ⟨k + 1,a' :: c' :: tail,le_rfl,hnd3,?_,?_,h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem reach_to_run_aux {u:Bool} {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hr:NatReach u d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD u d)) → RunD u d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hd hd0 hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : ¬ IsConst d T) (hr:NatReach u d roots p bank) (ha : Avail u d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD u d (T&&&d) s ws:=by
  have hTmem : T&&&d ∈ bank.map (nrmD u d):=by
    have:=avail_nrm_mem hd hd0 ha hnc
    rwa [nrmD_of_bit0_false u d T hT0] at this
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD u d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hd0 hr (List.nodup_singleton _) hprop hsub Run.done
  have hrmap : roots.map (nrmD u d) = roots.map (·&&&d):=by
    apply List.map_congr_left
    intro r hr_m
    have h0:=List.all_eq_true.1 hR0 r hr_m
    simp only [Bool.not_eq_true'] at h0
    exact nrmD_of_bit0_false u d r h0
  rw [hrmap] at hsub'
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {u d y s ws} (hd : d&&&mask256 = d) (h : RunD u d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [opD,andD,orD,negD,ha,hb,hi,hj,hmi,hmj]
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem runD_bits_le_mono {d y s ws} (h : RunD false d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [opD,andD,beq_self_eq_true,ite_true,Nat.testBit_and,hi,hj,Bool.and_true]; grind
      · simp only [opD,orD,beq_self_eq_true,ite_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true]; grind
      · contradiction
      · contradiction
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs:List α) (acc i:Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i||xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def opsOf (u:Bool):List Nat:=if u then [0,1,2,3] else [0,1]
theorem mem_opsOf {u:Bool} {op:Nat} (hop : allowedB u op = true) : op ∈ opsOf u:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> decide
  · cases u <;> decide
  · decide
  · decide
def nextD (u:Bool) (dm:Nat) (slack:Nat) (ws:List Nat) (f : (Nat × Nat × Nat) → List Nat → Bool):Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    ra.any fun b =>
      a ≤ b&&(let r:=ra.erase b
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(ws.contains w) &&
            (f g (w :: r)||(slack ≥ 1&&(f g (w :: a :: r)||f g (w :: b :: r))) ||
              (slack ≥ 2&&f g (w :: a :: b :: r))))
theorem nextD_two_sorted {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opD dm op a b) = false:=by
    cases h : ws.contains (opD dm op a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opD dm op a b != 0) = true:=bne_iff_ne.2 h0
  have hdb : (opD dm op a b != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨op,mem_opsOf hop,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf (op,a,b) _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opD dm op a b = opD dm (flipOp op) b a:=opD_comm dm hop a b
    have hnm' : opD dm (flipOp op) b a ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (op:=flipOp op) (ka:=kb) (kb:=ka) (flipOp_allowed hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {u:Bool} {dm y t ws} (h : RunD u dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : (Nat × Nat × Nat) → List Nat → Bool,
      (∀ g ys,RunD u dm y s ys → f g ys = true) →
      nextD u dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two hop p h0 hd hnm h f hf

def domain (q : Nat) := 2^(2*q+1)-1
def ones (q : Nat) := 2^q-1
def targetWord (q : Nat) := ones q <<< (q+1)
def footprint (q w : Nat) := ((w >>> (q+1)) &&& ((w >>> 1) ^^^ ones q)) &&& ones q
def supportsTarget (q : Nat) (ws : List Nat) :=
  (ws.foldl (fun n w => n ||| footprint q w) 0 == ones q)

private theorem support_of_subset {q s : Nat} {ws : List Nat}
    (h : RunD false (domain q) (targetWord q) s ws)
    {pool : List Nat} (sub : ∀ w ∈ ws, w ∈ pool) : supportsTarget q pool = true := by
  simp only [supportsTarget, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
  by_cases hi : i < q
  · have nd : (domain q).testBit (i+1) = true := by simp [domain, Nat.testBit_two_pow_sub_one]; omega
    have pd : (domain q).testBit (q+1+i) = true := by simp [domain, Nat.testBit_two_pow_sub_one]; omega
    have ng : (targetWord q).testBit (i+1) = false := by
      simp [targetWord,Nat.testBit_shiftLeft,show ¬q+1 ≤ i+1 by omega]
    have pg : (targetWord q).testBit (q+1+i) = true := by
      simp [targetWord,ones,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,hi]
    have sep : ∃ w ∈ ws, w.testBit (q+1+i) = true ∧ w.testBit (i+1) = false := by
      by_contra! z
      have hh := runD_bits_le_mono h (q+1+i) (i+1) pd nd (by
        intro w hw
        cases hp : w.testBit (q+1+i) <;> cases hn : w.testBit (i+1) <;> simp_all)
      rw [pg,ng] at hh
      exact (by decide : ¬ (true ≤ false)) hh
    obtain ⟨w,hw,hp,hn⟩ := sep
    rw [show (ones q).testBit i = true by simpa [ones,Nat.testBit_two_pow_sub_one] using hi]
    apply List.any_eq_true.mpr
    exact ⟨w, sub w hw, by simp [footprint,ones,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one,hi,Nat.add_comm i (q+1),Nat.add_comm 1 i,hp,hn]⟩
  · rw [show (ones q).testBit i = false by simpa [ones,Nat.testBit_two_pow_sub_one] using hi]
    apply List.any_eq_false.mpr
    intro w hw
    simp [footprint,ones,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi]

def coversP (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  if !u then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1&&w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : coversP u pairs ws = true:=by
  cases u with
  | false =>
    simp only [coversP,Bool.not_false,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le_mono h v1 u1 hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u1 <;> cases hv : w.testBit v1 <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  | true =>
    simp only [coversP,Bool.not_true,Bool.false_eq_true,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def maskP (m:Nat):Nat:=2 ^ m - 1
def projBit (rs:List Nat) (w:Nat):Nat :=
  rs.foldr (fun r acc=>(acc <<< 1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs:List Nat) (w:Nat) (i:Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
def opP (mp op:Nat) (pa pb:Nat):Nat :=
  if op==0 then pa&&&pb
  else if op==1 then pa|||pb
  else if op==2 then pa&&&(pb^^^mp)
  else (pa^^^mp)&&&pb
theorem projBit_opD {dm:Nat} (hd : dm&&&mask256 = dm) {rs:List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (op a b:Nat) :
    projBit rs (opD dm op a b) = opP (maskP rs.length) op (projBit rs a) (projBit rs b):=by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_true,andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_true,hdr,hmr,Bool.and_true,Bool.xor_true] <;>
      (cases a.testBit rs[i] <;> cases b.testBit rs[i] <;> rfl)
  · unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_false,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_false,Bool.false_and,Bool.and_false,Bool.false_or,Bool.xor_false]
def colB (mp:Nat) (oriented:Bool) (p:Nat × Nat):Nat :=
  if oriented then (p.1^^^mp)&&&p.2 else p.1^^^p.2
def coversD (u:Bool) (mp:Nat) (dws:List (Nat × Nat × Nat)):Bool :=
  dws.foldl (fun acc d=>acc|||colB mp (!u) d.2) 0==mp
theorem coversD_eq (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat) :
    coversD u (maskP pairs.length) (ws.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) =
      coversP u pairs ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  cases u with
  | false =>
    simp only [Bool.not_false,colB,ite_true]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
        Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
            Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true,r1s,r2s,List.getElem_map]
          exact hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Nat.testBit_two_pow_sub_one,decide_false,Bool.xor_false,Bool.and_false,not_false_eq_true,Bool.false_eq_true]
  | true =>
    simp only [Bool.not_true,colB,Bool.false_eq_true,ite_false]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s,bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,r1s,r2s,List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Bool.xor_false,Bool.false_eq_true,not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs:List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x==f a) = false:=beq_false_of_ne (fun e=>h (hinj e))
      have hx : (x==a) = false:=beq_false_of_ne h
      simp [hf,hx,ih]
def nextD_decor (u:Bool) (dm mp:Nat) (slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b&&(let r:=ra.erase db
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
            let dw:=(w,opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
            (f g (dw :: r)||(slack ≥ 1&&(f g (dw :: da :: r)||f g (dw :: db :: r))) ||
              (slack ≥ 2&&f g (dw :: da :: db :: r))))
theorem nextD_decor_gen (u:Bool) (dm mp:Nat) (dec:Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hop : ∀ op a b,(opD dm op a b,opP mp op (dec a).2.1 (dec b).2.1,opP mp op (dec a).2.2 (dec b).2.2) = dec (opD dm op a b))
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_decor u dm mp slack (ws.map dec) g = nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l:List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l:List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hop,List.map_cons]
theorem nextD_decor_eq (u:Bool) {dm:Nat} (hd : dm&&&mask256 = dm)
    (pairs:List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)
    nextD_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec,projBit_opD hd hr1,projBit_opD hd hr2,List.length_map]
def addC (x:Nat) (c:Nat × Nat × Nat):Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)):Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c:Nat × Nat × Nat) (x:Nat):Nat:=(c.1^^^x)|||c.2.1
def takeTwo (c:Nat × Nat × Nat) (x y:Nat):Nat :=
  (c.1^^^(x|||y))|||(c.2.1&&&(x^^^y))|||c.2.2
theorem cov3_bit (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)) (i:Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs:List (Nat × Nat × Nat)) (c:Nat × Nat × Nat) (k0:Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k:=k0 + xs.countP (fun dw=>(colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k):=by
    intro xs
    induction xs with
    | nil=>intro c k0 ⟨h1,h2,h3⟩; simp [h1,h2,h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1,h2,h3⟩
      simp only [List.foldl_cons,List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)):=by
        simp only [addC,Nat.testBit_or,Nat.testBit_and,h1,h2,h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb,Nat.le_add_left]
      have ih':=ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb,↓reduceIte,Bool.false_eq_true,Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih'
  simpa only [cov3,Nat.zero_testBit,Nat.zero_add] using hgen dws (0,0,0) 0 (by simp)
theorem cov3_perm (mp:Nat) (d:Bool) {xs ys:List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys:=by
  have heq : ∀ i,(cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i:=by
    intro i
    obtain ⟨a1,a2,a3⟩:=cov3_bit mp d xs i
    obtain ⟨b1,b2,b3⟩:=cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i=>(heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.2)
theorem takeOne_eq (mp:Nat) (d:Bool) (a:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,_⟩:=cov3_bit mp d (a :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeOne,Nat.testBit_or,Nat.testBit_xor,h1,h2,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,decide_true,Bool.xor_false,Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 1 ≤ k + 3 by omega,
      decide_true,Bool.xor_true,Bool.or_true,Bool.or_false]
theorem takeTwo_eq (mp:Nat) (d:Bool) (a b:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,h3⟩:=cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeTwo,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h1,h2,h3,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega,show 2 ≤ k + 3 + 1 + 1 by omega,show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true,Bool.xor_true,Bool.xor_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.and_false])
theorem cov3_coversD (u:Bool) (mp:Nat) (dw:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2==mp) = coversD u mp (dw :: rest):=by
  have e : ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp (!u) x.2) 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp (!u) rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x=>(colB mp (!u) x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  unfold coversD; exact congrArg (·==mp) e
def nextD_cov (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  let ori:=!u
  let cov:=cov3 mp ori dws
  dws.any fun da =>
    let a:=da.1
    let ca:=colB mp ori da.2
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b &&
        (let cb:=colB mp ori db.2
         let base0:=takeTwo cov ca cb
         let base1a:=takeOne cov cb
         let base1b:=takeOne cov ca
         let r:=ra.erase db
         (opsOf u).any fun op =>
           let pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
           let cz:=colB mp ori pz
           let ok0:=(base0|||cz)==mp
           let ok1a:=slack ≥ 1&&((base1a|||cz)==mp)
           let ok1b:=slack ≥ 1&&((base1b|||cz)==mp)
           let ok2:=slack ≥ 2&&((cov.1|||cz)==mp)
           (ok0||ok1a||ok1b||ok2) &&
           (let w:=opD dm op a b
            let g:=(op,a,b)
            w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
              let dw:=(w,pz)
              ((ok0&&f g (dw :: r))||(ok1a&&f g (dw :: da :: r)) ||
               (ok1b&&f g (dw :: db :: r))||(ok2&&f g (dw :: da :: db :: r)))))
theorem nextD_cov_eq (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_cov u dm mp slack dws g =
      nextD_decor u dm mp slack dws (fun opab dzs=>coversD u mp dzs&&g opab dzs):=by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,db,hdb,hab,op,hop,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0,hf0⟩
    · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a ▸ hu1a,hf1a⟩⟩
    · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b ▸ hu1b,hf1b⟩⟩
    · right; exact ⟨hsl2,hcov2 ▸ hu2,hf2⟩
  · rintro ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
    · have u0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
    · have u1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
    · have u1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) = true:=hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
    · have u2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) = true:=hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def span (f:Nat → Bool):Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i&&span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P:Nat → Prop} {lo mid hi:Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

private def probes (q : Nat) : List (Nat × Nat) :=
  (List.range q).map fun i => (i+1,q+1+i)

private def project (pairs : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)

private def splitWord (q w : Nat) : Nat × Nat × Nat :=
  (w,(w >>> 1) &&& ones q,(w >>> (q+1)) &&& ones q)

private theorem project_probes (q w : Nat) : project (probes q) w = splitWord q w := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    by_cases h : i < q <;>
    simp [project,splitWord,probes,projBit_testBit,ones,Nat.testBit_and,
      Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,h,Nat.add_comm]

private def packedSearch (d T mp : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0,ws => ws.map Prod.fst == [T]
  | s+1,ws => decide (ws.length ≤ s+2) &&
      nextD_cov false d mp (s+2-ws.length) ws (fun _ ys => packedSearch d T mp s ys)

private theorem packedSearch_yes {d T s : Nat} (pairs : List (Nat × Nat))
    (hd : d &&& mask256 = d) (ht : T &&& d = T)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !T.testBit p.1 && T.testBit p.2) = true)
    {ws : List Nat} (run : RunD false d T s ws) :
    packedSearch d T (maskP pairs.length) s (ws.map (project pairs)) = true := by
  have p1 : ∀ i ∈ pairs.map Prod.fst, d.testBit i = true := by
    intro i hi
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hi
    have good := List.all_eq_true.mp hp p hm
    simp only [Bool.and_eq_true] at good
    exact good.1.1.1
  have p2 : ∀ i ∈ pairs.map Prod.snd, d.testBit i = true := by
    intro i hi
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hi
    have good := List.all_eq_true.mp hp p hm
    simp only [Bool.and_eq_true] at good
    exact good.1.1.2
  induction s generalizing ws with
  | zero => simp [packedSearch,zero_done run rfl,project]
  | succ s ih =>
    simp only [packedSearch,List.length_map,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by have := run_len run; omega,?_⟩
    unfold project
    rw [nextD_cov_eq, nextD_decor_eq false hd pairs p1 p2]
    apply nextD_complete run s rfl ws (.refl _)
    intro g ys h
    rw [Bool.and_eq_true]
    refine ⟨?_,ih h⟩
    rw [coversD_eq]
    apply coversP_ok (T:=T) hd pairs <;> simpa only [ht]

private def essentialCheck (q k : Nat) (xs : List Nat) : Bool :=
  decide xs.Nodup && xs.all (fun x => !supportsTarget q (xs.erase x)) &&
    (List.range (k+1)).all fun s => decide (s+1 < xs.length) ||
      !(packedSearch (domain q) (targetWord q) (ones q) s (xs.map (splitWord q)))

private theorem essential_sound {q k s : Nat} {xs ws : List Nat}
    (hd : domain q &&& mask256 = domain q)
    (ok : essentialCheck q k xs = true)
    (run : RunD false (domain q) (targetWord q) s ws)
    (nd : ws.Nodup) (sub : ∀ w ∈ ws, w ∈ xs) (bound : s ≤ k) : False := by
  simp only [essentialCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq : ws.Perm xs := by
    apply (List.perm_ext_iff_of_nodup nd ok.1.1).2
    intro x
    refine ⟨sub x,?_⟩
    intro hx
    by_contra h
    have sup := support_of_subset run (pool:=xs.erase x) (by
      intro w hw
      exact (List.mem_erase_of_ne (show w ≠ x from fun he => h (he ▸ hw))).mpr (sub w hw))
    have fail := List.all_eq_true.mp ok.1.2 x hx
    simp [sup] at fail
  have h := Run.perm eq run
  have ht : targetWord q &&& domain q = targetWord q := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 2*q+1
    · simp [domain,Nat.testBit_two_pow_sub_one,hi]
    · have lb : q+1 ≤ i := by omega
      have outside : ¬ i-(q+1) < q := by omega
      simp [targetWord,ones,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,lb,outside]
  have hp : (probes q).all (fun p => (domain q).testBit p.1 && (domain q).testBit p.2 &&
      !(targetWord q).testBit p.1 && (targetWord q).testBit p.2) = true := by
    apply List.all_eq_true.mpr
    intro p hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have lt := List.mem_range.mp hi
    have lo : ¬ q+1 ≤ i+1 := by omega
    simp [domain,targetWord,ones,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,lo,lt] <;> omega
  have yes := packedSearch_yes (probes q) hd ht hp h
  have de : project (probes q) = splitWord q := funext (project_probes q)
  rw [de] at yes
  have length_probes : (probes q).length = q := by simp [probes]
  rw [length_probes] at yes
  change packedSearch (domain q) (targetWord q) (ones q) s (List.map (splitWord q) xs) = true at yes
  have fail := List.all_eq_true.mp ok.2 s (List.mem_range.mpr (by omega))
  have len := run_len h
  simp [show ¬ s+1 < xs.length by omega,yes] at fail

def Fits (cells : List Cell) (d : Nat) (t : Tab) (w : Nat) : Prop :=
  w &&& d = w ∧ w.testBit 0 = false ∧
    ∀ i : Fin cells.length, w.testBit (i.val+1) = true ↔ cells[i] ∈ t

private lemma fits_gate (q : Nat) {cells : List Cell} (hc : cells.length = 2*q)
    (g : G) {a b : Nat} (ha : Fits cells (domain q) g.1 a) (hb : Fits cells (domain q) g.2.1 b) :
    Fits cells (domain q) (value g) (opD (domain q) (if g.2.2 then 0 else 1) a b) := by
  obtain ⟨hm,ha0,ha⟩ := ha
  obtain ⟨hn,hb0,hb⟩ := hb
  rcases g with ⟨x,y,op⟩
  cases op <;> simp only [Fits,opD,andD,orD,value,ite_true,ite_false,decide_true,
    Bool.false_eq_true,Bool.true_eq_false,reduceCtorEq,beq_iff_eq,Nat.and_assoc,Nat.and_self]
  all_goals
    refine ⟨?_,?_,?_⟩
    · simp [Nat.and_assoc,Nat.and_self]
    · simp only [Nat.testBit_and,Nat.testBit_or,ha0,hb0,Bool.false_or,Bool.false_and]
    · intro i
      have hd : (domain q).testBit (i.val+1) = true := by
        simp [domain,Nat.testBit_two_pow_sub_one]; omega
      simp [Nat.testBit_and,Nat.testBit_or,hd,ha i,hb i]

private lemma simulate (q : Nat) {cells : List Cell} (hc : cells.length = 2*q)
    (roots : List Nat) (gs : List G) (A : Set Tab) (p : Nat) (bank : List Nat)
    (reach : NatReach false (domain q) roots p bank)
    (av : ∀ u ∈ A, ∃ w ∈ bank, Fits cells (domain q) u w) :
    ∃ p' bank', p' ≤ p+gs.length ∧ NatReach false (domain q) roots p' bank' ∧
      ∀ u ∈ gs.foldl step A, ∃ w ∈ bank', Fits cells (domain q) u w := by
  classical
  induction gs generalizing A p bank with
  | nil => exact ⟨p,bank,by simp,reach,av⟩
  | cons g gs ih =>
    by_cases hg : g.1 ∈ A ∧ g.2.1 ∈ A
    · obtain ⟨a,ha,fa⟩ := av _ hg.1
      obtain ⟨b,hb,fb⟩ := av _ hg.2
      let o : Nat := if g.2.2 then 0 else 1
      let v := opD (domain q) o a b
      have newReach : NatReach false (domain q) roots (p+1) (v::bank) :=
        ⟨bank,a,b,o,by cases h : g.2.2 <;> simp [o,h,allowedB],rfl,reach,
         Or.inr (Or.inl ⟨a,ha,rfl⟩),Or.inr (Or.inl ⟨b,hb,rfl⟩)⟩
      have next : ∀ u ∈ step A g, ∃ w ∈ v::bank, Fits cells (domain q) u w := by
        intro u hu
        rcases hu with h | ⟨_,_,rfl⟩
        · obtain ⟨w,hw,fw⟩ := av _ h
          exact ⟨w,List.mem_cons_of_mem _ hw,fw⟩
        · exact ⟨v,List.mem_cons_self, fits_gate q hc g fa fb⟩
      obtain ⟨p',b',sz,r,f⟩ := ih _ _ _ newReach next
      exact ⟨p',b',by simp only [List.length_cons]; omega,r,f⟩
    · have next : ∀ u ∈ step A g, ∃ w ∈ bank, Fits cells (domain q) u w := by
        intro u hu
        rcases hu with h | ⟨a,b,_⟩
        · exact av _ h
        · exact (hg ⟨a,b⟩).elim
      obtain ⟨p',b',sz,r,f⟩ := ih _ _ _ reach next
      exact ⟨p',b',by simp only [List.length_cons]; omega,r,f⟩

private lemma fits_unique {q : Nat} {cells : List Cell} (hc : cells.length = 2*q)
    {t : Tab} {a b : Nat} (fa : Fits cells (domain q) t a) (fb : Fits cells (domain q) t b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => rw [fa.2.1, fb.2.1]
  | succ i =>
    by_cases hi : i < cells.length
    · exact Bool.eq_iff_iff.mpr ((fa.2.2 ⟨i,hi⟩).trans (fb.2.2 ⟨i,hi⟩).symm)
    · have hd : (domain q).testBit (i+1) = false := by simp [domain,Nat.testBit_two_pow_sub_one]; omega
      have ha := congrArg (fun w : Nat => w.testBit (i+1)) fa.1
      have hb := congrArg (fun w : Nat => w.testBit (i+1)) fb.1
      simp only [Nat.testBit_and,hd,Bool.and_false] at ha hb
      exact ha.symm.trans hb

private lemma denyBank {q k : Nat} {cs : List Cell} (hlen : cs.length = 2*q)
    {roots : List Nat} {t : Tab} {P : Finset Tab} {gs : List G}
    (ft : Fits cs (domain q) t (targetWord q))
    (hd : domain q &&& mask256 = domain q) (hd0 : (domain q).testBit 0 = true)
    (hnc : ¬ IsConst (domain q) (targetWord q))
    (hz : roots.all (fun w => !w.testBit 0) = true)
    (avail : ∀ a ∈ P, ∃ w ∈ roots, Fits cs (domain q) a w)
    (ok : essentialCheck q k (roots.map (· &&& domain q)) = true)
    (hm : t ∈ gs.foldl step (↑P)) (hk : gs.length ≤ k) : False := by
  obtain ⟨p,b,hs,hr,ha⟩ := simulate q hlen roots gs (↑P) 0 roots rfl avail
  obtain ⟨w,hw,fw⟩ := ha _ hm
  obtain rfl := fits_unique hlen ft fw
  have hav : Avail false (domain q) b (targetWord q) := Or.inr (Or.inl ⟨_,hw,rfl⟩)
  obtain ⟨s,ws,hl,nd,sub,h⟩ := reach_to_run hd hd0 ft.2.1 hz hnc hr hav
  rw [ft.1] at h
  exact essential_sound hd ok h nd sub (by omega)

private theorem pull_route (phi : Cell → Cell) {T : Tab} {k : Nat} {P : Finset Tab}
    (rt : Route T k P) (A : Set Tab) (initial : ∀ u ∈ P, phi ⁻¹' u ∈ A) :
    ∃ gs : List G, gs.length ≤ k ∧ phi ⁻¹' T ∈ gs.foldl step A := by
  classical
  induction rt generalizing A with
  | goal => exact ⟨[],by simp,initial _ (by simp)⟩
  | skip rt ih =>
    obtain ⟨gs,l,h⟩ := ih A initial
    exact ⟨gs,by omega,h⟩
  | gate g use fresh rt ih =>
    let h : G := (phi ⁻¹' g.1,phi ⁻¹' g.2.1,g.2.2)
    have eg : value h = phi ⁻¹' value g := by
      cases e : g.2.2 <;> simp [h,value,e]
    have ga := initial g.1 (Finset.mem_insert_self ..)
    have gb := initial g.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    obtain ⟨gs,len,out⟩ := ih (step A h) (by
      intro u hu
      by_cases same : u = value g
      · exact Or.inr ⟨ga,gb,by rw [same,eg]⟩
      · exact Or.inl (initial u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨same,hu⟩)))))
    exact ⟨h::gs,by simp only [List.length_cons];omega,out⟩

abbrev WireLabel := Bool × M
def rootLabels (r c : List M) : List WireLabel := r.map (false,·) ++ c.map (true,·)
def labelSet (t : WireLabel) := den t.1 t.2
noncomputable def sourceSet (l : List WireLabel) : Finset Tab := (l.map labelSet).toFinset
def labelWire (rw cw : M → Nat) (t : WireLabel) := if t.1 then cw t.2 else rw t.2

private theorem deny_relabel {n q symCount repCount : Nat} [NeZero symCount] [NeZero repCount]
    (coord : Fin symCount → Cell → Cell) (act : Fin symCount → WireLabel → WireLabel)
    (invar : ∀ s, coord s ⁻¹' decode n = decode n)
    (source : ∀ s t, coord s ⁻¹' labelSet t = labelSet (act s t))
    (rep : Fin repCount → List WireLabel) (rw cw : M → Nat)
    (cells : List Cell) (hlen : cells.length = 2*q)
    (rfit : ∀ m, Fits cells (domain q) (den false m) (rw m))
    (cfit : ∀ m, Fits cells (domain q) (den true m) (cw m))
    (ft : Fits cells (domain q) (decode n) (targetWord q))
    (hd : domain q &&& mask256 = domain q) (hd0 : (domain q).testBit 0 = true)
    (nc : ¬IsConst (domain q) (targetWord q))
    (approved : ∀ j, essentialCheck q 8 (((rep j).map (labelWire rw cw)).map (· &&& domain q)) = true)
    {r c : List M} {P : Finset Tab} (rt : Route (decode n) 8 P) (cov : covers P r.toFinset c.toFinset)
    (s : Fin symCount) (j : Fin repCount)
    (mapped : (rootLabels r c).all (fun t => (rep j).contains (act s t)) = true) : False := by
  classical
  let xs := rep j
  have av : ∀ t ∈ rootLabels r c, act s t ∈ xs :=
    fun t ht => List.contains_iff_mem.mp (List.all_eq_true.mp mapped t ht)
  obtain ⟨gs,hk,hh⟩ := pull_route (coord s) rt (↑(sourceSet xs)) (by
    intro u hu
    obtain ⟨t,ht,rfl⟩ : ∃ t ∈ rootLabels r c, labelSet t = u := by
      rcases cov u hu with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
      · exact ⟨(false,m),List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_toFinset.mp hm,rfl⟩),rfl⟩
      · exact ⟨(true,m),List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_toFinset.mp hm,rfl⟩),rfl⟩
    rw [source]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,av t ht,rfl⟩))
  rw [invar] at hh
  have fit (t : WireLabel) : Fits cells (domain q) (labelSet t) (labelWire rw cw t) := by
    obtain ⟨b,m⟩ := t
    cases b <;> first | exact rfit m | exact cfit m
  have bit0 : (xs.map (labelWire rw cw)).all (fun w => !w.testBit 0) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hw
    simp [(fit t).2.1]
  apply denyBank hlen ft hd hd0 nc bit0 _ (approved j) hh hk
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact ⟨_,List.mem_map.mpr ⟨_,ht,rfl⟩,fit t⟩

private def sampleCells : List Cell := [(3,0),(0,4),(3,0),(2,2),(0,4),(0,4),(2,2),(3,1),(3,2),(1,3),(3,0),(4,0),(4,0),(1,3),(1,3),(1,4),(4,1),(1,4),(3,0),(3,2),(2,4),(2,2),(0,4),(1,1),(4,0),(2,4),(0,3),(4,0),(0,3),(4,1),(4,1),(3,2),(2,4),(1,3),(0,3),(0,2),(1,1),(1,1),(0,2),(2,4),(2,2),(4,1),(3,1),(1,4),(3,2),(3,1),(4,0),(3,1),(1,4),(0,3),(0,2),(0,3),(2,2),(0,2),(1,1),(4,0),(4,1),(2,4),(1,3),(3,0),(3,1),(4,1),(0,3),(0,3),(0,2),(0,4),(1,3),(1,3),(2,2),(3,0),(0,2),(3,0),(1,3),(0,2),(0,3),(1,1),(3,2),(1,3),(1,1),(2,4),(3,0),(1,4),(3,2),(2,4),(4,0),(1,3),(2,4),(3,0),(0,4),(3,2),(0,4),(3,1),(2,2),(4,1),(1,1),(2,4),(1,4),(3,1),(0,3),(0,4),(0,2),(0,4),(2,2),(4,0),(4,0),(1,1),(2,2),(0,2),(4,1),(2,4),(0,4),(0,2),(4,1),(4,0),(1,4),(4,0),(0,3),(4,1),(3,0),(0,2),(1,1),(1,4),(3,0),(1,4),(3,1),(0,2),(1,3),(2,0),(0,1),(3,3),(2,1),(0,0),(3,4),(1,2),(3,4),(4,2),(2,3),(0,0),(4,4),(2,0),(1,0),(1,2),(1,0),(4,4),(3,4),(1,0),(1,2),(2,1),(2,0),(4,4),(0,1),(4,2),(4,4),(0,1),(4,3),(3,3),(2,1),(4,2),(3,4),(2,3),(3,3),(2,3),(0,1),(1,2),(1,0),(0,0),(3,4),(4,2),(4,3),(2,1),(1,2),(3,3),(3,3),(0,0),(0,1),(4,4),(4,3),(4,2),(0,0),(2,3),(1,2),(2,1),(1,0),(0,1),(2,0),(4,3),(3,4),(2,3),(2,0),(4,2),(4,4),(3,3),(2,1),(4,4),(0,0),(3,3),(4,3),(1,0),(4,4),(3,4),(3,4),(3,4),(4,2),(1,0),(2,1),(4,4),(0,1),(1,2),(3,3),(2,1),(1,2),(2,1),(4,2),(4,2),(2,3),(1,0),(2,3),(2,3),(1,2),(4,4),(0,0),(3,3),(1,0),(2,3),(4,4),(2,1),(4,2),(4,4),(4,3),(4,3),(3,3),(2,3),(0,0),(0,0),(2,0),(3,3),(0,0),(1,2),(2,3),(3,4),(1,2),(4,3),(3,4),(1,0),(1,2),(0,1),(4,3),(4,3),(4,2),(4,2),(0,1),(1,0),(2,1),(0,1)]
private def rw (m : M) : Nat := (#[0x0,0x48402600200080080108c04804800412412190780a000c87805c009828800064,0x103240008909104000a00830000ce040960804028044d218088210640105c400,0x58726600a909904801a8c878048ce452d729947a8a44de9f88de10fc2985c464,0x2000890506942002325004052030120900004881209100200420030204600090,0x6840af052694a00a3358c44d24b0161b4121d8f92a910ca7847c039a2ce000f4,0x3032c9058f9d304232f00c35203cf24996084c83a0d5d2380ca213660565c490,0x7872ef05af9db04a33f8cc7d24bcf65bd729dcfbaad5debf8cfe13fe2de5c4f4,0x910804002071108003082900200a428800004150a21403001680100180b0a,0x48493680600287190908f0ca948204b669a1907c1f0a2dc7b05d689928980b6e,0x103b5080c90b175108a038b2900ee0e4be880406954ef35838837865011dcf0a,0x587b7680e90b975909a8f8fa948ee4f6ffa9947e9f4effdfb8df78fd299dcf6e,0x20099985469627133a503487b03212ad28804885359b216034216b0304780b9a,0x6849bf856696a71b3b58f4cfb4b216bf69a1d8fd3f9b2de7b47d6b9b2cf80bfe,0x303bd985cf9f37533af03cb7b03ef2edbe884c87b5dff3783ca37b67057dcf9a,0x787bff85ef9fb75b3bf8fcffb4bef6ffffa9dcffbfdfffffbcff7bff2dfdcffe,0x784007a106048a4c40703004b410900005623004020000043008400d2023000,0x4fc4267a3060c8acc50fc3484fc10d124177b3784a200c87c35c8498fa823064,0x17b6407a996958e4c4a70b304b4de940965e2702c064d2184b829464d307f400,0x5ff6667ab969d8ecc5afcb784fcded52d77fb77aca64de9fcbde94fcfb87f464,0x2784897f16f468a6f65707056b711b0900566b8160b1002047208702d6623090,0x6fc4af7f36f4e8aef75fc74d6ff11f1b4177fbf96ab10ca7c77c879afee230f4,0x37b6c97f9ffd78e6f6f70f356b7dfb49965e6f83e0f5d2384fa29766d767f490,0x7ff6ef7fbffdf8eef7ffcf7d6ffdff5bd77ffffbeaf5debfcffe97feffe7f4f4,0x78d10fa50624fb5cc073382db4309a428d62304552a21407301ec01d21a3b0a,0x4fcd36fa7062cfbdcd0ff3cadfc30db669f7b37c5f2a2dc7f35dec99fa9a3b6e,0x17bf50fad96b5ff5cca73bb2db4fe9e4bede2706d56ef3587b83fc65d31fff0a,0x5fff76faf96bdffdcdaffbfadfcfedf6ffffb77edf6effdffbdffcfdfb9fff6e,0x278d99ff56f66fb7fe573787fb731bad28d66b8575bb21607721ef03d67a3b9a,0x6fcdbfff76f6efbfff5ff7cffff31fbf69f7fbfd7fbb2de7f77def9bfefa3bfe,0x37bfd9ffdfff7ff7fef73fb7fb7ffbedbede6f87f5fff3787fa3ff67d77fff9a,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
private def cw (m : M) : Nat := (#[0x0,0x10102e00a1001048228840600024b4110894030001220140110080001208380a,0x684000040014a002014084082490000a22422404d000900062814c60c1020100,0x78502e04a114b04a23c8c46824b4b41b2ad62704d12291407381cc60d30a390a,0x6224008086908004024091041084140410118a0240824a20068229100500290,0x16326e08a969184862ac4970412cf55149951ba0252a25e21168a29112583a9a,0x6e62400c087da80241648d186598414a63433ca4f408b4a262e96ef1c1520390,0x7e726e0ca97db84a63eccd7865bcf55b6bd73fa4f52ab5e273e9eef1d35a3b9a,0x18491e14682003114123207180002048020000800404a198814000c2800c400,0x1194bfe1e7821079369a72671824b61588b4030801624b599914800c3a08fc0a,0x69c491e54696a0331552b60f3c90020ea262240cd040da19ea954c6ce902c500,0x79d4bfe5e796b07b37daf66f3cb4b61faaf6270cd162db59fb95cc6cfb0afd0a,0x7a6d1e94eeb083154363b1759084344c12118a824486ebb887c229d2850c690,0x17b6ffe9efeb187976be7b77592cf755c9b51ba8256a6ffb997ca29d3a58fe9a,0x6fe6d1ed4effa8335576bf1f7d98434ee3633cacf448febbeafd6efde952c790,0x7ff6ffedefffb87b77feff7f7dbcf75febf73facf56afffbfbfdeefdfb5aff9a,0x900121000478488010080824308a01408c0530a9500040402110204a50064,0x10192e12b10057ccaa8940e08267bcb11c9cc3530bb701441502910216ad386e,0x684900161014e78689418488a6d308aa364ae457da95900466835d62c5a70164,0x78592e16b114f7ceabc9c4e8a6f7bcbb3edee757dbb791447783dd62d7af396e,0x62b401a18694f84c8250990c34b49e05509d8f32e9d24a6046a339304f502f4,0x163b6e1ab9695fcceaad49f0c36ffdf15d9ddbf32fbf25e6156ab39316fd3afe,0x6e6b401e187def86c9658d98e7db49ea774bfcf7fe9db4a666eb7ff3c5f703f4,0x7e7b6e1eb97dffceebedcdf8e7fffdfb7fdffff7ffbfb5e677ebfff3d7ff3bfe,0x18d91f3568247b59c1332879a430aa49428c05b0ad54a1d8c16110e2ca5c464,0x119dbff3f78257fdbe9b72e79a67beb59cbcc35b0bf74b5d9d16910e3eadfc6e,0x69cd91f75696e7b79d53b68fbed30aaeb66ae45fdad5da1dee975d6eeda7c564,0x79ddbff7f796f7ffbfdbf6efbef7bebfbefee75fdbf7db5dff97dd6effaffd6e,0x7afd1fb5eeb4fb5dc373b97db4b4be4d529d8fb2edd6ebf8c7e339f2cf5c6f4,0x17bffffbffeb5ffdfebf7bf7db6ffff5ddbddbfb2fff6fff9d7eb39f3efdfefe,0x6fefd1ff5effefb7dd77bf9fffdb4beef76bfcfffeddfebfeeff7fffedf7c7f4,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe] : Array Nat)[m.val]!
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sampleLen : sampleCells.length = 2*127 := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fitR : ∀ m, Fits sampleCells (domain 127) (den false m) (rw m) := by
  unfold Fits den
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fitC : ∀ m, Fits sampleCells (domain 127) (den true m) (cw m) := by
  unfold Fits den
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem fitT : Fits sampleCells (domain 127) (decode 30157987) (targetWord 127) := by
  unfold Fits decode
  simp only [Set.mem_setOf_eq]
  decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def turns : Array Bool := #[false,true]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perR : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[4,3,1,2,0]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perRM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,16,4,20,8,24,12,28,2,18,6,22,10,26,14,30,1,17,5,21,9,25,13,29,3,19,7,23,11,27,15,31]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perC : Array (Array (Fin 5)) := #[#[0,1,2,3,4],#[4,2,3,1,0]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def perCM : Array (Array M) := #[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],#[0,16,8,24,2,18,10,26,4,20,12,28,6,22,14,30,1,17,9,25,3,19,11,27,5,21,13,29,7,23,15,31]]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def pointMove (s : Fin 2) (p : Cell) : Cell :=
  let t := turns[s.val]!
  ((perR[s.val]!)[(if t then p.2 else p.1).val]!,(perC[s.val]!)[(if t then p.1 else p.2).val]!)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def labelMove (s : Fin 2) (t : WireLabel) : WireLabel :=
  ((if turns[s.val]! then !t.1 else t.1),
    if t.1 then (perCM[s.val]!)[t.2.val]! else (perRM[s.val]!)[t.2.val]!)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private def labelBit (t : WireLabel) (p : Cell) := bit t.2 (if t.1 then p.2 else p.1)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem tableNum : ∀ (s : Fin 2) (p : Cell), table 30157987 (pointMove s p) = table 30157987 p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum0 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 0 p) = labelBit (labelMove 0 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem sourceNum1 : ∀ (t : WireLabel) (p : Cell), labelBit t (pointMove 1 p) = labelBit (labelMove 1 t) p := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem srcNum : ∀ (s : Fin 2) (t : WireLabel) (p : Cell), labelBit t (pointMove s p) = labelBit (labelMove s t) p := by
  intro s
  fin_cases s
  · exact sourceNum0
  · exact sourceNum1
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem inv (s : Fin 2) : pointMove s ⁻¹' decode 30157987 = decode 30157987 := by
  ext p
  change (table 30157987 (pointMove s p) = true) ↔ (table 30157987 p = true)
  rw [tableNum]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 9000000 in
private theorem labelInv (s : Fin 2) (t : WireLabel) : pointMove s ⁻¹' labelSet t = labelSet (labelMove s t) := by
  ext p
  change (labelBit t (pointMove s p) = true) ↔ (labelBit (labelMove s t) p = true)
  rw [srcNum]

private def coords : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,146,147,148,149,150,151,152,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,194,195,196,198,199,200,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,242,243,244,246,247,248,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,275,276,277,278,279,280,281,282,283,284,285,286,287,290,291,292,294,295,296,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,323,324,325,326,327,328,329,330,331,332,334,335,338,339,340,342,343,344,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,367,368,369,371,372,373,374,375,376,377,378,379,380,382,383,386,387,388,390,391,392,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,415,416,417,419,420,421,422,423,424,425,426,427,428,430,431,434,435,436,438,439,440,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,463,464,465,467,468,469,470,471,472,473,474,476,478,479,482,483,484,486,487,488,491,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,511,512,513,515,516,517,518,519,520,521,522,524,526,527,531,532,534,535,536,539,541,542,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,559,560,561,563,564,565,566,567,568,569,570,572,574,575,579,580,583,584,587,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,607,608,609,611,612,613,614,615,616,617,618,620,622,623,627,628,631,632,635,637,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,655,656,657,659,660,661,662,663,664,665,666,668,670,671,675,676,679,680,683,685,687,688,689,690,691,692,693,694,695,696,698,699,700,701,703,704,705,707,708,709,710,711,712,713,714,716,718,719,723,727,728,731,733,735,736,737,738,739,740,741,742,743,744,746,747,748,749,751,752,753,755,756,757,758,759,760,761,762,764,766,767,771,775,776,779,781,783,784,785,786,787,788,789,790,791,792,794,796,797,799,800,801,803,804,805,806,807,808,809,810,812,814,815,819,823,824,827,829,831,832,833,834,836,837,838,839,840,842,844,845,847,848,849,851,852,853,854,855,856,857,858,860,862,863,867,871,872,877,879,880,881,882,884,885,886,887,888,890,892,893,895,896,897,899,900,901,902,903,904,905,906,908,910,911,919,920,925,927,928,929,930,932,933,934,935,936,938,940,941,943,944,945,947,948,949,950,951,952,953,954,956,958,959,967,968,973,975,976,977,978,980,982,983,984,986,988,989,991,992,993,995,996,997,998,999,1000,1001,1002,1004,1006,1007,1015,1016,1023,1024,1025,1026,1028,1030,1031,1032,1034,1036,1037,1039,1040,1041,1043,1044,1045,1046,1047,1048,1049,1050,1052,1054,1055,1063,1064,1071,1072,1073,1074,1076,1078,1079,1080,1082,1084,1085,1087,1088,1089,1091,1092,1093,1094,1095,1096,1097,1098,1100,1102,1111,1112,1119,1120,1121,1122,1124,1126,1127,1128,1130,1132,1133,1135,1136,1137,1139,1140,1141,1142,1144,1145,1146,1148,1150,1159,1160,1167,1168,1169,1170,1172,1174,1175,1176,1178,1180,1181,1183,1184,1185,1187,1188,1189,1190,1192,1193,1194,1196,1207,1215,1216,1217,1218,1220,1222,1223,1224,1226,1228,1229,1231,1232,1233,1235,1236,1237,1238,1240,1241,1242,1244,1255,1263,1264,1265,1266,1268,1270,1271,1272,1274,1276,1277,1279,1280,1281,1283,1284,1285,1288,1289,1290,1292,1311,1312,1313,1314,1316,1318,1319,1320,1322,1324,1325,1327,1328,1329,1331,1332,1333,1336,1337,1338,1340,1359,1360,1361,1362,1364,1366,1367,1368,1370,1372,1373,1375,1376,1377,1379,1380,1381,1385,1386,1388,1407,1408,1410,1412,1414,1415,1416,1418,1420,1421,1423,1424,1425,1427,1428,1429,1433,1434,1436,1455,1456,1458,1460,1462,1463,1464,1466,1469,1471,1472,1473,1475,1476,1477,1481,1482,1484,1503,1504,1506,1508,1510,1511,1514,1517,1519,1520,1521,1523,1524,1525,1529,1530,1532,1551,1552,1554,1556,1559,1562,1565,1567,1568,1569,1571,1572,1573,1577,1578,1580,1599,1600,1602,1604,1607,1610,1613,1615,1616,1619,1620,1621,1625,1626,1628,1648,1650,1652,1655,1658,1661,1663,1664,1667,1668,1669,1673,1674,1676,1696,1698,1700,1703,1706,1709,1711,1712,1716,1717,1721,1722,1724,1744,1746,1748,1751,1754,1757,1760,1764,1765,1769,1770,1772,1792,1794,1796,1799,1802,1805,1808,1813,1817,1818,1820,1840,1844,1847,1850,1853,1856,1861,1865,1866,1868,1888,1892,1895,1898,1904,1909,1913,1914,1916,1936,1940,1943,1946,1957,1961,1962,1964,1984,1988,1991,1994,2009,2010,2012,2032,2036,2039,2042,2058,2060,2080,2087,2090,2106,2108,2128,2135,2138,2156,2176,2183,2204,2224,2252,2272]
private def repAt (i : Nat) : List WireLabel :=
  let a := coords[i]!
  rootLabels (rowBanks.toArray[a/48]!) (colBanks.toArray[a%48]!)
private def rep (j : Fin 1176) := repAt j.val
private def approveAt (j : Nat) := essentialCheck 127 8 (((repAt j).map (labelWire rw cw)).map (· &&& domain 127))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region0_8 : ∀ i, 0 ≤ i → i < 8 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 0 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region8_16 : ∀ i, 8 ≤ i → i < 16 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 8 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region16_24 : ∀ i, 16 ≤ i → i < 24 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 16 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region24_32 : ∀ i, 24 ≤ i → i < 32 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 24 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region32_40 : ∀ i, 32 ≤ i → i < 40 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 32 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region40_48 : ∀ i, 40 ≤ i → i < 48 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 40 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region48_56 : ∀ i, 48 ≤ i → i < 56 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 48 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region56_64 : ∀ i, 56 ≤ i → i < 64 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 56 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region64_72 : ∀ i, 64 ≤ i → i < 72 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 64 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region72_80 : ∀ i, 72 ≤ i → i < 80 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 72 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region80_88 : ∀ i, 80 ≤ i → i < 88 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 80 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region88_96 : ∀ i, 88 ≤ i → i < 96 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 88 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region96_104 : ∀ i, 96 ≤ i → i < 104 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 96 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region104_112 : ∀ i, 104 ≤ i → i < 112 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 104 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region112_120 : ∀ i, 112 ≤ i → i < 120 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 112 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region120_128 : ∀ i, 120 ≤ i → i < 128 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 120 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region128_136 : ∀ i, 128 ≤ i → i < 136 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 128 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region136_144 : ∀ i, 136 ≤ i → i < 144 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 136 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region144_152 : ∀ i, 144 ≤ i → i < 152 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 144 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region152_160 : ∀ i, 152 ≤ i → i < 160 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 152 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region160_168 : ∀ i, 160 ≤ i → i < 168 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 160 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region168_176 : ∀ i, 168 ≤ i → i < 176 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 168 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region176_184 : ∀ i, 176 ≤ i → i < 184 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 176 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region184_192 : ∀ i, 184 ≤ i → i < 192 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 184 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region192_200 : ∀ i, 192 ≤ i → i < 200 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 192 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region200_208 : ∀ i, 200 ≤ i → i < 208 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 200 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region208_216 : ∀ i, 208 ≤ i → i < 216 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 208 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region216_224 : ∀ i, 216 ≤ i → i < 224 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 216 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region224_232 : ∀ i, 224 ≤ i → i < 232 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 224 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region232_240 : ∀ i, 232 ≤ i → i < 240 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 232 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region240_248 : ∀ i, 240 ≤ i → i < 248 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 240 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region248_256 : ∀ i, 248 ≤ i → i < 256 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 248 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region256_264 : ∀ i, 256 ≤ i → i < 264 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 256 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region264_272 : ∀ i, 264 ≤ i → i < 272 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 264 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region272_280 : ∀ i, 272 ≤ i → i < 280 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 272 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region280_288 : ∀ i, 280 ≤ i → i < 288 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 280 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region288_296 : ∀ i, 288 ≤ i → i < 296 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 288 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region296_304 : ∀ i, 296 ≤ i → i < 304 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 296 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region304_312 : ∀ i, 304 ≤ i → i < 312 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 304 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region312_320 : ∀ i, 312 ≤ i → i < 320 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 312 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region320_328 : ∀ i, 320 ≤ i → i < 328 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 320 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region328_336 : ∀ i, 328 ≤ i → i < 336 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 328 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region336_344 : ∀ i, 336 ≤ i → i < 344 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 336 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region344_352 : ∀ i, 344 ≤ i → i < 352 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 344 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region352_360 : ∀ i, 352 ≤ i → i < 360 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 352 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region360_368 : ∀ i, 360 ≤ i → i < 368 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 360 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region368_376 : ∀ i, 368 ≤ i → i < 376 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 368 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region376_384 : ∀ i, 376 ≤ i → i < 384 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 376 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region384_392 : ∀ i, 384 ≤ i → i < 392 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 384 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region392_400 : ∀ i, 392 ≤ i → i < 400 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 392 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region400_408 : ∀ i, 400 ≤ i → i < 408 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 400 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region408_416 : ∀ i, 408 ≤ i → i < 416 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 408 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region416_424 : ∀ i, 416 ≤ i → i < 424 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 416 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region424_432 : ∀ i, 424 ≤ i → i < 432 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 424 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region432_440 : ∀ i, 432 ≤ i → i < 440 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 432 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region440_448 : ∀ i, 440 ≤ i → i < 448 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 440 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region448_456 : ∀ i, 448 ≤ i → i < 456 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 448 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region456_464 : ∀ i, 456 ≤ i → i < 464 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 456 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region464_472 : ∀ i, 464 ≤ i → i < 472 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 464 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region472_480 : ∀ i, 472 ≤ i → i < 480 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 472 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region480_488 : ∀ i, 480 ≤ i → i < 488 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 480 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region488_496 : ∀ i, 488 ≤ i → i < 496 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 488 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region496_504 : ∀ i, 496 ≤ i → i < 504 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 496 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region504_512 : ∀ i, 504 ≤ i → i < 512 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 504 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region512_520 : ∀ i, 512 ≤ i → i < 520 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 512 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region520_528 : ∀ i, 520 ≤ i → i < 528 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 520 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region528_536 : ∀ i, 528 ≤ i → i < 536 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 528 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region536_544 : ∀ i, 536 ≤ i → i < 544 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 536 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region544_552 : ∀ i, 544 ≤ i → i < 552 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 544 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region552_560 : ∀ i, 552 ≤ i → i < 560 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 552 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region560_568 : ∀ i, 560 ≤ i → i < 568 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 560 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region568_576 : ∀ i, 568 ≤ i → i < 576 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 568 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region576_584 : ∀ i, 576 ≤ i → i < 584 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 576 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region584_592 : ∀ i, 584 ≤ i → i < 592 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 584 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region592_600 : ∀ i, 592 ≤ i → i < 600 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 592 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region600_608 : ∀ i, 600 ≤ i → i < 608 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 600 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region608_616 : ∀ i, 608 ≤ i → i < 616 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 608 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region616_624 : ∀ i, 616 ≤ i → i < 624 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 616 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region624_632 : ∀ i, 624 ≤ i → i < 632 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 624 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region632_640 : ∀ i, 632 ≤ i → i < 640 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 632 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region640_648 : ∀ i, 640 ≤ i → i < 648 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 640 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region648_656 : ∀ i, 648 ≤ i → i < 656 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 648 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region656_664 : ∀ i, 656 ≤ i → i < 664 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 656 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region664_672 : ∀ i, 664 ≤ i → i < 672 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 664 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region672_680 : ∀ i, 672 ≤ i → i < 680 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 672 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region680_688 : ∀ i, 680 ≤ i → i < 688 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 680 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region688_696 : ∀ i, 688 ≤ i → i < 696 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 688 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region696_704 : ∀ i, 696 ≤ i → i < 704 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 696 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region704_712 : ∀ i, 704 ≤ i → i < 712 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 704 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region712_720 : ∀ i, 712 ≤ i → i < 720 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 712 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region720_728 : ∀ i, 720 ≤ i → i < 728 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 720 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region728_736 : ∀ i, 728 ≤ i → i < 736 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 728 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region736_744 : ∀ i, 736 ≤ i → i < 744 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 736 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region744_752 : ∀ i, 744 ≤ i → i < 752 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 744 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region752_760 : ∀ i, 752 ≤ i → i < 760 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 752 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region760_768 : ∀ i, 760 ≤ i → i < 768 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 760 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region768_776 : ∀ i, 768 ≤ i → i < 776 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 768 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region776_784 : ∀ i, 776 ≤ i → i < 784 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 776 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region784_792 : ∀ i, 784 ≤ i → i < 792 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 784 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region792_800 : ∀ i, 792 ≤ i → i < 800 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 792 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region800_808 : ∀ i, 800 ≤ i → i < 808 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 800 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region808_816 : ∀ i, 808 ≤ i → i < 816 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 808 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region816_824 : ∀ i, 816 ≤ i → i < 824 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 816 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region824_832 : ∀ i, 824 ≤ i → i < 832 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 824 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region832_840 : ∀ i, 832 ≤ i → i < 840 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 832 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region840_848 : ∀ i, 840 ≤ i → i < 848 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 840 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region848_856 : ∀ i, 848 ≤ i → i < 856 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 848 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region856_864 : ∀ i, 856 ≤ i → i < 864 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 856 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region864_872 : ∀ i, 864 ≤ i → i < 872 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 864 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region872_880 : ∀ i, 872 ≤ i → i < 880 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 872 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region880_888 : ∀ i, 880 ≤ i → i < 888 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 880 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region888_896 : ∀ i, 888 ≤ i → i < 896 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 888 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region896_904 : ∀ i, 896 ≤ i → i < 904 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 896 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region904_912 : ∀ i, 904 ≤ i → i < 912 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 904 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region912_920 : ∀ i, 912 ≤ i → i < 920 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 912 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region920_928 : ∀ i, 920 ≤ i → i < 928 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 920 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region928_936 : ∀ i, 928 ≤ i → i < 936 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 928 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region936_944 : ∀ i, 936 ≤ i → i < 944 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 936 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region944_952 : ∀ i, 944 ≤ i → i < 952 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 944 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region952_960 : ∀ i, 952 ≤ i → i < 960 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 952 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region960_968 : ∀ i, 960 ≤ i → i < 968 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 960 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region968_976 : ∀ i, 968 ≤ i → i < 976 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 968 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region976_984 : ∀ i, 976 ≤ i → i < 984 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 976 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region984_992 : ∀ i, 984 ≤ i → i < 992 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 984 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region992_1000 : ∀ i, 992 ≤ i → i < 1000 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 992 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1000_1008 : ∀ i, 1000 ≤ i → i < 1008 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1000 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1008_1016 : ∀ i, 1008 ≤ i → i < 1016 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1008 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1016_1024 : ∀ i, 1016 ≤ i → i < 1024 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1016 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1024_1032 : ∀ i, 1024 ≤ i → i < 1032 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1024 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1032_1040 : ∀ i, 1032 ≤ i → i < 1040 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1032 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1040_1048 : ∀ i, 1040 ≤ i → i < 1048 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1040 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1048_1056 : ∀ i, 1048 ≤ i → i < 1056 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1048 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1056_1064 : ∀ i, 1056 ≤ i → i < 1064 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1056 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1064_1072 : ∀ i, 1064 ≤ i → i < 1072 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1064 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1072_1080 : ∀ i, 1072 ≤ i → i < 1080 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1072 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1080_1088 : ∀ i, 1080 ≤ i → i < 1088 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1080 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1088_1096 : ∀ i, 1088 ≤ i → i < 1096 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1088 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1096_1104 : ∀ i, 1096 ≤ i → i < 1104 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1096 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1104_1112 : ∀ i, 1104 ≤ i → i < 1112 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1104 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1112_1120 : ∀ i, 1112 ≤ i → i < 1120 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1112 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1120_1128 : ∀ i, 1120 ≤ i → i < 1128 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1120 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1128_1136 : ∀ i, 1128 ≤ i → i < 1136 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1128 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1136_1144 : ∀ i, 1136 ≤ i → i < 1144 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1136 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1144_1152 : ∀ i, 1144 ≤ i → i < 1152 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1144 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1152_1160 : ∀ i, 1152 ≤ i → i < 1160 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1152 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1160_1168 : ∀ i, 1160 ≤ i → i < 1168 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1160 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem region1168_1176 : ∀ i, 1168 ≤ i → i < 1176 → approveAt i = true := span_ok (by decide +kernel : span approveAt 8 1168 = true)
private theorem region0_16 : ∀ i, 0 ≤ i → i < 16 → approveAt i = true := range_split region0_8 region8_16
private theorem region16_32 : ∀ i, 16 ≤ i → i < 32 → approveAt i = true := range_split region16_24 region24_32
private theorem region32_48 : ∀ i, 32 ≤ i → i < 48 → approveAt i = true := range_split region32_40 region40_48
private theorem region48_64 : ∀ i, 48 ≤ i → i < 64 → approveAt i = true := range_split region48_56 region56_64
private theorem region64_80 : ∀ i, 64 ≤ i → i < 80 → approveAt i = true := range_split region64_72 region72_80
private theorem region80_96 : ∀ i, 80 ≤ i → i < 96 → approveAt i = true := range_split region80_88 region88_96
private theorem region96_112 : ∀ i, 96 ≤ i → i < 112 → approveAt i = true := range_split region96_104 region104_112
private theorem region112_128 : ∀ i, 112 ≤ i → i < 128 → approveAt i = true := range_split region112_120 region120_128
private theorem region128_144 : ∀ i, 128 ≤ i → i < 144 → approveAt i = true := range_split region128_136 region136_144
private theorem region144_160 : ∀ i, 144 ≤ i → i < 160 → approveAt i = true := range_split region144_152 region152_160
private theorem region160_176 : ∀ i, 160 ≤ i → i < 176 → approveAt i = true := range_split region160_168 region168_176
private theorem region176_192 : ∀ i, 176 ≤ i → i < 192 → approveAt i = true := range_split region176_184 region184_192
private theorem region192_208 : ∀ i, 192 ≤ i → i < 208 → approveAt i = true := range_split region192_200 region200_208
private theorem region208_224 : ∀ i, 208 ≤ i → i < 224 → approveAt i = true := range_split region208_216 region216_224
private theorem region224_240 : ∀ i, 224 ≤ i → i < 240 → approveAt i = true := range_split region224_232 region232_240
private theorem region240_256 : ∀ i, 240 ≤ i → i < 256 → approveAt i = true := range_split region240_248 region248_256
private theorem region256_272 : ∀ i, 256 ≤ i → i < 272 → approveAt i = true := range_split region256_264 region264_272
private theorem region272_288 : ∀ i, 272 ≤ i → i < 288 → approveAt i = true := range_split region272_280 region280_288
private theorem region288_304 : ∀ i, 288 ≤ i → i < 304 → approveAt i = true := range_split region288_296 region296_304
private theorem region304_320 : ∀ i, 304 ≤ i → i < 320 → approveAt i = true := range_split region304_312 region312_320
private theorem region320_336 : ∀ i, 320 ≤ i → i < 336 → approveAt i = true := range_split region320_328 region328_336
private theorem region336_352 : ∀ i, 336 ≤ i → i < 352 → approveAt i = true := range_split region336_344 region344_352
private theorem region352_368 : ∀ i, 352 ≤ i → i < 368 → approveAt i = true := range_split region352_360 region360_368
private theorem region368_384 : ∀ i, 368 ≤ i → i < 384 → approveAt i = true := range_split region368_376 region376_384
private theorem region384_400 : ∀ i, 384 ≤ i → i < 400 → approveAt i = true := range_split region384_392 region392_400
private theorem region400_416 : ∀ i, 400 ≤ i → i < 416 → approveAt i = true := range_split region400_408 region408_416
private theorem region416_432 : ∀ i, 416 ≤ i → i < 432 → approveAt i = true := range_split region416_424 region424_432
private theorem region432_448 : ∀ i, 432 ≤ i → i < 448 → approveAt i = true := range_split region432_440 region440_448
private theorem region448_464 : ∀ i, 448 ≤ i → i < 464 → approveAt i = true := range_split region448_456 region456_464
private theorem region464_480 : ∀ i, 464 ≤ i → i < 480 → approveAt i = true := range_split region464_472 region472_480
private theorem region480_496 : ∀ i, 480 ≤ i → i < 496 → approveAt i = true := range_split region480_488 region488_496
private theorem region496_512 : ∀ i, 496 ≤ i → i < 512 → approveAt i = true := range_split region496_504 region504_512
private theorem region512_528 : ∀ i, 512 ≤ i → i < 528 → approveAt i = true := range_split region512_520 region520_528
private theorem region528_544 : ∀ i, 528 ≤ i → i < 544 → approveAt i = true := range_split region528_536 region536_544
private theorem region544_560 : ∀ i, 544 ≤ i → i < 560 → approveAt i = true := range_split region544_552 region552_560
private theorem region560_576 : ∀ i, 560 ≤ i → i < 576 → approveAt i = true := range_split region560_568 region568_576
private theorem region576_592 : ∀ i, 576 ≤ i → i < 592 → approveAt i = true := range_split region576_584 region584_592
private theorem region592_608 : ∀ i, 592 ≤ i → i < 608 → approveAt i = true := range_split region592_600 region600_608
private theorem region608_624 : ∀ i, 608 ≤ i → i < 624 → approveAt i = true := range_split region608_616 region616_624
private theorem region624_640 : ∀ i, 624 ≤ i → i < 640 → approveAt i = true := range_split region624_632 region632_640
private theorem region640_656 : ∀ i, 640 ≤ i → i < 656 → approveAt i = true := range_split region640_648 region648_656
private theorem region656_672 : ∀ i, 656 ≤ i → i < 672 → approveAt i = true := range_split region656_664 region664_672
private theorem region672_688 : ∀ i, 672 ≤ i → i < 688 → approveAt i = true := range_split region672_680 region680_688
private theorem region688_704 : ∀ i, 688 ≤ i → i < 704 → approveAt i = true := range_split region688_696 region696_704
private theorem region704_720 : ∀ i, 704 ≤ i → i < 720 → approveAt i = true := range_split region704_712 region712_720
private theorem region720_736 : ∀ i, 720 ≤ i → i < 736 → approveAt i = true := range_split region720_728 region728_736
private theorem region736_752 : ∀ i, 736 ≤ i → i < 752 → approveAt i = true := range_split region736_744 region744_752
private theorem region752_768 : ∀ i, 752 ≤ i → i < 768 → approveAt i = true := range_split region752_760 region760_768
private theorem region768_784 : ∀ i, 768 ≤ i → i < 784 → approveAt i = true := range_split region768_776 region776_784
private theorem region784_800 : ∀ i, 784 ≤ i → i < 800 → approveAt i = true := range_split region784_792 region792_800
private theorem region800_816 : ∀ i, 800 ≤ i → i < 816 → approveAt i = true := range_split region800_808 region808_816
private theorem region816_832 : ∀ i, 816 ≤ i → i < 832 → approveAt i = true := range_split region816_824 region824_832
private theorem region832_848 : ∀ i, 832 ≤ i → i < 848 → approveAt i = true := range_split region832_840 region840_848
private theorem region848_864 : ∀ i, 848 ≤ i → i < 864 → approveAt i = true := range_split region848_856 region856_864
private theorem region864_880 : ∀ i, 864 ≤ i → i < 880 → approveAt i = true := range_split region864_872 region872_880
private theorem region880_896 : ∀ i, 880 ≤ i → i < 896 → approveAt i = true := range_split region880_888 region888_896
private theorem region896_912 : ∀ i, 896 ≤ i → i < 912 → approveAt i = true := range_split region896_904 region904_912
private theorem region912_928 : ∀ i, 912 ≤ i → i < 928 → approveAt i = true := range_split region912_920 region920_928
private theorem region928_944 : ∀ i, 928 ≤ i → i < 944 → approveAt i = true := range_split region928_936 region936_944
private theorem region944_960 : ∀ i, 944 ≤ i → i < 960 → approveAt i = true := range_split region944_952 region952_960
private theorem region960_976 : ∀ i, 960 ≤ i → i < 976 → approveAt i = true := range_split region960_968 region968_976
private theorem region976_992 : ∀ i, 976 ≤ i → i < 992 → approveAt i = true := range_split region976_984 region984_992
private theorem region992_1008 : ∀ i, 992 ≤ i → i < 1008 → approveAt i = true := range_split region992_1000 region1000_1008
private theorem region1008_1024 : ∀ i, 1008 ≤ i → i < 1024 → approveAt i = true := range_split region1008_1016 region1016_1024
private theorem region1024_1040 : ∀ i, 1024 ≤ i → i < 1040 → approveAt i = true := range_split region1024_1032 region1032_1040
private theorem region1040_1056 : ∀ i, 1040 ≤ i → i < 1056 → approveAt i = true := range_split region1040_1048 region1048_1056
private theorem region1056_1072 : ∀ i, 1056 ≤ i → i < 1072 → approveAt i = true := range_split region1056_1064 region1064_1072
private theorem region1072_1088 : ∀ i, 1072 ≤ i → i < 1088 → approveAt i = true := range_split region1072_1080 region1080_1088
private theorem region1088_1104 : ∀ i, 1088 ≤ i → i < 1104 → approveAt i = true := range_split region1088_1096 region1096_1104
private theorem region1104_1120 : ∀ i, 1104 ≤ i → i < 1120 → approveAt i = true := range_split region1104_1112 region1112_1120
private theorem region1120_1136 : ∀ i, 1120 ≤ i → i < 1136 → approveAt i = true := range_split region1120_1128 region1128_1136
private theorem region1136_1152 : ∀ i, 1136 ≤ i → i < 1152 → approveAt i = true := range_split region1136_1144 region1144_1152
private theorem region1152_1168 : ∀ i, 1152 ≤ i → i < 1168 → approveAt i = true := range_split region1152_1160 region1160_1168
private theorem region0_32 : ∀ i, 0 ≤ i → i < 32 → approveAt i = true := range_split region0_16 region16_32
private theorem region32_64 : ∀ i, 32 ≤ i → i < 64 → approveAt i = true := range_split region32_48 region48_64
private theorem region64_96 : ∀ i, 64 ≤ i → i < 96 → approveAt i = true := range_split region64_80 region80_96
private theorem region96_128 : ∀ i, 96 ≤ i → i < 128 → approveAt i = true := range_split region96_112 region112_128
private theorem region128_160 : ∀ i, 128 ≤ i → i < 160 → approveAt i = true := range_split region128_144 region144_160
private theorem region160_192 : ∀ i, 160 ≤ i → i < 192 → approveAt i = true := range_split region160_176 region176_192
private theorem region192_224 : ∀ i, 192 ≤ i → i < 224 → approveAt i = true := range_split region192_208 region208_224
private theorem region224_256 : ∀ i, 224 ≤ i → i < 256 → approveAt i = true := range_split region224_240 region240_256
private theorem region256_288 : ∀ i, 256 ≤ i → i < 288 → approveAt i = true := range_split region256_272 region272_288
private theorem region288_320 : ∀ i, 288 ≤ i → i < 320 → approveAt i = true := range_split region288_304 region304_320
private theorem region320_352 : ∀ i, 320 ≤ i → i < 352 → approveAt i = true := range_split region320_336 region336_352
private theorem region352_384 : ∀ i, 352 ≤ i → i < 384 → approveAt i = true := range_split region352_368 region368_384
private theorem region384_416 : ∀ i, 384 ≤ i → i < 416 → approveAt i = true := range_split region384_400 region400_416
private theorem region416_448 : ∀ i, 416 ≤ i → i < 448 → approveAt i = true := range_split region416_432 region432_448
private theorem region448_480 : ∀ i, 448 ≤ i → i < 480 → approveAt i = true := range_split region448_464 region464_480
private theorem region480_512 : ∀ i, 480 ≤ i → i < 512 → approveAt i = true := range_split region480_496 region496_512
private theorem region512_544 : ∀ i, 512 ≤ i → i < 544 → approveAt i = true := range_split region512_528 region528_544
private theorem region544_576 : ∀ i, 544 ≤ i → i < 576 → approveAt i = true := range_split region544_560 region560_576
private theorem region576_608 : ∀ i, 576 ≤ i → i < 608 → approveAt i = true := range_split region576_592 region592_608
private theorem region608_640 : ∀ i, 608 ≤ i → i < 640 → approveAt i = true := range_split region608_624 region624_640
private theorem region640_672 : ∀ i, 640 ≤ i → i < 672 → approveAt i = true := range_split region640_656 region656_672
private theorem region672_704 : ∀ i, 672 ≤ i → i < 704 → approveAt i = true := range_split region672_688 region688_704
private theorem region704_736 : ∀ i, 704 ≤ i → i < 736 → approveAt i = true := range_split region704_720 region720_736
private theorem region736_768 : ∀ i, 736 ≤ i → i < 768 → approveAt i = true := range_split region736_752 region752_768
private theorem region768_800 : ∀ i, 768 ≤ i → i < 800 → approveAt i = true := range_split region768_784 region784_800
private theorem region800_832 : ∀ i, 800 ≤ i → i < 832 → approveAt i = true := range_split region800_816 region816_832
private theorem region832_864 : ∀ i, 832 ≤ i → i < 864 → approveAt i = true := range_split region832_848 region848_864
private theorem region864_896 : ∀ i, 864 ≤ i → i < 896 → approveAt i = true := range_split region864_880 region880_896
private theorem region896_928 : ∀ i, 896 ≤ i → i < 928 → approveAt i = true := range_split region896_912 region912_928
private theorem region928_960 : ∀ i, 928 ≤ i → i < 960 → approveAt i = true := range_split region928_944 region944_960
private theorem region960_992 : ∀ i, 960 ≤ i → i < 992 → approveAt i = true := range_split region960_976 region976_992
private theorem region992_1024 : ∀ i, 992 ≤ i → i < 1024 → approveAt i = true := range_split region992_1008 region1008_1024
private theorem region1024_1056 : ∀ i, 1024 ≤ i → i < 1056 → approveAt i = true := range_split region1024_1040 region1040_1056
private theorem region1056_1088 : ∀ i, 1056 ≤ i → i < 1088 → approveAt i = true := range_split region1056_1072 region1072_1088
private theorem region1088_1120 : ∀ i, 1088 ≤ i → i < 1120 → approveAt i = true := range_split region1088_1104 region1104_1120
private theorem region1120_1152 : ∀ i, 1120 ≤ i → i < 1152 → approveAt i = true := range_split region1120_1136 region1136_1152
private theorem region1152_1176 : ∀ i, 1152 ≤ i → i < 1176 → approveAt i = true := range_split region1152_1168 region1168_1176
private theorem region0_64 : ∀ i, 0 ≤ i → i < 64 → approveAt i = true := range_split region0_32 region32_64
private theorem region64_128 : ∀ i, 64 ≤ i → i < 128 → approveAt i = true := range_split region64_96 region96_128
private theorem region128_192 : ∀ i, 128 ≤ i → i < 192 → approveAt i = true := range_split region128_160 region160_192
private theorem region192_256 : ∀ i, 192 ≤ i → i < 256 → approveAt i = true := range_split region192_224 region224_256
private theorem region256_320 : ∀ i, 256 ≤ i → i < 320 → approveAt i = true := range_split region256_288 region288_320
private theorem region320_384 : ∀ i, 320 ≤ i → i < 384 → approveAt i = true := range_split region320_352 region352_384
private theorem region384_448 : ∀ i, 384 ≤ i → i < 448 → approveAt i = true := range_split region384_416 region416_448
private theorem region448_512 : ∀ i, 448 ≤ i → i < 512 → approveAt i = true := range_split region448_480 region480_512
private theorem region512_576 : ∀ i, 512 ≤ i → i < 576 → approveAt i = true := range_split region512_544 region544_576
private theorem region576_640 : ∀ i, 576 ≤ i → i < 640 → approveAt i = true := range_split region576_608 region608_640
private theorem region640_704 : ∀ i, 640 ≤ i → i < 704 → approveAt i = true := range_split region640_672 region672_704
private theorem region704_768 : ∀ i, 704 ≤ i → i < 768 → approveAt i = true := range_split region704_736 region736_768
private theorem region768_832 : ∀ i, 768 ≤ i → i < 832 → approveAt i = true := range_split region768_800 region800_832
private theorem region832_896 : ∀ i, 832 ≤ i → i < 896 → approveAt i = true := range_split region832_864 region864_896
private theorem region896_960 : ∀ i, 896 ≤ i → i < 960 → approveAt i = true := range_split region896_928 region928_960
private theorem region960_1024 : ∀ i, 960 ≤ i → i < 1024 → approveAt i = true := range_split region960_992 region992_1024
private theorem region1024_1088 : ∀ i, 1024 ≤ i → i < 1088 → approveAt i = true := range_split region1024_1056 region1056_1088
private theorem region1088_1152 : ∀ i, 1088 ≤ i → i < 1152 → approveAt i = true := range_split region1088_1120 region1120_1152
private theorem region0_128 : ∀ i, 0 ≤ i → i < 128 → approveAt i = true := range_split region0_64 region64_128
private theorem region128_256 : ∀ i, 128 ≤ i → i < 256 → approveAt i = true := range_split region128_192 region192_256
private theorem region256_384 : ∀ i, 256 ≤ i → i < 384 → approveAt i = true := range_split region256_320 region320_384
private theorem region384_512 : ∀ i, 384 ≤ i → i < 512 → approveAt i = true := range_split region384_448 region448_512
private theorem region512_640 : ∀ i, 512 ≤ i → i < 640 → approveAt i = true := range_split region512_576 region576_640
private theorem region640_768 : ∀ i, 640 ≤ i → i < 768 → approveAt i = true := range_split region640_704 region704_768
private theorem region768_896 : ∀ i, 768 ≤ i → i < 896 → approveAt i = true := range_split region768_832 region832_896
private theorem region896_1024 : ∀ i, 896 ≤ i → i < 1024 → approveAt i = true := range_split region896_960 region960_1024
private theorem region1024_1152 : ∀ i, 1024 ≤ i → i < 1152 → approveAt i = true := range_split region1024_1088 region1088_1152
private theorem region0_256 : ∀ i, 0 ≤ i → i < 256 → approveAt i = true := range_split region0_128 region128_256
private theorem region256_512 : ∀ i, 256 ≤ i → i < 512 → approveAt i = true := range_split region256_384 region384_512
private theorem region512_768 : ∀ i, 512 ≤ i → i < 768 → approveAt i = true := range_split region512_640 region640_768
private theorem region768_1024 : ∀ i, 768 ≤ i → i < 1024 → approveAt i = true := range_split region768_896 region896_1024
private theorem region1024_1176 : ∀ i, 1024 ≤ i → i < 1176 → approveAt i = true := range_split region1024_1152 region1152_1176
private theorem region0_512 : ∀ i, 0 ≤ i → i < 512 → approveAt i = true := range_split region0_256 region256_512
private theorem region512_1024 : ∀ i, 512 ≤ i → i < 1024 → approveAt i = true := range_split region512_768 region768_1024
private theorem region0_1024 : ∀ i, 0 ≤ i → i < 1024 → approveAt i = true := range_split region0_512 region512_1024
private theorem region0_1176 : ∀ i, 0 ≤ i → i < 1176 → approveAt i = true := range_split region0_1024 region1024_1176
private theorem approved : ∀ j : Fin 1176, essentialCheck 127 8 (((rep j).map (labelWire rw cw)).map (· &&& domain 127)) = true := fun j => region0_1176 _ (Nat.zero_le _) j.isLt
private def mappedOK (r c : List M) (v : Nat) := (rootLabels r c).all (fun t => (rep (Fin.ofNat 1176 (v/2))).contains (labelMove (Fin.ofNat 2 v) t))
private def map0 : List Nat := [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK0 : zipOK (mappedOK [2,5,20,24]) colBanks map0 = true := by decide +kernel
private def map1 : List Nat := [3,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,186,188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK1 : zipOK (mappedOK [2,5,22,24]) colBanks map1 = true := by decide +kernel
private def map2 : List Nat := [19,113,190,192,194,196,198,200,202,204,206,208,210,212,214,216,218,220,222,224,226,228,230,232,234,236,238,240,242,244,246,248,250,252,254,256,258,260,262,264,266,268,270,272,274,276,278,280]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK2 : zipOK (mappedOK [3,5,22,24]) colBanks map2 = true := by decide +kernel
private def map3 : List Nat := [11,105,282,284,286,288,290,292,294,197,296,298,300,302,304,306,308,310,312,314,316,318,320,322,324,326,328,330,332,334,336,338,340,342,344,346,348,350,352,354,356,358,360,362,364,366,368,370]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK3 : zipOK (mappedOK [3,6,21,24]) colBanks map3 = true := by decide +kernel
private def map4 : List Nat := [69,163,372,374,376,345,378,380,382,255,384,386,388,390,392,394,396,398,400,402,404,406,408,410,412,414,416,418,420,422,424,426,428,430,432,434,436,438,440,442,444,446,448,450,452,454,456,458]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK4 : zipOK (mappedOK [3,12,21,26]) colBanks map4 = true := by decide +kernel
private def map5 : List Nat := [91,185,460,462,464,367,466,468,470,277,472,474,476,478,480,482,484,486,488,490,492,494,496,498,500,502,504,506,508,510,512,514,516,518,455,520,522,524,526,528,530,532,534,536,538,540,542,544]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK5 : zipOK (mappedOK [3,12,22,25]) colBanks map5 = true := by decide +kernel
private def map6 : List Nat := [61,155,546,548,550,337,552,554,556,247,558,560,562,564,566,568,570,572,574,576,578,580,582,584,586,588,590,592,594,596,598,600,602,604,425,606,608,610,612,614,616,618,620,622,624,513,626,628]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK6 : zipOK (mappedOK [3,13,20,26]) colBanks map6 = true := by decide +kernel
private def map7 : List Nat := [21,115,630,632,634,297,636,638,640,207,642,644,646,648,650,652,654,656,658,660,662,664,666,668,670,672,674,676,678,680,559,682,684,686,385,688,690,692,694,696,698,700,702,704,706,473,708,710]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK7 : zipOK (mappedOK [3,13,22,24]) colBanks map7 = true := by decide +kernel
private def map8 : List Nat := [87,181,712,714,716,363,718,720,722,273,705,724,726,728,730,732,734,736,738,740,742,744,746,748,750,752,754,756,758,760,623,762,764,766,451,768,770,772,774,776,778,780,782,784,786,537,788,790]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK8 : zipOK (mappedOK [3,14,20,25]) colBanks map8 = true := by decide +kernel
private def map9 : List Nat := [25,119,792,794,796,301,798,800,802,211,647,804,806,808,810,812,814,816,818,820,822,824,826,828,830,832,834,836,838,840,563,842,844,846,389,848,850,852,854,856,858,860,862,727,864,477,866,868]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK9 : zipOK (mappedOK [3,14,21,24]) colBanks map9 = true := by decide +kernel
private def map10 : List Nat := [5,99,870,872,874,283,876,878,880,191,631,882,793,884,886,888,890,892,894,896,898,900,902,904,906,908,910,912,914,916,547,918,920,922,373,924,926,928,930,932,934,936,938,713,940,461,942,944]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK10 : zipOK (mappedOK [5,6,18,24]) colBanks map10 = true := by decide +kernel
private def map11 : List Nat := [13,107,877,946,948,291,950,952,954,199,637,956,799,958,960,962,964,966,968,970,972,974,976,978,980,982,984,986,988,990,553,992,994,996,379,998,1000,1002,1004,1006,1008,1010,1012,719,1014,467,1016,1018]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK11 : zipOK (mappedOK [5,6,19,24]) colBanks map11 = true := by decide +kernel
private def map12 : List Nat := [29,123,887,1020,1022,305,961,1024,1026,215,651,1028,811,1030,1032,1034,1036,1038,1040,1042,1044,1046,1048,1050,1052,1054,1056,1058,1060,1062,567,1064,1066,1068,393,1070,1072,1074,1076,1078,1080,1082,1084,731,1086,481,1088,1090]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK12 : zipOK (mappedOK [5,10,18,28]) colBanks map12 = true := by decide +kernel
private def map13 : List Nat := [51,145,909,1092,1094,327,983,1096,1098,237,673,1100,833,1102,1055,1104,1106,1108,1110,1112,1114,1116,1118,1120,1122,1124,1126,1128,1130,1132,589,1134,1136,1138,415,1140,1142,1144,1146,1148,1150,1152,1154,753,1156,503,1158,1160]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK13 : zipOK (mappedOK [5,10,19,28]) colBanks map13 = true := by decide +kernel
private def map14 : List Nat := [9,103,875,1162,1164,287,949,1166,1168,195,635,1170,797,1172,1023,1174,1176,1178,1180,1182,1184,1186,1188,1190,1192,1095,1194,1196,1198,1200,551,1202,1204,1206,377,1208,1210,1212,1214,1216,1218,1220,1222,717,1224,465,1226,1228]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK14 : zipOK (mappedOK [5,10,22,24]) colBanks map14 = true := by decide +kernel
private def map15 : List Nat := [55,149,913,1230,1197,331,987,1232,1234,241,677,1236,837,1238,1059,1240,1242,1244,1246,1248,1250,1252,1254,1256,1258,1129,1260,1262,1264,1266,593,1268,1270,1272,419,1274,1276,1278,1280,1282,1284,1286,1288,757,1290,507,1292,1294]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK15 : zipOK (mappedOK [5,10,22,25]) colBanks map15 = true := by decide +kernel
private def map16 : List Nat := [39,133,897,1296,1183,315,971,1298,1300,225,661,1302,821,1304,1043,1306,1308,1310,1312,1314,1316,1318,1320,1322,1324,1113,1326,1249,1328,1330,577,1332,1334,1336,403,1338,1340,1342,1344,1346,1348,1350,1352,741,1354,491,1356,1358]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK16 : zipOK (mappedOK [5,11,18,28]) colBanks map16 = true := by decide +kernel
private def map17 : List Nat := [23,117,883,1360,1171,299,957,1362,1364,209,645,1366,805,1368,1029,1370,1372,1374,1376,1303,1378,1380,1382,1384,1386,1101,1388,1237,1390,1392,561,1394,1396,1398,387,1400,1402,1404,1406,1408,1410,1412,1414,725,1416,475,1418,1420]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK17 : zipOK (mappedOK [5,11,22,24]) colBanks map17 = true := by decide +kernel
private def map18 : List Nat := [7,101,873,1422,1163,285,947,1424,1426,193,633,1361,795,1428,1021,1430,1432,1434,1436,1297,1438,1440,1442,1444,1446,1093,1448,1231,1450,1452,549,1454,1456,1458,375,1460,1462,1464,1466,1468,1470,1472,1474,715,1476,463,1478,1480]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK18 : zipOK (mappedOK [5,14,18,24]) colBanks map18 = true := by decide +kernel
private def map19 : List Nat := [43,137,901,1441,1187,319,975,1482,1484,229,665,1381,825,1486,1047,1488,1490,1492,1494,1319,1496,1498,1500,1502,1504,1117,1506,1253,1508,1510,581,1512,1514,1516,407,1518,1520,1522,1524,1526,1528,1530,1532,745,1534,495,1536,1538]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK19 : zipOK (mappedOK [5,14,18,25]) colBanks map19 = true := by decide +kernel
private def map20 : List Nat := [27,121,885,1429,1173,303,959,1540,1542,213,649,1369,809,1544,1031,1546,1548,1550,1552,1305,1554,1487,1556,1558,1560,1103,1562,1239,1564,1566,565,1568,1570,1572,391,1574,1576,1578,1580,1582,1584,1586,1588,729,1590,479,1592,1594]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK20 : zipOK (mappedOK [5,14,19,24]) colBanks map20 = true := by decide +kernel
private def map21 : List Nat := [95,189,945,1481,1229,371,1019,1596,1598,281,711,1421,869,1595,1091,1600,1602,1604,1606,1359,1608,1539,1610,1612,1614,1161,1616,1295,1618,1620,629,1622,1624,1626,459,1628,1630,1632,1634,1636,1638,1640,1642,791,1644,545,1646,1648]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK21 : zipOK (mappedOK [6,9,19,28]) colBanks map21 = true := by decide +kernel
private def map22 : List Nat := [79,173,933,1469,1217,355,1007,1650,1652,265,697,1409,857,1583,1079,1654,1656,1658,1660,1347,1662,1527,1664,1666,1668,1149,1670,1283,1672,1674,615,1676,1678,1680,443,1682,1684,1686,1688,1690,1692,1694,1696,777,1698,529,1700,1637]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK22 : zipOK (mappedOK [6,9,21,26]) colBanks map22 = true := by decide +kernel
private def map23 : List Nat := [93,187,943,1479,1227,369,1017,1702,1704,279,709,1419,867,1593,1089,1706,1708,1710,1712,1357,1714,1537,1716,1718,1720,1159,1722,1293,1724,1726,627,1728,1730,1732,457,1734,1736,1738,1740,1701,1742,1744,1746,789,1748,543,1750,1647]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK23 : zipOK (mappedOK [6,11,17,28]) colBanks map23 = true := by decide +kernel
private def map24 : List Nat := [17,111,881,1427,1169,295,955,1752,1754,203,641,1365,803,1543,1027,1756,1758,1760,1762,1301,1764,1485,1766,1768,1770,1099,1772,1235,1774,1776,557,1778,1780,1782,383,1784,1786,1788,1790,1653,1792,1794,1796,723,1798,471,1705,1599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK24 : zipOK (mappedOK [6,11,21,24]) colBanks map24 = true := by decide +kernel
private def map25 : List Nat := [77,171,931,1467,1215,353,1005,1800,1791,263,695,1407,855,1581,1077,1802,1804,1806,1808,1345,1810,1525,1812,1814,1816,1147,1818,1281,1820,1822,613,1824,1826,1828,441,1830,1832,1834,1836,1689,1838,1840,1842,775,1844,527,1741,1635]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK25 : zipOK (mappedOK [6,13,17,26]) colBanks map25 = true := by decide +kernel
private def map26 : List Nat := [15,109,879,1425,1167,293,953,1846,1753,201,639,1363,801,1541,1025,1848,1850,1852,1854,1299,1856,1483,1858,1860,1862,1097,1864,1233,1866,1868,555,1870,1872,1874,381,1876,1878,1880,1801,1651,1882,1884,1886,721,1888,469,1703,1597]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK26 : zipOK (mappedOK [6,13,19,24]) colBanks map26 = true := by decide +kernel
private def map27 : List Nat := [81,175,935,1471,1219,357,1009,1883,1793,267,699,1411,859,1585,1081,1890,1892,1894,1896,1349,1898,1529,1900,1902,1904,1151,1906,1285,1908,1910,617,1912,1914,1916,445,1918,1920,1922,1839,1693,1924,1926,1928,779,1930,531,1743,1639]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK27 : zipOK (mappedOK [6,13,21,26]) colBanks map27 = true := by decide +kernel
private def map28 : List Nat := [35,129,893,1435,1179,311,967,1853,1761,221,657,1375,817,1551,1039,1932,1934,1936,1938,1311,1940,1493,1942,1944,1946,1109,1948,1245,1950,1952,573,1954,1956,1958,399,1960,1962,1964,1807,1659,1895,1966,1968,737,1970,487,1711,1605]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK28 : zipOK (mappedOK [7,9,18,28]) colBanks map28 = true := by decide +kernel
private def map29 : List Nat := [57,151,915,1451,1199,333,989,1867,1775,243,679,1391,839,1565,1061,1972,1974,1951,1976,1329,1978,1509,1980,1982,1984,1131,1986,1265,1988,1990,595,1992,1994,1996,421,1998,2000,2002,1821,1673,1909,2004,2006,759,2008,509,1725,1619]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK29 : zipOK (mappedOK [7,9,20,26]) colBanks map29 = true := by decide +kernel
private def map30 : List Nat := [49,143,907,1447,1193,325,981,1863,1771,235,671,1387,831,1561,1053,2010,2012,1947,2014,1325,2016,1505,2018,2020,2022,1123,2024,1259,1985,2026,587,2028,2030,2032,413,2034,2036,2038,1817,1669,1905,2040,2042,751,2044,501,1721,1615]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK30 : zipOK (mappedOK [7,10,17,28]) colBanks map30 = true := by decide +kernel
private def map31 : List Nat := [45,139,903,1443,1189,321,977,1859,1767,231,667,1383,827,1557,1049,2046,2048,1943,2050,1321,2052,1501,2054,2056,2019,1119,2058,1255,1981,2060,583,2062,2064,2066,409,2068,2070,2072,1813,1665,1901,2074,2076,747,2078,497,1717,1611]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK31 : zipOK (mappedOK [7,10,20,25]) colBanks map31 = true := by decide +kernel
private def map32 : List Nat := [67,161,923,1459,1207,343,997,1875,1783,253,687,1399,847,1573,1069,2080,2082,1959,2084,1337,2086,1517,2067,2088,2033,1139,2090,1273,1997,2092,605,2094,2096,2098,431,2100,2102,2104,1829,1681,1917,2106,2108,767,2110,519,1733,1627]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK32 : zipOK (mappedOK [7,12,17,26]) colBanks map32 = true := by decide +kernel
private def map33 : List Nat := [31,125,889,1431,1175,307,963,1849,1757,217,653,1371,813,1547,1035,2112,2114,1933,2116,1307,2118,1489,2047,2120,2011,1105,2122,1241,1973,2124,569,2126,2128,2081,395,2130,2132,2134,1803,1655,1891,2136,2138,733,2140,483,1707,1601]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK33 : zipOK (mappedOK [7,12,18,25]) colBanks map33 = true := by decide +kernel
private def map34 : List Nat := [71,165,925,1461,1209,347,999,1877,1785,257,689,1401,849,1575,1071,2131,2142,1961,2144,1339,2146,1519,2069,2148,2035,1141,2150,1275,1999,2152,607,2154,2156,2101,435,2158,2160,2162,1831,1683,1919,2164,2166,769,2168,521,1735,1629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK34 : zipOK (mappedOK [7,12,21,26]) colBanks map34 = true := by decide +kernel
private def map35 : List Nat := [63,157,919,1455,1203,339,993,1871,1779,249,683,1395,843,1569,1065,2127,2170,1955,2172,1333,2174,1513,2063,2176,2029,1135,2178,1269,1993,2180,601,2182,2184,2095,427,2155,2186,2188,1825,1677,1913,2190,2192,763,2194,515,1729,1623]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK35 : zipOK (mappedOK [7,13,20,26]) colBanks map35 = true := by decide +kernel
private def map36 : List Nat := [73,167,927,1463,1211,349,1001,1879,1787,259,691,1403,851,1577,1073,2133,2196,1963,2198,1341,2200,1521,2071,2202,2037,1143,2204,1277,2001,2206,609,2187,2208,2103,437,2161,2210,2212,1833,1685,1921,2214,2216,771,2218,523,1737,1631]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK36 : zipOK (mappedOK [7,17,26,28]) colBanks map36 = true := by decide +kernel
private def map37 : List Nat := [37,131,895,1437,1181,313,969,1855,1763,223,659,1377,819,1553,1041,2117,2220,1939,2222,1313,2224,1495,2051,2226,2015,1111,2228,1247,1977,2230,575,2173,2232,2085,401,2145,2199,2234,1809,1661,1897,2236,2238,739,2240,489,1713,1607]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK37 : zipOK (mappedOK [7,18,25,28]) colBanks map37 = true := by decide +kernel
private def map38 : List Nat := [59,153,917,1453,1201,335,991,1869,1777,245,681,1393,841,1567,1063,2125,2242,1953,2231,1331,2244,1511,2061,2246,2027,1133,2248,1267,1991,2250,597,2181,2252,2093,423,2153,2207,2254,1823,1675,1911,2256,2258,761,2260,511,1727,1621]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK38 : zipOK (mappedOK [7,20,25,26]) colBanks map38 = true := by decide +kernel
private def map39 : List Nat := [65,159,921,1457,1205,341,995,1873,1781,251,685,1397,845,1571,1067,2129,2262,1957,2233,1335,2264,1515,2065,2266,2031,1137,2268,1271,1995,2253,603,2185,2270,2097,429,2157,2209,2272,1827,1679,1915,2274,2276,765,2278,517,1731,1625]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK39 : zipOK (mappedOK [7,20,26,29]) colBanks map39 = true := by decide +kernel
private def map40 : List Nat := [75,169,929,1465,1213,351,1003,1881,1789,261,693,1405,853,1579,1075,2135,2280,1965,2235,1343,2282,1523,2073,2284,2039,1145,2286,1279,2003,2255,611,2189,2273,2105,439,2163,2213,2288,1835,1687,1923,2290,2292,773,2294,525,1739,1633]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK40 : zipOK (mappedOK [7,21,26,28]) colBanks map40 = true := by decide +kernel
private def map41 : List Nat := [83,177,937,1473,1221,359,1011,1885,1795,269,701,1413,861,1587,1083,2137,2296,1967,2237,1351,2298,1531,2075,2300,2041,1153,2302,1287,2005,2257,619,2191,2275,2107,447,2165,2215,2291,1841,1695,1927,2304,2306,781,2308,533,1745,1641]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK41 : zipOK (mappedOK [7,22,26,29]) colBanks map41 = true := by decide +kernel
private def map42 : List Nat := [41,135,899,1439,1185,317,973,1857,1765,227,663,1379,823,1555,1045,2119,2310,1941,2225,1317,2312,1497,2053,2314,2017,1115,2316,1251,1979,2245,579,2175,2265,2087,405,2147,2201,2283,1811,1663,1899,2299,2318,743,2320,493,1715,1609]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK42 : zipOK (mappedOK [9,14,18,21]) colBanks map42 = true := by decide +kernel
private def map43 : List Nat := [85,179,939,1475,1223,361,1013,1887,1797,271,703,1415,863,1589,1085,2139,2322,1969,2239,1353,2319,1533,2077,2324,2043,1155,2326,1289,2007,2259,621,2193,2277,2109,449,2167,2217,2293,1843,1697,1929,2307,2328,783,2330,535,1747,1643]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK43 : zipOK (mappedOK [9,14,19,20]) colBanks map43 = true := by decide +kernel
private def map44 : List Nat := [53,147,911,1449,1195,329,985,1865,1773,239,675,1389,835,1563,1057,2123,2332,1949,2229,1327,2317,1507,2059,2334,2025,1127,2336,1261,1987,2249,591,2179,2269,2091,417,2151,2205,2287,1819,1671,1907,2303,2327,755,2338,505,1723,1617]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK44 : zipOK (mappedOK [10,13,17,22]) colBanks map44 = true := by decide +kernel
private def map45 : List Nat := [47,141,905,1445,1191,323,979,1861,1769,233,669,1385,829,1559,1051,2121,2340,1945,2227,1323,2315,1503,2057,2342,2021,1121,2335,1257,1983,2247,585,2177,2267,2089,411,2149,2203,2285,1815,1667,1903,2301,2325,749,2344,499,1719,1613]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK45 : zipOK (mappedOK [10,13,19,20]) colBanks map45 = true := by decide +kernel
private def map46 : List Nat := [89,183,941,1477,1225,365,1015,1889,1799,275,707,1417,865,1591,1087,2141,2346,1971,2241,1355,2321,1535,2079,2345,2045,1157,2339,1291,2009,2261,625,2195,2279,2111,453,2169,2219,2295,1845,1699,1931,2309,2331,787,2348,539,1749,1645]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK46 : zipOK (mappedOK [11,12,17,22]) colBanks map46 = true := by decide +kernel
private def map47 : List Nat := [33,127,891,1433,1177,309,965,1851,1759,219,655,1373,815,1549,1037,2115,2350,1935,2221,1309,2311,1491,2049,2341,2013,1107,2333,1243,1975,2243,571,2171,2263,2083,397,2143,2197,2281,1805,1657,1893,2297,2323,735,2347,485,1709,1603]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK47 : zipOK (mappedOK [11,12,18,21]) colBanks map47 = true := by decide +kernel
private def allMaps := [map0,map1,map2,map3,map4,map5,map6,map7,map8,map9,map10,map11,map12,map13,map14,map15,map16,map17,map18,map19,map20,map21,map22,map23,map24,map25,map26,map27,map28,map29,map30,map31,map32,map33,map34,map35,map36,map37,map38,map39,map40,map41,map42,map43,map44,map45,map46,map47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem mapsOK : zipOK (fun r v => zipOK (mappedOK r) colBanks v) rowBanks allMaps = true := by
  simp only [rowBanks,allMaps,zipOK,mapsOK0,mapsOK1,mapsOK2,mapsOK3,mapsOK4,mapsOK5,mapsOK6,mapsOK7,mapsOK8,mapsOK9,mapsOK10,mapsOK11,mapsOK12,mapsOK13,mapsOK14,mapsOK15,mapsOK16,mapsOK17,mapsOK18,mapsOK19,mapsOK20,mapsOK21,mapsOK22,mapsOK23,mapsOK24,mapsOK25,mapsOK26,mapsOK27,mapsOK28,mapsOK29,mapsOK30,mapsOK31,mapsOK32,mapsOK33,mapsOK34,mapsOK35,mapsOK36,mapsOK37,mapsOK38,mapsOK39,mapsOK40,mapsOK41,mapsOK42,mapsOK43,mapsOK44,mapsOK45,mapsOK46,mapsOK47,Bool.true_and]
theorem slackEight (r : List M) (hr : r ∈ rowBanks) (c : List M) (hc : c ∈ colBanks)
    (P : Finset Tab) (rt : Route (decode 30157987) 8 P) (cov : covers P r.toFinset c.toFinset) : False := by
  obtain ⟨v,_,hv⟩ := zip_sound mapsOK r hr
  obtain ⟨code,_,ok⟩ := zip_sound hv c hc
  exact deny_relabel pointMove labelMove inv labelInv rep rw cw sampleCells sampleLen fitR fitC fitT
    (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) approved rt cov
    (Fin.ofNat 2 code) (Fin.ofNat 1176 (code/2)) ok

end SlackWork
end PEqualNP.Outside.L_meta_69745

theorem PEqualNP.Outside.L_meta_69745 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 8 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30157987 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  intro ⟨gs,len,out⟩
  apply PEqualNP.Outside.L_meta_69745.close_eight 30157987 _ _ PEqualNP.Outside.L_meta_69745.rowScan PEqualNP.Outside.L_meta_69745.colScan PEqualNP.Outside.L_meta_69745.rowFour PEqualNP.Outside.L_meta_69745.colFour PEqualNP.Outside.L_meta_69745.rowAll PEqualNP.Outside.L_meta_69745.colAll _ gs len out
  intro r hr c hc P rt cv _
  exact PEqualNP.Outside.L_meta_69745.SlackWork.slackEight r hr c hc P rt cv
