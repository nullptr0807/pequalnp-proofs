import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61180

def majority (x y z : Bool) := (x && y) || (x && z) || (y && z)
def md (a b c : Fin 3) := max (min a b) (min (max a b) c)

theorem glue {ι : Type} [Fintype ι] [Nonempty ι] (T : (ι → Bool) → Prop)
    (cl : ∀ a b c, T a → T b → T c → T (fun i => majority (a i) (b i) (c i)))
    (x : ι → Bool) (pairs : ∀ i j, ∃ y, T y ∧ y i = x i ∧ y j = x j) : T x := by
  classical
  have patch : ∀ s : Finset ι, ∃ y, T y ∧ ∀ i ∈ s, y i = x i := by
    intro s
    induction s using Finset.strongInductionOn
    rename_i s ih
    all_goals
      by_cases small : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i = j ∨ i = k ∨ j = k
      · by_cases two : ∃ i ∈ s, ∃ j ∈ s, i ≠ j
        · obtain ⟨i,hi,j,hj,ne⟩ := two
          obtain ⟨y,hy,yi,yj⟩ := pairs i j
          exact ⟨y,hy,fun k hk => by rcases (small i hi j hj k hk).resolve_left ne with h|h <;> subst k <;> assumption⟩
        · let i := if h : s.Nonempty then h.choose else Classical.choice (inferInstance : Nonempty ι)
          obtain ⟨y,hy,yi,_⟩ := pairs i i
          refine ⟨y,hy,fun k hk => ?_⟩
          have h : s.Nonempty := ⟨k,hk⟩
          have hi : i ∈ s := by simp [i,h,h.choose_spec]
          have e : i = k := by by_contra hn; exact two ⟨i,hi,k,hk,hn⟩
          simpa [e] using yi
      · push_neg at small
        obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := small
        obtain ⟨a,ha,aa⟩ := ih _ (Finset.erase_ssubset hi)
        obtain ⟨b,hb,bb⟩ := ih _ (Finset.erase_ssubset hj)
        obtain ⟨c,hc,cc⟩ := ih _ (Finset.erase_ssubset hk)
        refine ⟨_,cl _ _ _ ha hb hc,fun v hv => ?_⟩
        by_cases vi : v = i
        · subst v; rw [bb _ (Finset.mem_erase.mpr ⟨ij,hv⟩),cc _ (Finset.mem_erase.mpr ⟨ik,hv⟩)]; cases a i <;> cases x i <;> rfl
        · rw [aa _ (Finset.mem_erase.mpr ⟨vi,hv⟩)]
          by_cases vj : v = j
          · subst v; rw [cc _ (Finset.mem_erase.mpr ⟨jk,hv⟩)]; cases x j <;> cases b j <;> rfl
          · rw [bb _ (Finset.mem_erase.mpr ⟨vj,hv⟩)]; cases x v <;> cases c v <;> rfl
  obtain ⟨y,hy,eq⟩ := patch Finset.univ
  have : y = x := funext fun i => eq i (Finset.mem_univ _)
  simpa [this] using hy

theorem path {P : Type} (lev : P → Nat) (bound : ∀ i, lev i ≤ 18) :
    ∃ H : P → Fin 109 → Int, (∀ i, H i 0 = 0 ∧ H i 108 = 6*(lev i : Int)) ∧
        ∀ i (t : Fin 108), |H i t.succ - H i t.castSucc| = 1 := by
  refine ⟨fun i t => min (t.val : Int) (108 + 6*(lev i : Int) - t.val), ?_, ?_⟩
  · intro i; have := bound i; change min 0 _ = 0 ∧ min 108 _ = _; omega
  · intro i t
    change |min ((t.val : Int)+1) _ - min (t.val : Int) _| = 1
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, abs_eq_max_neg]; omega

end PEqualNP.Outside.L_meta_61180
namespace PEqualNP.Outside.L_meta_61180
abbrev Pin (k m t : Nat) := Sum (Fin k) (Sum (Fin (m+1)) (Fin t × Fin (k+1)))
abbrev Clause (k m : Nat) := (Fin k → Fin 3) × (Fin (m+1) × Bool) × (Fin (m+1) × Bool)
abbrev EKind (k : Nat) := Bool ⊕ Fin k × Bool
variable {k m t : Nat}
def sp : Pin k m t → Nat
  | .inr (.inr (_,j)) => if j.val % 2 = 0 then 1 else 3
  | _ => 9
def pm : Pin k m t → Fin 3 → Bool
  | .inl _, _ => true
  | .inr (.inl _), a => decide (a.val < 2)
  | .inr (.inr (_,j)), a => decide (j.val ≠ k ∨ a ≠ 1)
def leftP (cl : Clause k m) (l : Fin t) : EKind k → Pin k m t
  | .inl false => .inr (.inl cl.2.1.1)
  | .inl true => .inr (.inl cl.2.2.1)
  | .inr (j,false) => .inl j
  | .inr (j,true) => .inr (.inr (l,j.castSucc))
def rightP (l : Fin t) : EKind k → Pin k m t
  | .inl false => .inr (.inr (l,0))
  | .inl true => .inr (.inr (l,Fin.last k))
  | .inr (j,false) => .inr (.inr (l,j.castSucc))
  | .inr (j,true) => .inr (.inr (l,j.succ))
def table (cl : Clause k m) (on : Prop) : EKind k → Fin 3 → Fin 3 → Prop
  | .inl false, a,b => on → a.val = cl.2.1.2.toNat → b ≠ 2
  | .inl true, a,b => on → a.val = cl.2.2.2.toNat → b ≠ 0
  | .inr (j,false), a,b => a = cl.1 j → b ≠ 1
  | .inr (_,true), a,b => (a ≠ 0 ↔ b = 2)

def diff (cl : Clause k m) (l : Fin t) (e : EKind k) (a b : Fin 3) : Int := (↑(sp (rightP (m := m) l e) * b.val) : Int) - ↑(sp (leftP cl l e) * a.val)

theorem steps (i : Pin k m t) : sp i = 1 ∨ sp i = 3 ∨ sp i = 9 := by
  rcases i with r|(v|⟨l,j⟩) <;> simp [sp] <;> (try split) <;> omega

theorem sep (cl : Clause k m) (l : Fin t) (e : EKind k) {a b c d : Fin 3} (h : diff cl l e a b = diff cl l e c d) : a = c ∧ b = d := by
  have co : ∀ (s t : Nat), (s=9 ∧ (t=1 ∨ t=3) ∨ s=1 ∧ t=3 ∨ s=3 ∧ t=1) → ∀ a b c d : Fin 3, (↑(t*b.val):Int)-↑(s*a.val) = ↑(t*d.val)-↑(s*c.val) → a=c ∧ b=d := by
    rintro s t (⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel
  apply co _ _ _ a b c d h
  rcases e with (f|⟨j,f⟩) <;> cases f <;> simp [leftP,rightP,sp] <;> (try split_ifs) <;> omega

theorem diff_bound (cl : Clause k m) (l : Fin t) (e : EKind k) (a b : Fin 3) : -18 ≤ diff cl l e a b ∧ diff cl l e a b ≤ 18 := by
  unfold diff
  have := a.isLt; have := b.isLt
  rcases steps (leftP cl l e) with h|h|h <;> rw [h] <;> rcases steps (rightP (m := m) l e) with h|h|h <;> rw [h] <;> push_cast <;> omega

noncomputable def mn (cl : Clause k m) (l : Fin t) (on : Prop) (e : EKind k) (v : Fin 37) : Bool := by
  classical
  exact decide (∃ a b, diff cl l e a b = (v.val : Int)-18 ∧ table cl on e a b)
theorem wall_iff (cl : Clause k m) (l : Fin t) (on : Prop) (e : EKind k) (a b : Fin 3) : (∃ v : Fin 37, diff cl l e a b = (v.val : Int)-18 ∧ mn cl l on e v = true) ↔ table cl on e a b := by
  classical
  simp only [mn,decide_eq_true_eq]
  constructor
  · rintro ⟨v,h,c,d,h',tb⟩; obtain ⟨rfl,rfl⟩ := sep cl l e (h.trans h'.symm); exact tb
  · intro tb; have := diff_bound cl l e a b
    let v : Fin 37 := ⟨(diff cl l e a b + 18).toNat,by omega⟩
    have eq : diff cl l e a b = (v.val : Int)-18 := by dsimp [v]; omega
    exact ⟨v,eq,a,b,eq,tb⟩

end PEqualNP.Outside.L_meta_61180
namespace PEqualNP.Outside.L_meta_61180
variable {k m t : Nat}
def avail (g : Fin k → Fin 3) (i : Pin k m t) (a : Fin 3) := pm i a = true ∧ ∀ r, i = .inl r → a = g r

theorem median_mem (a b c : Fin 3) : md a b c = a ∨ md a b c = b ∨ md a b c = c := by revert a b c; decide +kernel

set_option synthInstance.maxSize 2048 in
theorem table_med (cl : Clause k m) (l : Fin t) (on : Prop) (g : Fin k → Fin 3) (e : EKind k) (a b c x y z : Fin 3)
    (ha : avail g (leftP cl l e) a) (hb : avail g (leftP cl l e) b) (hc : avail g (leftP cl l e) c)
    (ax : table cl on e a x) (byy : table cl on e b y) (cz : table cl on e c z) : table cl on e (md a b c) (md x y z) := by
  have endCase : ∀ (v : Bool) (bad a b c x y z : Fin 3), (bad = 0 ∨ bad = 2) → a.val < 2 → b.val < 2 → c.val < 2 →
      (a.val = v.toNat → x ≠ bad) → (b.val = v.toNat → y ≠ bad) → (c.val = v.toNat → z ≠ bad) → (md a b c).val = v.toNat → md x y z ≠ bad := by
    intro v bad; cases v <;> fin_cases bad <;> decide +kernel
  rcases e with (f|⟨j,f⟩) <;> cases f
  · intro hn; exact endCase _ _ _ _ _ _ _ _ (.inr rfl) (of_decide_eq_true ha.1) (of_decide_eq_true hb.1) (of_decide_eq_true hc.1) (ax hn) (byy hn) (cz hn)
  · intro hn; exact endCase _ _ _ _ _ _ _ _ (.inl rfl) (of_decide_eq_true ha.1) (of_decide_eq_true hb.1) (of_decide_eq_true hc.1) (ax hn) (byy hn) (cz hn)
  · have eq1 := ha.2 j rfl; have eq2 := hb.2 j rfl; have eq3 := hc.2 j rfl
    intro eq
    have e1 : md a b c = a := by rw [eq1,eq2,eq3]; simp [md]
    rw [e1] at eq
    rcases median_mem x y z with h|h|h <;> rw [h]
    · exact ax eq
    · exact byy (eq2.trans (eq1.symm.trans eq))
    · exact cz (eq3.trans (eq1.symm.trans eq))
  · have alg : ∀ a b c x y z : Fin 3, (a ≠ 0 ↔ x = 2) → (b ≠ 0 ↔ y = 2) → (c ≠ 0 ↔ z = 2) → (md a b c ≠ 0 ↔ md x y z = 2) := by decide +kernel
    exact alg _ _ _ _ _ _ ax byy cz

def chain (g p : Fin k → Fin 3) (A B : Prop) (h : Fin (k+1) → Fin 3) :=
    (A → h 0 ≠ 2) ∧ (B → h (Fin.last k) ≠ 0) ∧ h (Fin.last k) ≠ 1 ∧
    (∀ i : Fin k, g i = p i → h i.castSucc ≠ 1) ∧ ∀ i : Fin k, (h i.castSucc ≠ 0 ↔ h i.succ = 2)

theorem chain_iff (g p : Fin k → Fin 3) (A B : Prop) : (∃ h, chain g p A B h) ↔ ¬ (g = p ∧ A ∧ B) := by
  classical
  constructor
  · rintro ⟨h,hl,hr,last,lock,link⟩ ⟨rfl,a,b⟩
    have no : ∀ j : Fin (k+1), h j ≠ 2 := by
      intro j; induction j using Fin.induction with
      | zero => exact hl a
      | succ i ih => intro two; have nz := (link i).mpr two; have no1 := lock i rfl; have := (h i.castSucc).isLt; omega
    have n0 := hr b; have n2 := no (Fin.last k); have := (h (Fin.last k)).isLt; omega
  · intro hn
    by_cases a : A
    · by_cases b : B
      · have diff : ∃ i, g i ≠ p i := by by_contra! h; exact hn ⟨funext h,a,b⟩
        obtain ⟨r,dr⟩ := diff
        let h := fun j : Fin (k+1) => (if j.val < r.val then 0 else if j.val = r.val then 1 else 2 : Fin 3)
        refine ⟨h,?_,?_,?_,?_,?_⟩
        · intro _; change (if 0 < r.val then 0 else if 0 = r.val then 1 else 2 : Fin 3) ≠ 2; split_ifs <;> first | decide | omega
        · intro _; simp [h,Nat.not_lt_of_ge r.isLt.le, Nat.ne_of_gt r.isLt]
        · simp [h,Nat.not_lt_of_ge r.isLt.le, Nat.ne_of_gt r.isLt]
        · intro i eq; have ne : i.val ≠ r.val := fun e => dr (Fin.ext e ▸ eq); simp [h,ne]; split <;> decide
        · intro i; simp [h]; split_ifs <;> simp_all <;> omega
      · exact ⟨fun _ => 0,fun _ => by exact (by decide : (0 : Fin 3) ≠ 2),fun h => False.elim (b h),by exact (by decide : (0 : Fin 3) ≠ 1),fun _ _ => by exact (by decide : (0 : Fin 3) ≠ 1),fun _ => by exact (by decide : ((0 : Fin 3) ≠ 0 ↔ (0 : Fin 3) = 2))⟩
    · exact ⟨fun _ => 2,fun h => False.elim (a h),fun _ => by exact (by decide : (2 : Fin 3) ≠ 0),by exact (by decide : (2 : Fin 3) ≠ 1),fun _ _ => by exact (by decide : (2 : Fin 3) ≠ 1),fun _ => by exact (by decide : ((2 : Fin 3) ≠ 0 ↔ (2 : Fin 3) = 2))⟩

end PEqualNP.Outside.L_meta_61180
namespace PEqualNP.Outside.L_meta_61180
variable {k m t : Nat}
def bval (b : Bool) : Fin 3 := ⟨b.toNat,by cases b <;> decide⟩
def assign (g : Fin k → Fin 3) (x : Fin (m+1) → Bool) (hs : Fin t → Fin (k+1) → Fin 3) : Pin k m t → Fin 3
  | .inl r => g r
  | .inr (.inl i) => bval (x i)
  | .inr (.inr (l,j)) => hs l j

def forbidden (T : (Fin k → Fin 3) → (Fin m → Bool) → Prop) (cl : Clause k m) :=
  ¬ ∃ y : Fin (m+1) → Bool, T cl.1 (fun i => y i.castSucc) ∧ y cl.2.1.1 = cl.2.1.2 ∧ y cl.2.2.1 = cl.2.2.2

theorem pairEq (a b : Bool) : a.toNat = b.toNat ↔ a = b := by cases a <;> cases b <;> decide

theorem encodes (C : Fin t ≃ Clause k m) (T : (Fin k → Fin 3) → (Fin m → Bool) → Prop)
    (clo : ∀ g a b c, T g a → T g b → T g c → T g (fun i => majority (a i) (b i) (c i))) (g : Fin k → Fin 3) (x : Fin m → Bool) :
  T g x ↔ ∃ h : Pin k m t → Fin 3, (∀ i, pm i (h i) = true) ∧
    (∀ l e, table (C l) (forbidden T (C l)) e (h (leftP (C l) l e)) (h (rightP l e))) ∧
    (∀ r, h (.inl r) = g r) ∧ ∀ i : Fin m, (h (.inr (.inl i.castSucc))).val = (x i).toNat := by
  classical
  constructor
  · intro hx
    let X : Fin (m+1) → Bool := Fin.lastCases false x
    have Xeq (i : Fin m) : X i.castSucc = x i := Fin.lastCases_castSucc i
    have ex (l : Fin t) : ∃ h, chain g (C l).1 (forbidden T (C l) ∧ X (C l).2.1.1 = (C l).2.1.2) (forbidden T (C l) ∧ X (C l).2.2.1 = (C l).2.2.2) h := by
      apply (chain_iff ..).mpr
      rintro ⟨eq,⟨bad,fst⟩,_,snd⟩
      exact bad ⟨X, by simpa only [←eq,Xeq] using hx,fst,snd⟩
    choose hs prop using ex
    refine ⟨assign g X hs,?_,?_,fun _ => rfl,fun i => congrArg Bool.toNat (Xeq i)⟩
    · rintro (r|(i|⟨l,j⟩)); · rfl
      · change decide ((X i).toNat < 2) = true; cases X i <;> decide
      · apply decide_eq_true; by_cases eq : j.val=k
        · right; have e : j = Fin.last k := Fin.ext eq; exact e ▸ (prop l).2.2.1
        · exact Or.inl eq
    · rintro l (b|⟨i,b⟩) <;> cases b
      · intro on eq; exact (prop l).1 ⟨on,(pairEq ..).mp eq⟩
      · intro on eq; exact (prop l).2.1 ⟨on,(pairEq ..).mp eq⟩
      · exact (prop l).2.2.2.1 i
      · exact (prop l).2.2.2.2 i
  · rintro ⟨h,pmh,tabs,sel,vis⟩
    let X := fun i : Fin (m+1) => decide ((h (.inr (.inl i))).val = 1)
    have eq (i : Fin (m+1)) : (X i).toNat = (h (.inr (.inl i))).val := by
      have lt : (h (.inr (.inl i))).val < 2 := of_decide_eq_true (pmh (.inr (.inl i)))
      dsimp [X]; by_cases e : (h (.inr (.inl i))).val = 1 <;> simp [e] <;> omega
    have pair (i j : Fin (m+1)) : ∃ y : Fin (m+1) → Bool, T g (fun a => y a.castSucc) ∧ y i = X i ∧ y j = X j := by
      by_contra bad
      let c : Clause k m := (g,(i,X i),(j,X j))
      let l := C.symm c
      have hc : C l = c := C.apply_symm_apply _
      have tt := tabs l
      rw [hc] at tt
      let H := fun s : Fin (k+1) => h (.inr (.inr (l,s)))
      have no := (chain_iff g g True True).mp (show ∃ s, chain g g True True s from ⟨H,fun _ => tt (.inl false) bad (eq i).symm,fun _ => tt (.inl true) bad (eq j).symm,?_,?_,?_⟩)
      · exact no ⟨rfl,trivial,trivial⟩
      · have pr : (Fin.last k).val ≠ k ∨ H (Fin.last k) ≠ 1 := of_decide_eq_true (pmh (.inr (.inr (l,Fin.last k))))
        exact pr.resolve_left (by simp)
      · intro r _; exact tt (.inr (r,false)) (sel r)
      · intro r; exact tt (.inr (r,true))
    have hx := glue (fun y : Fin (m+1) → Bool => T g (fun a => y a.castSucc)) (fun a b c => clo g _ _ _) X pair
    have ee : (fun i : Fin m => X i.castSucc) = x := funext fun i => (pairEq ..).mp ((eq i.castSucc).trans (vis i))
    rwa [ee] at hx

end PEqualNP.Outside.L_meta_61180

open PEqualNP.Outside.L_meta_61180 in
theorem PEqualNP.Outside.L_meta_61180 : (letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ k m : Nat,
  let F := Fin k → Fin 3
  let V := Fin m → Bool
  let maj := fun (x y z : V) (i : Fin m) => (x i && y i) || (x i && z i) || (y i && z i)
  ∀ T : F → V → Prop,
  (∀ g x y z, T g x → T g y → T g z → T g (maj x y z)) ↔
  ∃ t : Nat, t ≤ 4*(m+1)^2*3^k ∧
  let P := Sum (Fin k) (Sum (Fin (m+1)) (Fin t × Fin (k+1)))
  let sel : Fin k → P := Sum.inl
  let vis := fun (i : Fin (m+1)) => (Sum.inr (Sum.inl i) : P)
  let q := t*(2*k+2)
  let med := fun (a b c : Fin 3) => max (min a b) (min (max a b) c)
  ∃ (step : P → Nat) (permit : P → Fin 3 → Bool)
    (u v : Fin q → P) (menu : Fin q → Fin 37 → Bool),
    (∀ i, step i = 1 ∨ step i = 3 ∨ step i = 9) ∧
    (∀ r a, permit (sel r) a = true) ∧
    (∀ i a, permit (vis i) a = true ↔ a.val < 2) ∧
    let lev := fun (i : P) (a : Fin 3) => ((step i * a.val : Nat) : Int)
    let wall := fun (e : Fin q) (a b : Fin 3) =>
      ∃ h : Fin 37, lev (v e) b - lev (u e) a = (h.val : Int)-18 ∧ menu e h = true
    let allowed := fun (g : F) (i : P) (a : Fin 3) =>
      permit i a = true ∧ ∀ r, i = sel r → a = g r
    let R := fun g i j a b => allowed g i a ∧ allowed g j b ∧ (i = j → a = b) ∧
      (∀ e, u e = i → v e = j → wall e a b) ∧ (∀ e, u e = j → v e = i → wall e b a)
    let good := fun (h : P → Fin 3) => (∀ i, permit i (h i) = true) ∧
      (∀ e, wall e (h (u e)) (h (v e))) ∧
      ∃ H : P → Fin 109 → Int, (∀ i, H i 0 = 0 ∧ H i 108 = 6*lev i (h i)) ∧
        ∀ i (t : Fin 108), |H i t.succ - H i t.castSucc| = 1
    (∀ g i j a b c x y z, R g i j a x → R g i j b y → R g i j c z →
      R g i j (med a b c) (med x y z)) ∧
    (∀ (g : F) (x : V), T g x ↔
      ∃ h, good h ∧ (∀ r, h (sel r) = g r) ∧
        ∀ i : Fin m, (h (vis i.castSucc)).val = (x i).toNat)) := by
  classical
  dsimp only
  intro k m T
  constructor
  · intro cl
    let t := Fintype.card (Clause k m)
    let C : Fin t ≃ Clause k m := (Fintype.equivFin _).symm
    let E : Fin (t*(2*k+2)) ≃ Fin t × EKind k := Fintype.equivOfCardEq (by simp [EKind]; ring_nf; simp)
    let u := fun e => leftP (C (E e).1) (E e).1 (E e).2
    let v := fun e => rightP (m := m) (E e).1 (E e).2
    let M := fun e => mn (C (E e).1) (E e).1 (forbidden T (C (E e).1)) (E e).2
    let W := fun e (a b : Fin 3) => ∃ j : Fin 37, (↑(sp (v e) * b.val) : Int)-↑(sp (u e) * a.val) = (j.val : Int)-18 ∧ M e j = true
    have wiff (e) (a b : Fin 3) : W e a b ↔ table (C (E e).1) (forbidden T (C (E e).1)) (E e).2 a b := wall_iff ..
    refine ⟨t,?_,sp,pm,u,v,M,steps,fun _ _ => rfl,fun _ _ => decide_eq_true_iff,?_,?_⟩
    · simp [t,Clause,Fintype.card_pi_const]; ring_nf; exact le_rfl
    · intro g i j a b c x y z ax byy cz
      let R := fun i j (a x : Fin 3) => avail g i a ∧ avail g j x ∧ (i=j → a=x) ∧ (∀ e, u e=i → v e=j → W e a x) ∧ (∀ e, u e=j → v e=i → W e x a)
      change R i j a x at ax; change R i j b y at byy; change R i j c z at cz
      change R i j (md a b c) (md x y z)
      have unary {i : Pin k m t} {a b c} (ha : avail g i a) (hb : avail g i b) (hc : avail g i c) : avail g i (md a b c) := by rcases median_mem a b c with h|h|h <;> rwa [h]
      have edge (e) {a b c x y z} (ha : avail g (u e) a) (hb : avail g (u e) b) (hc : avail g (u e) c) (h1 : W e a x) (h2 : W e b y) (h3 : W e c z) : W e (md a b c) (md x y z) := (wiff ..).mpr (table_med _ _ _ g _ _ _ _ _ _ _ ha hb hc ((wiff ..).mp h1) ((wiff ..).mp h2) ((wiff ..).mp h3))
      refine ⟨unary ax.1 byy.1 cz.1,unary ax.2.1 byy.2.1 cz.2.1,fun eq => by rw [ax.2.2.1 eq,byy.2.2.1 eq,cz.2.2.1 eq],?_,?_⟩
      · rintro e rfl rfl; exact edge e ax.1 byy.1 cz.1 (ax.2.2.2.1 e rfl rfl) (byy.2.2.2.1 e rfl rfl) (cz.2.2.2.1 e rfl rfl)
      · rintro e rfl rfl; exact edge e ax.2.1 byy.2.1 cz.2.1 (ax.2.2.2.2 e rfl rfl) (byy.2.2.2.2 e rfl rfl) (cz.2.2.2.2 e rfl rfl)
    · intro g x; rw [encodes C T cl g x]
      constructor
      · rintro ⟨h,hp,ht,hs,hv⟩
        refine ⟨h,⟨hp,fun e => (wiff ..).mpr (ht _ _),path _ ?_⟩,hs,hv⟩
        intro i; have := (h i).isLt; rcases steps i with h|h|h <;> rw [h] <;> omega
      · rintro ⟨h,⟨hp,hw,_⟩,hs,hv⟩
        refine ⟨h,hp,?_,hs,hv⟩; intro l e
        have tt := (wiff ..).mp (hw (E.symm (l,e)))
        simpa only [u,v,E.apply_symm_apply] using tt
  · rintro ⟨t,_,step,permit,u,v,menu,hstep,_,_,closed,rep⟩ g x y z hx hy hz
    obtain ⟨a,ga,sa,va⟩ := (rep g x).mp hx
    obtain ⟨b,gb,sb,vb⟩ := (rep g y).mp hy
    obtain ⟨c,gc,sc,vc⟩ := (rep g z).mp hz
    let d := fun i => md (a i) (b i) (c i)
    let L := fun i (h : Fin 3) => (↑(step i * h.val) : Int)
    let wall := fun e (p q : Fin 3) => ∃ j : Fin 37, L (v e) q - L (u e) p = (j.val : Int)-18 ∧ menu e j = true
    let valid := fun (h : _ → Fin 3) => (∀ i, permit i (h i) = true) ∧ (∀ e, wall e (h (u e)) (h (v e))) ∧ ∀ r, h (.inl r) = g r
    let allowed := fun i (p : Fin 3) => permit i p = true ∧ ∀ r, i = .inl r → p = g r
    let R := fun i j (p q : Fin 3) => allowed i p ∧ allowed j q ∧ (i = j → p = q) ∧ (∀ e, u e = i → v e = j → wall e p q) ∧ (∀ e, u e = j → v e = i → wall e q p)
    have liftR : ∀ h, valid h → ∀ i j, R i j (h i) (h j) := by
      intro h ⟨hp,hw,hs⟩ i j
      have al : ∀ i, allowed i (h i) := fun i => ⟨hp i,fun r eq => eq ▸ hs r⟩
      exact ⟨al _,al _,congrArg h,fun e e1 e2 => e1 ▸ e2 ▸ hw e,fun e e1 e2 => e1 ▸ e2 ▸ hw e⟩
    have allR : ∀ i j, R i j (d i) (d j) := fun i j => closed g i j _ _ _ _ _ _ (liftR a ⟨ga.1,ga.2.1,sa⟩ i j) (liftR b ⟨gb.1,gb.2.1,sb⟩ i j) (liftR c ⟨gc.1,gc.2.1,sc⟩ i j)
    apply (rep g _).mpr
    refine ⟨d,⟨fun i => (allR i i).1.1,fun e => (allR (u e) (v e)).2.2.2.1 e rfl rfl, path (fun i => step i * (d i).val) ?_⟩,fun r => (allR (.inl r) (.inl r)).1.2 r rfl, ?_⟩
    · intro i; have := (d i).isLt; rcases hstep i with h|h|h <;> rw [h] <;> omega
    · intro i
      have alg : ∀ (a b c : Fin 3) (x y z : Bool), a.val = x.toNat → b.val = y.toNat → c.val = z.toNat → (md a b c).val = (majority x y z).toNat := by decide +kernel
      exact alg _ _ _ _ _ _ (va i) (vb i) (vc i)
