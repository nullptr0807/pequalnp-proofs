import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2180

noncomputable section

abbrev Board (a b : Nat) := Finset (Fin a × Fin b)
abbrev Site (a b : Nat) := Sum (Fin a) (Fin b)
abbrev Mask (a b : Nat) := Finset (Site a b)
abbrev Pin (a b : Nat) := Site a b → Option Bool
abbrev Reply (a b : Nat) := Option (Mask a b × Mask a b)

def family {a b : Nat} (D : Board a b) (u : Pin a b) : Finset (Mask a b) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Mask a b)).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)

def answer {a b : Nat} (D : Board a b) (u : Pin a b) : Reply a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let fam := family D u
  if fam.Nonempty then some (
    (Finset.univ : Mask a b).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask a b).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else none

def satisfies {a b : Nat} (D : Board a b) (u : Pin a b) (W : Mask a b) : Prop :=
  (∀ v, (u v = some true → v ∈ W) ∧ (u v = some false → v ∉ W)) ∧
  ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W

lemma mem_family {a b : Nat} (D : Board a b) (u : Pin a b) (W : Mask a b) :
    W ∈ family D u ↔ satisfies D u W := by
  classical
  unfold family satisfies
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hD⟩
    refine ⟨fun v => ?_, hD⟩
    specialize h v
    cases h with
    | inl hn => simp [hn]
    | inr hs =>
      by_cases hv : v ∈ W <;> simp_all
  · rintro ⟨h, hD⟩
    refine ⟨fun v => ?_, hD⟩
    cases hv : u v with
    | none => exact Or.inl rfl
    | some t =>
      cases t
      · exact Or.inr (by simp [(h v).2 hv])
      · exact Or.inr (by simp [(h v).1 hv])

def lower {a b : Nat} (D : Board a b) (u : Pin a b) : Mask a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun
    | Sum.inl i => u (.inl i) = some true
    | Sum.inr j => u (.inr j) = some true ∨ ∃ i, u (.inl i) = some true ∧ (i,j) ∉ D

def upper {a b : Nat} (D : Board a b) (u : Pin a b) : Mask a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun
    | Sum.inl i => u (.inl i) ≠ some false ∧ ∀ j, u (.inr j) = some false → (i,j) ∈ D
    | Sum.inr j => u (.inr j) ≠ some false

def compatible {a b : Nat} (D : Board a b) (u : Pin a b) : Prop :=
  ∀ i j, u (.inl i) = some true → u (.inr j) = some false → (i,j) ∈ D

lemma lower_left {a b : Nat} (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ lower D u ↔ u (.inl i) = some true := by simp [lower]

lemma lower_right {a b : Nat} (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ lower D u ↔
      u (.inr j) = some true ∨ ∃ i, u (.inl i) = some true ∧ (i,j) ∉ D := by simp [lower]

lemma upper_left {a b : Nat} (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ upper D u ↔
      u (.inl i) ≠ some false ∧ ∀ j, u (.inr j) = some false → (i,j) ∈ D := by simp [upper]

lemma upper_right {a b : Nat} (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ upper D u ↔ u (.inr j) ≠ some false := by simp [upper]

lemma lower_mem {a b : Nat} {D : Board a b} {u : Pin a b} (h : compatible D u) :
    lower D u ∈ family D u := by
  rw [mem_family]
  constructor
  · intro v
    cases v with
    | inl i => simp only [lower_left]; exact ⟨id, by aesop⟩
    | inr j =>
      simp only [lower_right]
      refine ⟨Or.inl, fun hj hm => ?_⟩
      rcases hm with ht | ⟨i, hi, hd⟩
      · simp_all
      · exact hd (h i j hi hj)
  · intro i j hd hi
    exact (lower_right D u j).2 (Or.inr ⟨i, (lower_left D u i).1 hi, hd⟩)

lemma upper_mem {a b : Nat} {D : Board a b} {u : Pin a b} (h : compatible D u) :
    upper D u ∈ family D u := by
  rw [mem_family]
  constructor
  · intro v
    cases v with
    | inl i =>
      simp only [upper_left]
      exact ⟨fun hi => ⟨by simp [hi], fun j => h i j hi⟩, fun hi hm => hm.1 hi⟩
    | inr j => simp only [upper_right]; exact ⟨by aesop, fun hj hm => hm hj⟩
  · intro i j hd hi
    exact (upper_right D u j).2 (fun hj => hd ((upper_left D u i).1 hi |>.2 j hj))

lemma bounds {a b : Nat} {D : Board a b} {u : Pin a b} {W : Mask a b}
    (hW : W ∈ family D u) : lower D u ⊆ W ∧ W ⊆ upper D u := by
  obtain ⟨hp, he⟩ := (mem_family D u W).1 hW
  constructor
  · intro v hv
    cases v with
    | inl i => exact (hp _).1 ((lower_left D u i).1 hv)
    | inr j =>
      rcases (lower_right D u j).1 hv with hj | ⟨i, hi, hd⟩
      · exact (hp _).1 hj
      · exact he i j hd ((hp _).1 hi)
  · intro v hv
    cases v with
    | inl i =>
      refine (upper_left D u i).2 ⟨fun hi => (hp _).2 hi hv, fun j hj => ?_⟩
      by_contra hd
      exact (hp _).2 hj (he i j hd hv)
    | inr j => exact (upper_right D u j).2 (fun hj => (hp _).2 hj hv)

lemma compatible_of_mem {a b : Nat} {D : Board a b} {u : Pin a b} {W : Mask a b}
    (hW : W ∈ family D u) : compatible D u := by
  obtain ⟨hp, he⟩ := (mem_family D u W).1 hW
  intro i j hi hj
  by_contra hd
  exact (hp _).2 hj (he i j hd ((hp _).1 hi))

lemma answer_of_compatible {a b : Nat} {D : Board a b} {u : Pin a b}
    (h : compatible D u) : answer D u = some (lower D u, upper D u) := by
  classical
  unfold answer
  rw [if_pos ⟨_, lower_mem h⟩]
  congr 2
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv => hv _ (lower_mem h), fun hv _ hW => (bounds hW).1 hv⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hW, hv⟩ => (bounds hW).2 hv, fun hv => ⟨_, upper_mem h, hv⟩⟩

lemma answer_of_incompatible {a b : Nat} {D : Board a b} {u : Pin a b}
    (h : ¬ compatible D u) : answer D u = none := by
  classical
  unfold answer
  exact if_neg (fun ⟨_, hW⟩ => h (compatible_of_mem hW))

def onePin {a b : Nat} (v : Site a b) : Pin a b := fun k =>
  if k = v then some (match v with | .inl _ => true | .inr _ => false) else none

def pinWidth {a b : Nat} (u : Pin a b) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Mask a b).filter (fun v => (u v).isSome)).card

lemma onePin_width {a b : Nat} (v : Site a b) : pinWidth (onePin v) = 1 := by
  classical
  unfold pinWidth
  calc
    _ = ({v} : Mask a b).card := by
      congr 1
      ext k
      by_cases h : k = v <;> simp [onePin, h]
    _ = 1 := Finset.card_singleton _

lemma onePin_left {a b : Nat} (D D' : Board a b) (i : Fin a)
    (h : answer D (onePin (Sum.inl i)) = answer D' (onePin (Sum.inl i))) :
    ∀ j, (i,j) ∈ D ↔ (i,j) ∈ D' := by
  have hc (B : Board a b) : compatible B (onePin (Sum.inl i)) := by
    intro k j hk hj
    simp [onePin] at hj
  rw [answer_of_compatible (hc D), answer_of_compatible (hc D')] at h
  have hlow : lower D (onePin (Sum.inl i)) = lower D' (onePin (Sum.inl i)) := congrArg Prod.fst (Option.some.inj h)
  intro j
  have hf (B : Board a b) : Sum.inr j ∈ lower B (onePin (Sum.inl i)) ↔ (i,j) ∉ B := by
    simp [lower_right, onePin, ite_eq_left_iff]
  have hh : (i,j) ∉ D ↔ (i,j) ∉ D' := by rw [← hf D, ← hf D', hlow]
  exact not_iff_not.mp hh

lemma onePin_right {a b : Nat} (D D' : Board a b) (j : Fin b)
    (h : answer D (onePin (Sum.inr j)) = answer D' (onePin (Sum.inr j))) :
    ∀ i, (i,j) ∈ D ↔ (i,j) ∈ D' := by
  have hc (B : Board a b) : compatible B (onePin (Sum.inr j)) := by
    intro i k hi hk
    simp [onePin] at hi
  rw [answer_of_compatible (hc D), answer_of_compatible (hc D')] at h
  have hupp : upper D (onePin (Sum.inr j)) = upper D' (onePin (Sum.inr j)) := congrArg Prod.snd (Option.some.inj h)
  intro i
  have hf (B : Board a b) : Sum.inl i ∈ upper B (onePin (Sum.inr j)) ↔ (i,j) ∈ B := by
    simp [upper_left, onePin, ite_eq_left_iff]
  rw [← hf D, ← hf D', hupp]

def sensitive {a b : Nat} (u : Pin a b) (p : Fin a × Fin b) : Prop :=
  (u (.inl p.1) = some true ∨ u (.inr p.2) = some false) ∧
    (∀ i, u (.inl i) = some true → i = p.1) ∧
    (∀ j, u (.inr j) = some false → j = p.2)

lemma sensitive_unique {a b : Nat} {u : Pin a b} {p q : Fin a × Fin b}
    (hp : sensitive u p) (hq : sensitive u q)
    (hl : p.1 = q.1 → p = q) (hr : p.2 = q.2 → p = q) : p = q := by
  rcases hp.1 with h | h
  · exact hl (hq.2.1 _ h)
  · exact hr (hq.2.2 _ h)

lemma singleton_irrelevant {a b : Nat} (u : Pin a b) (i : Fin a) (j : Fin b)
    (hs : ¬ sensitive u (i,j)) : answer ({(i,j)} : Board a b) u = answer ∅ u := by
  classical
  by_cases hc : compatible (∅ : Board a b) u
  · have hc' : compatible ({(i,j)} : Board a b) u := by
      intro k l hk hl
      exact False.elim (Finset.notMem_empty _ (hc k l hk hl))
    rw [answer_of_compatible hc', answer_of_compatible hc]
    congr 2
    · ext v
      cases v with
      | inl k => simp only [lower_left]
      | inr l =>
        simp only [lower_right, Finset.notMem_empty, not_false_eq_true, and_true]
        refine or_congr_right (⟨fun ⟨k, hk, _⟩ => ⟨k, hk⟩, ?_⟩)
        rintro ⟨k, hk⟩
        by_cases hkl : (k,l) ∈ ({(i,j)} : Board a b)
        · obtain ⟨hiEq, hjEq⟩ := Prod.mk.inj (Finset.mem_singleton.mp hkl)
          subst k
          subst l
          have hl (v : Fin b) (hv : u (.inr v) = some false) : v = j :=
            False.elim (Finset.notMem_empty _ (hc i v hk hv))
          have hother : ∃ k' : Fin a, u (.inl k') = some true ∧ k' ≠ i := by
            by_contra! hn
            exact hs ⟨Or.inl hk, hn, hl⟩
          obtain ⟨k', hk', hne⟩ := hother
          exact ⟨k', hk', by simpa using hne⟩
        · exact ⟨k, hk, hkl⟩
    · ext v
      cases v with
      | inr l => simp only [upper_right]
      | inl k =>
        simp only [upper_left]
        refine and_congr_right (fun _ => ⟨?_, ?_⟩)
        · intro hf l hl
          have hkl := hf l hl
          obtain ⟨hiEq, hjEq⟩ := Prod.mk.inj (Finset.mem_singleton.mp hkl)
          subst k
          subst l
          exact False.elim (hs ⟨Or.inr hl,
            fun v hv => False.elim (Finset.notMem_empty _ (hc v j hv hl)),
            fun v hv => (Prod.mk.inj (Finset.mem_singleton.mp (hf v hv))).2⟩)
        · intro hf l hl
          exact False.elim (Finset.notMem_empty _ (hf l hl))
  · rw [answer_of_incompatible hc]
    apply answer_of_incompatible
    intro hc'
    obtain ⟨k, l, hk, hl, _⟩ : ∃ k l, u (.inl k) = some true ∧
        u (.inr l) = some false ∧ (k,l) ∉ (∅ : Board a b) := by
      unfold compatible at hc
      push Not at hc
      exact hc
    obtain ⟨hiEq, hjEq⟩ := Prod.mk.inj (Finset.mem_singleton.mp (hc' k l hk hl))
    subst k
    subst l
    exact hs ⟨Or.inl hk, fun v hv => (Prod.mk.inj (Finset.mem_singleton.mp (hc' v j hv hl))).1,
      fun v hv => (Prod.mk.inj (Finset.mem_singleton.mp (hc' i v hk hv))).2⟩

open Finset

universe u v

namespace HallMarriageTheorem

variable {ι : Type u} {α : Type v} [DecidableEq α] {t : ι → Finset α}

section Fintype

variable [Fintype ι]

theorem hall_cond_of_erase {x : ι} (a : α)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t))
    (s' : Finset { x' : ι | x' ≠ x }) : #s' ≤ #(s'.biUnion fun x' => (t x').erase a) := by
  have := Classical.decEq ι
  specialize ha (s'.image fun z => z.1)
  rw [image_nonempty, Finset.card_image_of_injective s' Subtype.coe_injective] at ha
  by_cases! he : s'.Nonempty
  · have ha' : #s' < #(s'.biUnion fun x => t x) := by
      convert ha he fun h => by simpa [← h] using mem_univ x using 2
      ext x
      simp only [mem_image, mem_biUnion, SetCoe.exists, exists_and_right,
        exists_eq_right]
    rw [← erase_biUnion]
    by_cases hb : a ∈ s'.biUnion fun x => t x
    · rw [card_erase_of_mem hb]
      exact Nat.le_sub_one_of_lt ha'
    · rw [erase_eq_of_notMem hb]
      exact Nat.le_of_lt ha'
  · subst s'
    simp

theorem hall_hard_inductive_step_A {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (ha : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.succ_pos _)
  have := Classical.decEq ι

  let x := Classical.arbitrary ι
  have tx_ne : (t x).Nonempty := by
    rw [← Finset.card_pos]
    calc
      0 < 1 := Nat.one_pos
      _ ≤ #(.biUnion {x} t) := ht {x}
      _ = (t x).card := by rw [Finset.singleton_biUnion]
  choose y hy using tx_ne

  let ι' := { x' : ι | x' ≠ x }
  let t' : ι' → Finset α := fun x' => (t x').erase y
  have card_ι' : Fintype.card ι' = n :=
    calc
      Fintype.card ι' = Fintype.card ι - 1 := Set.card_ne_eq _
      _ = n := by rw [hn, Nat.add_succ_sub_one, add_zero]
  rcases ih t' card_ι'.le (hall_cond_of_erase y ha) with ⟨f', hfinj, hfr⟩

  refine ⟨fun z => if h : z = x then y else f' ⟨z, h⟩, ?_, ?_⟩
  · rintro z₁ z₂
    have key : ∀ {x}, y ≠ f' x := by
      intro x h
      simpa [t', ← h] using hfr x
    by_cases h₁ : z₁ = x <;> by_cases h₂ : z₂ = x <;>
      simp [h₁, h₂, hfinj.eq_iff, key, key.symm]
  · intro z
    simp only
    split_ifs with hz
    · rwa [hz]
    · specialize hfr ⟨z, hz⟩
      rw [mem_erase] at hfr
      exact hfr.2

theorem hall_cond_of_restrict {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) (s' : Finset (s : Set ι)) :
    #s' ≤ #(s'.biUnion fun a' => t a') := by
  classical
    rw [← card_image_of_injective s' Subtype.coe_injective]
    convert ht (s'.image fun z => z.1) using 1
    apply congr_arg
    ext y
    simp

theorem hall_cond_of_compl {ι : Type u} {t : ι → Finset α} {s : Finset ι}
    (hus : #s = #(s.biUnion t)) (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (s' : Finset (sᶜ : Set ι)) : #s' ≤ #(s'.biUnion fun x' => t x' \ s.biUnion t) := by
  have := Classical.decEq ι
  have disj : Disjoint s (s'.image fun z => z.1) := by
    simp only [disjoint_left, not_exists, mem_image, SetCoe.exists, exists_and_right,
      exists_eq_right]
    intro x hx hc _
    exact absurd hx hc
  have : #s' = #(s ∪ s'.image fun z => z.1) - #s := by
    simp [disj, card_image_of_injective _ Subtype.coe_injective, Nat.add_sub_cancel_left]
  rw [this, hus]
  refine (Nat.sub_le_sub_right (ht _) _).trans ?_
  rw [← card_sdiff_of_subset]
  · gcongr
    intro t
    simp only [mem_biUnion, mem_sdiff, not_exists, mem_image, and_imp, mem_union,
      exists_imp]
    rintro x (hx | ⟨x', hx', rfl⟩) rat hs
    · exact False.elim <| (hs x) <| And.intro hx rat
    · use x', hx', rat, hs
  · apply biUnion_subset_biUnion_of_subset_left
    apply subset_union_left

theorem hall_hard_inductive_step_B {n : ℕ} (hn : Fintype.card ι = n + 1)
    (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t))
    (ih :
      ∀ {ι' : Type u} [Fintype ι'] (t' : ι' → Finset α),
        Fintype.card ι' ≤ n →
          (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
            ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x)
    (s : Finset ι) (hs : s.Nonempty) (hns : s ≠ univ) (hus : #s = #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  have := Classical.decEq ι

  rw [Nat.add_one] at hn
  have card_ι'_le : Fintype.card s ≤ n := by
    apply Nat.le_of_lt_succ
    calc
      Fintype.card s = #s := Fintype.card_coe _
      _ < Fintype.card ι := (card_lt_iff_ne_univ _).mpr hns
      _ = n.succ := hn
  let t' : s → Finset α := fun x' => t x'
  rcases ih t' card_ι'_le (hall_cond_of_restrict ht) with ⟨f', hf', hsf'⟩

  set ι'' := (s : Set ι)ᶜ
  let t'' : ι'' → Finset α := fun a'' => t a'' \ s.biUnion t
  have card_ι''_le : Fintype.card ι'' ≤ n := by
    simp_rw [ι'', ← Nat.lt_succ_iff, ← hn, ← Finset.coe_compl, coe_sort_coe]
    rwa [Fintype.card_coe, card_compl_lt_iff_nonempty]
  rcases ih t'' card_ι''_le (hall_cond_of_compl hus ht) with ⟨f'', hf'', hsf''⟩

  have f''_notMem_biUnion : ∀ (x'') (hx'' : x'' ∉ s), f'' ⟨x'', hx''⟩ ∉ s.biUnion t := by
    intro x'' hx''
    have h := hsf'' ⟨x'', hx''⟩
    rw [mem_sdiff] at h
    exact h.2
  have im_disj :
      ∀ (x' x'' : ι) (hx' : x' ∈ s) (hx'' : x'' ∉ s), f' ⟨x', hx'⟩ ≠ f'' ⟨x'', hx''⟩ := by
    grind
  refine ⟨fun x => if h : x ∈ s then f' ⟨x, h⟩ else f'' ⟨x, h⟩, ?_, ?_⟩
  · refine hf'.dite _ hf'' (@fun x x' => im_disj x x' _ _)
  · intro x
    simp only
    split_ifs with h
    · exact hsf' ⟨x, h⟩
    · exact sdiff_subset (hsf'' ⟨x, h⟩)

end Fintype

variable [Finite ι]

theorem hall_hard_inductive (ht : ∀ s : Finset ι, #s ≤ #(s.biUnion t)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x := by
  cases nonempty_fintype ι
  generalize hn : Fintype.card ι = m
  induction m using Nat.strongRecOn generalizing ι with | ind n ih => _
  rcases n with (_ | n)
  · rw [Fintype.card_eq_zero_iff] at hn
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  · have ih' : ∀ (ι' : Type u) [Fintype ι'] (t' : ι' → Finset α), Fintype.card ι' ≤ n →
        (∀ s' : Finset ι', #s' ≤ #(s'.biUnion t')) →
        ∃ f : ι' → α, Function.Injective f ∧ ∀ x, f x ∈ t' x := by
      intro ι' _ _ hι' ht'
      exact ih _ (Nat.lt_succ_of_le hι') ht' _ rfl
    by_cases! h : ∀ s : Finset ι, s.Nonempty → s ≠ univ → #s < #(s.biUnion t)
    · refine hall_hard_inductive_step_A hn ht (@fun ι' => ih' ι') h
    · rcases h with ⟨s, sne, snu, sle⟩
      exact hall_hard_inductive_step_B hn ht (@fun ι' => ih' ι')
        s sne snu (Nat.le_antisymm (ht _) sle)

end HallMarriageTheorem

abbrev Batch (n : Nat) (X : Type) := Fin n → Option X
abbrev Transcript (k n : Nat) (X : Type) := Fin k → Batch n X
abbrev State (B : Type) := B → Nat → Nat → Prop

def count {X : Type} [Fintype X] (p : X → Prop) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter p).card

def asked {n : Nat} {Q : Type} (q : Batch n Q) : Nat :=
  count fun j => (q j).isSome

def lost {n : Nat} {Q A : Type} (q : Batch n Q) (r : Batch n A) : Nat :=
  count fun j => (q j).isSome ∧ (r j).isNone

def changed {n : Nat} {B Q A : Type} (read : B → Q → A)
    (D : B) (q : Batch n Q) (r : Batch n A) : Nat :=
  count fun j => (r j).isSome ∧ ∃ u, q j = some u ∧ r j ≠ some (read D u)

def admissible {n : Nat} {Q A : Type} (q : Batch n Q) (r : Batch n A) : Prop :=
  ∀ j, q j = none → r j = none

def update {n : Nat} {B Q A : Type} (read : B → Q → A)
    (S : State B) (q : Batch n Q) (r : Batch n A) : State B :=
  fun D p l => S D (changed read D q r + p) (lost q r + l)

def game {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat) :
    Nat → State B → Nat → Prop
  | 0, S, _ => ∃ out, ∀ D, S D 0 0 → out = D
  | k+1, S, cap =>
    ∃ q : Batch n Q, (∀ j u, q j = some u → legal u) ∧ asked q ≤ cap ∧
      ∀ r : Batch n A, admissible q r → game read legal n k (update read S q r) (cap - asked q)

def policy {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n k : Nat)
    (S : State B) (cap : Nat) : Prop :=
  ∃ (f : Fin k → Fin n → Transcript k n A → Option Q) (out : Transcript k n A → B),
    (∀ i j t u, f i j t = some u → legal u) ∧
    (∀ i j s t, (∀ h : Fin k, h < i → ∀ v, s h v = t h v) → f i j s = f i j t) ∧
    (∀ t, (Finset.univ.sum fun i => asked (fun j => f i j t)) ≤ cap) ∧
    ∀ D t, (∀ i, admissible (fun j => f i j t) (t i)) →
      S D (Finset.univ.sum fun i => changed read D (fun j => f i j t) (t i))
        (Finset.univ.sum fun i => lost (fun j => f i j t) (t i)) → out t = D

lemma count_prod {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y → Prop) :
    count p = Finset.univ.sum (fun x => count (fun y => p (x,y))) := by
  classical
  let F := Finset.univ.filter p
  have he : ∀ x : X, (F.filter (fun xy => xy.1 = x)).card =
      count (fun y => p (x,y)) := by
    intro x
    unfold count
    let emb : Y ↪ X × Y := ⟨fun y => (x,y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hset : F.filter (fun xy => xy.1 = x) =
        (Finset.univ.filter (fun y => p (x,y))).map emb := by
      ext ⟨a,b⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨b, hp, rfl⟩
      · rintro ⟨y, hp, he⟩
        change (x,y) = (a,b) at he
        cases he
        exact ⟨hp, rfl⟩
    rw [hset, Finset.card_map]
  change F.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  exact Finset.sum_congr rfl (fun x _ => he x)

lemma game_iff_policy {B Q A : Type} (read : B → Q → A) (legal : Q → Prop)
    (n k : Nat) (S : State B) (cap : Nat) :
    game read legal n k S cap ↔ policy read legal n k S cap := by
  classical
  induction k generalizing S cap with
  | zero =>
    constructor
    · rintro ⟨out, ho⟩
      exact ⟨fun i => Fin.elim0 i, fun _ => out, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, by simp, fun D t _ h => ho D (by simpa using h)⟩
    · rintro ⟨f, out, _, _, _, hf⟩
      let t : Transcript 0 n A := fun i => Fin.elim0 i
      exact ⟨out t, fun D h => hf D t (fun i => Fin.elim0 i) (by simpa using h)⟩
  | succ k ih =>
    constructor
    · rintro ⟨q, hq, hcap, hrest⟩
      have cont (r : Batch n A) {hr : admissible q r} :=
        (ih (update read S q r) (cap - asked q)).1 (hrest r hr)
      have allCont (r : Batch n A) :
          ∃ (f : Fin k → Fin n → Transcript k n A → Option Q)
            (out : Transcript k n A → B),
            (∀ i j t u, f i j t = some u → legal u) ∧
            (∀ i j s t, (∀ h : Fin k, h < i → ∀ v, s h v = t h v) → f i j s = f i j t) ∧
            (∀ t, (Finset.univ.sum fun i => asked (fun j => f i j t)) ≤ cap - asked q) ∧
            (admissible q r → ∀ D t, (∀ i, admissible (fun j => f i j t) (t i)) →
              update read S q r D
                (Finset.univ.sum fun i => changed read D (fun j => f i j t) (t i))
                (Finset.univ.sum fun i => lost (fun j => f i j t) (t i)) → out t = D) := by
        by_cases hr : admissible q r
        · obtain ⟨f, out, hl, ht, hb, hd⟩ := cont r (hr := hr)
          exact ⟨f, out, hl, ht, hb, fun _ => hd⟩
        · have emptyAd : admissible q (fun _ => none : Batch n A) := fun _ _ => rfl
          obtain ⟨f, out, _, _, _, _⟩ := cont _ (hr := emptyAd)
          refine ⟨fun _ _ _ => none, out, by simp, by simp, ?_, fun hh => (hr hh).elim⟩
          simp [asked, count]
      choose f out hl ht hb hd using allCont
      refine ⟨fun i j t => Fin.cases (q j) (fun h => f (t 0) h j (Fin.tail t)) i,
        fun t => out (t 0) (Fin.tail t), ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun h => ?_) i
        · simpa using hq
        · intro j t u hu
          exact hl (t 0) h j (Fin.tail t) u hu
      · intro i
        refine Fin.cases ?_ (fun h => ?_) i
        · simp
        · intro j s t hst
          have hzero : s 0 = t 0 := funext (hst 0 (Fin.succ_pos h))
          simp only [Fin.cases_succ, hzero]
          apply ht
          intro x hx v
          exact hst x.succ (Fin.succ_lt_succ_iff.mpr hx) v
      · intro t
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        change asked q + (Finset.univ.sum fun i => asked (fun j => f (t 0) i j (Fin.tail t))) ≤ cap
        have hb' := hb (t 0) (Fin.tail t)
        omega
      · intro D t ha hS
        apply hd (t 0) (ha 0) D (Fin.tail t) (fun i => ha i.succ)
        simpa only [update, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.tail] using hS
    · rintro ⟨f, out, hl, ht, hb, hd⟩
      let q : Batch n Q := fun j => f 0 j (fun _ _ => none)
      have hq (t : Transcript (k+1) n A) (j : Fin n) : f 0 j t = q j :=
        ht 0 j _ _ (fun h hh => (Fin.not_lt_zero h hh).elim)
      have hcap : asked q ≤ cap := by
        have hh := hb (fun _ _ => none)
        rw [Fin.sum_univ_succ] at hh
        exact (Nat.le_add_right _ _).trans hh
      refine ⟨q, fun j u hu => hl 0 j _ u hu, hcap, ?_⟩
      intro r hr
      apply (ih _ _).2
      refine ⟨fun i j t => f i.succ j (Fin.cons r t), fun t => out (Fin.cons r t),
        fun i j t u => hl i.succ j _ u, ?_, ?_, ?_⟩
      · intro i j s t hst
        apply ht
        intro h
        refine Fin.cases ?_ (fun x => ?_) h
        · simp
        · intro hx v
          simpa only [Fin.cons_succ] using hst x (Fin.succ_lt_succ_iff.mp hx) v
      · intro t
        have h := hb (Fin.cons r t)
        rw [Fin.sum_univ_succ] at h
        simp only [hq] at h
        change asked q + (Finset.univ.sum fun i : Fin k => asked (fun j => f i.succ j (Fin.cons r t))) ≤ cap at h
        change (Finset.univ.sum fun i : Fin k => asked (fun j => f i.succ j (Fin.cons r t))) ≤ cap - asked q
        omega
      · intro D t ha hS
        apply hd D (Fin.cons r t)
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa only [hq, Fin.cons_zero] using hr
          · simpa only [Fin.cons_succ] using ha i
        · simpa only [update, Fin.sum_univ_succ, hq, Fin.cons_zero, Fin.cons_succ] using hS

def score {a b : Nat} (s : Board a b) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0

def matchSize {a b : Nat} (H : Board a b) : Nat := H.powerset.sup score

def isMatching {a b : Nat} (M : Board a b) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card

lemma card_le_matchSize {a b : Nat} {H M : Board a b} (hM : M ⊆ H)
    (hm : isMatching M) : M.card ≤ matchSize H := by
  have hs : score M = M.card := by
    unfold isMatching at hm
    unfold score
    exact if_pos hm
  rw [← hs]
  exact Finset.le_sup (f := score) (Finset.mem_powerset.mpr hM)

lemma matching_attains {a b : Nat} (H : Board a b) :
    ∃ M ⊆ H, isMatching M ∧ M.card = matchSize H := by
  have hh : H.powerset.Nonempty := ⟨∅, by simp⟩
  obtain ⟨M, hM, he⟩ := Finset.exists_mem_eq_sup H.powerset hh score
  change matchSize H = score M at he
  by_cases hm : isMatching M
  · refine ⟨M, Finset.mem_powerset.mp hM, hm, ?_⟩
    unfold isMatching at hm
    simpa only [score, if_pos hm] using he.symm
  · refine ⟨∅, Finset.empty_subset _, by simp [isMatching], ?_⟩
    unfold isMatching at hm
    simpa only [score, if_neg hm, Finset.card_empty] using he.symm

def neighborhood {a b : Nat} (H : Board a b) (S : Finset (Fin a)) : Finset (Fin b) :=
  S.biUnion fun i => Finset.univ.filter fun j => (i,j) ∈ H

lemma mem_neighborhood {a b : Nat} {H : Board a b} {S : Finset (Fin a)} {j : Fin b} :
    j ∈ neighborhood H S ↔ ∃ i ∈ S, (i,j) ∈ H := by
  simp [neighborhood]

def covers {a b : Nat} (C : Mask a b) (H : Board a b) : Prop :=
  ∀ i j, (i,j) ∈ H → Sum.inl i ∈ C ∨ Sum.inr j ∈ C

lemma small_cover {a b : Nat} {H : Board a b} (hH : H.Nonempty) :
    ∃ C : Mask a b, covers C H ∧ C.card ≤ matchSize H := by
  classical
  obtain ⟨p, hp⟩ := hH

  let deficiency (S : Finset (Fin a)) : Nat := S.card - (neighborhood H S).card
  let all := (Finset.univ : Finset (Fin a)).powerset
  let d := all.sup deficiency
  have hm : ∃ S : Finset (Fin a), d = deficiency S ∧ (neighborhood H S).card ≤ S.card := by
    by_cases h0 : d = 0
    · exact ⟨∅, by simp [h0, deficiency, neighborhood], by simp [neighborhood]⟩
    · obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup all ⟨∅, by simp [all]⟩ deficiency
      change d = S.card - (neighborhood H S).card at hS
      exact ⟨S, hS, by omega⟩
  obtain ⟨S, hd, hNS⟩ := hm
  let L : Fin a ↪ Site a b := ⟨Sum.inl, Sum.inl_injective⟩
  let R : Fin b ↪ Site a b := ⟨Sum.inr, Sum.inr_injective⟩
  let C : Mask a b := (Finset.univ \ S).map L ∪ (neighborhood H S).map R
  refine ⟨C, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ S
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨j, mem_neighborhood.mpr ⟨i, hi, hij⟩, rfl⟩))
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, by simp [hi], rfl⟩))
  let real : Fin b ↪ Sum (Fin b) (Fin d) := ⟨Sum.inl, Sum.inl_injective⟩
  let dummy : Fin d ↪ Sum (Fin b) (Fin d) := ⟨Sum.inr, Sum.inr_injective⟩
  let ds := (Finset.univ : Finset (Fin d)).map dummy
  let t (i : Fin a) := (neighborhood H {i}).map real ∪ ds
  have dis (X : Finset (Fin b)) : Disjoint (X.map real) ds := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hy
    change Sum.inr k = (Sum.inl j : Sum (Fin b) (Fin d)) at hk
    cases hk
  have cardDs : ds.card = d := by simp [ds]
  have hall : ∀ U : Finset (Fin a), U.card ≤ (U.biUnion t).card := by
    intro U
    by_cases he : U = ∅
    · simp [he]
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hU : U.biUnion t = (neighborhood H U).map real ∪ ds := by
        ext x
        simp only [t, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
          mem_neighborhood, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, ⟨j, ⟨k, he, hk⟩, rfl⟩ | hx⟩
          subst k
          · exact Or.inl ⟨j, ⟨i, hi, hk⟩, rfl⟩
          · exact Or.inr hx
        · rintro (⟨j, ⟨i, hi, hj⟩, rfl⟩ | hx)
          · exact ⟨i, hi, Or.inl ⟨j, ⟨i, rfl, hj⟩, rfl⟩⟩
          · exact ⟨i₀, hi₀, Or.inr hx⟩
      have hu : deficiency U ≤ d := Finset.le_sup (f := deficiency) (by simp [all])
      rw [hU, Finset.card_union_of_disjoint (dis _), Finset.card_map, cardDs]
      change U.card - (neighborhood H U).card ≤ d at hu
      omega
  obtain ⟨f, hf, hft⟩ := HallMarriageTheorem.hall_hard_inductive hall
  let G := Finset.univ.filter fun i : Fin a => ∃ j : Fin b, f i = Sum.inl j
  let jval (i : Fin a) : Fin b := match f i with | .inl j => j | .inr _ => p.2
  have hjval {i : Fin a} (hi : i ∈ G) : f i = Sum.inl (jval i) := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    simp [jval, hj]
  let M := G.image fun i => (i,jval i)
  have hMH : M ⊆ H := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp (hft i) with ht | ht
    · obtain ⟨j, hj, he⟩ := Finset.mem_map.mp ht
      have hj' : j = jval i := Sum.inl.inj (he.trans (hjval hi))
      obtain ⟨k, hk, hkj⟩ := mem_neighborhood.mp hj
      have hk' : k = i := Finset.mem_singleton.mp hk
      simpa [hj', hk'] using hkj
    · obtain ⟨k, _, he⟩ := Finset.mem_map.mp ht
      have heq : Sum.inr k = Sum.inl (jval i) := he.trans (hjval hi)
      cases heq
  have hcard : M.card = G.card := Finset.card_image_of_injective _
    (fun _ _ he => (Prod.mk.inj he).1)
  have hmatch : isMatching M := by
    unfold isMatching
    simp only [M, Finset.image_image, Function.comp_def, Finset.image_id', hcard, and_self, true_and]
    letI : DecidableEq (Fin b) := fun x y => Classical.propDecidable (x = y)
    refine Finset.card_image_of_injOn ?_
    intro i hi k hk he
    exact hf ((hjval hi).trans ((congrArg Sum.inl he).trans (hjval hk).symm))
  have hbad : (Finset.univ \ G).card ≤ d := by
    rw [← Finset.card_image_of_injective (Finset.univ \ G) hf]
    apply Nat.le_trans _ cardDs.le
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hng := (Finset.mem_sdiff.mp hi).2
    cases he : f i with
    | inl j => exact (hng (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, he⟩)).elim
    | inr k => exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hbad
  have hdis : Disjoint ((Finset.univ \ S).map L) ((neighborhood H S).map R) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
    change Sum.inr j = (Sum.inl i : Site a b) at hj
    cases hj
  have hCS : C.card = a - S.card + (neighborhood H S).card := by
    simp [C, Finset.card_union_of_disjoint hdis,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hSle : S.card ≤ a := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have hGle : G.card ≤ a := by simpa using Finset.card_le_card (Finset.subset_univ G)
  have hmax := card_le_matchSize hMH hmatch
  change d = S.card - (neighborhood H S).card at hd
  omega

def win {I : Type} [Fintype I] : Nat → (I → Nat) → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => (I → Nat) → Nat → Nat → Nat → Prop)
    (fun g E _ _ => ∀ i, E < g i)
    (fun _ prev g E Z cap => ∃ r : I → Nat, Finset.univ.sum r ≤ cap ∧
      ∀ l v : I → Nat, (∀ i, l i ≤ r i ∧ v i ≤ r i-l i ∧ 2*v i ≤ g i+(r i-l i)) →
      Finset.univ.sum l ≤ Z → Finset.univ.sum v ≤ E →
      prev (fun i => g i+(r i-l i)-2*v i) (E-Finset.univ.sum v)
        (Z-Finset.univ.sum l) (cap-Finset.univ.sum r))

lemma count_le_card {X : Type} [Fintype X] {p : X → Prop} {s : Finset X}
    (h : ∀ x, p x → x ∈ s) : count p ≤ s.card := by
  apply Finset.card_le_card
  simpa [Finset.subset_iff, count] using h

def fiber {I : Type} {n : Nat} (tag : Fin n → Option I) (i : I) : Finset (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun j => tag j = some i

lemma mem_fiber {I : Type} {n : Nat} (tag : Fin n → Option I) (i : I) (j : Fin n) :
    j ∈ fiber tag i ↔ tag j = some i := by simp [fiber]

lemma sum_fiber {I X : Type} [Fintype I] {n : Nat}
    (q : Batch n X) (τ : X → Option I) :
    (Finset.univ.sum fun i => (fiber (fun j => (q j).bind τ) i).card) ≤ asked q := by
  classical
  let tag := fun j => (q j).bind τ
  rw [← Finset.card_biUnion]
  · unfold asked count
    apply Finset.card_le_card
    intro j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    have he := (mem_fiber tag i j).mp hi
    have hq : (q j).isSome := by
      cases hh : q j <;> simp_all [tag]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq
  · intro i _ k _ hne
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact hne (Option.some.inj ((mem_fiber tag i j).mp hj |>.symm.trans ((mem_fiber tag k j).mp hk)))

lemma lower_batch {I B Q A : Type} [Fintype I] {n : Nat}
    (read : B → Q → A) (base : B) (single : I → B) (τ : Q → Option I)
    (stable : ∀ u i, τ u ≠ some i → read (single i) u = read base u)
    (q : Batch n Q) (l v : I → Nat)
    (hlv : ∀ i, l i ≤ (fiber (fun j => (q j).bind τ) i).card ∧
      v i ≤ (fiber (fun j => (q j).bind τ) i).card - l i) :
    ∃ ans : Batch n A, admissible q ans ∧ lost q ans ≤ Finset.univ.sum l ∧
      changed read base q ans ≤ Finset.univ.sum v ∧
      ∀ i, changed read (single i) q ans ≤ (Finset.univ.sum v - v i) +
        ((fiber (fun j => (q j).bind τ) i).card - l i - v i) := by
  classical
  let tag := fun j => (q j).bind τ
  let F := fiber tag
  have lossExists (i : I) := Finset.exists_subset_card_eq (hlv i).1
  choose L hL cardL using lossExists
  have downExists (i : I) : ∃ V ⊆ F i \ L i, V.card = v i := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_sdiff_of_subset (hL i), cardL i]
    exact (hlv i).2
  choose V hV cardV using downExists
  let LL := Finset.univ.biUnion L
  let VV := Finset.univ.biUnion V
  have cardLL : LL.card ≤ Finset.univ.sum l := by
    exact Finset.card_biUnion_le.trans (by simp only [cardL]; exact le_rfl)
  have cardVV : VV.card ≤ Finset.univ.sum v := by
    exact Finset.card_biUnion_le.trans (by simp only [cardV]; exact le_rfl)
  have inLL (i : I) : L i ⊆ LL := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have inVV (i : I) : V i ⊆ VV := fun j hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  have tagV {i : I} {j : Fin n} (hj : j ∈ V i) : tag j = some i :=
    (mem_fiber tag i j).mp (Finset.mem_sdiff.mp (hV i hj)).1
  let ans : Batch n A := fun j => (q j).bind fun u =>
    if j ∈ LL then none else
      some (match τ u with
        | none => read base u
        | some i => if j ∈ V i then read (single i) u else read base u)
  refine ⟨ans, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [ans, hj]
  · apply Nat.le_trans _ cardLL
    apply count_le_card
    rintro j ⟨hq, hr⟩
    by_contra hj
    cases he : q j <;> simp_all [ans]
  · apply Nat.le_trans _ cardVV
    apply count_le_card
    rintro j ⟨hr, u, hq, hne⟩
    have hn : j ∉ LL := by
      intro h
      simp [ans, hq, h] at hr
    cases ht : τ u with
    | none => exact (hne (by simp [ans, hn, hq, ht])).elim
    | some k =>
      by_cases hv : j ∈ V k
      · exact inVV k hv
      · exact (hne (by simp [ans, hn, hq, ht, hv])).elim
  · intro i

    let A := (F i \ L i) \ V i
    have cardA : A.card = (F i).card - l i - v i := by
      rw [Finset.card_sdiff_of_subset (hV i), Finset.card_sdiff_of_subset (hL i), cardL, cardV]
    have hh : ((VV \ V i) ∪ A).card ≤ (Finset.univ.sum v - v i) + A.card := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_sdiff_of_subset (inVV i), cardV]
      exact Nat.add_le_add_right (Nat.sub_le_sub_right cardVV _) _
    rw [← cardA]
    apply Nat.le_trans _ hh
    apply count_le_card
    rintro j ⟨hr, u, hq, hne⟩
    have hn : j ∉ LL := by
      intro h
      simp [ans, hq, h] at hr
    cases ht : τ u with
    | none =>
      have he := stable u i (by simp [ht])
      exact (hne (by simp [ans, hn, hq, ht, he])).elim
    | some k =>
      by_cases hi : k = i
      · subst k
        have hf : j ∈ F i := (mem_fiber tag i j).mpr (by simp [tag, hq, ht])
        have hd : j ∉ V i := by
          intro hd
          exact hne (by simp [ans, hn, hq, ht, hd])
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hf, fun h => hn (inLL i h)⟩, hd⟩)
      · have he := stable u i (by simpa [ht] using hi)
        by_cases hv : j ∈ V k
        · have hd : j ∉ V i := fun h => hi (Option.some.inj ((tagV hv).symm.trans (tagV h)))
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inVV k hv, hd⟩)
        · exact (hne (by simp [ans, hn, hq, ht, hv, he])).elim

lemma game_lower {I B Q A : Type} [Fintype I]
    (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (base : B) (single : I → B) (distinct : ∀ i, base ≠ single i)
    (τ : Q → Option I) (stable : ∀ u i, τ u ≠ some i → read (single i) u = read base u) :
    ∀ k S cap g E Z target, game read legal n k S cap → cap ≤ target →
      (∀ p l, p ≤ E → l ≤ Z → S base p l) →
      (∀ i p l, p + g i ≤ E → l ≤ Z → S (single i) p l) →
      win k g E Z target := by
  classical
  intro k
  induction k with
  | zero =>
    rintro S cap g E Z target ⟨out, hout⟩ _ hb hs
    intro i
    by_contra! he
    have hb' := hout base (hb 0 0 (Nat.zero_le _) (Nat.zero_le _))
    have hs' := hout (single i) (hs i 0 0 (by simpa using he) (Nat.zero_le _))
    exact distinct i (hb'.symm.trans hs')
  | succ k ih =>
    rintro S cap g E Z target ⟨q, hq, hcap, hgame⟩ htarget hb hs
    let r := fun i => (fiber (fun j => (q j).bind τ) i).card
    have hrs : Finset.univ.sum r ≤ asked q := sum_fiber q τ
    refine ⟨r, hrs.trans (hcap.trans htarget), ?_⟩
    intro l v hlv hZ hE
    obtain ⟨ans, hadm, hl, hbase, hsingle⟩ := lower_batch read base single τ stable q l v
      (fun i => ⟨(hlv i).1, (hlv i).2.1⟩)
    apply ih _ (cap - asked q) _ _ _ _ (hgame ans hadm)
    · omega
    · intro p d hp hd
      apply hb <;> omega
    · intro i p d hp hd
      have hv : v i ≤ Finset.univ.sum v :=
        Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hi := hlv i
      have hc := hsingle i
      change l i ≤ r i ∧ v i ≤ r i - l i ∧ 2 * v i ≤ g i + (r i - l i) at hi
      change changed read (single i) q ans ≤ _ + (r i - l i - v i) at hc
      apply hs i <;> omega

def kept {A : Type} (xs : List (Option A)) : Nat := xs.countP Option.isSome

def erased {A : Type} (xs : List (Option A)) : Nat := xs.countP Option.isNone

def errors {A : Type} [DecidableEq A] (a : A) (xs : List (Option A)) : Nat :=
  xs.countP (fun x => x.isSome && decide (x ≠ some a))

def mismatch {A : Type} [DecidableEq A] (x : Option A) (g : Nat) (a : A) : Nat :=
  if x = some a then 0 else g

def cancel {A : Type} [DecidableEq A] (x : Option A) (g : Nat) :
    List (Option A) → Option A × Nat × Nat
  | [] => (x, g, 0)
  | none :: xs => cancel x g xs
  | some b :: xs =>
      if g = 0 then cancel (some b) 1 xs
      else if x = some b then cancel x (g+1) xs
      else let res := cancel x (g-1) xs
           (res.1, res.2.1, res.2.2 + 1)

lemma kept_erased {A : Type} (xs : List (Option A)) : kept xs + erased xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [kept, erased, List.countP_cons] at * <;> omega

lemma cancel_spec {A : Type} [DecidableEq A] (a : A) (x : Option A) (g : Nat)
    (xs : List (Option A)) :
    let res := cancel x g xs
    res.2.2 ≤ kept xs ∧
      res.2.1 + 2 * res.2.2 = g + kept xs ∧
      res.2.2 + mismatch res.1 res.2.1 a ≤ mismatch x g a + errors a xs := by
  dsimp only
  induction xs generalizing x g with
  | nil => simp [cancel, kept, errors]
  | cons r xs ih =>
    cases r with
    | none => simpa [cancel, kept, errors, List.countP_cons] using ih x g
    | some b =>
      have hk : kept (some b :: xs) = kept xs + 1 := by simp [kept, List.countP_cons]
      have he0 (he : b = a) : errors a (some b :: xs) = errors a xs := by
        simp [errors, List.countP_cons, he]
      have he1 (he : b ≠ a) : errors a (some b :: xs) = errors a xs + 1 := by
        simp [errors, List.countP_cons, he]
      rw [hk]
      by_cases hg : g = 0
      · subst g
        simp only [cancel, if_pos rfl, if_true]
        obtain ⟨hv, hb, hm⟩ := ih (some b) 1
        refine ⟨by omega, by omega, ?_⟩
        have hz : mismatch x 0 a = 0 := by simp [mismatch]
        rw [hz, zero_add]
        by_cases he : b = a
        · rw [he0 he]
          simpa [mismatch, he] using hm
        · rw [he1 he]
          simpa [mismatch, he, Nat.add_comm] using hm
      · by_cases hx : x = some b
        · simp only [cancel, if_neg hg, if_pos hx]
          obtain ⟨hv, hb, hm⟩ := ih x (g+1)
          refine ⟨by omega, by omega, ?_⟩
          by_cases he : b = a
          · rw [he0 he]
            simpa [mismatch, hx, he] using hm
          · rw [he1 he]
            simpa [mismatch, hx, he, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hm
        · simp only [cancel, if_neg hg, if_neg hx]
          obtain ⟨hv, hb, hm⟩ := ih x (g-1)
          refine ⟨by omega, by omega, ?_⟩
          by_cases he : b = a
          · have hxa : x ≠ some a := by simpa [he] using hx
            rw [he0 he]
            simp only [mismatch, if_neg hxa] at hm ⊢
            omega
          · rw [he1 he]
            by_cases hxa : x = some a
            · simp only [mismatch, if_pos hxa] at hm ⊢
              omega
            · simp only [mismatch, if_neg hxa] at hm ⊢
              omega

lemma count_congr {X : Type} [Fintype X] {p q : X → Prop} (h : ∀ x, p x ↔ q x) :
    count p = count q :=
  congrArg count (funext fun x => propext (h x))

lemma count_embedding {X Y : Type} [Fintype X] [Fintype Y] (f : X ↪ Y) (p : Y → Prop)
    (h : ∀ y, p y → ∃ x, f x = y) : count p = count (fun x => p (f x)) := by
  classical
  unfold count
  rw [← Finset.card_map f]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy => by obtain ⟨x, rfl⟩ := h y hy; exact ⟨x, hy, rfl⟩,
    fun ⟨x, hx, he⟩ => he ▸ hx⟩

lemma count_sigma {I : Type} [Fintype I] {r : I → Nat} (p : (Σ i, Fin (r i)) → Prop) :
    count p = Finset.univ.sum (fun i => count (fun j => p ⟨i,j⟩)) := by
  classical
  unfold count
  simp only [Finset.card_filter]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

lemma count_ofFn {A : Type} {n : Nat} (f : Fin n → A) (p : A → Bool) :
    (List.ofFn f).countP p = count (fun j => p (f j) = true) := by
  rw [List.countP_ofFn]
  unfold count
  congr 1
  ext j
  simp only [Finset.mem_filter]

lemma count_true {X : Type} [Fintype X] : count (fun _ : X => True) = Fintype.card X := by
  simp [count]

lemma game_constant {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (out : B) : ∀ k (S : State B) cap, (∀ D p d, S D p d → out = D) → game read legal n k S cap := by
  intro k
  induction k with
  | zero => exact fun S cap h => ⟨out, fun D => h D 0 0⟩
  | succ k ih =>
    intro S cap h
    refine ⟨fun _ => none, by simp, by simp [asked, count], ?_⟩
    exact fun r hr => ih _ _ (fun D p d hD => h D _ _ hD)

lemma game_upper {I B Q A : Type} [Fintype I] [DecidableEq A] (read : B → Q → A)
    (legal : Q → Prop) (n : Nat) (query : I → Q) (hlegal : ∀ i, legal (query i))
    (valid : B → Prop) (defaultOut : B)
    (separates : ∀ D D', valid D → valid D' →
      (∀ i, read D (query i) = read D' (query i)) → D = D') :
    ∀ k S cap (x : I → Option A) g E Z, win k g E Z cap → cap ≤ n →
      (∀ D p d, S D p d → valid D ∧ d ≤ Z ∧
        p + Finset.univ.sum (fun i => mismatch (x i) (g i) (read D (query i))) ≤ E) →
      game read legal n k S cap := by
  classical
  intro k
  induction k with
  | zero =>
    intro S cap x g E Z hwin _ hS
    have hu : ∀ D D', S D 0 0 → S D' 0 0 → D = D' := by
      intro D D' hD hD'
      obtain ⟨hv, _, hE⟩ := hS D 0 0 hD
      obtain ⟨hv', _, hE'⟩ := hS D' 0 0 hD'
      apply separates D D' hv hv'
      have agrees (T : B) (ht : 0 + Finset.univ.sum
          (fun i => mismatch (x i) (g i) (read T (query i))) ≤ E) (i : I) :
          x i = some (read T (query i)) := by
        by_contra hn
        have hs := Finset.single_le_sum
          (f := fun j => mismatch (x j) (g j) (read T (query j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have hi := hwin i
        have he : mismatch (x i) (g i) (read T (query i)) = g i := if_neg hn
        rw [he] at hs
        omega
      intro i
      exact Option.some.inj ((agrees D hE i).symm.trans (agrees D' hE' i))
    by_cases hex : ∃ D, S D 0 0
    · obtain ⟨D, hD⟩ := hex
      exact ⟨D, fun D' hD' => hu D D' hD hD'⟩
    · exact ⟨defaultOut, fun D hD => (hex ⟨D, hD⟩).elim⟩
  | succ k ih =>
    rintro S cap x g E Z ⟨r, hrc, hwin⟩ hcap hS
    let P := Σ i, Fin (r i)
    have hcard : Fintype.card P = Finset.univ.sum r := by simp [P, Fintype.card_sigma]
    let em : P ↪ Fin n := (Fintype.equivFin P).toEmbedding.trans
      (Fin.castLEEmb (hcard.le.trans (hrc.trans hcap)))
    let q : Batch n Q := fun j =>
      if h : ∃ p : P, em p = j then some (query h.choose.1) else none
    have qs (p : P) : q (em p) = some (query p.1) := by
      have h : ∃ p' : P, em p' = em p := ⟨p, rfl⟩
      have he : h.choose = p := em.injective h.choose_spec
      simp [q, dif_pos h, he]
    have rangeQ (j : Fin n) (h : (q j).isSome) : ∃ p : P, em p = j := by
      by_contra hn
      simp [q, hn] at h
    have askedQ : asked q = Finset.univ.sum r := by
      unfold asked
      rw [count_embedding em _ rangeQ, ← hcard, ← count_true]
      apply count_congr
      simp [qs]
    refine ⟨q, ?_, askedQ ▸ hrc, ?_⟩
    · intro j u hu
      obtain ⟨p, rfl⟩ := rangeQ j (by simp [hu])
      rw [qs] at hu
      exact Option.some.inj hu ▸ hlegal p.1
    · intro ans hadm
      let xs (i : I) := List.ofFn fun j : Fin (r i) => ans (em ⟨i,j⟩)
      let l := fun i => erased (xs i)
      let c := fun i => cancel (x i) (g i) (xs i)
      let v := fun i => (c i).2.2
      let x' := fun i => (c i).1
      let g' := fun i => (c i).2.1
      have hlost : lost q ans = Finset.univ.sum l := by
        unfold lost
        rw [count_embedding em _ (fun j h => rangeQ j h.1), count_sigma]
        apply Finset.sum_congr rfl
        intro i _
        simp only [l, xs, erased, count_ofFn, qs, Option.isSome_some, true_and]
      have hchanged (D : B) : changed read D q ans =
          Finset.univ.sum (fun i => errors (read D (query i)) (xs i)) := by
        unfold changed
        have hrange (j : Fin n) (h : (ans j).isSome ∧
            ∃ u, q j = some u ∧ ans j ≠ some (read D u)) : ∃ p : P, em p = j := by
          obtain ⟨_, u, hu, _⟩ := h
          exact rangeQ j (by simp [hu])
        rw [count_embedding em _ hrange, count_sigma]
        apply Finset.sum_congr rfl
        intro i _
        simp only [xs, errors, count_ofFn, qs]
        apply count_congr
        intro j
        simp
      have hlen (i : I) : kept (xs i) + l i = r i := by
        simpa [l, xs] using kept_erased (xs i)
      have hspec (D : B) (i : I) :
          v i + mismatch (x' i) (g' i) (read D (query i)) ≤
            mismatch (x i) (g i) (read D (query i)) + errors (read D (query i)) (xs i) :=
        (cancel_spec (read D (query i)) (x i) (g i) (xs i)).2.2
      have hb (D : B) (i : I) : v i ≤ kept (xs i) ∧ g' i + 2 * v i = g i + kept (xs i) := by
        obtain ⟨h₁, h₂, _⟩ := cancel_spec (read D (query i)) (x i) (g i) (xs i)
        exact ⟨h₁, h₂⟩
      have hg' : g' = (fun i => g i + (r i - l i) - 2*v i) := by
        funext i
        have hh := (hb defaultOut i).2
        have hl := hlen i
        omega
      have casesFit (D : B) (p d : Nat) (h : update read S q ans D p d) :
          valid D ∧ lost q ans + d ≤ Z ∧
          (Finset.univ.sum v) + (p + Finset.univ.sum (fun i =>
            mismatch (x' i) (g' i) (read D (query i)))) ≤ E := by
        obtain ⟨hD, hd, hp⟩ := hS _ _ _ h
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I))
          (fun i _ => hspec D i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hchanged D] at hs
        change Finset.univ.sum v + (Finset.univ.sum fun i =>
          mismatch (x' i) (g' i) (read D (query i))) ≤
          (Finset.univ.sum fun i => mismatch (x i) (g i) (read D (query i))) +
            changed read D q ans at hs
        exact ⟨hD, hd, by omega⟩
      by_cases hl : Finset.univ.sum l ≤ Z
      · by_cases hv : Finset.univ.sum v ≤ E
        · have hw := hwin l v (fun i => by
            obtain ⟨h₁, h₂⟩ := hb defaultOut i
            have h₃ := hlen i
            exact ⟨by omega, by omega, by omega⟩) hl hv
          rw [← hg', ← askedQ] at hw
          apply ih _ _ x' g' _ _ hw (Nat.sub_le _ _ |>.trans hcap)
          intro D p d h
          obtain ⟨hD, hd, hp⟩ := casesFit D p d h
          rw [hlost] at hd
          exact ⟨hD, by omega, by omega⟩
        · have impossible : ∀ D p d, ¬ update read S q ans D p d := by
            intro D p d h
            have hh := (casesFit D p d h).2.2
            omega
          exact game_constant read legal n defaultOut _ _ _ (fun D p d h => (impossible D p d h).elim)
      · have impossible : ∀ D p d, ¬ update read S q ans D p d := by
          intro D p d h
          have hh := (casesFit D p d h).2.1
          rw [hlost] at hh
          omega
        exact game_constant read legal n defaultOut _ _ _ (fun D p d h => (impossible D p d h).elim)

lemma game_indistinct {B Q A : Type} (read : B → Q → A) (legal : Q → Prop) (n : Nat)
    (D D' : B) (same : ∀ u, legal u → read D u = read D' u) :
    ∀ k (S : State B) cap, game read legal n k S cap → S D 0 0 → S D' 0 0 → D = D' := by
  intro k
  induction k with
  | zero =>
    rintro S cap ⟨out, ho⟩ hd hd'
    exact (ho D hd).symm.trans (ho D' hd')
  | succ k ih =>
    rintro S cap ⟨q, hq, hcap, hg⟩ hd hd'
    let r : Batch n A := fun j => (q j).map (read D)
    have ha : admissible q r := fun j hj => by simp [r, hj]
    have hl : lost q r = 0 := by
      have hfalse (j : Fin n) : ¬ ((q j).isSome ∧ (r j).isNone) := by
        cases e : q j <;> simp [r, e]
      unfold lost
      rw [count_congr (q := fun _ => False) (fun j => iff_false_intro (hfalse j))]
      simp [count]
    have hc (T : B) (ht : ∀ u, legal u → read D u = read T u) : changed read T q r = 0 := by
      have hfalse (j : Fin n) : ¬ ((r j).isSome ∧
          ∃ u, q j = some u ∧ r j ≠ some (read T u)) := by
        cases e : q j with
        | none => simp [r, e]
        | some u => simp [r, e, ht u (hq j u e)]
      simp [changed, count, hfalse]
    apply ih _ _ (hg r ha)
    · simpa [update, hl, hc D (fun _ _ => rfl)] using hd
    · simpa [update, hl, hc D' same] using hd'

lemma pins_of_zero_width {a b : Nat} {u : Pin a b} (hu : pinWidth u ≤ 0) :
    ∀ v, u v = none := by
  unfold pinWidth at hu
  have hz := Finset.card_eq_zero.mp (Nat.le_zero.mp hu)
  intro v
  have ht : ¬ (u v).isSome := by
    intro h
    have hm' : v ∈ (@Finset.filter _ (fun v => (u v).isSome)
        (fun P => Classical.propDecidable _) (Finset.univ : Mask a b)) := by
      simp [h]
    simpa [hz] using hm'
  simpa using ht

lemma answer_unpinned {a b : Nat} (D : Board a b) {u : Pin a b}
    (hu : ∀ v, u v = none) : answer D u = some (∅, Finset.univ) := by
  have hc : compatible D u := by simp [compatible, hu]
  rw [answer_of_compatible hc]
  congr 2
  · ext v
    cases v <;> simp [lower_left, lower_right, hu]
  · ext v
    cases v <;> simp [upper_left, upper_right, hu]

def initial {a b : Nat} (H : Board a b) (e z : Nat) : State (Board a b) :=
  fun D p d => D ⊆ H ∧ p ≤ e ∧ d ≤ z

lemma cover_index {a b : Nat} {H : Board a b} (hH : H.Nonempty) :
    ∃ site : Fin (matchSize H) → Site a b, ∀ i j, (i,j) ∈ H →
      (∃ k, site k = Sum.inl i) ∨ (∃ k, site k = Sum.inr j) := by
  classical
  obtain ⟨C, hc, hcard⟩ := small_cover hH
  obtain ⟨p, hp⟩ := hH
  have hb : Fintype.card C ≤ matchSize H := (Fintype.card_coe C).trans_le hcard
  let emb : C ↪ Fin (matchSize H) := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb hb)
  let site : Fin (matchSize H) → Site a b := fun k =>
    if h : ∃ c : C, emb c = k then h.choose.val else Sum.inl p.1
  have hsurj (v : Site a b) (hv : v ∈ C) : ∃ k, site k = v := by
    let c : C := ⟨v, hv⟩
    have he : ∃ x : C, emb x = emb c := ⟨c, rfl⟩
    have hc : he.choose = c := emb.injective he.choose_spec
    refine ⟨emb c, ?_⟩
    change (if h : ∃ x : C, emb x = emb c then h.choose.val else Sum.inl p.1) = v
    rw [dif_pos he, hc]
  exact ⟨site, fun i j hp => (hc i j hp).imp (hsurj _) (hsurj _)⟩

lemma matching_index {a b : Nat} (H : Board a b) :
    ∃ (p : Fin (matchSize H) → Fin a × Fin b),
      (∀ i, p i ∈ H) ∧ Function.Injective (fun i => (p i).1) ∧
        Function.Injective (fun i => (p i).2) := by
  classical
  obtain ⟨M, hMH, hm, hcard⟩ := matching_attains H
  let eqv : M ≃ Fin (matchSize H) := (Fintype.equivFin M).trans
    (finCongr ((Fintype.card_coe M).trans hcard))
  let p := fun i => (eqv.symm i).val
  have hp (i : Fin (matchSize H)) : p i ∈ M := (eqv.symm i).property
  have hpinj : Function.Injective p := fun _ _ h => eqv.symm.injective (Subtype.ext h)
  unfold isMatching at hm
  letI : DecidableEq (Fin a) := fun x y => Classical.propDecidable (x = y)
  letI : DecidableEq (Fin b) := fun x y => Classical.propDecidable (x = y)
  have hl := Finset.card_image_iff.mp hm.1
  have hr := Finset.card_image_iff.mp hm.2
  exact ⟨p, fun i => hMH (hp i), fun i j h => hpinj (hl (hp i) (hp j) h),
    fun i j h => hpinj (hr (hp i) (hp j) h)⟩

lemma game_board {a b : Nat} (H : Board a b) (w k n e z : Nat) :
    game answer (fun u : Pin a b => pinWidth u ≤ w) n k (initial H e z) n ↔
      H = ∅ ∨ 0 < w ∧ win k (fun _ : Fin (matchSize H) => 0) e z n := by
  classical
  constructor
  · intro hgame
    by_cases hH : H = ∅
    · exact Or.inl hH
    · right
      have hN := Finset.nonempty_iff_ne_empty.mpr hH
      have hw : 0 < w := by
        by_contra! hw
        obtain ⟨p, hp⟩ := hN
        have heq := game_indistinct (answer (a := a) (b := b)) (fun u => pinWidth u ≤ w) n
          (∅ : Board a b) {p} (fun u hu => by
            have hun := pins_of_zero_width (hu.trans hw)
            rw [answer_unpinned _ hun, answer_unpinned _ hun])
          k (initial H e z) n hgame
          ⟨Finset.empty_subset _, Nat.zero_le _, Nat.zero_le _⟩
          ⟨Finset.singleton_subset_iff.mpr hp, Nat.zero_le _, Nat.zero_le _⟩
        exact Finset.singleton_ne_empty _ heq.symm
      refine ⟨hw, ?_⟩
      obtain ⟨p, hp, hl, hr⟩ := matching_index H
      let τ (u : Pin a b) : Option (Fin (matchSize H)) :=
        if h : ∃ i, sensitive u (p i) then some h.choose else none
      have stable (u : Pin a b) (i : Fin (matchSize H)) (hi : τ u ≠ some i) :
          answer ({p i} : Board a b) u = answer ∅ u := by
        apply singleton_irrelevant u (p i).1 (p i).2
        intro hs
        have he : ∃ k, sensitive u (p k) := ⟨i, hs⟩
        have heq : he.choose = i := by
          apply hl
          have hh := sensitive_unique he.choose_spec hs
            (fun h => congrArg p (hl h)) (fun h => congrArg p (hr h))
          exact congrArg Prod.fst hh
        exact hi (by simp [τ, dif_pos he, heq])
      exact game_lower answer (fun u : Pin a b => pinWidth u ≤ w) n
        (∅ : Board a b) (fun i => {p i})
        (fun i h => Finset.singleton_ne_empty _ h.symm) τ stable k (initial H e z) n
        (fun _ => 0) e z n hgame le_rfl
        (fun p d hp hd => ⟨Finset.empty_subset _, hp, hd⟩)
        (fun i p d hpe hd => ⟨Finset.singleton_subset_iff.mpr (hp i), by simpa using hpe, hd⟩)
  · rintro (hH | ⟨hw, hwin⟩)
    · apply game_constant answer _ n ∅
      intro D p d h
      have hD := h.1
      rw [hH] at hD
      exact Finset.Subset.antisymm (Finset.empty_subset _) hD
    · by_cases hH : H = ∅
      · apply game_constant answer _ n ∅
        intro D p d h
        have hD := h.1
        rw [hH] at hD
        exact Finset.Subset.antisymm (Finset.empty_subset _) hD
      obtain ⟨site, hsite⟩ := cover_index (Finset.nonempty_iff_ne_empty.mpr hH)
      let query := fun i => onePin (site i)
      have hlegal (i : Fin (matchSize H)) : pinWidth (query i) ≤ w := by
        change pinWidth (onePin (site i)) ≤ w
        rw [onePin_width]
        exact hw
      have sep (D D' : Board a b) (hD : D ⊆ H) (hD' : D' ⊆ H)
          (he : ∀ i, answer D (query i) = answer D' (query i)) : D = D' := by
        ext ⟨i,j⟩
        by_cases hp : (i,j) ∈ H
        · rcases hsite i j hp with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hh := he t
            change answer D (onePin (site t)) = answer D' (onePin (site t)) at hh
            rw [ht] at hh
            exact onePin_left D D' i hh j
          · have hh := he t
            change answer D (onePin (site t)) = answer D' (onePin (site t)) at hh
            rw [ht] at hh
            exact onePin_right D D' j hh i
        · exact ⟨fun h => (hp (hD h)).elim, fun h => (hp (hD' h)).elim⟩
      apply game_upper answer (fun u : Pin a b => pinWidth u ≤ w) n query hlegal
        (fun D => D ⊆ H) ∅ sep k (initial H e z) n (fun _ => none) (fun _ => 0) e z hwin le_rfl
      rintro D p d ⟨hD, hp, hd⟩
      refine ⟨hD, hd, ?_⟩
      simpa [mismatch] using hp

def raw {a b : Nat} (H : Board a b) (w rounds n e z : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (f : Fin rounds → Fin n → Transcript rounds n (Reply a b) → Option (Pin a b))
      (g : Transcript rounds n (Reply a b) → Board a b),
    (∀ i j t u, f i j t = some u → pinWidth u ≤ w) ∧
    (∀ i j (s t : Transcript rounds n (Reply a b)),
      (∀ earlier : Fin rounds, earlier < i → ∀ v, s earlier v = t earlier v) →
      f i j s = f i j t) ∧
    (∀ t, count (fun ij : Fin rounds × Fin n => (f ij.1 ij.2 t).isSome) ≤ n) ∧
    ∀ D ⊆ H, ∀ t,
      (∀ i j, f i j t = none → t i j = none) →
      count (fun ij : Fin rounds × Fin n => (t ij.1 ij.2).isSome ∧
        ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (answer D u)) ≤ e →
      count (fun ij : Fin rounds × Fin n => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone) ≤ z →
      g t = D

lemma raw_iff_policy {a b : Nat} (H : Board a b) (w k n e z : Nat) :
    raw H w k n e z ↔
      policy answer (fun u : Pin a b => pinWidth u ≤ w) n k (initial H e z) n := by
  classical
  unfold raw policy
  constructor
  · rintro ⟨f, g, hl, ht, hb, hd⟩
    refine ⟨f, g, hl, ht, ?_, ?_⟩
    · intro t
      simpa only [count_prod, asked] using hb t
    · rintro D t ha ⟨hD, he, hz⟩
      apply hd D hD t ha
      · simpa only [count_prod, changed] using he
      · simpa only [count_prod, lost] using hz
  · rintro ⟨f, g, hl, ht, hb, hd⟩
    refine ⟨f, g, hl, ht, ?_, ?_⟩
    · intro t
      simpa only [count_prod, asked] using hb t
    · intro D hD t ha he hz
      apply hd D t ha
      refine ⟨hD, ?_, ?_⟩
      · simpa only [count_prod, changed] using he
      · simpa only [count_prod, lost] using hz

end

open Finset
open scoped BigOperators

noncomputable section

def fee {I : Type} (A : Finset I) (q : I → Nat) : Nat :=
  ∑ i ∈ A, (q i - 1)

def payment {I : Type} (A : Finset I) (q : I → Nat) : Nat :=
  ∑ i ∈ A, q i

open scoped Classical in
def Plan {I : Type} : Nat → Finset I → Nat → Nat → Nat → Prop
  | 0, A, E, z, s => (A.card-1)*(E+z) ≤ s
  | d+1, A, E, z, s => A.card ≤ 1 ∨
    ∃ q : I → Nat,
      (∀ i ∈ A, q i ≤ z+1) ∧
      (∀ i ∈ A, fee (A.erase i) q ≤ s) ∧
      ∀ B ⊆ A, (∀ i ∈ A, q i = 0 → i ∈ B) → 2 ≤ B.card →
        payment B q ≤ z →
        Plan d B E (z - payment B q) (s - fee (A \ B) q)

lemma fee_mono {I : Type} {A B : Finset I} (h : A ⊆ B) (q : I → Nat) :
    fee A q ≤ fee B q := by
  exact sum_le_sum_of_subset h

lemma can_zero {I : Type} (A : Finset I) (E z s : Nat) :
    Plan 0 A E z s ↔ (A.card-1)*(E+z) ≤ s := Iff.rfl

open scoped Classical in
lemma can_succ {I : Type} (d : Nat) (A : Finset I) (E z s : Nat) :
    Plan (d+1) A E z s ↔ A.card ≤ 1 ∨
    ∃ q : I → Nat, (∀ i ∈ A, q i ≤ z+1) ∧
      (∀ i ∈ A, fee (A.erase i) q ≤ s) ∧
      ∀ B ⊆ A, (∀ i ∈ A, q i = 0 → i ∈ B) → 2 ≤ B.card →
        payment B q ≤ z →
        Plan d B E (z - payment B q) (s - fee (A \ B) q) := Iff.rfl

lemma can_mono {I : Type} (d : Nat) {A C : Finset I} (h : C ⊆ A)
    {E E' z z' s s' : Nat} (hE : E' ≤ E) (hz : z' ≤ z) (hs : s ≤ s') (hc : Plan d A E z s) :
    Plan d C E' z' s' := by
  classical
  induction d generalizing A C E E' z z' s s' with
  | zero =>
    exact (Nat.mul_le_mul (Nat.sub_le_sub_right (card_le_card h) 1)
      (Nat.add_le_add hE hz)).trans (hc.trans hs)
  | succ d ih =>
    apply (can_succ _ _ _ _ _).mpr
    rcases (can_succ _ _ _ _ _).mp hc with hA | ⟨q, _, hfee, hstep⟩
    · exact Or.inl (le_trans (card_le_card h) hA)
    right
    let q' i := min (q i) (z'+1)
    have hf (X Y : Finset I) (hXY : X ⊆ Y) : fee X q' ≤ fee Y q :=
      le_trans (sum_le_sum fun i _ => Nat.sub_le_sub_right (min_le_left _ _) _) (fee_mono hXY q)
    refine ⟨q', fun i _ => min_le_right _ _, fun i hi =>
      le_trans (hf _ _ (erase_subset_erase _ h)) (le_trans (hfee i (h hi)) hs), ?_⟩
    intro B hB hzB hcard hpay
    let Z := A.filter fun i => q i = 0
    let D := B ∪ Z
    have hD : D ⊆ A := union_subset (hB.trans h) (filter_subset _ _)
    have hBD : B ⊆ D := subset_union_left
    have hq (i : I) (hi : i ∈ B) : q' i = q i := by
      have hi' : q' i ≤ z' := le_trans (single_le_sum (f := q') (fun _ _ => Nat.zero_le _) hi) hpay
      dsimp [q'] at hi' ⊢
      omega
    have hp : payment D q = payment B q' := by
      unfold payment
      calc
        ∑ i ∈ D, q i = ∑ i ∈ B, q i := by
          symm
          apply sum_subset hBD
          intro i hi hn
          exact (mem_filter.mp ((mem_union.mp hi).resolve_left hn)).2
        _ = ∑ i ∈ B, q' i := sum_congr rfl fun i hi => (hq i hi).symm
    have hfee' : fee (C \ B) q' ≤ fee (A \ D) q := by
      calc
        fee (C \ B) q' ≤ fee (C \ B) q :=
          sum_le_sum fun i _ => Nat.sub_le_sub_right (min_le_left _ _) _
        _ = fee ((C \ B) \ Z) q := by
          symm
          apply sum_subset sdiff_subset
          intro i hi hn
          have hiZ : i ∈ Z := by simpa [mem_sdiff, hi] using hn
          simp [(mem_filter.mp hiZ).2]
        _ ≤ fee (A \ D) q := fee_mono (by
          intro i hi
          simp only [mem_sdiff, mem_union, not_or, D] at hi ⊢
          exact ⟨h hi.1.1, hi.1.2, hi.2⟩) q
    apply ih (z := z - payment D q) (s := s - fee (A \ D) q) hBD hE (by omega) (by omega)
    exact hstep D hD (fun i hi hzero => mem_union_right _ (mem_filter.mpr ⟨hi,hzero⟩))
      (le_trans hcard (card_le_card hBD)) (by omega)

section Arithmetic

variable {I : Type}

open scoped Classical

def minority (E : Nat) (B p y v : I → Nat) (i : I) : Nat :=
  min (E+1-B i + (p i - (y i + v i))) (v i)

def deficit (E d : Nat) (B p y v : I → Nat) (i : I) : Nat :=
  B i + y i + 2*minority E B p y v i - (p i + d)

def active (A : Finset I) (P : I → Nat) : Finset I :=
  A.filter fun i => 0 < P i

def Reads : Nat → Finset I → (I → Nat) → Nat → Nat → Nat → Prop
  | 0, A, _, _, _, _ => A = ∅
  | k+1, A, B, E, z, n =>
    ∃ p : I → Nat, payment A p ≤ n ∧
      ∀ y v : I → Nat, (∀ i ∈ A, y i + v i ≤ p i) → payment A y ≤ z →
        let d := payment A (minority E B p y v)
        let P := deficit E d B p y v
        d ≤ E → Reads k (active A P) P (E-d) (z-payment A y) (n-payment A p)

lemma reads_step (k : Nat) (A : Finset I) (B : I → Nat) (E z n : Nat) :
    Reads (k+1) A B E z n ↔
    ∃ p : I → Nat, payment A p ≤ n ∧
      ∀ y v : I → Nat, (∀ i ∈ A, y i + v i ≤ p i) → payment A y ≤ z →
        let d := payment A (minority E B p y v)
        let P := deficit E d B p y v
        d ≤ E → Reads k (active A P) P (E-d) (z-payment A y) (n-payment A p) := Iff.rfl

lemma payment_mono {A C : Finset I} (h : C ⊆ A) (p : I → Nat) :
    payment C p ≤ payment A p := sum_le_sum_of_subset h

lemma payment_split {A C : Finset I} (h : C ⊆ A) (p : I → Nat) :
    payment C p + payment (A \ C) p = payment A p := by
  unfold payment
  rw [Nat.add_comm, sum_sdiff h]

lemma active_sub (A : Finset I) (P : I → Nat) : active A P ⊆ A :=
  filter_subset _ _

lemma active_mem {A : Finset I} {P : I → Nat} {i : I} :
    i ∈ active A P ↔ i ∈ A ∧ 0 < P i := mem_filter

lemma deficit_le {A : Finset I} {E : Nat} {B p y v : I → Nat}
    (hB : ∀ i ∈ A, B i ≤ E+1) (hp : ∀ i ∈ A, y i+v i ≤ p i)
    (hd : payment A (minority E B p y v) ≤ E) (i : I) (hi : i ∈ A) :
    deficit E (payment A (minority E B p y v)) B p y v i ≤
      E-payment A (minority E B p y v)+1 := by
  have h1 := min_le_left (E+1-B i+(p i-(y i+v i))) (v i)
  have h2 := min_le_right (E+1-B i+(p i-(y i+v i))) (v i)
  have hbi := hB i hi
  have hpi := hp i hi
  unfold deficit minority
  omega

lemma reads_monotone (k : Nat) {A : Finset I} {B : I → Nat} {E z n n' : Nat}
    (hn : n ≤ n') (h : Reads k A B E z n) : Reads k A B E z n' := by
  induction k generalizing A B E z n n' with
  | zero => exact h
  | succ k ih =>
    obtain ⟨p,hp,step⟩ := (reads_step _ _ _ _ _ _).mp h
    exact (reads_step _ _ _ _ _ _).mpr ⟨p, hp.trans hn, fun y v h1 h2 hd =>
      ih (by omega) (step y v h1 h2 hd)⟩

lemma zero_reads (k : Nat) (B : I → Nat) (E z n : Nat) :
    Reads k ∅ B E z n := by
  induction k generalizing B E z n with
  | zero => rfl
  | succ k ih =>
    apply (reads_step _ _ _ _ _ _).mpr
    refine ⟨fun _ => 0, by simp [payment], ?_⟩
    intro y v _ _
    dsimp only
    intro _
    simpa only [active, filter_empty] using ih
      (deficit E (payment ∅ (minority E B (fun _ => 0) y v)) B (fun _ => 0) y v)
      (E-payment ∅ (minority E B (fun _ => 0) y v)) (z-payment ∅ y)
      (n-payment ∅ (fun _ => 0))

def pulse (i : I) (r : Nat) (j : I) : Nat := if j = i then r else 0

lemma payment_pulse {A : Finset I} {i : I} (hi : i ∈ A) (r : Nat) :
    payment A (pulse i r) = r := by simp [payment, pulse, hi]

lemma single_site_outcome {A : Finset I} {i : I} (hi : i ∈ A) {B p : I → Nat}
    {E y v : Nat} (hB : B i ≤ E+1) (hp : y+v ≤ p i)
    (hv : v ≤ E+1-B i + (p i-(y+v))) :
    payment A (minority E B p (pulse i y) (pulse i v)) = v := by
  have eq : minority E B p (pulse i y) (pulse i v) = pulse i v := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa [minority, pulse] using min_eq_right hv
    · simp [minority, pulse, hj]
  rw [eq, payment_pulse hi]

lemma other_deficit {i j : I} {B p : I → Nat} {E y v d : Nat} (h : j ≠ i) :
    deficit E d B p (pulse i y) (pulse i v) j = B j - (p j+d) := by
  simp [deficit, minority, pulse, h]

lemma single_deficit {i : I} {B p : I → Nat} {E y v : Nat}
    (hv : v ≤ E+1-B i + (p i-(y+v))) :
    deficit E v B p (pulse i y) (pulse i v) i = B i+y+v-p i := by
  unfold deficit minority
  simp only [pulse, if_true, min_eq_right hv]
  omega

lemma reads_last_lower {A : Finset I} {B : I → Nat} {E z n : Nat}
    (hB : ∀ i ∈ A, 0 < B i ∧ B i ≤ E+1) (hr : Reads 1 A B E z n) :
    payment A B + A.card*(E+z) ≤ n := by
  obtain ⟨p,hp,step⟩ := (reads_step _ _ _ _ _ _).mp hr
  have hl (i) (hi : i ∈ A) : B i+E+z ≤ p i := by
    by_contra! hsmall
    let y := min z (p i)
    let v := p i - (y+(B i-1))
    have hbi := hB i hi
    have hy : y ≤ p i := min_le_right _ _
    have hyz : y ≤ z := min_le_left _ _
    have hvE : v ≤ E := by dsimp [v,y]; omega
    have hv : v ≤ E+1-B i + (p i-(y+v)) := by dsimp [v]; omega
    have hpyv : y+v ≤ p i := by dsimp [v]; omega
    have hh := step (pulse i y) (pulse i v) (by
      intro j _
      by_cases hj : j = i
      · subst j; simpa [pulse] using hpyv
      · simp [pulse,hj]) (by rwa [payment_pulse hi])
    dsimp only at hh
    rw [single_site_outcome hi hbi.2 hpyv hv] at hh
    have hnil := hh hvE
    have hm : i ∈ active A (deficit E v B p (pulse i y) (pulse i v)) :=
      active_mem.mpr ⟨hi, by rw [single_deficit hv]; dsimp [v]; omega⟩
    change active A _ = ∅ at hnil
    simpa [hnil] using hm
  have h := sum_le_sum hl
  exact (by simpa [payment, sum_add_distrib, Nat.add_assoc] using h.trans hp)

lemma reads_adaptive {A : Finset I} {B : I → Nat} {E z n : Nat} (k : Nat)
    (hA : A.Nonempty) (hB : ∀ i ∈ A, 0 < B i ∧ B i ≤ E+1) (hr : Reads k A B E z n) :
    payment A B + E + z ≤ n := by
  induction k generalizing A B E z n with
  | zero =>
    change A = ∅ at hr
    simpa [hr] using hA
  | succ k ih =>
    obtain ⟨p,hp,step⟩ := (reads_step _ _ _ _ _ _).mp hr
    let C := active A (fun i => B i - p i)
    by_cases hc : C.Nonempty
    · have hh := step (fun _ => 0) (fun _ => 0) (by simp) (by simp [payment])
      have hzero : payment A (minority E B p (fun _ => 0) (fun _ => 0)) = 0 := by
        simp [payment, minority]
      have hz : payment A (fun _ => 0) = 0 := by simp [payment]
      dsimp only at hh
      rw [hzero, hz] at hh
      have he : deficit E 0 B p (fun _ => 0) (fun _ => 0) = fun i => B i - p i := by
        funext i
        simp [deficit,minority]
      simp only [he, Nat.sub_zero, zero_le, forall_const] at hh
      have hn := ih hc (by
        intro i hi
        obtain ⟨hiA,hiB⟩ := active_mem.mp hi
        exact ⟨hiB, (Nat.sub_le ..).trans (hB i hiA).2⟩) hh
      have hs : payment A B ≤ payment A p + payment C (fun i => B i-p i) := by
        rw [← payment_split (show C ⊆ A from active_sub A _) B, ← payment_split (show C ⊆ A from active_sub A _) p]
        have hC : payment C B ≤ payment C p + payment C (fun i => B i-p i) := by
          simp only [payment, ← sum_add_distrib]
          exact sum_le_sum fun i _ => by omega
        have hD : payment (A \ C) B ≤ payment (A \ C) p := by
          apply sum_le_sum
          intro i hi
          have he : ¬ 0 < B i-p i := fun h => (mem_sdiff.mp hi).2 (active_mem.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
          omega
        omega
      omega
    · have hbig (i) (hi : i ∈ A) : B i ≤ p i := by
        have h : ¬ 0 < B i - p i := fun hh => hc ⟨i, active_mem.mpr ⟨hi,hh⟩⟩
        omega
      by_cases hsmall : ∃ i ∈ A, p i < B i+E+z
      · obtain ⟨i,hi,hsmall⟩ := hsmall
        let q := p i+1-B i
        let y := min z q
        let v := q-y
        have hbi := hB i hi
        have hpi := hbig i hi
        have hy : y ≤ q := min_le_right _ _
        have hvE : v ≤ E := by dsimp [v,y,q]; omega
        have hpyv : y+v ≤ p i := by dsimp [v,q]; omega
        have hv : v ≤ E+1-B i + (p i-(y+v)) := by dsimp [v,q]; omega
        have hh := step (pulse i y) (pulse i v) (by
          intro j _
          by_cases hj : j = i
          · subst j; simpa [pulse] using hpyv
          · simp [pulse,hj]) (by rw [payment_pulse hi]; exact min_le_left _ _)
        dsimp only at hh
        rw [single_site_outcome hi hbi.2 hpyv hv, payment_pulse hi] at hh
        let P := deficit E v B p (pulse i y) (pulse i v)
        have hPi : P i = 1 := by dsimp [P]; rw [single_deficit hv]; dsimp [v,q]; omega
        have hPA : active A P = {i} := by
          ext j
          rw [active_mem, mem_singleton]
          constructor
          · rintro ⟨hj,hP⟩
            by_contra hji
            rw [show P j = B j - (p j+v) from other_deficit hji] at hP
            have := hbig j hj
            omega
          · rintro rfl
            simp [hi,hPi]
        have hb' : ∀ j ∈ active A P, 0 < P j ∧ P j ≤ E-v+1 := by
          rw [hPA]
          intro j hj
          obtain rfl := mem_singleton.mp hj
          simp [hPi]
        have had := ih (show (active A P).Nonempty by rw [hPA]; exact singleton_nonempty _) hb' (hh hvE)
        rw [hPA] at had
        rw [show payment ({i} : Finset I) P = 1 by simp [payment,hPi]] at had
        have hothers : payment (A.erase i) B ≤ payment (A.erase i) p := by
          apply sum_le_sum
          intro j hj
          exact hbig j (mem_of_mem_erase hj)
        have he (f : I → Nat) : payment (A.erase i) f + f i = payment A f :=
          sum_erase_add _ _ hi
        have heB := he B
        have hep := he p
        dsimp [v,q] at had
        omega
      · have hlarge : ∀ j ∈ A, B j+E+z ≤ p j := fun j hj =>
          le_of_not_gt (fun h => hsmall ⟨j,hj,h⟩)
        obtain ⟨i,hi⟩ := hA
        have hs : payment (A.erase i) B ≤ payment (A.erase i) p :=
          sum_le_sum fun j hj => hbig j (mem_of_mem_erase hj)
        have hBsum : payment (A.erase i) B + B i = payment A B := sum_erase_add _ _ hi
        have hpsum : payment (A.erase i) p + p i = payment A p := sum_erase_add _ _ hi
        change payment (A.erase i) B ≤ payment (A.erase i) p at hs
        have := hlarge i hi
        omega

lemma reads_last_upper {A : Finset I} {B : I → Nat} {E z n : Nat}
    (hn : payment A B + A.card*(E+z) ≤ n) :
    Reads 1 A B E z n := by
  apply (reads_step _ _ _ _ _ _).mpr
  let p := fun i => B i+E+z
  refine ⟨p, by simpa [p,payment, Nat.add_assoc, sum_add_distrib] using hn, ?_⟩
  intro y v hpy hy
  dsimp only
  intro hd
  change active A _ = ∅
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hiA,hi⟩ := active_mem.mp hi
  have hyi := (single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hiA).trans hy
  have hdi := single_le_sum (f := minority E B p y v) (fun _ _ => Nat.zero_le _) hiA
  change _ ≤ payment A _ at hdi
  change 0 < deficit E (payment A (minority E B p y v)) B p y v i at hi
  unfold deficit at hi
  have hpi : p i = B i+E+z := rfl
  omega

lemma reads_pad {A : Finset I} {B : I → Nat} {E z n : Nat}
    (k : Nat) (h : Reads 1 A B E z n) : Reads (k+1) A B E z n := by
  obtain ⟨p,hp,hstep⟩ := (reads_step _ _ _ _ _ _).mp h
  apply (reads_step _ _ _ _ _ _).mpr
  refine ⟨p,hp,?_⟩
  intro y v hpy hy
  dsimp only
  intro hd
  have he := hstep y v hpy hy hd
  change active A _ = ∅ at he
  rw [he]
  exact zero_reads k _ _ _ _

lemma plain_reads {A : Finset I} {B p y : I → Nat} {E z n k : Nat}
    (hstep : ∀ y v : I → Nat, (∀ i ∈ A, y i+v i ≤ p i) → payment A y ≤ z →
      let d := payment A (minority E B p y v)
      let P := deficit E d B p y v
      d ≤ E → Reads k (active A P) P (E-d) (z-payment A y) (n-payment A p))
    (hy : ∀ i ∈ A, y i ≤ p i) (hyz : payment A y ≤ z) :
    Reads k (active A (fun i => B i+y i-p i)) (fun i => B i+y i-p i)
      E (z-payment A y) (n-payment A p) := by
  have hh := hstep y (fun _ => 0) (by simpa using hy) hyz
  dsimp only at hh
  have h0 : payment A (minority E B p y (fun _ => 0)) = 0 := by simp [payment,minority]
  have hP : deficit E 0 B p y (fun _ => 0) = fun i => B i+y i-p i := by
    funext i
    simp [deficit,minority]
  simpa only [h0,hP,Nat.sub_zero] using hh (by omega)

lemma plain_price {A C : Finset I} {B p y : I → Nat}
    (hC : C = active A (fun i => B i+y i-p i))
    (hy : ∀ i ∈ A \ C, y i = 0) :
    payment A p + payment C (fun i => B i+y i-p i) =
      payment A B + payment A y + fee (A \ C) (fun i => p i+1-B i) := by
  have hs : C ⊆ A := hC ▸ active_sub A _
  have h1 : payment C p + payment C (fun i => B i+y i-p i) =
      payment C B + payment C y := by
    simp only [payment, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h := (active_mem.mp (hC ▸ hi)).2
    omega
  have h2 : payment (A \ C) p = payment (A \ C) B +
        payment (A \ C) y + fee (A \ C) (fun i => p i+1-B i) := by
    simp only [payment, fee, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hiA,hiC⟩ := mem_sdiff.mp hi
    have hn : ¬ 0 < B i+y i-p i := fun h => hiC (hC.symm ▸ active_mem.mpr ⟨hiA,h⟩)
    have := hy i hi
    omega
  rw [← payment_split hs p, ← payment_split hs B, ← payment_split hs y]
  omega

lemma live_pulse {A : Finset I} {i : I} {B p : I → Nat} {E z n k : Nat}
    (hi : i ∈ A) (hB : ∀ j ∈ A, 0 < B j ∧ B j ≤ E+1)
    (hbig : ∀ j ∈ A, B j ≤ p j) (hsmall : p i < B i+E+z)
    (hstep : ∀ y v : I → Nat, (∀ i ∈ A, y i+v i ≤ p i) → payment A y ≤ z →
      let d := payment A (minority E B p y v)
      let P := deficit E d B p y v
      d ≤ E → Reads k (active A P) P (E-d) (z-payment A y) (n-payment A p)) :
    B i+E+z-(p i) ≤ n-payment A p := by
  let q := p i+1-B i
  let y := min z q
  let v := q-y
  have hbi := hB i hi
  have hpi := hbig i hi
  have hy : y ≤ q := min_le_right _ _
  have hvE : v ≤ E := by dsimp [v,y,q]; omega
  have hpyv : y+v ≤ p i := by dsimp [v,q]; omega
  have hv : v ≤ E+1-B i + (p i-(y+v)) := by dsimp [v,q]; omega
  have hh := hstep (pulse i y) (pulse i v) (by
    intro j _
    by_cases hj : j = i
    · subst j; simpa [pulse] using hpyv
    · simp [pulse,hj]) (by rw [payment_pulse hi]; exact min_le_left _ _)
  dsimp only at hh
  rw [single_site_outcome hi hbi.2 hpyv hv, payment_pulse hi] at hh
  let P := deficit E v B p (pulse i y) (pulse i v)
  have hPi : P i = 1 := by dsimp [P]; rw [single_deficit hv]; dsimp [v,q]; omega
  have hiP : i ∈ active A P := active_mem.mpr ⟨hi, by simp [hPi]⟩
  have hp' (j) (hj : j ∈ active A P) : 0 < P j ∧ P j ≤ E-v+1 := by
    have he : j = i := by
      by_contra hji
      have ⟨hjA,hP⟩ := active_mem.mp hj
      rw [show P j = B j - (p j+v) from other_deficit hji] at hP
      have := hbig j hjA
      omega
    subst j
    simp [hPi]
  have had := reads_adaptive k ⟨i,hiP⟩ hp' (hh hvE)
  have h1 := single_le_sum (f := P) (fun _ _ => Nat.zero_le _) hiP
  change P i ≤ payment (active A P) P at h1
  rw [hPi] at h1
  dsimp [v,q] at had
  have hyz : y ≤ z := min_le_left _ _
  omega

lemma reads_plan (k : Nat) {A : Finset I} {B : I → Nat} {E z n s : Nat}
    (hB : ∀ i ∈ A, 0 < B i ∧ B i ≤ E+1)
    (hn : n ≤ payment A B + E + z + s) (hr : Reads (k+1) A B E z n) :
    Plan k A E z s := by
  induction k generalizing A B E z n s with
  | zero =>
    change (A.card-1)*(E+z) ≤ s
    have hl := reads_last_lower hB hr
    by_cases h : A.card = 0
    · simp [h] <;> omega
    have he : A.card*(E+z) = (A.card-1)*(E+z)+(E+z) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ A.card)]
    omega
  | succ k ih =>
    apply (can_succ _ _ _ _ _).mpr
    by_cases hA : A.card ≤ 1
    · exact Or.inl hA
    right
    obtain ⟨p,hp,step⟩ := (reads_step _ _ _ _ _ _).mp hr
    let r i := p i+1-B i
    let q i := min (r i) (z+1)
    have hfee (i) (hi : i ∈ A) : fee (A.erase i) r ≤ s := by
      by_cases hsmall : ∃ j ∈ A, r j = 0
      · let C := active A (fun i => B i+0-p i)
        have hc : C.Nonempty := by
          obtain ⟨j,hj,hj0⟩ := hsmall
          exact ⟨j, active_mem.mpr ⟨hj, by dsimp [r] at hj0; omega⟩⟩
        have hnext := plain_reads step (y := fun _ => 0) (by simp) (by simp [payment])
        have had := reads_adaptive (k+1) hc (by
          intro j hj
          obtain ⟨hjA,hjp⟩ := active_mem.mp hj
          have := (hB j hjA).2
          exact ⟨hjp, by omega⟩) hnext
        have hprice := plain_price (p := p) (B := B) (y := fun _ => 0)
          (C := C) rfl (by simp)
        have hcomp : fee (A.erase i) r = fee ((A.erase i) \ C) r := by
          symm
          apply sum_subset sdiff_subset
          intro j hj hj'
          have hjC : j ∈ C := by simpa [mem_sdiff,hj] using hj'
          have h := (active_mem.mp hjC).2
          dsimp [r]
          omega
        rw [hcomp]
        have hmono := fee_mono (show (A.erase i) \ C ⊆ A \ C from
          fun j hj => mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩) r
        have hzero : payment A (fun _ => 0) = 0 := by simp [payment]
        simp only [hzero, Nat.sub_zero, Nat.add_zero] at had hprice
        change _ = payment A B + fee (A \ C) r at hprice
        omega
      · obtain ⟨j,hj,hmin⟩ := exists_min_image A r (card_pos.mp (by omega))
        have hbig (i) (hi : i ∈ A) : B i ≤ p i := by
          have h : r i ≠ 0 := fun hz => hsmall ⟨i,hi,hz⟩
          dsimp [r] at h
          omega
        have htarget : B j+E+z-(p j) ≤ n-payment A p := by
          by_cases hq : p j < B j+E+z
          · exact live_pulse hj hB hbig hq step
          · omega
        have hform (j) (hj : j ∈ A) :
            payment (A.erase j) B + fee (A.erase j) r = payment (A.erase j) p := by
          simp only [payment,fee,← sum_add_distrib]
          apply sum_congr rfl
          intro u hu
          have := hbig u (mem_of_mem_erase hu)
          dsimp [r]
          omega
        have hb : payment (A.erase j) B + B j = payment A B := sum_erase_add _ _ hj
        have hpp : payment (A.erase j) p + p j = payment A p := sum_erase_add _ _ hj
        have hprice := hform j hj
        have hzj : fee (A.erase j) r ≤ s := by omega
        have herase (u) (hu : u ∈ A) :
            fee (A.erase u) r + (r u-1) = fee A r := sum_erase_add _ _ hu
        have hji := hmin i hi
        have he1 := herase i hi
        have he2 := herase j hj
        omega
    refine ⟨q, fun i _ => min_le_right _ _, ?_, ?_⟩
    · intro i hi
      refine le_trans (sum_le_sum fun _ _ => Nat.sub_le_sub_right (min_le_left _ _) _) (hfee i hi)
    · intro C hCA hzero hc hpay
      have hEq (i) (hi : i ∈ C) : q i = r i := by
        have hi' := (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hi).trans hpay
        dsimp [q] at hi' ⊢
        omega
      let y i := if i ∈ C then r i else 0
      have hyp (i) (hi : i ∈ A) : y i ≤ p i := by
        have := (hB i hi).1
        dsimp [y,r]
        split <;> omega
      have hyz : payment A y = payment C q := by
        unfold payment
        calc
          ∑ i ∈ A, y i = ∑ i ∈ C, y i := by
            symm
            apply sum_subset hCA
            intro j _ hj
            simp [y,hj]
          _ = ∑ i ∈ C, q i := sum_congr rfl fun i hi => by simp [y,hi,hEq i hi]
      let P i := B i+y i-p i
      have hCP : C = active A P := by
        ext i
        rw [active_mem]
        by_cases hi : i ∈ C
        · have hpos := (hB i (hCA hi)).1
          have hy : y i = r i := by simp [y,hi]
          have hp : 0 < P i := by dsimp [P]; rw [hy]; dsimp [r]; omega
          simp [hi,hCA hi,hp]
        · constructor
          · exact fun h => (hi h).elim
          · rintro ⟨hiA,hPi⟩
            have hz : y i = 0 := by simp [y,hi]
            dsimp [P] at hPi
            rw [hz] at hPi
            have hr0 : r i = 0 := by dsimp [r]; omega
            exact (hi (hzero i hiA (by simp [q,hr0]))).elim
      have hprice := plain_price hCP (by intro j hj; simp [y,(mem_sdiff.mp hj).2])
      change payment A p + payment C P = payment A B + payment A y + fee (A \ C) r at hprice
      have hnext := plain_reads step hyp (hyz.le.trans hpay)
      rw [← hCP,hyz] at hnext
      have hf : fee (A \ C) q ≤ fee (A \ C) r :=
        sum_le_sum fun _ _ => Nat.sub_le_sub_right (min_le_left _ _) _
      have hsub : n-payment A p ≤ payment C P + E + (z-payment C q) + (s-fee (A \ C) q) := by
        rw [hyz] at hprice
        omega
      apply ih (B := P) (E := E) (n := n-payment A p) _ hsub hnext
      intro i hi
      have hi' := active_mem.mp (hCP ▸ hi)
      have h1 := (hB i hi'.1).2
      have h2 := hyp i hi'.1
      exact ⟨hi'.2, by dsimp [P]; omega⟩

lemma plan_reads (k : Nat) {A : Finset I} {B : I → Nat} {E z s : Nat}
    (hB : ∀ i ∈ A, 0 < B i ∧ B i ≤ E+1) (hc : Plan k A E z s) :
    Reads (k+1) A B E z (payment A B + E + z + s) := by
  have small (h : A.card ≤ 1) : Reads (k+1) A B E z (payment A B+E+z+s) :=
    reads_pad k (reads_last_upper (by
      have hm := Nat.mul_le_mul_right (E+z) h
      simp only [Nat.one_mul] at hm
      omega))
  induction k generalizing A B E z s with
  | zero =>
    apply reads_last_upper
    change (A.card-1)*(E+z) ≤ s at hc
    by_cases h : A.card = 0
    · simp [h] <;> omega
    have he : A.card*(E+z) = (A.card-1)*(E+z)+(E+z) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ A.card)]
    omega
  | succ k ih =>
    rcases (can_succ _ _ _ _ _).mp hc with h | ⟨q,hq,hfee,step⟩
    · exact small h
    by_cases hA : A.card ≤ 1
    · exact small hA
    let n := payment A B+E+z+s
    let p i := B i-1+q i
    have hAp : payment A p ≤ n := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
      have h1 : fee (A.erase i) q + (q i-1) = fee A q := sum_erase_add _ _ hi
      have h2 := hfee i hi
      have h3 := hq i hi
      have h4 : payment A p ≤ payment A B + fee A q := by
        simp only [payment,fee,← sum_add_distrib]
        exact sum_le_sum fun j hj => by have := (hB j hj).1; dsimp [p]; omega
      dsimp [n]
      omega
    apply (reads_step _ _ _ _ _ _).mpr
    refine ⟨p,hAp,?_⟩
    intro y v hpy hy
    dsimp only
    let d := payment A (minority E B p y v)
    change d ≤ E → _
    intro hd
    let P := deficit E d B p y v
    let C := active A P
    change Reads (k+1) C P (E-d) (z-payment A y) (n-payment A p)
    by_cases hC : C = ∅
    · rw [hC]
      exact zero_reads _ _ _ _ _
    have hCA : C ⊆ A := active_sub _ _
    have hCpos : 0 < C.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hC)
    have hv (i) (hi : i ∈ C) :
        p i + P i + d = B i + y i + 2*minority E B p y v i := by
      have hi' := (active_mem.mp hi).2
      dsimp [P,deficit] at hi' ⊢
      omega
    have hsum_eq : payment C p + payment C P + C.card*d =
        payment C B + payment C y + 2*payment C (minority E B p y v) := by
      simpa only [payment, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Finset.mul_sum] using
        sum_congr (rfl : C = C) hv
    have hsum_le : payment (A \ C) p ≤ payment (A \ C) B + fee (A \ C) q := by
      simp only [payment,fee,← sum_add_distrib]
      exact sum_le_sum fun j hj => by have := (hB j (mem_sdiff.mp hj).1).1; dsimp [p]; omega
    have hδ : payment C (minority E B p y v) ≤ d := payment_mono hCA _
    have hyC := payment_mono hCA y
    have hpC := payment_split hCA p
    have hBC := payment_split hCA B
    have hm := Nat.mul_le_mul_right d hCpos
    simp only [Nat.one_mul] at hm
    have hprice : payment C P + (E-d) + (z-payment A y) + (s-fee (A \ C) q) ≤
        n-payment A p := by
      obtain ⟨i,hi⟩ := card_pos.mp hCpos
      have hf : fee (A \ C) q ≤ s := (fee_mono (by
        intro j hj
        exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hj).2 (he.symm ▸ hi), (mem_sdiff.mp hj).1⟩) q).trans
        (hfee i (hCA hi))
      dsimp [n] at hAp ⊢
      omega
    apply reads_monotone (k+1) hprice
    by_cases hc1 : C.card ≤ 1
    · apply reads_pad
      apply reads_last_upper
      have hm := Nat.mul_le_mul_right (E-d+(z-payment A y)) hc1
      simp only [Nat.one_mul] at hm
      omega
    have hpz : payment C q ≤ payment A y := by
      have hs : payment C q + C.card*d ≤ payment C y + 2*payment C (minority E B p y v) := by
        have hh (i) (hi : i ∈ C) : q i+d ≤ y i + 2*minority E B p y v i := by
          have hbi := (hB i (hCA hi)).1
          have hPi := (active_mem.mp hi).2
          have hh := hv i hi
          have hpi : p i = B i-1+q i := rfl
          omega
        simpa only [payment, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Finset.mul_sum] using
          sum_le_sum hh
      have hm := Nat.mul_le_mul_right d (show 2 ≤ C.card by omega)
      omega
    let Z := A.filter fun i => q i = 0
    let D := C ∪ Z
    have hDA : D ⊆ A := union_subset hCA (filter_subset _ _)
    have hCD : C ⊆ D := subset_union_left
    have hpD : payment D q = payment C q := by
      symm
      apply sum_subset hCD
      intro i hi hn
      exact (mem_filter.mp ((mem_union.mp hi).resolve_left hn)).2
    have hfD : fee (A \ D) q = fee (A \ C) q := by
      apply sum_subset (sdiff_subset_sdiff_right A hCD)
      intro i hi hn
      have hiD : i ∈ D := by simpa [mem_sdiff,(mem_sdiff.mp hi).1] using hn
      simp [(mem_filter.mp ((mem_union.mp hiD).resolve_left (mem_sdiff.mp hi).2)).2]
    have hcD := step D hDA (fun i hi h0 => mem_union_right _ (mem_filter.mpr ⟨hi,h0⟩))
      (le_trans (by omega : 2 ≤ C.card) (card_le_card hCD)) (by omega)
    apply ih (B := P) (E := E-d)
    · intro i hi
      exact ⟨(active_mem.mp hi).2, deficit_le (A := A) (fun j hj => (hB j hj).2) hpy hd i (hCA hi)⟩
    · apply can_mono k hCD (by omega) (by omega) (by omega) hcD
    · exact fun hh => (hc1 hh).elim

end Arithmetic

end

private def batch (h p k : Nat) : Nat :=
  k * (p / h) + (k + p % h - h)

private noncomputable def threshold (E : Nat) : Nat → Nat → Nat → Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun h u => u/(h-1)+1-E)
    (fun _ prev h u =>
      ((Finset.range (h+2*u+1)).filter (fun p => p-p/h+1 ≤ h+u)).sup (fun p =>
        (List.range h).foldl (fun best k =>
          if 2 ≤ k ∧ h-p ≤ k then
            let T := batch h p k
            min best (T + prev k (h+u+T-(k+p)))
          else best) (p+prev h u)))

private def scalar (E : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, h, z, b => h * (1 + E + z) ≤ b + E + z
  | t + 1, h, z, b =>
    ∃ p, p ≤ h * (z + 1) ∧ p - p / h + 1 ≤ b ∧
      ∀ k, 2 ≤ k → k ≤ h → batch h p k ≤ z →
        scalar E t k (z - batch h p k) (b + batch h p k - p)

private theorem batch_full {h p : Nat} : batch h p h = p := by
  unfold batch
  simpa using Nat.div_add_mod p h

private theorem scalar_budget {E t h z b b' : Nat} (hle : b ≤ b') :
    scalar E t h z b → scalar E t h z b' := by
  induction t generalizing h z b b' with
  | zero =>
    simp only [scalar]
    omega
  | succ t ih =>
    rintro ⟨p, hp, hb, hk⟩
    exact ⟨p, hp, hb.trans hle, fun k h₂ hh hz =>
      ih (Nat.sub_le_sub_right (Nat.add_le_add_right hle _) _) (hk k h₂ hh hz)⟩

private theorem division_form {p h q r : Nat} (hh : 0 < h) (hr : r < h)
    (hp : p = h * q + r) : p / h = q ∧ p % h = r := by
  subst p
  rw [Nat.mul_comm, Nat.add_comm]
  simp [Nat.add_mul_div_right, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, hh]

private theorem drop_largest {h p z : Nat} (hh : 0 < h)
    (hp : p ≤ (h + 1) * (z + 1)) :
    ∃ p' ≤ p, p' ≤ h * (z + 1) ∧ p' / h = p / (h + 1) ∧
      ∀ k ≤ h, batch h p' k = batch (h + 1) p k := by
  let q := p / (h + 1)
  let r := p % (h + 1)
  have hd : p = (h + 1) * q + r := (Nat.div_add_mod p (h + 1)).symm
  have hr : r ≤ h := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hq : q ≤ z + 1 := (Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos h)).2
    (hp.trans (Nat.le_add_right _ _))
  have hdiff : r ≠ 0 → q < z + 1 := by
    intro hne
    by_contra hn
    have hqeq : q = z + 1 := by omega
    rw [hqeq] at hd
    omega
  let p' := h * q + (r - 1)
  have hform := division_form hh (r := r - 1) (q := q) (p := p') (by omega) rfl
  have hd' : p = h * q + q + r := by
    simpa only [Nat.succ_mul] using hd
  have hcap : p' ≤ h * (z + 1) := by
    dsimp [p']
    by_cases hr0 : r = 0
    · simpa [hr0] using Nat.mul_le_mul_left h hq
    · have hm := Nat.mul_le_mul_left h (hdiff hr0)
      rw [Nat.mul_succ] at hm
      omega
  have hpp : p' ≤ p := by
    have hrem : r - 1 ≤ q + r := (Nat.sub_le r 1).trans (Nat.le_add_left r q)
    calc
      p' ≤ h * q + (q + r) := Nat.add_le_add_left hrem _
      _ = p := by rw [← Nat.add_assoc, ← hd']
  refine ⟨p', hpp, hcap, hform.1, ?_⟩
  intro k hk
  change k * (p' / h) + (k + p' % h - h) = k * q + (k + r - (h + 1))
  rw [hform.1, hform.2]
  omega

private theorem scalar_width {E t h z b : Nat} (hh : 0 < h) :
    scalar E t (h + 1) z b → scalar E t h z b := by
  cases t with
  | zero =>
    simp only [scalar, Nat.succ_mul]
    omega
  | succ t =>
    rintro ⟨p, hp, hb, hk⟩
    obtain ⟨p', hpp, hcap, hq, hbatch⟩ := drop_largest hh hp
    refine ⟨p', hcap, ?_, ?_⟩
    · rw [hq]
      omega
    · intro k h₂ hkh hz
      rw [hbatch k hkh] at hz ⊢
      exact scalar_budget (Nat.sub_le_sub_left hpp _) (hk k h₂ (by omega) hz)

private theorem scalar_width_mono {E t h k z b : Nat} (hk : 0 < k) (hkh : k ≤ h) :
    scalar E t h z b → scalar E t k z b := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases heq : k = h + 1
    · subst k
      exact id
    · intro hs
      exact ih (by omega) (scalar_width (by omega) hs)

private theorem branch_budget {h k p b : Nat} (hh : 0 < h) (hk : 0 < k)
    (hkh : k ≤ h) (hhb : h ≤ b) (hb : p - p / h + 1 ≤ b) :
    k + p ≤ b + batch h p k := by
  generalize hq : p / h = q at hb
  have hqle : q ≤ p := hq ▸ Nat.div_le_self p h
  unfold batch
  rw [hq]
  by_cases hzero : q = 0
  · simp only [hzero, Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at hb ⊢
    have hd := Nat.div_add_mod p h
    rw [hq, hzero, Nat.mul_zero, Nat.zero_add] at hd
    omega
  · have hmul := Nat.mul_le_mul_left (k - 1) (show 1 ≤ q by omega)
    have hkq : k * q = (k - 1) * q + q := by
      calc
        k * q = (k - 1 + 1) * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    simp only [Nat.mul_one] at hmul
    omega

private theorem batch_size_bound {h p u : Nat} (hh : 2 ≤ h)
    (hb : p - p / h + 1 ≤ h + u) : p ≤ h + 2 * u := by
  let q := p / h
  have hqle : q ≤ p := Nat.div_le_self _ _
  have hdiv : h * q + p % h = p := Nat.div_add_mod p h
  change p - q + 1 ≤ h + u at hb
  by_cases hq : q = 0
  · omega
  · have hm := Nat.mul_le_mul_right (q - 1) hh
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have heq : h * q = h * (q - 1) + h := by
      calc
        h * q = h * (q - 1 + 1) := by rw [Nat.sub_add_cancel hqpos]
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.two_mul] at hm
    omega

private theorem fold_threshold (L : List Nat) (allow : Nat → Prop)
    [DecidablePred allow] (score : Nat → Nat) (best z : Nat) :
    z < L.foldl (fun b k => if allow k then min b (score k) else b) best ↔
      z < best ∧ ∀ k ∈ L, allow k → z < score k := by
  induction L generalizing best with
  | nil => simp
  | cons k L ih =>
    rw [List.foldl_cons, ih]
    by_cases h : allow k
    · simp only [if_pos h, lt_min_iff, List.mem_cons]
      constructor
      · rintro ⟨⟨hb, hs⟩, hL⟩
        exact ⟨hb, fun i hi ha => hi.elim (fun he => he ▸ hs) (fun hi => hL i hi ha)⟩
      · rintro ⟨hb, hL⟩
        exact ⟨⟨hb, hL k (Or.inl rfl) h⟩, fun i hi => hL i (Or.inr hi)⟩
    · simp only [if_neg h, List.mem_cons]
      constructor
      · rintro ⟨hb, hL⟩
        refine ⟨hb, ?_⟩
        rintro i (rfl | hi) ha
        · exact (h ha).elim
        · exact hL i hi ha
      · exact fun ⟨hb, hL⟩ => ⟨hb, fun i hi => hL i (Or.inr hi)⟩

private theorem scalar_base {E h z u : Nat} (hh : 2 ≤ h) :
    scalar E 0 h z (h + u) ↔ z < threshold E 0 h u := by
  simp only [scalar, threshold, Nat.rec_zero, Nat.mul_add, Nat.mul_one]
  have hp : 0 < h - 1 := by omega
  have hm : h * E = (h - 1) * E + E := by
    calc
      _ = (h - 1 + 1) * E := by congr 1 <;> omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hn : h * z = (h - 1) * z + z := by
    calc
      _ = (h - 1 + 1) * z := by congr 1 <;> omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  rw [hm, hn]
  have hs := Nat.mul_add (h - 1) E z
  have hd : (h - 1) * (E + z) ≤ u ↔ E + z ≤ u / (h - 1) := by
    rw [Nat.mul_comm, Nat.le_div_iff_mul_le hp]
  omega

private theorem threshold_step {E t h z u : Nat} :
    z < threshold E (t + 1) h u ↔
      ∃ p ≤ h + 2 * u, p - p / h + 1 ≤ h + u ∧
        z < p + threshold E t h u ∧
        ∀ k, k < h → 2 ≤ k → h - p ≤ k →
          z < batch h p k + threshold E t k (h + u + batch h p k - (k + p)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  simp only [threshold, Finset.lt_sup_iff, Finset.mem_filter, Finset.mem_range, fold_threshold,
    List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨p, ⟨hp, hb⟩, hfull, hrest⟩
    exact ⟨p, hp, hb, hfull, fun k hk h₂ hz => hrest k hk ⟨h₂, hz⟩⟩
  · rintro ⟨p, hp, hb, hfull, hrest⟩
    exact ⟨p, ⟨hp, hb⟩, hfull, fun k hk hs => hrest k hk hs.1 hs.2⟩

private theorem excess_batch {E t h p z b : Nat} (hh : 0 < h)
    (hp : h * (z + 1) < p) (hb : p - p / h + 1 ≤ b) :
    scalar E (t + 1) h z b := by
  let q := p / h
  have hq : z + 1 ≤ q :=
    (Nat.le_div_iff_mul_le hh).2 (by simpa only [Nat.mul_comm] using hp.le)
  have hdiv : h * q + p % h = p := Nat.div_add_mod p h
  have hqle : q ≤ p := Nat.div_le_self _ _
  have hs : h * q = (h - 1) * q + q := by
    calc
      h * q = (h - 1 + 1) * q := by rw [Nat.sub_add_cancel hh]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hs' : h * (z + 1) = (h - 1) * (z + 1) + (z + 1) := by
    calc
      h * (z + 1) = (h - 1 + 1) * (z + 1) := by rw [Nat.sub_add_cancel hh]
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hm := Nat.mul_le_mul_left (h - 1) hq
  obtain ⟨hq', _⟩ := division_form (p := h * (z + 1)) hh (q := z + 1) (r := 0) hh (by simp)
  refine ⟨h * (z + 1), le_rfl, ?_, ?_⟩
  · rw [hq']
    change p - q + 1 ≤ b at hb
    omega
  · intro k hk _ ht
    unfold batch at ht
    rw [hq'] at ht
    have hmul := Nat.mul_le_mul_right (z + 1) hk
    rw [Nat.two_mul] at hmul
    omega

private theorem low_load_subset {ι : Type*} [DecidableEq ι] (load : ι → Nat)
    (S : Finset ι) (k : Nat) (hk : k ≤ S.card) :
    ∃ L ⊆ S, L.card = k ∧ ∀ i ∈ L, ∀ j ∈ S, j ∉ L → load i ≤ load j := by
  induction k generalizing S with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hsmall⟩ := S.exists_min_image load hne
    obtain ⟨L, hLS, hLc, hL⟩ := ih (S.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    have hiL : i ∉ L := fun h => (Finset.mem_erase.mp (hLS h)).1 rfl
    refine ⟨insert i L, Finset.insert_subset hi (hLS.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hiL, hLc], ?_⟩
    intro a ha j hj hjL
    simp only [Finset.mem_insert] at ha hjL
    rcases ha with (rfl | ha)
    · exact hsmall j hj
    · exact hL a ha j (Finset.mem_erase.mpr ⟨fun he => hjL (Or.inl he), hj⟩)
        (fun hj' => hjL (Or.inr hj'))

private theorem low_load_bound {ι : Type*} [DecidableEq ι] (load : ι → Nat)
    (S : Finset ι) (k : Nat) (hk : k ≤ S.card) :
    ∃ L ⊆ S, L.card = k ∧ L.sum load ≤ batch S.card (S.sum load) k := by
  obtain ⟨L, hLS, hLc, hL⟩ := low_load_subset load S k hk
  refine ⟨L, hLS, hLc, ?_⟩
  set h := S.card
  set p := S.sum load
  set q := p / h
  set r := p % h
  change L.sum load ≤ k * q + (k + r - h)
  by_cases hsmall : ∀ i ∈ L, load i ≤ q
  · have hsum := Finset.sum_le_sum hsmall
    simp only [Finset.sum_const, nsmul_eq_mul, hLc] at hsum
    change L.sum load ≤ k * q at hsum
    exact hsum.trans (Nat.le_add_right _ _)
  · push Not at hsmall
    obtain ⟨i, hi, hgi⟩ := hsmall
    have hout : ∀ j ∈ S \ L, q + 1 ≤ load j := by
      intro j hj
      have hj' := Finset.mem_sdiff.mp hj
      have hle := hL i hi j hj'.1 hj'.2
      omega
    have hs := Finset.sum_sdiff (f := load) hLS
    change (S \ L).sum load + L.sum load = p at hs
    have hbound := Finset.sum_le_sum hout
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hLS, hLc,
      Nat.mul_succ] at hbound
    change (h - k) * q + (h - k) ≤ (S \ L).sum load at hbound
    have hd : h * q + r = p := Nat.div_add_mod p h
    have hmul : h * q = (h - k) * q + k * q := by
      calc
        _ = (h - k + k) * q := by rw [Nat.sub_add_cancel hk]
        _ = _ := by rw [Nat.add_mul]
    omega

private theorem scalar_relax {E E' t h z z' b : Nat} (hh : 0 < h)
    (hE : E' ≤ E) (hz : z' ≤ z) :
    scalar E t h z b → scalar E' t h z' b := by
  induction t generalizing h z z' b with
  | zero =>
    simp only [scalar]
    have heq := Nat.sub_add_cancel hh
    have hm := Nat.mul_le_mul_left (h - 1) (show 1 + E' + z' ≤ 1 + E + z by omega)
    intro hs
    have hleft : h * (1 + E' + z') =
        (h - 1) * (1 + E' + z') + (1 + E' + z') := by
      calc
        _ = (h - 1 + 1) * (1 + E' + z') := by rw [heq]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    have hright : h * (1 + E + z) =
        (h - 1) * (1 + E + z) + (1 + E + z) := by
      calc
        _ = (h - 1 + 1) * (1 + E + z) := by rw [heq]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  | succ t ih =>
    rintro ⟨p, _, hb, hk⟩
    by_cases hp : p ≤ h * (z' + 1)
    · refine ⟨p, hp, hb, ?_⟩
      intro k h₂ hkh hT
      exact ih (by omega) (Nat.sub_le_sub_right hz _) (hk k h₂ hkh (hT.trans hz))
    · exact excess_batch hh (by omega) hb

private theorem scalar_threshold (E t h z u : Nat) (hh : 2 ≤ h) :
    scalar E t h z (h + u) ↔ z < threshold E t h u := by
  induction t generalizing h z u with
  | zero => exact scalar_base hh
  | succ t ih =>
    rw [threshold_step]
    have hhpos : 0 < h := by omega
    have hbranch (p k : Nat) (hb : p - p / h + 1 ≤ h + u) (h₂ : 2 ≤ k) (hkh : k ≤ h)
        (ht : batch h p k ≤ z) :
        scalar E t k (z - batch h p k) (h + u + batch h p k - p) ↔
          z < batch h p k + threshold E t k (h + u + batch h p k - (k + p)) := by
      have hbudget := branch_budget hhpos (by omega : 0 < k) hkh (Nat.le_add_right _ _) hb
      have heq : h + u + batch h p k - p = k + (h + u + batch h p k - (k + p)) := by
        omega
      rw [heq, ih _ _ _ h₂]
      omega
    constructor
    · rintro ⟨p, hp, hb, hrest⟩
      have htest (k : Nat) (h₂ : 2 ≤ k) (hkh : k ≤ h) :
          z < batch h p k + threshold E t k (h + u + batch h p k - (k + p)) := by
        by_cases ht : batch h p k ≤ z
        · exact (hbranch p k hb h₂ hkh ht).1 (hrest k h₂ hkh ht)
        · omega
      refine ⟨p, batch_size_bound hh hb, hb, ?_, fun k hk h₂ _ => htest k h₂ (by omega)⟩
      have heq : h + u + p - (h + p) = u := by omega
      simpa only [batch_full, heq] using htest h hh le_rfl
    · rintro ⟨p, _, hb, hfull, hrest⟩
      by_cases hp : p ≤ h * (z + 1)
      swap
      · exact excess_batch hhpos (by omega) hb
      refine ⟨p, hp, hb, ?_⟩
      intro k h₂ hkh ht
      have hfull' : z < batch h p h + threshold E t h (h + u + batch h p h - (h + p)) := by
        have heq : h + u + p - (h + p) = u := by omega
        simpa only [batch_full, heq] using hfull
      by_cases heq : k = h
      · subst k
        exact (hbranch p h hb hh le_rfl ht).2 hfull'
      · by_cases hnonzero : h - p ≤ k
        · exact (hbranch p k hb h₂ hkh ht).2 (hrest k (by omega) h₂ hnonzero)
        · have hph : p < h := by omega
          have hzero (j : Nat) (hj : j ≤ h - p) : batch h p j = 0 := by
            unfold batch
            rw [Nat.div_eq_of_lt hph, Nat.mod_eq_of_lt hph, Nat.mul_zero, Nat.zero_add]
            omega
          have hw₂ : 2 ≤ h - p := by omega
          have hwh : h - p ≤ h := Nat.sub_le _ _
          have hwz : batch h p (h - p) ≤ z := by rw [hzero _ le_rfl]; omega
          have hwtest := (hbranch p (h - p) hb hw₂ hwh hwz).2 (by
            by_cases hweq : h - p = h
            · simpa only [hweq] using hfull'
            · exact hrest (h - p) (by omega) hw₂ le_rfl)
          rw [hzero _ le_rfl, Nat.sub_zero, Nat.add_zero] at hwtest
          rw [hzero k (by omega), Nat.sub_zero, Nat.add_zero]
          exact scalar_width_mono (by omega) (by omega) hwtest

def reserve (h q : Nat) : Nat :=
  (Finset.range (h-1)).sum (fun j => (q-1)/(j+2))

def gain (h s : Nat) : Nat :=
  ((Finset.range (2*s+3)).filter (fun q => reserve h q ≤ s)).sup id

theorem reserve_step {h : Nat} (hh : 1 ≤ h) (q : Nat) :
    reserve (h+1) q = reserve h q + (q-1)/(h+1) := by
  have he : h+1-1 = (h-1)+1 := by omega
  unfold reserve
  rw [he, Finset.sum_range_succ]
  have he' : h-1+2 = h+1 := by omega
  rw [he']

theorem reserve_mono (h : Nat) : Monotone (reserve h) := by
  intro x y hxy
  unfold reserve
  exact Finset.sum_le_sum fun j _ => Nat.div_le_div_right (by omega)

theorem reserve_ge_half {h : Nat} (hh : 2 ≤ h) (q : Nat) :
    (q-1)/2 ≤ reserve h q := by
  unfold reserve
  exact Finset.single_le_sum (fun j _ => Nat.zero_le ((q-1)/(j+2)))
    (Finset.mem_range.mpr (show 0 < h-1 by omega))

theorem reserve_le_iff {h s q : Nat} (hh : 2 ≤ h) :
    reserve h q ≤ s ↔ q ≤ gain h s := by
  classical
  have mem_iff : ∀ v : Nat, v ∈ (Finset.range (2*s+3)).filter
      (fun j => reserve h j ≤ s) ↔ reserve h v ≤ s := by
    intro v
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
    have := (reserve_ge_half hh v).trans hv
    omega
  constructor
  · intro hq
    exact Finset.le_sup (f := id) ((mem_iff q).mpr hq)
  · intro hq
    have hn : ((Finset.range (2*s+3)).filter (fun j => reserve h j ≤ s)).Nonempty := by
      refine ⟨0, (mem_iff 0).mpr ?_⟩
      simp [reserve]
    obtain ⟨v, hv, hg⟩ := Finset.exists_mem_eq_sup _ hn id
    exact (reserve_mono h (by simpa [gain, hg] using hq)).trans ((mem_iff v).mp hv)

def retained (h p k : Nat) : Nat :=
  k*(p/h)+(k+p%h-h)

def legal (h s p : Nat) : Prop :=
  p ≤ h+2*s ∧ p-p/h+1 ≤ h+s

theorem retained_split {h p k : Nat} (hk : k ≤ h) :
    p = retained h p k + ((h-k)*(p/h) + min (h-k) (p%h)) := by
  have hsum := Nat.mod_add_div p h
  have hmul : k*(p/h)+(h-k)*(p/h) = h*(p/h) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hk]
  unfold retained
  omega

theorem ceil_eq {h p : Nat} (hh : 0 < h) (hp : 0 < p) :
    (p-1)/h+1 = p/h + (if p%h = 0 then 0 else 1) := by
  have he := Nat.mod_add_div p h
  rw [Nat.mul_comm h] at he
  have hr := Nat.mod_lt p hh
  split
  · rename_i hz
    have hd : 0 < p/h := by
      apply Nat.pos_of_ne_zero
      intro hzero
      simp [hz, hzero] at he
      omega
    have hmul : (p/h-1)*h+h = (p/h)*h := by
      calc
        (p/h-1)*h+h = ((p/h-1)+1)*h := by rw [Nat.add_mul, Nat.one_mul]
        _ = (p/h)*h := by rw [show (p/h-1)+1 = p/h by omega]
    have : (p-1)/h = p/h-1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [show p/h-1+1 = p/h by omega]
        omega
    omega
  · rename_i hn
    have : (p-1)/h = p/h := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega
    omega

theorem discarded_bounds {h p k : Nat} (hh : 0 < h) (hp : 0 < p)
    (hk : k ≤ h) (hkp : h-p ≤ k) :
    h-k ≤ p-retained h p k ∧
      p-retained h p k ≤ (h-k)*((p-1)/h+1) := by
  have hs := retained_split (p := p) hk
  rw [ceil_eq hh hp]
  by_cases hz : p%h = 0
  · simp only [hz, Nat.min_zero, Nat.add_zero, ↓reduceIte] at hs ⊢
    have hd : 1 ≤ p/h := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have he := Nat.mod_add_div p h
      simp [hz, hzero] at he
      omega
    have := Nat.mul_le_mul_left (h-k) hd
    simp only [Nat.mul_one] at this
    omega
  · simp only [hz, ↓reduceIte, Nat.mul_add, Nat.mul_one]
    constructor
    · by_cases hd : p/h = 0
      · have he := Nat.mod_add_div p h
        simp only [hd, Nat.mul_zero, Nat.add_zero] at he hs
        omega
      · have := Nat.mul_le_mul_left (h-k) (Nat.pos_of_ne_zero hd)
        simp only [Nat.mul_one] at this
        omega
    · omega

theorem reserve_span {h k q : Nat} (hk : 1 ≤ k) (hkh : k ≤ h) :
    reserve k q + (h-k)*((q-1)/h) ≤ reserve h q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkh
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, reserve_step (by omega)]
    simp only [Nat.succ_eq_add_one]
    have hle : (q-1)/(k+d+1) ≤ (q-1)/(k+d) :=
      Nat.div_le_div_left (by omega) (by omega)
    have hm := Nat.mul_le_mul_left d hle
    rw [show k+d+1-k = d+1 by omega, Nat.add_mul, Nat.one_mul]
    rw [show k+d-k = d by omega] at ih
    omega

theorem retained_one {h p : Nat} (hh : 2 ≤ h) :
    retained h p 1 = p/h := by
  unfold retained
  have := Nat.mod_lt p (by omega : 0 < h)
  simp only [Nat.one_mul]
  omega

theorem legal_gain {h s : Nat} (hh : 2 ≤ h) : legal h s (gain h s) := by
  let q := gain h s
  have hq : reserve h q ≤ s := (reserve_le_iff hh).mpr le_rfl
  have hpos : 2 ≤ q := (reserve_le_iff hh).mp (by
    unfold reserve
    apply le_trans (b := 0) _ (Nat.zero_le s)
    rw [Finset.sum_eq_zero]
    intro j _
    exact Nat.div_eq_of_lt (by omega))
  have hhalf := (reserve_ge_half hh q).trans hq
  refine ⟨by omega, ?_⟩
  change q-q/h+1 ≤ h+s
  by_cases ht : h-q ≤ 1
  · have hbound := (discarded_bounds (p := q) (k := 1) (by omega) (by omega) (by omega) ht).2
    rw [retained_one hh, Nat.mul_add, Nat.mul_one] at hbound
    have hr := reserve_span (q := q) (k := 1) (by omega) (by omega : 1 ≤ h)
    have hz : reserve 1 q = 0 := by simp [reserve]
    rw [hz, Nat.zero_add] at hr
    omega
  · exact (Nat.succ_le_succ (Nat.sub_le _ _)).trans (by omega)

def surplus (h s p k : Nat) : Nat :=
  h+s+retained h p k-(k+p)

theorem gain_child {h s k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) (hkh : k ≤ h)
    (hkp : h-gain h s ≤ k) :
    gain h s ≤ gain k (surplus h s (gain h s) k) := by
  let q := gain h s
  have hq : reserve h q ≤ s := (reserve_le_iff hh).mpr le_rfl
  have hpos : 2 ≤ q := (reserve_le_iff hh).mp (by
    unfold reserve
    apply le_trans (b := 0) _ (Nat.zero_le s)
    rw [Finset.sum_eq_zero]
    intro j _
    exact Nat.div_eq_of_lt (by omega))
  have hbound := (discarded_bounds (p := q) (k := k) (by omega) (by omega) hkh hkp).2
  have hs := retained_split (p := q) hkh
  rw [Nat.mul_add, Nat.mul_one] at hbound
  have hr := reserve_span (q := q) (k := k) (by omega) hkh
  apply (reserve_le_iff hk).mp
  unfold surplus
  change reserve k q ≤ h+s+retained h q k-(k+q)
  omega

theorem discard_one {h p : Nat} (hh : 2 ≤ h) (hp : 0 < p) :
    p-retained h p (h-1) = (p-1)/h+1 := by
  have hs := retained_split (h := h) (p := p) (k := h-1) (by omega)
  rw [ceil_eq (by omega) hp]
  rw [show h-(h-1) = 1 by omega, Nat.one_mul] at hs
  by_cases hm : p%h = 0
  · simp only [hm, Nat.min_zero, Nat.add_zero, ↓reduceIte] at hs ⊢
    exact Nat.sub_eq_of_eq_add (hs.trans (Nat.add_comm _ _))
  · have hm' : 1 ≤ p%h := Nat.pos_of_ne_zero hm
    simp only [hm, ↓reduceIte, min_eq_left hm'] at hs ⊢
    exact Nat.sub_eq_of_eq_add (hs.trans (Nat.add_comm _ _))

theorem faster_drop {h s p : Nat} (hh : 2 ≤ h) (hp : legal h s p)
    (hg : gain h s < p) :
    ∃ k, 2 ≤ k ∧ k < h ∧ h-p ≤ k ∧
      gain k (surplus h s p k) ≤ gain h s := by
  let q := gain h s
  have hb : s < reserve h (q+1) := by
    by_contra! hn
    have := (reserve_le_iff hh).mp hn
    change q+1 ≤ q at this
    omega
  have hpos : 0 < p := by omega
  have hbig : 3 ≤ h := by
    by_contra! hn
    have he : h = 2 := by omega
    subst h
    have hallowed : reserve 2 p ≤ s := by
      have hl := hp.2
      unfold reserve
      simp only [show 2-1 = 1 by decide, Finset.sum_range_one, Nat.zero_add]
      omega
    exact (Nat.not_le_of_lt hg) ((reserve_le_iff (by decide)).mp hallowed)
  refine ⟨h-1, by omega, by omega, by omega, ?_⟩
  have hq : q/h ≤ (p-1)/h := Nat.div_le_div_right (by omega)
  have hr := reserve_step (h := h-1) (by omega) (q+1)
  rw [show h-1+1 = h by omega, Nat.add_sub_cancel] at hr
  have hd := discard_one hh hpos
  have hs := retained_split (h := h) (p := p) (k := h-1) (by omega)
  have hret : p/h ≤ retained h p (h-1) := by
    unfold retained
    have := Nat.mul_le_mul_right (p/h) (show 1 ≤ h-1 by omega)
    rw [Nat.one_mul] at this
    omega
  have hl := hp.2
  have hsp : surplus h s p (h-1) = s-(p-1)/h := by
    unfold surplus
    omega
  have hsd : (p-1)/h ≤ s := by
    let d := (p-1)/h
    change d ≤ s
    by_cases hz : d = 0
    · simp [hz]
    have hdpos : 1 ≤ d := Nat.pos_of_ne_zero hz
    have hm := Nat.mod_add_div p h
    have hceil := ceil_eq (h := h) (by omega) hpos
    change d+1 = _ at hceil
    have hsplit : p = p/h + ((h-1)*(p/h)+p%h) := by
      have hmul : h*(p/h) = p/h+(h-1)*(p/h) := by
        calc
          h*(p/h) = (1+(h-1))*(p/h) :=
            congrArg (fun x : Nat => x*(p/h)) (by omega)
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsub : p-p/h = (h-1)*(p/h)+p%h :=
      Nat.sub_eq_of_eq_add (hsplit.trans (Nat.add_comm _ _))
    rw [hsub] at hl
    by_cases hr0 : p%h = 0
    · simp only [hr0, ↓reduceIte, Nat.add_zero] at hceil hl
      rw [← hceil, Nat.mul_add, Nat.mul_one] at hl
      have hmul := Nat.mul_le_mul_right d (show 1 ≤ h-1 by omega)
      rw [Nat.one_mul] at hmul
      omega
    · simp only [hr0, ↓reduceIte] at hceil
      have hquot : p/h = (d-1)+1 := by omega
      rw [hquot, Nat.mul_add, Nat.mul_one] at hl
      have hmul := Nat.mul_le_mul_right (d-1) (show 1 ≤ h-1 by omega)
      rw [Nat.one_mul] at hmul
      exact by omega
  have hfail : ¬ reserve (h-1) (q+1) ≤ surplus h s p (h-1) := by
    rw [hsp]
    omega
  have := mt (reserve_le_iff (show 2 ≤ h-1 by omega)).mpr hfail
  change ¬ q+1 ≤ gain (h-1) (surplus h s p (h-1)) at this
  change gain (h-1) (surplus h s p (h-1)) ≤ q
  omega

open Finset
open scoped Classical

private theorem plan_small {I : Type} (d : Nat) (A : Finset I) (E z s : Nat)
    (ha : A.card ≤ 1) : Plan d A E z s := by
  cases d with
  | zero => exact (can_zero A E z s).2 (by rw [Nat.sub_eq_zero_of_le ha, Nat.zero_mul]; omega)
  | succ d => exact (can_succ d A E z s).2 (Or.inl ha)

private theorem complement_fee {I : Type} (A C : Finset I) (q : I → Nat)
    (hc : C ⊆ A) (hq : ∀ i ∈ A \ C, 0 < q i) :
    fee (A \ C) q + (A.card-C.card) + payment C q = payment A q := by
  have he : fee (A \ C) q + (A \ C).card = payment (A \ C) q := by
    have hs : ∀ i ∈ A \ C, q i - 1 + 1 = q i := fun i hi => Nat.sub_add_cancel (hq i hi)
    simpa [fee, payment, sum_add_distrib] using sum_congr rfl hs
  rw [← card_sdiff_of_subset hc, he]
  simpa only [Nat.add_comm] using payment_split hc q

private theorem balance_on {I : Type} (A : Finset I) {p : Nat} (ha : 0 < A.card) :
    ∃ q : I → Nat, payment A q = p ∧
      (∀ i ∈ A, p / A.card ≤ q i ∧ q i ≤ p / A.card + 1) ∧
      (p % A.card = 0 → ∀ i ∈ A, q i = p/A.card) ∧
      ∀ C ⊆ A, batch A.card p C.card ≤ payment C q := by
  classical
  have hr := Nat.mod_lt p ha
  obtain ⟨U, hu, huc⟩ := exists_subset_card_eq (Nat.le_of_lt hr)
  let q (i : I) := p / A.card + if i ∈ U then 1 else 0
  have hs (C : Finset I) : payment C q = C.card * (p/A.card) + (C ∩ U).card := by
    simp [payment, q, sum_add_distrib, sum_boole, filter_mem_eq_inter]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rw [hs, inter_eq_right.mpr hu, huc, add_comm, Nat.mod_add_div]
  · intro i hi
    dsimp [q]
    split <;> omega
  · intro h i hi
    have he : U = ∅ := card_eq_zero.mp (huc.trans h)
    simp [q, he]
  · intro C hc
    rw [hs]
    have hcu : (C ∪ U).card ≤ A.card := card_le_card (union_subset hc hu)
    have hsum := card_union_add_card_inter C U
    rw [huc] at hsum
    unfold batch
    omega

private theorem plan_scalar (E t : Nat) {I : Type} (A : Finset I) (z s : Nat)
    (ha : 2 ≤ A.card) : Plan t A E z s ↔ scalar E t A.card z (A.card+s) := by
  classical
  induction t generalizing A z s with
  | zero =>
    rw [can_zero]
    simp only [scalar, Nat.mul_add, Nat.mul_one]
    have he : (A.card-1+1)*(E+z) = A.card*E + A.card*z := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ A.card), Nat.mul_add]
    rw [Nat.add_mul, Nat.one_mul] at he
    rw [Nat.mul_add] at he
    omega
  | succ t ih =>
    rw [can_succ, or_iff_right (by omega : ¬ A.card ≤ 1)]
    change (∃ q : I → Nat, _) ↔ ∃ p, p ≤ A.card*(z+1) ∧
      p-p/A.card+1 ≤ A.card+s ∧ ∀ k, 2 ≤ k → k ≤ A.card → batch A.card p k ≤ z →
        scalar E t k (z-batch A.card p k) (A.card+s+batch A.card p k-p)
    constructor
    · rintro ⟨q, hq, hf, hstep⟩
      let p := payment A q
      have hpb : p ≤ A.card*(z+1) := by
        simpa [p,payment] using sum_le_sum (s := A) hq
      obtain ⟨i, hi, hmin⟩ := exists_min_image A q (card_pos.mp (by omega))
      have hdiv : q i ≤ p/A.card := (Nat.le_div_iff_mul_le (by omega)).2 (by
        simpa [p,payment,Nat.mul_comm] using sum_le_sum (s := A) (fun j hj => hmin j hj))
      have hiSum := payment_split (erase_subset i A) q
      rw [show A \ A.erase i = {i} by ext j; simp [mem_sdiff,mem_erase,hi]; aesop] at hiSum
      simp [payment] at hiSum
      have hleast : payment (A.erase i) q ≤ fee (A.erase i) q + (A.card-1) := by
        have hh := sum_le_sum (s := A.erase i) (f := q) (g := fun j => q j-1+1)
          (fun j _ => by omega)
        simpa [payment,fee,sum_add_distrib,card_erase_of_mem hi] using hh
      have hfb := hf i hi
      have hb : p-p/A.card+1 ≤ A.card+s := by
        change payment (A.erase i) q + q i = p at hiSum
        omega
      refine ⟨p, hpb, hb, ?_⟩
      intro k hk hkA ht
      obtain ⟨C, hCA, hcard, hlow⟩ := low_load_bound q A k hkA
      let Z := A.filter fun i => q i = 0
      let D := C ∪ Z
      have hDA : D ⊆ A := union_subset hCA (filter_subset _ _)
      have hCD : C ⊆ D := subset_union_left
      have hkd : k ≤ D.card := hcard ▸ card_le_card hCD
      have hDpay : payment D q = payment C q := by
        symm
        apply sum_subset hCD
        intro j hj hn
        exact (mem_filter.mp ((mem_union.mp hj).resolve_left hn)).2
      have hDb : payment D q ≤ batch A.card p k := by
        rw [hDpay]
        exact hlow
      have hcomp := complement_fee A D q hDA (fun j hj => by
        have h := mem_sdiff.mp hj
        exact Nat.pos_of_ne_zero (fun h0 => h.2 (mem_union_right _ (mem_filter.mpr ⟨h.1,h0⟩))))
      have hdfee : fee (A \ D) q ≤ s := by
        obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
        exact (fee_mono (show A \ D ⊆ A.erase j from fun x hx =>
          let hh := mem_sdiff.mp hx
          mem_erase.mpr ⟨fun h => hh.2 (h.symm ▸ hj), hh.1⟩) q).trans (hf j (hDA hj))
      have hd := hstep D hDA (fun j hj h0 => mem_union_right _ (mem_filter.mpr ⟨hj,h0⟩))
        (hk.trans hkd) (hDb.trans ht)
      have hrel := scalar_relax (E := E) (E' := E) (by omega : 0 < D.card) le_rfl
        (show z - batch A.card p k ≤ z - payment D q by omega) ((ih D _ _ (hk.trans hkd)).1 hd)
      apply scalar_budget _ (scalar_width_mono (by omega) hkd hrel)
      have := card_le_card hDA
      change _ + _ + _ = p at hcomp
      omega
    · rintro ⟨p, hp, hb, hstep⟩
      obtain ⟨q, hq, hr, heq, hlow⟩ := balance_on A (p := p) (by omega)
      have hcap (i) (hi : i ∈ A) : q i ≤ z+1 := by
        have hd := Nat.div_add_mod p A.card
        have hdiv : p/A.card ≤ z+1 :=
          (Nat.div_le_iff_le_mul_add_pred (show 0 < A.card by omega)).2 (hp.trans (Nat.le_add_right _ _))
        by_cases h : p/A.card = z+1
        · have hz0 : p % A.card = 0 := by rw [h] at hd; omega
          rw [heq hz0 i hi, h]
        · have := (hr i hi).2
          omega
      have hf (i) (hi : i ∈ A) : fee (A.erase i) q ≤ s := by
        by_cases h0 : p/A.card = 0
        · have hh : ∀ j ∈ A.erase i, q j-1 = 0 := fun j hj => by
            have := (hr j (mem_of_mem_erase hj)).2
            omega
          simp [fee, sum_eq_zero hh]
        · have hh := complement_fee A {i} q (singleton_subset_iff.mpr hi)
            (fun j hj => (Nat.pos_of_ne_zero h0).trans_le (hr j (mem_sdiff.mp hj).1).1)
          rw [sdiff_singleton_eq_erase, card_singleton, hq] at hh
          simp [payment] at hh
          have := (hr i hi).1
          omega
      refine ⟨q, hcap, hf, ?_⟩
      intro C hCA hzero hc hpay
      have ht := hlow C hCA
      have hca := card_le_card hCA
      have hcomp := complement_fee A C q hCA (fun j hj => by
        have h := mem_sdiff.mp hj
        exact Nat.pos_of_ne_zero (fun h0 => h.2 (hzero j h.1 h0)))
      rw [hq] at hcomp
      have hcfee : fee (A \ C) q ≤ s := by
        obtain ⟨j,hj⟩ := card_pos.mp (show 0 < C.card by omega)
        exact (fee_mono (show A \ C ⊆ A.erase j from fun x hx =>
          let hh := mem_sdiff.mp hx
          mem_erase.mpr ⟨fun h => hh.2 (h.symm ▸ hj), hh.1⟩) q).trans (hf j (hCA hj))
      apply (ih C _ _ hc).2
      apply scalar_budget _ (scalar_relax (E := E) (E' := E) (by omega : 0 < C.card) le_rfl
        (Nat.sub_le_sub_left ht z) (hstep C.card hc hca (ht.trans hpay)))
      omega

private theorem reads_congr {I : Type} (k : Nat) {A : Finset I} {B C : I → Nat}
    {E z n : Nat} (h : ∀ i ∈ A, B i = C i) : Reads k A B E z n → Reads k A C E z n := by
  induction k generalizing A B C E z n with
  | zero => exact id
  | succ k ih =>
    rw [reads_step, reads_step]
    rintro ⟨p,hp,hr⟩
    refine ⟨p,hp,?_⟩
    intro y v hy hz
    dsimp only
    have hm (i) (hi : i ∈ A) : minority E B p y v i = minority E C p y v i := by
      simp only [minority,h i hi]
    have hd : payment A (minority E B p y v) = payment A (minority E C p y v) := sum_congr rfl hm
    let d := payment A (minority E C p y v)
    change d ≤ E → Reads k (active A (deficit E d C p y v)) _ _ _ _
    intro he
    have hs := hr y v hy hz
    dsimp only at hs
    rw [hd] at hs
    have hh (i) (hi : i ∈ A) : deficit E d B p y v i = deficit E d C p y v i := by
      simp only [deficit, h i hi, hm i hi]
    have ha : active A (deficit E d B p y v) = active A (deficit E d C p y v) := by
      ext i
      rw [active_mem,active_mem]
      by_cases hi : i ∈ A <;> simp [hi, hh i]
    have hn := hs he
    rw [ha] at hn
    exact ih (fun i hi => hh i (active_mem.mp hi).1) hn

private def live {I : Type} [Fintype I] (E : Nat) (g : I → Nat) : Finset I :=
  univ.filter fun i => g i ≤ E

private theorem mem_live {I : Type} [Fintype I] {E : Nat} {g : I → Nat} {i : I} :
    i ∈ live E g ↔ g i ≤ E := by simp [live]

private theorem sum_on_live {I : Type} [Fintype I] (A : Finset I) (p : I → Nat)
    (h : ∀ i, i ∉ A → p i = 0) : payment A p = univ.sum p :=
  sum_subset (subset_univ A) (fun i _ hi => h i hi)

private theorem win_reads {I : Type} [Fintype I] (k : Nat) (g : I → Nat) (E z n : Nat) :
    win k g E z n ↔ Reads k (live E g) (fun i => E+1-g i) E z n := by
  classical
  induction k generalizing g E z n with
  | zero =>
    change (∀ i, E < g i) ↔ live E g = ∅
    simp [Finset.ext_iff, live, not_le]
  | succ k ih =>
    let A := live E g
    let B i := E+1-g i
    change (∃ r : I → Nat, univ.sum r ≤ n ∧
      ∀ y v : I → Nat, (∀ i, y i ≤ r i ∧ v i ≤ r i-y i ∧ 2*v i ≤ g i+(r i-y i)) →
        univ.sum y ≤ z → univ.sum v ≤ E →
          win k (fun i => g i+(r i-y i)-2*v i) (E-univ.sum v) (z-univ.sum y)
            (n-univ.sum r)) ↔ Reads (k+1) A B E z n
    have active_eq (r y v : I → Nat) (d : Nat) (hd : d ≤ E)
        (hv : ∀ i ∈ A, y i+v i ≤ r i ∧ 2*v i ≤ g i+(r i-y i))
        (hout : ∀ i ∉ A, y i = 0 ∧ v i = 0) :
        let G i := g i+(r i-y i)-2*v i
        let P i := B i+y i+2*v i-(r i+d)
        live (E-d) G = active A P ∧
          ∀ i ∈ active A P, E-d+1-G i = P i := by
      dsimp only
      constructor
      · ext i
        rw [mem_live, active_mem]
        by_cases hi : i ∈ A
        · have hg := mem_live.mp (show i ∈ live E g from hi)
          obtain ⟨h1,h2⟩ := hv i hi
          dsimp [B]
          simp only [hi, true_and]
          omega
        · obtain ⟨hy,hv⟩ := hout i hi
          have hg : E < g i := Nat.lt_of_not_ge (fun h => hi (mem_live.mpr h))
          simp only [hi, false_and, hy, hv, Nat.sub_zero, Nat.mul_zero, iff_false]
          exact fun h => (Nat.not_le_of_lt hg) ((Nat.le_add_right _ _).trans (h.trans (Nat.sub_le _ _)))
      · intro i hi
        obtain ⟨hi,hp⟩ := active_mem.mp hi
        have hg := mem_live.mp (show i ∈ live E g from hi)
        obtain ⟨h1,h2⟩ := hv i hi
        dsimp [B]
        omega
    rw [reads_step]
    constructor
    · rintro ⟨r, hr, hs⟩
      refine ⟨r, (sum_le_sum_of_subset (subset_univ A)).trans hr, ?_⟩
      intro y v hyv hy
      dsimp only
      intro hd
      let yl i := if i ∈ A then y i else 0
      let vl i := if i ∈ A then minority E B r y v i else 0
      have hyl (i) (hi : i ∈ A) : yl i = y i := if_pos hi
      have hvl (i) (hi : i ∈ A) : vl i = minority E B r y v i := if_pos hi
      have hout (i) (hi : i ∉ A) : yl i = 0 ∧ vl i = 0 := by simp [yl,vl,hi]
      have hV (i) (hi : i ∈ A) :
          yl i+vl i ≤ r i ∧ 2*vl i ≤ g i+(r i-yl i) := by
        rw [hyl i hi, hvl i hi]
        have hgi := mem_live.mp (show i ∈ live E g from hi)
        have hp := hyv i hi
        unfold minority
        dsimp [B]
        omega
      have hsY : univ.sum yl = payment A y :=
        (sum_on_live A yl (fun i hi => (hout i hi).1)).symm.trans (sum_congr rfl hyl)
      have hsV : univ.sum vl = payment A (minority E B r y v) :=
        (sum_on_live A vl (fun i hi => (hout i hi).2)).symm.trans (sum_congr rfl hvl)
      let d := payment A (minority E B r y v)
      let P i := B i+y i+2*minority E B r y v i-(r i+d)
      let Pl i := B i+yl i+2*vl i-(r i+d)
      let G i := g i+(r i-yl i)-2*vl i
      have hPl (i) (hi : i ∈ A) : Pl i = P i := by simp [Pl,P,hyl i hi,hvl i hi]
      have ha : active A Pl = active A P := by
        ext i
        simp only [active_mem]
        by_cases hi : i ∈ A <;> simp [hi, hPl i]
      have hn := hs yl vl (by
        intro i
        by_cases hi : i ∈ A
        · obtain ⟨h1,h2⟩ := hV i hi
          exact ⟨by omega, by omega, h2⟩
        · obtain ⟨h1,h2⟩ := hout i hi
          simp [h1,h2]) (hsY ▸ hy) (hsV ▸ hd)
      rw [hsV, hsY] at hn
      have hnext := (ih G (E-d) (z-payment A y) (n-univ.sum r)).1 hn
      obtain ⟨hA,hB⟩ := active_eq r yl vl d hd hV hout
      rw [hA, ha] at hnext
      have hBF (i) (hi : i ∈ active A P) : E-d+1-G i = P i := by
        have hi' : i ∈ active A Pl := ha.symm ▸ hi
        exact (hB i hi').trans (hPl i (active_mem.mp hi).1)
      apply reads_monotone _ (Nat.sub_le_sub_left (sum_le_sum_of_subset (subset_univ A)) n)
      exact reads_congr _ hBF hnext
    · rintro ⟨p,hp,hs⟩
      let r i := if i ∈ A then p i else 0
      have hr (i) (hi : i ∈ A) : r i = p i := if_pos hi
      have hn : univ.sum r = payment A p :=
        (sum_on_live A r (fun i hi => if_neg hi)).symm.trans (sum_congr rfl hr)
      refine ⟨r, hn ▸ hp, ?_⟩
      intro y v hyv hy hv
      have hout (i) (hi : i ∉ A) : y i = 0 ∧ v i = 0 := by
        obtain ⟨hh,hv,_⟩ := hyv i
        rw [show r i = 0 from if_neg hi] at hh hv
        omega
      have hyA := sum_on_live A y (fun i hi => (hout i hi).1)
      have hvA := sum_on_live A v (fun i hi => (hout i hi).2)
      have hV (i) (hi : i ∈ A) :
          y i+v i ≤ p i ∧ 2*v i ≤ g i+(p i-y i) := by
        obtain ⟨h1,h2,h3⟩ := hyv i
        rw [hr i hi] at h1 h2 h3
        exact ⟨by omega,h3⟩
      have hm (i) (hi : i ∈ A) : minority E B p y v i = v i := by
        have hg := mem_live.mp (show i ∈ live E g from hi)
        obtain ⟨h1,h2⟩ := hV i hi
        unfold minority
        dsimp [B]
        exact min_eq_right (by omega)
      have hd : payment A (minority E B p y v) = univ.sum v :=
        (sum_congr rfl hm).trans hvA
      have hnext := hs y v (fun i hi => (hV i hi).1) (hyA ▸ hy)
      dsimp only at hnext
      rw [hd,hyA] at hnext
      let G i := g i+(r i-y i)-2*v i
      let P := deficit E (univ.sum v) B p y v
      let Pr i := B i+y i+2*v i-(r i+univ.sum v)
      have hP (i) (hi : i ∈ A) : Pr i = P i := by simp [Pr,P,deficit,hr i hi,hm i hi]
      have ha : active A Pr = active A P := by
        ext i
        simp only [active_mem]
        by_cases hi : i ∈ A <;> simp [hi,hP i]
      obtain ⟨hA,hB⟩ := active_eq r y v _ hv (by
        intro i hi
        simpa only [hr i hi] using hV i hi) hout
      rw [hn]
      apply (ih G _ _ _).2
      rw [hA,ha]
      apply reads_congr _ _ (hnext hv)
      intro i hi
      exact ((hB i (ha.symm ▸ hi)).trans (hP i (active_mem.mp hi).1)).symm

private theorem scalar_shrink {E t h k z s : Nat} (hk : 2 ≤ k) (hh : k ≤ h) :
    scalar E t h z (h+s) → scalar E t k z (k+s) := by
  classical
  let A := (range h)
  let C := (range k)
  have hCA : C ⊆ A := range_mono hh
  have ha : 2 ≤ A.card := by simpa [A] using hk.trans hh
  have hc : 2 ≤ C.card := by simpa [C] using hk
  intro ht
  have hp := (plan_scalar E t A z s ha).2 (by simpa [A] using ht)
  have hl := can_mono t hCA le_rfl le_rfl le_rfl hp
  simpa [C] using (plan_scalar E t C z s hc).1 hl

private theorem batch_one {h k r : Nat} (hr : r < h) :
    batch h (h+r) k = k+(k+r-h) := by
  have ⟨hd,hm⟩ := division_form (by omega : 0 < h) hr (show h+r = h*1+r by simp)
  simp [batch,hd,hm]

private theorem scalar_large_step {E t h z s : Nat} (hh : s+2 ≤ h) :
    scalar E (t+1) h z (h+s) ↔
      ∃ r ≤ s, h+r ≤ h*(z+1) ∧
        ∀ k, 2 ≤ k → k ≤ h → k+(k+r-h) ≤ z →
          scalar E t k (z-(k+(k+r-h))) (k+(s-min r (h-k))) := by
  have hpos : 0 < h := by omega
  have hj (r k : Nat) (hr : r ≤ s) (hk : k ≤ h) :
      h+s+batch h (h+r) k-(h+r) = k+(s-min r (h-k)) := by
    rw [batch_one (by omega : r < h)]
    omega
  constructor
  · rintro ⟨p,hp,hb,hs⟩
    by_cases hph : h ≤ p
    · have hd := Nat.div_add_mod p h
      have hql : 1 ≤ p/h := (Nat.le_div_iff_mul_le hpos).2 (by simpa using hph)
      have hqu : p/h ≤ 1 := by
        by_contra! hq
        have he : h*(p/h) = (h-1)*(p/h)+p/h := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ h)]
        have hm := Nat.mul_le_mul_left (h-1) hq
        rw [Nat.mul_succ, Nat.mul_one] at hm
        omega
      have hq : p/h = 1 := by omega
      have hpr : p = h+(p-h) := by omega
      have hr : p-h ≤ s := by omega
      refine ⟨p-h,hr,by omega,?_⟩
      intro k hk hkh hz
      rw [hpr] at hs
      specialize hs k hk hkh (by rwa [batch_one (by omega : p-h < h)])
      rwa [hj _ _ hr hkh, batch_one (by omega : p-h < h)] at hs
    · have hbatch (k : Nat) : batch h p k = k+p-h := by
        simp [batch, Nat.div_eq_of_lt (by omega : p < h), Nat.mod_eq_of_lt (by omega : p < h)]
      refine ⟨0, by omega, ?_, ?_⟩
      · simpa using Nat.mul_le_mul_left h (Nat.succ_pos z)
      · intro k hk hkh hz
        let j := max k (h-p)
        have hjk : k ≤ j := le_max_left _ _
        have hjh : j ≤ h := max_le hkh (Nat.sub_le _ _)
        have hl : h-p ≤ j := le_max_right _ _
        have hT : batch h p j ≤ k := by
          rw [hbatch]
          dsimp [j]
          omega
        have hnext := hs j (hk.trans hjk) hjh (by omega)
        have hv : h+s+batch h p j-p=j+s := by rw [hbatch]; omega
        rw [hv] at hnext
        simp only [Nat.add_zero, Nat.sub_eq_zero_of_le hkh, Nat.zero_min] at hz ⊢
        exact scalar_shrink hk hjk (scalar_relax (by omega) le_rfl (by omega) hnext)
  · rintro ⟨r,hr,hp,hs⟩
    have hdiv : (h+r)/h=1 := (division_form hpos (by omega : r<h)
      (show h+r=h*1+r by simp)).1
    refine ⟨h+r,hp,by rw [hdiv]; omega,?_⟩
    intro k hk hkh hz
    rw [hj r k hr hkh, batch_one (by omega : r < h)] at *
    exact hs k hk hkh hz

private theorem scalar_width_cap (E t : Nat) :
    ∀ h s z : Nat, 2 ≤ h →
      (scalar E t h z (h+s) ↔
        scalar E t (min h (s+2)) z (min h (s+2)+s)) := by
  induction t with
  | zero =>
    intro h s z hh
    by_cases hl : h ≤ s+2
    · rw [min_eq_left hl]
    rw [min_eq_right (by omega : s+2 ≤ h)]
    rw [scalar_base hh, scalar_base (by omega : 2 ≤ s+2)]
    have hz₁ : s/(h-1) = 0 := Nat.div_eq_of_lt (by omega)
    have hz₂ : s/(s+1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [threshold,hz₁,hz₂]
  | succ t ih =>
    intro h s z hh
    by_cases hl : h ≤ s+2
    · rw [min_eq_left hl]
    rw [min_eq_right (by omega : s+2 ≤ h)]
    refine ⟨scalar_shrink (by omega) (by omega),?_⟩
    have hlift (a : Nat) (ha : s+2 ≤ a) :
        scalar E (t+1) a z (a+s) → scalar E (t+1) (a+1) z (a+1+s) := by
      rw [scalar_large_step ha, scalar_large_step (by omega : s+2 ≤ a+1)]
      rintro ⟨r,hr,hpz,hs⟩
      refine ⟨r, hr, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · intro k hk hka hz
        by_cases hc : k+r ≤ a
        · have hsub : min r (a-k)=r := min_eq_left (by omega)
          have hsub' : min r (a+1-k)=r := min_eq_left (by omega)
          rw [hsub', show k+r-(a+1)=0 by omega, Nat.add_zero]
          simpa [hsub, show k+r-a=0 by omega] using hs k hk (by omega) (by omega)
        · have hkk : 2 ≤ k-1 := by omega
          have hx : a+1-k ≤ r := by omega
          let u := s-(a+1-k)
          have he : (k-1)+((k-1)+r-a)+1 = k+(k+r-(a+1)) := by omega
          have hu : min r (a-(k-1)) = a+1-k := by
            rw [show a-(k-1)=a+1-k by omega, min_eq_right hx]
          have hc' : u+2 ≤ k-1 := by dsimp [u]; omega
          have hh' := hs (k-1) hkk (by omega) (by omega)
          rw [hu] at hh'
          change scalar E t (k-1) _ ((k-1)+u) at hh'
          have hnext := scalar_relax (by omega : 0 < k-1) le_rfl
            (show z-(k+(k+r-(a+1))) ≤ z-((k-1)+((k-1)+r-a)) by omega) hh'
          have hx' := (ih (k-1) u _ hkk).1 hnext
          rw [min_eq_right hc'] at hx'
          have hkg := (ih k u (z-(k+(k+r-(a+1)))) hk).2 (by
            rwa [min_eq_right (by omega : u+2 ≤ k)])
          simpa [min_eq_right hx,u] using hkg
    intro hstart
    have hle : s+2 ≤ h := by omega
    exact Nat.le_induction (motive := fun a _ => scalar E (t+1) a z (a+s))
      hstart hlift h hle

private theorem surplus_le {h s p k : Nat} (hh : 2 ≤ h) (hkh : k ≤ h)
    (hkp : h-p ≤ k) : surplus h s p k ≤ s := by
  by_cases hp : p = 0
  · subst p
    have : k = h := by omega
    subst k
    simp [surplus, retained]
  · have hd := (discarded_bounds (p := p) (k := k) (by omega) (by omega) hkh hkp).1
    have hs := retained_split (p := p) hkh
    unfold surplus
    omega

private theorem threshold_le_step {E t h s y : Nat} (hh : 2 ≤ h) :
    y ≤ threshold E (t+1) h s ↔
      ∃ p, legal h s p ∧ y ≤ p+threshold E t h s ∧
        ∀ k, 2 ≤ k → k < h → h-p ≤ k →
          y ≤ retained h p k + threshold E t k (surplus h s p k) := by
  cases y with
  | zero =>
    refine ⟨fun _ => ⟨0, ⟨by omega, by simp; omega⟩, by omega, by simp⟩, fun _ => Nat.zero_le _⟩
  | succ y =>
    simpa only [Nat.succ_le_iff, legal, retained, surplus, batch, and_assoc] using
      (threshold_step (E := E) (t := t) (h := h) (u := s) (z := y)).trans
        (by constructor <;> rintro ⟨p,hp,hb,ht,hs⟩ <;>
            exact ⟨p,hp,hb,ht,fun k h₁ h₂ h₃ => hs k h₂ h₁ h₃⟩)

private theorem affine_bounds (M E t : Nat) : ∀ h s, 2 ≤ h → h ≤ M → s+2 ≤ M →
    t*gain h s ≤ threshold E t h s + 3*M*h ∧ threshold E t h s ≤ t*gain h s+(3*M*h+M) := by
  induction t with
  | zero =>
    intro h s hh hM hs
    have hd := Nat.div_le_self s (h-1)
    constructor
    · simp
    · simp only [Nat.zero_mul, Nat.zero_add, threshold, Nat.rec_zero]
      omega
  | succ t ih =>
    intro h s hh hM hs
    let q := gain h s
    constructor
    · change (t+1)*q ≤ threshold E (t+1) h s + 3*M*h
      suffices ht : (t+1)*q-3*M*h ≤ threshold E (t+1) h s by omega
      apply (threshold_le_step hh).2
      refine ⟨q,legal_gain hh,?_,?_⟩
      · have hi : t*q ≤ threshold E t h s + 3*M*h := (ih h s hh hM hs).1
        rw [Nat.succ_mul]
        omega
      · intro k hk hkh hkp
        have hu := surplus_le (s := s) hh hkh.le hkp
        have hg : q ≤ gain k (surplus h s q k) := gain_child hh hk hkh.le hkp
        have hl := (ih k (surplus h s q k) hk (hkh.le.trans hM) (by omega)).1
        have hm := Nat.mul_le_mul_left t hg
        have hgap := Nat.mul_le_mul_left (3*M) hkh
        rw [Nat.mul_succ] at hgap
        have hq : q ≤ h+2*s := (legal_gain (s := s) hh).1
        rw [Nat.succ_mul]
        omega
    · obtain ⟨p,hp,hself,hbranch⟩ := (threshold_le_step hh).1
        (le_rfl : threshold E (t+1) h s ≤ _)
      rw [Nat.succ_mul]
      by_cases hpq : p ≤ q
      · have := (ih h s hh hM hs).2
        omega
      · obtain ⟨k,hk,hkh,hkp,hg⟩ := faster_drop hh hp (by omega : q < p)
        have hu := surplus_le (s := s) hh hkh.le hkp
        have hK := (ih k (surplus h s p k) hk (hkh.le.trans hM) (by omega)).2
        have hle := Nat.mul_le_mul_left t hg
        have hret : retained h p k ≤ p := by have := retained_split (p := p) hkh.le; omega
        have hgap := Nat.mul_le_mul_left (3*M) hkh
        rw [Nat.mul_succ] at hgap
        have hp₁ := hp.1
        have := hbranch k hk hkh hkp
        omega

private theorem interval_stable (r : Nat → Int) (N B : Nat)
    (hb : ∀ t, -(B : Int) ≤ r t ∧ r t ≤ B)
    (hs : ∀ t u, N ≤ t → N ≤ u → r t ≤ r u → r (t+1) ≤ r (u+1)) :
    ∀ t, N+2*B ≤ t → r t = r (N+2*B) := by
  have next_eq (t u : Nat) (ht : N ≤ t) (hu : N ≤ u) (he : r t = r u) :
      r (t+1) = r (u+1) := le_antisymm (hs t u ht hu he.le) (hs u t hu ht he.ge)
  have stable (j : Nat) (hj : N ≤ j) (he : r (j+1) = r j) :
      ∀ t, j ≤ t → r t = r j := by
    have hstep : ∀ t, j ≤ t → r (t+1) = r t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact he
      | succ t ht ih => exact next_eq (t+1) t (by omega) (by omega) ih
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => exact (hstep t ht).trans ih
  have hit : ∃ j, N ≤ j ∧ j ≤ N+2*B ∧ r (j+1) = r j := by
    by_contra! hn
    rcases le_total (r N) (r (N+1)) with hm | hm
    · have hm' : ∀ t, N ≤ t → r t ≤ r (t+1) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hm
        | succ t ht ih => exact hs t (t+1) ht (by omega) ih
      have hx : ∀ d ≤ 2*B+1, r N+d ≤ r (N+d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          intro hd
          have h₁ := ih (by omega)
          have h₂ := hm' (N+d) (by omega)
          have h₃ := hn (N+d) (by omega) (by omega)
          rw [← Nat.add_assoc N d 1]
          push_cast
          omega
      have := hx (2*B+1) le_rfl
      have := (hb N).1
      have := (hb (N+(2*B+1))).2
      push_cast at *
      omega
    · have hm' : ∀ t, N ≤ t → r (t+1) ≤ r t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hm
        | succ t ht ih => exact hs (t+1) t (by omega) ht ih
      have hx : ∀ d ≤ 2*B+1, r (N+d)+d ≤ r N := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          intro hd
          have h₁ := ih (by omega)
          have h₂ := hm' (N+d) (by omega)
          have h₃ := hn (N+d) (by omega) (by omega)
          rw [← Nat.add_assoc N d 1]
          push_cast
          omega
      have := hx (2*B+1) le_rfl
      have := (hb N).2
      have := (hb (N+(2*B+1))).1
      push_cast at *
      omega
  obtain ⟨j,hj,hjb,he⟩ := hit
  intro t ht
  exact (stable j hj he t (hjb.trans ht)).trans (stable j hj he _ hjb).symm

private noncomputable def residual (E t h s : Nat) : Int :=
  (threshold E t h s : Int)-(t : Int)*(gain h s : Int)

private theorem residual_bound (M E t h s : Nat) (hh : 2 ≤ h) (hM : h ≤ M)
    (hs : s+2 ≤ M) :
    -((4*M*M : Nat) : Int) ≤ residual E t h s ∧ residual E t h s ≤ (4*M*M : Nat) := by
  have ⟨hl,hu⟩ := affine_bounds M E t h s hh hM hs
  have h₁ := Nat.mul_le_mul_left (3*M) hM
  have h₂ := Nat.le_mul_of_pos_right M (show 0 < M by omega)
  have he : 4*M*M=3*M*M+M*M := by ring
  have hb : 3*M*h+M ≤ 4*M*M := by omega
  have hl' : (t*gain h s : Nat) ≤ threshold E t h s + 4*M*M := by omega
  have hu' : threshold E t h s ≤ t*gain h s+4*M*M := by omega
  unfold residual
  exact ⟨by exact_mod_cast (show -((4*M*M : Nat) : Int) ≤
      (threshold E t h s : Int)-(t*gain h s : Nat) by omega), by
      have h : (threshold E t h s : Int) ≤ (t*gain h s : Nat)+(4*M*M : Nat) := by exact_mod_cast hu'
      push_cast at h
      omega⟩

private theorem shift_step {E t h s : Nat} (hh : 2 ≤ h) (y : Int) :
    y ≤ residual E (t+1) h s ↔ ∃ p, legal h s p ∧
      y ≤ residual E t h s + (p : Int) - (gain h s : Int) ∧
      ∀ k, 2 ≤ k → k < h → h-p ≤ k →
        y ≤ residual E t k (surplus h s p k) +
          (t : Int)*((gain k (surplus h s p k) : Int)-(gain h s : Int)) +
          (retained h p k : Int) - (gain h s : Int) := by
  have hi (x : Int) : (x.toNat : Int) = max x 0 := by omega
  have hz (K : Nat) : y+((t+1 : Nat) : Int)*(gain h s : Int) ≤ K ↔
      (y+((t+1 : Nat) : Int)*(gain h s : Int)).toNat ≤ K := by omega
  unfold residual
  have he : ((t+1 : Nat) : Int)*(gain h s : Int) = (t : Int)*(gain h s : Int)+gain h s := by
    push_cast
    ring
  have hn (K : Nat) : y ≤ (K : Int)-((t+1 : Nat) : Int)*(gain h s : Int) ↔
      (y+((t+1 : Nat) : Int)*(gain h s : Int)).toNat ≤ K := by rw [← hz]; omega
  rw [hn, threshold_le_step hh]
  constructor <;> rintro ⟨p,hp,h₁,h₂⟩ <;> refine ⟨p,hp,?_,?_⟩
  · rw [← hz] at h₁
    rw [he] at h₁
    push_cast at h₁
    omega
  · intro k hk hkh hkp
    have h := h₂ k hk hkh hkp
    rw [← hz,he] at h
    push_cast at h
    rw [mul_sub]
    omega
  · rw [← hz,he]
    push_cast
    omega
  · intro k hk hkh hkp
    have h := h₂ k hk hkh hkp
    rw [mul_sub] at h
    rw [← hz,he]
    push_cast
    omega

private theorem residual_constant (M E : Nat) :
    ∀ h s, 2 ≤ h → h ≤ M → s+2 ≤ M →
    let B := 4*M*M
    let N := 4*B+8*M+4+h*(2*B+1)
    ∀ t u, N ≤ t → N ≤ u → residual E t h s = residual E u h s := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro s hh hM hs
    dsimp only
    let B := 4*M*M
    let N := 4*B+8*M+4+(h-1)*(2*B+1)
    have hnb : N+2*B ≤ 4*B+8*M+4+h*(2*B+1) := by
      have he : h*(2*B+1) = (h-1)*(2*B+1)+(2*B+1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ h)]
      dsimp [N]
      omega
    have hr (t : Nat) : -(B : Int) ≤ residual E t h s ∧ residual E t h s ≤ B :=
      residual_bound M E t h s hh hM hs
    have hbM : 3*M ≤ B := by
      have hm := Nat.mul_le_mul_left (4*M) (show 1 ≤ M by omega)
      rw [Nat.mul_one] at hm
      dsimp [B]
      omega
    have hEq (p k t u : Nat) (hp : legal h s p) (hk : 2 ≤ k) (hkh : k < h)
        (hkp : h-p ≤ k) (ht : N ≤ t) (hu : N ≤ u) (y : Int) (hy : -(B : Int) ≤ y ∧ y ≤ B) :
        (y ≤ residual E t k (surplus h s p k) +
          (t : Int)*((gain k (surplus h s p k) : Int)-(gain h s : Int)) +
          (retained h p k : Int) - (gain h s : Int)) ↔
        (y ≤ residual E u k (surplus h s p k) +
          (u : Int)*((gain k (surplus h s p k) : Int)-(gain h s : Int)) +
          (retained h p k : Int) - (gain h s : Int)) := by
      let v := surplus h s p k
      let q := gain h s
      let q' := gain k v
      have hv := surplus_le (s := s) hh hkh.le hkp
      have hsmall : v+2 ≤ M := by dsimp [v]; omega
      have hQ := (legal_gain (s := s) hh).1
      have hP := hp.1
      have hRet : retained h p k ≤ p := by have := retained_split (p := p) hkh.le; omega
      have hQb : q ≤ B := by dsimp [q]; omega
      have hRetb : retained h p k ≤ B := by omega
      have hb (j : Nat) (hj : N ≤ j) : (4*B+1 : Nat) ≤ j := by dsimp [N] at hj; omega
      have hl (j : Nat) := residual_bound M E j k v hk (hkh.le.trans hM) hsmall
      change (_ ≤ residual E t k v + (t : Int)*((q' : Int)-(q : Int)) +
        (retained h p k : Int)-(q : Int)) ↔
        (_ ≤ residual E u k v + (u : Int)*((q' : Int)-(q : Int)) +
        (retained h p k : Int)-(q : Int))
      rcases lt_trichotomy q' q with hlt | he | hgt
      · have hd : (q' : Int)-(q : Int) ≤ -1 := by omega
        have hx (j : Nat) (hj : N ≤ j) :
            ¬ y ≤ residual E j k v + (j : Int)*((q' : Int)-(q : Int)) +
              (retained h p k : Int)-(q : Int) := by
          have hm := mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ (j : Int) by omega)
          rw [mul_neg_one] at hm
          have hbt := hb j hj
          have hul := (hl j).2
          omega
        simp [hx t ht, hx u hu]
      · have heq : residual E t k v = residual E u k v := by
          apply ih k hkh v hk (hkh.le.trans hM) hsmall
          all_goals
            have hx := Nat.mul_le_mul_right (2*B+1) (show k ≤ h-1 by omega)
            dsimp [N] at ht hu
            change 4*B+8*M+4+k*(2*B+1) ≤ _
            omega
        rw [heq,he]
        simp
      · have hd : (1 : Int) ≤ (q' : Int)-(q : Int) := by omega
        have hx (j : Nat) (hj : N ≤ j) :
            y ≤ residual E j k v + (j : Int)*((q' : Int)-(q : Int)) +
              (retained h p k : Int)-(q : Int) := by
          have hm := mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ (j : Int) by omega)
          rw [mul_one] at hm
          have hbt := hb j hj
          have hul := (hl j).1
          omega
        simp [hx t ht, hx u hu]
    have hmono (t u : Nat) (ht : N ≤ t) (hu : N ≤ u)
        (hle : residual E t h s ≤ residual E u h s) :
        residual E (t+1) h s ≤ residual E (u+1) h s := by
      let y := residual E (t+1) h s
      obtain ⟨p,hp,h₁,h₂⟩ := (shift_step hh y).1 le_rfl
      apply (shift_step hh y).2
      refine ⟨p,hp,by omega,?_⟩
      intro k hk hkh hkp
      exact (hEq p k t u hp hk hkh hkp ht hu y (hr (t+1))).1 (h₂ k hk hkh hkp)
    intro t u ht hu
    exact (interval_stable _ N B hr hmono t (hnb.trans ht)).trans
      (interval_stable _ N B hr hmono u (hnb.trans hu)).symm

private theorem cutoff_exact {M E h s t : Nat} (hh : 2 ≤ h) (hM : h ≤ M) (hs : s+2 ≤ M) :
    threshold E t h s =
      threshold E (min t (32*M^3)) h s + (t-32*M^3)*gain h s := by
  let C := 32*M^3
  change threshold E t h s = threshold E (min t C) h s + (t-C)*gain h s
  by_cases ht : t ≤ C
  · simp [min_eq_left ht,Nat.sub_eq_zero_of_le ht]
  have hC : 4*(4*M*M)+8*M+4+h*(2*(4*M*M)+1) ≤ C := by
    have h₁ := Nat.mul_le_mul_right (2*(4*M*M)+1) hM
    have h₂ := Nat.mul_le_mul_left (M*M) (show 2 ≤ M by omega)
    have h₃ := Nat.mul_le_mul_left M (show 2 ≤ M by omega)
    dsimp [C]
    nlinarith
  have he := residual_constant M E h s hh hM hs t C (by omega) hC
  have hsplit : (t-C)*gain h s+C*gain h s=t*gain h s := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : C ≤ t)]
  rw [min_eq_right (by omega : C ≤ t)]
  unfold residual at he
  push_cast at he
  have hz : (t : Int)*(gain h s : Int) = ((t-C : Nat) : Int)*gain h s+C*gain h s := by exact_mod_cast hsplit.symm
  omega

private theorem plan_replacement_cap (t : Nat) {I : Type} (A : Finset I) (E z s S : Nat)
    (hs : s ≤ S) : Plan t A E z s ↔ Plan t A (min E (S+1)) z s := by
  classical
  induction t generalizing A z s with
  | zero =>
    rw [can_zero, can_zero]
    by_cases ha : A.card ≤ 1
    · simp [Nat.sub_eq_zero_of_le ha]
    by_cases he : E ≤ S+1
    · rw [min_eq_left he]
    rw [min_eq_right (by omega : S+1 ≤ E)]
    have h₁ := Nat.mul_le_mul_right (E+z) (show 1 ≤ A.card-1 by omega)
    have h₂ := Nat.mul_le_mul_right (S+1+z) (show 1 ≤ A.card-1 by omega)
    rw [Nat.one_mul] at h₁ h₂
    omega
  | succ t ih =>
    rw [can_succ, can_succ]
    apply or_congr Iff.rfl
    apply exists_congr
    intro q
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    constructor <;> intro hh B hBA hb hc hp
    · exact (ih B _ _ (Nat.le_trans (Nat.sub_le _ _) hs)).1 (hh B hBA hb hc hp)
    · exact (ih B _ _ (Nat.le_trans (Nat.sub_le _ _) hs)).2 (hh B hBA hb hc hp)

private theorem board_threshold {a b w e s t z : Nat} {H : Board a b}
    (hw : 0 < w) (hm : 2 ≤ matchSize H) :
    raw H w (t+1) (matchSize H*(e+1)+e+z+s) e z ↔
      z < threshold (min e (s+1)) t (min (matchSize H) (s+2)) s := by
  classical
  let m := matchSize H
  let A : Finset (Fin m) := univ
  let n := m*(e+1)+e+z+s
  have ha : A.card = m := by simp [A]
  have hA : 2 ≤ A.card := by rw [ha]; exact hm
  have hH : H ≠ ∅ := by
    intro he
    subst H
    simp [matchSize,score] at hm
  have hB : ∀ i ∈ A, 0 < e+1 ∧ e+1 ≤ e+1 := by simp
  have hlive : live e (fun _ : Fin m => 0) = A := by ext i; simp [live,A]
  have hn : payment A (fun _ => e+1) + e + z + s = n := by simp [payment,ha,n]
  rw [raw_iff_policy, ← game_iff_policy, game_board, or_iff_right hH, and_iff_right hw]
  rw [win_reads, hlive]
  change Reads (t+1) A (fun _ => e+1) e z n ↔ _
  have hR : Reads (t+1) A (fun _ => e+1) e z n ↔ Plan t A e z s :=
    ⟨reads_plan t hB (by omega), fun h => hn ▸ plan_reads t hB h⟩
  rw [hR, plan_replacement_cap t A e z s s le_rfl,
    plan_scalar (min e (s+1)) t A z s hA, ha,
    scalar_width_cap (min e (s+1)) t m s z hm, scalar_threshold]
  omega

end PEqualNP.Outside.L_lib_2180

namespace PEqualNP.Outside.L_lib_2180
private theorem gain_next {h s : Nat} (hs : s+2 ≤ h) : gain (h+1) s = gain h s := by
  have hh : 2 ≤ h := by omega
  have hh' : 2 ≤ h+1 := by omega
  apply Nat.le_antisymm
  · apply (reserve_le_iff hh).1
    have H := (reserve_le_iff (s := s) (q := gain (h+1) s) hh').2 le_rfl
    rw [reserve_step (by omega : 1 ≤ h)] at H
    exact (Nat.le_add_right _ _).trans H
  · apply (reserve_le_iff hh').1
    let q := gain h s
    have H : reserve h q ≤ s := (reserve_le_iff hh).2 le_rfl
    have hq : q-1 < h+1 := by
      by_contra hn
      have H' : (Finset.range (h-1)).sum (fun _ => 1) ≤ reserve h q := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact (Nat.le_div_iff_mul_le (by omega : 0 < j+2)).2 (by simp; omega)
      have hbad : h-1 ≤ s := by simpa using H'.trans H
      omega
    change reserve (h+1) q ≤ s
    simpa [reserve_step (by omega : 1 ≤ h), Nat.div_eq_of_lt hq] using H

private theorem gain_cap (m s : Nat) : gain (min m (s+2)) s = gain m s := by
  by_cases hm : m ≤ s+2
  · rw [min_eq_left hm]
  · have hh : s+2 ≤ m := by omega
    rw [min_eq_right hh]
    clear hm
    induction m, hh using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (gain_next hk).symm

end PEqualNP.Outside.L_lib_2180

open PEqualNP.Outside.L_lib_2180 in
theorem PEqualNP.Outside.L_lib_2180 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b w e spare : Nat,
let L := Fin a
let R := Fin b
let Board := Finset (L × R)
let Site := Sum L R
let Mask := Finset Site
let Pin := Site → Option Bool
let Reply := Option (Mask × Mask)
let ans := fun (D : Board) (u : Pin) =>
  let fam := (Finset.univ : Finset Mask).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else (none : Reply)
let width := fun u : Pin => ((Finset.univ : Mask).filter (fun v => (u v).isSome)).card
∀ H : Board,
let m := H.powerset.sup (fun s =>
  if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0)
0 < w → 2 ≤ m →
let solve := fun (rounds n erased : Nat) =>
  let Rnd := Fin rounds
  let Slot := Fin n
  let T := Rnd → Slot → Option Reply
  ∃ (f : Rnd → Slot → T → Option Pin) (g : T → Board),
    (∀ i j t u, f i j t = some u → width u ≤ w) ∧
    (∀ i j (s t : T), (∀ earlier : Rnd, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t) ∧
    (∀ t : T, ((Finset.univ : Finset (Rnd × Slot)).filter
      (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n) ∧
    ∀ D ⊆ H, ∀ t : T,
      (∀ i j, f i j t = none → t i j = none) →
      ((Finset.univ : Finset (Rnd × Slot)).filter (fun ij => (t ij.1 ij.2).isSome ∧
        ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card ≤ e →
      ((Finset.univ : Finset (Rnd × Slot)).filter
        (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ erased →
      g t = D
let rate := ((Finset.range (2*spare+3)).filter (fun q =>
  (Finset.range (m-1)).sum (fun j => (q-1)/(j+2)) ≤ spare)).sup id
∃ start : Nat, ∃ intercept : Int, ∀ t z : Nat, start ≤ t →
  (solve (t+1) (m*(e+1)+e+z+spare) z ↔
    (z : Int) < (t : Int)*(rate : Int)+intercept)) := by
  intro a b w e s L R Board Site Mask Pin Reply ans width H m hw hm solve rate
  let M := s+2
  let h := min m M
  let E := min e (s+1)
  let C := 32*M^3
  let I := threshold E C h s
  have hr : rate = gain m s := by
    unfold rate gain reserve
    congr 1
    ext v
    simp only [Finset.mem_filter]
  have hg : gain h s = rate := (gain_cap m s).trans hr.symm
  refine ⟨C, (I : Int) - (C : Int)*(rate : Int), ?_⟩
  intro t z ht
  have hsolve : solve (t+1) (m*(e+1)+e+z+s) z ↔ raw H w (t+1) (matchSize H*(e+1)+e+z+s) e z := Iff.rfl
  rw [hsolve, board_threshold hw (show 2 ≤ matchSize H from hm)]
  change z < threshold E t h s ↔ _
  rw [cutoff_exact (M := M) (show 2 ≤ h from le_min hm (by omega : 2 ≤ s+2)) (show h ≤ M from min_le_right _ _) le_rfl]
  change z < threshold E (min t C) h s + (t-C)*gain h s ↔ _
  rw [min_eq_right ht, hg]
  change z < I + (t-C)*rate ↔ _
  rw [← Int.ofNat_lt, Nat.cast_add, Nat.cast_mul, Int.ofNat_sub ht, sub_mul]
  omega
