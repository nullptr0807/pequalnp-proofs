import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61189

abbrev med (a b d : Nat) := max (min a b) (min (max a b) d)
abbrev maj (a b d : Bool) := (a && b) || (a && d) || (b && d)
abbrev sm {c} (a b d : Fin c → Nat) := fun j => med (a j) (b j) (d j)
abbrev wm {k} (a b d : Fin k → Bool) := fun i => maj (a i) (b i) (d i)
abbrev delta (x y : Nat) := x-y+(y-x)
def dist {c} (a b : Fin c → Nat) := ∑ j, delta (a j) (b j)

lemma closer {c} (a b z : Fin c → Nat) (h : sm a b z ≠ a) : dist (sm a b z) b < dist a b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.sum_lt_sum
  · intro j _
    dsimp [sm, med, delta]; omega
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    dsimp [sm, med, delta] at hi ⊢; omega

lemma separ {c} (R : (Fin c → Nat) → Bool → Prop)
    (uniq : ∀ s x y, R s x → R s y → x = y)
    (closed : ∀ a b d x y z, R a x → R b y → R d z → R (sm a b d) (maj x y z))
    {a b} (ha : R a false) (hb : R b true) :
    ∃ (j : Fin c) (flip : Bool), ∀ s x t y, R s x → R t y → s j ≤ t j →
      (xor x flip).toNat ≤ (xor y flip).toNat := by
  classical
  let P := fun n => ∃ a b, R a false ∧ R b true ∧ dist a b = n
  have ex : ∃ n, P n := ⟨_, a,b,ha,hb,rfl⟩
  obtain ⟨u,v,hu,hv,hd⟩ := Nat.find_spec ex
  have minimal a b (ha : R a false) (hb : R b true) : dist u v ≤ dist a b :=
    hd ▸ Nat.find_min' ex (show P (dist a b) from ⟨a,b,ha,hb,rfl⟩)
  have huv : u ≠ v := by rintro rfl; exact Bool.false_ne_true (uniq u _ _ hu hv)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp huv
  have clamp s x (hs : R s x) : sm u v s j = if x then v j else u j := by
    have H := closed u v s false true x hu hv hs
    cases x
    · have he : sm u v s = u := by
        by_contra hn
        exact (Nat.not_lt_of_ge (minimal _ _ H hv)) (closer u v s hn)
      exact congrFun he j
    · have symm (a b : Fin c → Nat) : dist a b = dist b a := by
        unfold dist; apply Finset.sum_congr rfl; intro i _; dsimp [delta]; omega
      have sw : sm u v s = sm v u s := by funext i; dsimp [sm,med]; omega
      have he : sm v u s = v := by
        by_contra hn
        have low := minimal _ _ hu H
        rw [symm u v, symm u (sm u v s), sw] at low
        exact (Nat.not_lt_of_ge low) (closer v u s hn)
      exact congrFun (sw.trans he) j
  refine ⟨j, decide (v j < u j), ?_⟩
  intro s x t y hs ht hle
  have h₁ := clamp s x hs
  have h₂ := clamp t y ht
  by_cases hh : v j < u j <;> cases x <;> cases y <;>
    simp [hh,sm,med] at h₁ h₂ ⊢ <;> omega

abbrev Stable {c k} (H : (Fin c → Nat) → (Fin k → Bool) → Prop) :=
  ∀ a b d x y z, H a x → H b y → H d z → H (sm a b d) (wm x y z)
abbrev Accept {c k} (T : (Fin k → Bool) → Prop) :=
  ∃ A B, @Stable c k A ∧ Stable B ∧ ∀ x y, (∃ s, A s x ∧ B s y) ↔ T x ∧ x = y
abbrev LeB {c k} (axis : Fin k → Option (Fin c)) (flip : Fin k → Bool) (j : Fin c) (x y : Fin k → Bool) :=
  ∀ i, axis i = some j → (xor (x i) (flip i)).toNat ≤ (xor (y i) (flip i)).toNat
abbrev Blocks {c k} (T : (Fin k → Bool) → Prop) :=
  ∃ (axis : Fin k → Option (Fin c)) (flip : Fin k → Bool),
    (∀ i, axis i = none → ∀ x y, T x → T y → x i = y i) ∧
    ∀ j x y, T x → T y → LeB axis flip j x y ∨ LeB axis flip j y x

lemma forward {c k} {T : (Fin k → Bool) → Prop} (h : @Accept c k T) : @Blocks c k T := by
  classical
  obtain ⟨A,B,hA,hB,hAB⟩ := h
  let R i s (b : Bool) := ∃ x, A s x ∧ B s x ∧ x i = b
  have sel (i : Fin k) : ∃ (ax : Option (Fin c)) (f : Bool),
      (ax = none → ∀ x y, T x → T y → x i = y i) ∧
      ∀ j, ax = some j → ∀ s x t y, R i s x → R i t y → s j ≤ t j →
        (xor x f).toNat ≤ (xor y f).toNat := by
    by_cases hc : ∀ x y, T x → T y → x i = y i
    · exact ⟨none,false,fun _ => hc,by simp⟩
    push Not at hc
    obtain ⟨x,y,hx,hy,hxy⟩ := hc
    obtain ⟨s,hs,hs'⟩ := (hAB x x).mpr ⟨hx,rfl⟩
    obtain ⟨t,ht,ht'⟩ := (hAB y y).mpr ⟨hy,rfl⟩
    have ex : (∃ s, R i s false) ∧ (∃ t, R i t true) := by
      cases exx : x i <;> cases eyy : y i
      · exact False.elim (hxy (exx.trans eyy.symm))
      · exact ⟨⟨s,x,hs,hs',exx⟩,⟨t,y,ht,ht',eyy⟩⟩
      · exact ⟨⟨t,y,ht,ht',eyy⟩,⟨s,x,hs,hs',exx⟩⟩
      · exact False.elim (hxy (exx.trans eyy.symm))
    obtain ⟨⟨a,ha⟩,b,hb⟩ := ex
    obtain ⟨j,f,H⟩ := separ (R i) (by
      rintro s _ _ ⟨x,hx,_,rfl⟩ ⟨y,_,hy,rfl⟩
      exact congrFun ((hAB x y).mp ⟨s,hx,hy⟩).2 i) (by
      rintro a b d _ _ _ ⟨x,hx,hx',rfl⟩ ⟨y,hy,hy',rfl⟩ ⟨z,hz,hz',rfl⟩
      exact ⟨_,hA _ _ _ _ _ _ hx hy hz,hB _ _ _ _ _ _ hx' hy' hz',rfl⟩) ha hb
    exact ⟨some j,f,by simp,by intro j' hj; cases hj; exact H⟩
  choose axis flip hc hle using sel
  refine ⟨axis,flip,hc,?_⟩
  intro j x y hx hy
  obtain ⟨s,hs,hs'⟩ := (hAB x x).mpr ⟨hx,rfl⟩
  obtain ⟨t,ht,ht'⟩ := (hAB y y).mpr ⟨hy,rfl⟩
  rcases le_total (s j) (t j) with hh|hh
  · exact Or.inl fun i hi => hle i j hi s _ t _ ⟨x,hs,hs',rfl⟩ ⟨y,ht,ht',rfl⟩ hh
  · exact Or.inr fun i hi => hle i j hi t _ s _ ⟨y,ht,ht',rfl⟩ ⟨x,hs,hs',rfl⟩ hh

lemma glue {c k} {T : (Fin k → Bool) → Prop} (ne : ∃ x, T x)
    (cl : ∀ x y z, T x → T y → T z → T (wm x y z))
    (rank : (Fin k → Bool) → Fin c → Nat)
    (rm : ∀ x y z, T x → T y → T z → ∀ j, rank (wm x y z) j = med (rank x j) (rank y j) (rank z j))
    (s : Fin c → Nat) (pair : ∀ i j, ∃ w, T w ∧ rank w i = s i ∧ rank w j = s j) :
    ∃ w, T w ∧ rank w = s := by
  classical
  have aux (F : Finset (Fin c)) (j : Fin c) : ∃ w, T w ∧ (∀ i ∈ F, rank w i = s i) ∧ rank w j = s j := by
    induction F using Finset.induction_on generalizing j with
    | empty => obtain ⟨w,hw,h,_⟩ := pair j j; exact ⟨w,hw,by simp,h⟩
    | insert a F _ ih =>
      obtain ⟨x,hx,hF,ha⟩ := ih a
      obtain ⟨y,hy,hG,hj⟩ := ih j
      obtain ⟨z,hz,hb,hl⟩ := pair a j
      refine ⟨_,cl _ _ _ hx hy hz,?_,?_⟩
      · intro i hi
        rw [rm _ _ _ hx hy hz]; rcases Finset.mem_insert.mp hi with rfl|hi
        · rw [ha,hb]; unfold med; omega
        · rw [hF i hi,hG i hi]; unfold med; omega
      · rw [rm _ _ _ hx hy hz,hj,hl]; unfold med; omega
  by_cases h : Nonempty (Fin c)
  · obtain ⟨w,hw,hF,_⟩ := aux Finset.univ h.some
    exact ⟨w,hw,funext fun i => hF i (Finset.mem_univ _)⟩
  · obtain ⟨w,hw⟩ := ne; exact ⟨w,hw,funext fun i => (h ⟨i⟩).elim⟩

abbrev mask {c k} (axis : Fin k → Option (Fin c)) (flip : Fin k → Bool) (x : Fin k → Bool) (j : Fin c) :=
  Finset.univ.filter fun i => axis i = some j ∧ xor (x i) (flip i) = true
lemma subMask {c k ax f j x y} (h : @LeB c k ax f j x y) : mask ax f x j ⊆ mask ax f y j := by
  intro i hi; simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  refine ⟨hi.1,?_⟩; have H := h i hi.1; rw [hi.2] at H
  cases hh : xor (y i) (f i) <;> simp_all

lemma middle {c k ax f j x y z} (h : @LeB c k ax f j x y) (g : LeB ax f j y z) :
    mask ax f (wm x y z) j = mask ax f y j := by
  ext i; simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and]; by_cases e : ax i = some j
  · have H := h i e; have G := g i e; simp only [e,true_and]; unfold wm maj
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> cases hf : f i <;> simp_all
  · simp [e]

lemma swap12 {k} (x y z : Fin k → Bool) : wm x y z = wm y x z := by
  funext i; change maj (x i) (y i) (z i) = maj (y i) (x i) (z i); cases x i <;> cases y i <;> cases z i <;> rfl
lemma swap23 {k} (x y z : Fin k → Bool) : wm x y z = wm x z y := by
  funext i; change maj (x i) (y i) (z i) = maj (x i) (z i) (y i); cases x i <;> cases y i <;> cases z i <;> rfl

abbrev Decode {c k} (axis : Fin k → Option (Fin c)) (cut : Fin k → Nat) (base : Fin k → Bool)
    (s : Fin c → Nat) (x : Fin k → Bool) := ∀ i, (axis i = none → x i = base i) ∧
      ∀ j, axis i = some j → x i = if s j < cut i then base i else !(base i)
lemma uniqueDec {c k ax cut base s x y} (h : @Decode c k ax cut base s x) (g : Decode ax cut base s y) : x = y := by
  funext i; cases e : ax i with
  | none => exact ((h i).1 e).trans ((g i).1 e).symm
  | some j => exact ((h i).2 j e).trans ((g i).2 j e).symm

lemma encode {c k} {T : (Fin k → Bool) → Prop} (ne : ∃ w, T w) (h : @Blocks c k T) :
    ∃ (r : (Fin k → Bool) → Fin c → Fin (k+1)) (ax : Fin k → Option (Fin c)) (cut : Fin k → Nat) (base : Fin k → Bool),
    (∀ x y z, T x → T y → T z → ∀ j, (r (wm x y z) j).val = med (r x j).val (r y j).val (r z j).val) ∧
    ∀ x, T x → Decode ax cut base (fun j => (r x j).val) x := by
  classical
  obtain ⟨w,hw⟩ := ne
  obtain ⟨ax,f,hc,tot⟩ := h
  let r (x : Fin k → Bool) (j : Fin c) : Fin (k+1) := ⟨(mask ax f x j).card, by
    have H := Finset.card_le_univ (mask ax f x j); simp only [Fintype.card_fin] at H; omega⟩
  let P (i : Fin k) (n : Nat) := ∃ j x, ax i = some j ∧ T x ∧ xor (x i) (f i) = true ∧ (r x j).val = n
  let cut i := if H : ∃ n, P i n then Nat.find H else k+1
  let base i := if ax i = none then w i else f i
  refine ⟨r,ax,cut,base,?_,?_⟩
  · intro x y z hx hy hz j
    have mid a b d (H : LeB ax f j a b) (G : LeB ax f j b d) : (r (wm a b d) j).val = (r b j).val := congrArg Finset.card (middle H G)
    have mono a b (H : LeB ax f j a b) : (r a j).val ≤ (r b j).val := Finset.card_le_card (subMask H)
    rcases tot j x y hx hy with H|H <;> rcases tot j x z hx hz with G|G <;> rcases tot j y z hy hz with K|K <;>
      first | have E := mid _ _ _ H K | have E := mid _ _ _ G K | have E := mid _ _ _ H G | have E := mid _ _ _ K H | have E := mid _ _ _ K G | have E := mid _ _ _ G H
    all_goals
      have H' := mono _ _ H; have G' := mono _ _ G; have K' := mono _ _ K
      try simp only [swap12,swap23] at E ⊢
      unfold med; omega
  · intro x hx i
    refine ⟨fun e => by simpa [base,e] using hc i e x w hx hw,?_⟩
    intro j e
    have be : base i = f i := by simp [base,e]
    rw [be]; by_cases X : xor (x i) (f i) = true
    · have ex : ∃ n, P i n := ⟨_,j,x,e,hx,X,rfl⟩
      have lo := Nat.find_min' ex (show P i (r x j).val from ⟨j,x,e,hx,X,rfl⟩)
      simp only [cut,dif_pos ex,if_neg (Nat.not_lt_of_ge lo)]; cases a : x i <;> cases b : f i <;> simp_all
    · have lo : (r x j).val < cut i := by
        by_cases ex : ∃ n, P i n
        · obtain ⟨j',y,ey,hy,Y,eq⟩ := Nat.find_spec ex
          have jj : j' = j := Option.some.inj (ey.symm.trans e); subst j'
          have out : i ∉ mask ax f x j := fun hh => X (Finset.mem_filter.mp hh).2.2
          have inside : i ∈ mask ax f y j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,Y⟩
          have sub : mask ax f x j ⊆ mask ax f y j := (tot j x y hx hy).elim subMask (fun H => False.elim (out (subMask H inside)))
          have lt := Finset.card_lt_card (show mask ax f x j ⊂ mask ax f y j from Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => out (eq ▸ inside)⟩)
          simpa only [cut,dif_pos ex,← eq] using lt
        · simpa only [cut,dif_neg ex] using (r x j).isLt
      rw [if_pos lo]; cases a : x i <;> cases b : f i <;> simp_all

end PEqualNP.Outside.L_meta_61189

theorem PEqualNP.Outside.L_meta_61189 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ c k : Nat, let C := Fin c
  let I := Fin k
  let W := I → Bool
  let S := C → Nat
  let D := Fin (k+1)
  let med := fun a b d : Nat => max (min a b) (min (max a b) d)
  let sm := fun (a b d : S) j => med (a j) (b j) (d j)
  let wm := fun (a b d : W) i => (a i && b i) || (a i && d i) || (b i && d i)
  let stable := fun (H : S → W → Prop) => ∀ a b d x y z,
    H a x → H b y → H d z → H (sm a b d) (wm x y z)
  ∀ T : W → Prop, (∃ x, T x) → (∀ x y z, T x → T y → T z → T (wm x y z)) →
    let accepts := ∃ A B : S → W → Prop, stable A ∧ stable B ∧
      ∀ x y, (∃ s, A s x ∧ B s y) ↔ T x ∧ x = y
    let blocks := ∃ (axis : I → Option C) (flip : I → Bool),
      (∀ i, axis i = none → ∀ x y, T x → T y → x i = y i) ∧
      ∀ j x y, T x → T y →
        let le := fun (u v : W) => ∀ i, axis i = some j →
          (xor (u i) (flip i)).toNat ≤ (xor (v i) (flip i)).toNat
        le x y ∨ le y x
    (accepts ↔ blocks) ∧ (blocks →
      ∃ (rank : W → C → D) (axis : I → Option C) (cut : I → Nat) (base : I → Bool),
        (∀ x y z, T x → T y → T z → ∀ j,
          (rank (wm x y z) j).val = med (rank x j).val (rank y j).val (rank z j).val) ∧
        ∀ x y, (∃ s : C → D,
          (∀ j, ∃ w, T w ∧ rank w j = s j) ∧
          (∀ u v, ∃ w, T w ∧ rank w u = s u ∧ rank w v = s v) ∧
          ∀ i, (axis i = none → x i = base i ∧ y i = base i) ∧
            (∀ j, axis i = some j →
              let b := if (s j).val < cut i then base i else !(base i)
              x i = b ∧ y i = b)) ↔ T x ∧ x = y)) := by
  classical
  intro c k
  dsimp only
  intro T ne cl
  constructor
  · refine ⟨PEqualNP.Outside.L_meta_61189.forward, ?_⟩
    intro h
    obtain ⟨r,ax,cut,base,rm,dec⟩ := PEqualNP.Outside.L_meta_61189.encode ne h
    let R (s : Fin c → Nat) (x : Fin k → Bool) := T x ∧ s = fun j => (r x j).val
    have st : PEqualNP.Outside.L_meta_61189.Stable R := by
      rintro a b d x y z ⟨hx,rfl⟩ ⟨hy,rfl⟩ ⟨hz,rfl⟩
      exact ⟨cl _ _ _ hx hy hz,funext fun j => (rm _ _ _ hx hy hz j).symm⟩
    refine ⟨R,R,st,st,?_⟩
    intro x y; constructor
    · rintro ⟨s,⟨hx,ex⟩,⟨hy,ey⟩⟩
      have dx := dec x hx; have dy := dec y hy
      rw [← ex] at dx; rw [← ey] at dy
      exact ⟨hx,PEqualNP.Outside.L_meta_61189.uniqueDec dx dy⟩
    · rintro ⟨hx,rfl⟩; exact ⟨_,⟨hx,rfl⟩,⟨hx,rfl⟩⟩
  · intro h
    obtain ⟨r,ax,cut,base,rm,dec⟩ := PEqualNP.Outside.L_meta_61189.encode ne h
    refine ⟨r,ax,cut,base,rm,?_⟩
    intro x y; constructor
    · rintro ⟨s,_,pairs,D⟩
      obtain ⟨w,hw,eq⟩ := PEqualNP.Outside.L_meta_61189.glue ne cl (fun w j => (r w j).val) rm (fun j => (s j).val) (by
        intro u v; obtain ⟨w,hw,hu,hv⟩ := pairs u v; exact ⟨w,hw,congrArg Fin.val hu,congrArg Fin.val hv⟩)
      have dw := dec w hw; rw [eq] at dw
      have dx : PEqualNP.Outside.L_meta_61189.Decode ax cut base (fun j => (s j).val) x :=
        fun i => ⟨fun e => ((D i).1 e).1,fun j e => by by_cases H : (s j).val < cut i <;> simpa [H] using ((D i).2 j e).1⟩
      have dy : PEqualNP.Outside.L_meta_61189.Decode ax cut base (fun j => (s j).val) y :=
        fun i => ⟨fun e => ((D i).1 e).2,fun j e => by by_cases H : (s j).val < cut i <;> simpa [H] using ((D i).2 j e).2⟩
      exact ⟨PEqualNP.Outside.L_meta_61189.uniqueDec dw dx ▸ hw,PEqualNP.Outside.L_meta_61189.uniqueDec dx dy⟩
    · rintro ⟨hx,rfl⟩
      have d := dec x hx
      exact ⟨r x,fun _ => ⟨x,hx,rfl⟩,fun _ _ => ⟨x,hx,rfl,rfl⟩,fun i =>
        ⟨fun e => ⟨(d i).1 e,(d i).1 e⟩,fun j e => by
          have E := (d i).2 j e
          by_cases H : (r x j).val < cut i <;> simp [H] at E ⊢ <;> exact E⟩⟩
