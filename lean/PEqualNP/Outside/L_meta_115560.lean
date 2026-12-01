import PEqualNP.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace PEqualNP.Outside.L_meta_115560

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.TopForm SimpleGraph BigOperators

inductive Expr where
  | bot
  | atom (wire : ℕ)
  | join (both : Bool) (left right : Expr)

def combine (b x y : Bool) : Bool := if b then x && y else x || y

def Expr.run (s : ℕ → Bool) : Expr → Bool
  | .bot => false
  | .atom w => s w
  | .join b l r => combine b (l.run s) (r.run s)

def Expr.mass (f : ℕ → ℕ) : Expr → ℕ
  | .bot => 0
  | .atom w => f w
  | .join _ l r => l.mass f + r.mass f

def Expr.hits (t : Expr) (w : ℕ) : ℕ := t.mass fun i => if i = w then 1 else 0

def Expr.cost (t : Expr) : ℕ := t.mass fun _ => 1

def Expr.sub (t : Expr) (w : ℕ) (u : Expr) : Expr :=
  match t with
  | .bot => .bot
  | .atom z => if z = w then u else .atom z
  | .join b l r => .join b (l.sub w u) (r.sub w u)

lemma subRun (t u : Expr) (w : ℕ) (s : ℕ → Bool) :
    (t.sub w u).run s = t.run (fun z => if z = w then u.run s else s z) := by
  induction t with
  | bot => rfl
  | atom z => by_cases h : z = w <;> simp [Expr.sub, Expr.run, h]
  | join b l r hl hr => simp only [Expr.sub, Expr.run, hl, hr]

lemma subMass (t u : Expr) (w : ℕ) (f : ℕ → ℕ) :
    (t.sub w u).mass f + t.hits w * f w = t.mass f + t.hits w * u.mass f := by
  induction t with
  | bot => simp [Expr.sub, Expr.mass, Expr.hits]
  | atom z => by_cases h : z = w <;> simp [Expr.sub, Expr.mass, Expr.hits, h, Nat.add_comm]
  | join b l r hl hr =>
    simp only [Expr.sub, Expr.hits, Expr.mass, Nat.add_mul] at hl hr ⊢
    omega

def Expr.expand (t : Expr) (w : ℕ) (u : Expr) : Expr :=
  if t.hits w ≤ 1 then t.sub w u else .join false u (t.sub w .bot)

lemma expandCost (t u : Expr) (w : ℕ) (hu : u.cost ≤ 2) :
    (t.expand w u).cost ≤ t.cost + 1 := by
  have a := subMass t u w (fun _ => 1)
  have b := subMass t .bot w (fun _ => 1)
  unfold Expr.cost at hu ⊢
  unfold Expr.expand
  split
  · rename_i h
    rcases (show t.hits w = 0 ∨ t.hits w = 1 by omega) with hz | hz <;> simp [hz] at a <;> omega
  · simp only [Expr.mass, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at b ⊢
    omega

lemma expandMass (t u : Expr) (w : ℕ) (f : ℕ → ℕ) :
    (t.expand w u).mass f ≤ t.mass f + u.mass f := by
  have a := subMass t u w f
  have b := subMass t .bot w f
  unfold Expr.expand
  split
  · rename_i h
    rcases (show t.hits w = 0 ∨ t.hits w = 1 by omega) with hz | hz <;> simp [hz] at a <;> omega
  · simp only [Expr.mass, Nat.mul_zero, Nat.add_zero] at b ⊢
    omega

lemma expandRun (t u : Expr) (w : ℕ) (s : ℕ → Bool) (v : Bool)
    (hv : t.run (fun z => if z = w then u.run s else s z) = v)
    (hshared : 2 ≤ t.hits w → u.run s = true → v = true) :
    (t.expand w u).run s = v := by
  unfold Expr.expand
  split
  · simpa only [subRun] using hv
  · rename_i h
    cases he : u.run s with
    | false => simpa [Expr.run, combine, he, subRun] using hv
    | true => simp [Expr.run, combine, he, hshared (by omega) he]

def gateExpr (b : Bool) (p q : ℕ) : Expr :=
  if p = q then .atom p else .join b (.atom p) (.atom q)

lemma gateRun (b : Bool) (p q : ℕ) (s : ℕ → Bool) :
    (gateExpr b p q).run s = combine b (s p) (s q) := by
  by_cases h : p = q
  · subst q; cases b <;> simp [gateExpr, Expr.run, combine]
  · simp [gateExpr, Expr.run, h]

lemma gateCost (b : Bool) (p q : ℕ) : (gateExpr b p q).cost ≤ 2 := by
  by_cases h : p = q <;> simp [gateExpr, Expr.mass, Expr.cost, h]

lemma gateHits (b : Bool) (p q z : ℕ) :
    (gateExpr b p q).hits z ≤ if z ∈ [p, q] then 1 else 0 := by
  by_cases h : p = q <;> by_cases hp : p = z <;> by_cases hq : q = z <;>
    simp_all [gateExpr, Expr.hits, Expr.mass, eq_comm]

def appendGate (l : List Bool) (g : Gate) : List Bool :=
  l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]

def prefixBits {n : ℕ} (C : Circuit) (k : ℕ) (x : Fin n → Bool) : List Bool :=
  (C.gates.take k).foldl appendGate (List.ofFn x)

def pv {n : ℕ} (C : Circuit) (k : ℕ) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (prefixBits C k x).getD w false

lemma foldLen (gs : List Gate) (l : List Bool) :
    (gs.foldl appendGate l).length = l.length + gs.length := by
  induction gs generalizing l with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, appendGate, List.length_append, List.length_cons, List.length_nil]
    omega

lemma prefLen {n : ℕ} (C : Circuit) (k : ℕ) (hk : k ≤ C.gates.length) (x : Fin n → Bool) :
    (prefixBits C k x).length = n + k := by
  simp [prefixBits, foldLen, Nat.min_eq_left hk]

lemma fullRead (gs : List Gate) (l : List Bool) (w : ℕ) (hw : w < l.length) :
    (gs.foldl appendGate l).getD w false = l.getD w false := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (appendGate l g) (by simp [appendGate]; omega)]
    exact List.getD_append _ _ _ _ hw

lemma prefixRead {n : ℕ} (C : Circuit) (k : ℕ) (hk : k ≤ C.gates.length) (x : Fin n → Bool)
    (w : ℕ) (hw : w < n + k) :
    (C.wires (List.ofFn x)).getD w false = pv C k x w := by
  change (C.gates.foldl appendGate (List.ofFn x)).getD w false = _
  conv_lhs => rw [← List.take_append_drop k C.gates, List.foldl_append]
  exact fullRead _ (prefixBits C k x) w (by rwa [prefLen C k hk x])

lemma prefixNext {n : ℕ} (C : Circuit) (k : ℕ) (hk : k < C.gates.length) (x : Fin n → Bool) :
    prefixBits C (k+1) x = appendGate (prefixBits C k x) (gateAt C k) := by
  unfold prefixBits gateAt
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.getD_eq_getElem _ _ hk]
  rfl

lemma wireStep {n : ℕ} (C : Circuit) (k : ℕ) (hk : k < C.gates.length) (x : Fin n → Bool) :
    pv C (k+1) x = fun w => if w = n+k then
      (gateAt C k).op.eval ((gateAt C k).inputs.map (pv C k x)) else pv C k x w := by
  funext w
  have hl := prefLen C k hk.le x
  by_cases he : w = n+k
  · subst w
    simp only [pv, prefixNext C k hk, appendGate]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hl]
    rfl
  · rw [ite_eq_right he]
    by_cases hw : w < n+k
    · unfold pv
      rw [prefixNext C k hk, appendGate, List.getD_append _ _ _ _ (by omega)]
    · have hl' := prefLen C (k+1) hk x
      unfold pv
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

lemma twoInputs (l : List ℕ) (h : l.length = 2) : ∃ p q, l = [p,q] := by
  match l with
  | [] => simp at h
  | [p] => simp at h
  | [p,q] => exact ⟨p,q,rfl⟩
  | _ :: _ :: _ :: _ => simp at h

def future (n : ℕ) (C : Circuit) (j k : ℕ) : Finset ℕ :=
  (readers n C j).filter fun z => k ≤ z

lemma futureStep (n : ℕ) (C : Circuit) (j k : ℕ) (hk : k < C.gates.length) :
    (future n C j k).card = (future n C j (k+1)).card +
      (if n+j ∈ (gateAt C k).inputs then 1 else 0) := by
  classical
  by_cases h : n+j ∈ (gateAt C k).inputs
  · have eq : future n C j k = insert k (future n C j (k+1)) := by
      ext i
      simp only [future, readers, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hg,hi⟩
        by_cases e : i = k
        · exact Or.inl e
        · exact Or.inr ⟨hg,by omega⟩
      · rintro (rfl | ⟨hg,hi⟩)
        · exact ⟨⟨hk,h⟩,le_rfl⟩
        · exact ⟨hg,by omega⟩
    have nf : k ∉ future n C j (k+1) := by simp [future]
    rw [eq, Finset.card_insert_of_notMem nf, ite_eq_left h]
  · have eq : future n C j k = future n C j (k+1) := by
      ext i
      simp only [future, readers, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi,hr⟩,hl⟩
        exact ⟨⟨hi,hr⟩,by by_contra! hh; exact h ((show i = k by omega) ▸ hr)⟩
      · rintro ⟨u,hl⟩; exact ⟨u,by omega⟩
    calc
      (future n C j k).card = (future n C j (k+1)).card := congrArg Finset.card eq
      _ = _ := by simp [h]

theorem eliminate {n : ℕ} (C : Circuit) (F : (Fin n → Bool) → Bool) (hc : IsAO2 n C)
    (hout : circuitFun n C = F) (hshare : ∀ j < C.gates.length, 2 ≤ (readers n C j).card →
      ∀ x, gateVal n C j x = true → F x = true) :
    ∃ t : Expr, t.cost ≤ C.size + 1 ∧ ∀ x, t.run (pv C 0 x) = F x := by
  let Inv (k : ℕ) := ∃ t : Expr, t.cost + k ≤ C.gates.length + 1 ∧
    (∀ j, t.hits (n+j) ≤ (if C.output = n+j then 1 else 0) + (future n C j k).card) ∧
    ∀ x, t.run (pv C k x) = F x
  have start : Inv C.gates.length := by
    refine ⟨.atom C.output, by simp [Expr.cost, Expr.mass, Nat.add_comm], ?_, ?_⟩
    · intro j; simp [Expr.hits, Expr.mass]
    · intro x
      change ((C.gates.take C.gates.length).foldl appendGate (List.ofFn x)).getD C.output false = F x
      rw [List.take_of_length_le (le_refl C.gates.length)]
      exact congrFun hout x
  have step (k : ℕ) (hk : k < C.gates.length) (hprev : Inv (k+1)) : Inv k := by
    obtain ⟨t,hsize,hcount,hval⟩ := hprev
    have hg : gateAt C k ∈ C.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    obtain ⟨p,q,hpq⟩ := twoInputs _ (hc.2.2 _ hg)
    obtain ⟨b,he⟩ : ∃ b : Bool, ∀ v : ℕ → Bool, (gateExpr b p q).run v =
        (gateAt C k).op.eval ((gateAt C k).inputs.map v) := by
      rcases hc.1 _ hg with ha | ho
      · exact ⟨true,fun v => by simp [gateRun, combine, ha, hpq, GateOp.eval]⟩
      · exact ⟨false,fun v => by simp [gateRun, combine, ho, hpq, GateOp.eval]⟩
    refine ⟨t.expand (n+k) (gateExpr b p q),?_,?_,?_⟩
    · have h := expandCost t (gateExpr b p q) (n+k) (gateCost b p q)
      omega
    · intro j
      have hw : (t.expand (n+k) (gateExpr b p q)).hits (n+j) ≤
          t.hits (n+j) + (gateExpr b p q).hits (n+j) := expandMass _ _ _ _
      have hh := gateHits b p q (n+j)
      have hr := futureStep n C j k hk
      rw [hpq] at hr
      have h := hcount j
      omega
    · intro x
      apply expandRun
      · rw [he, ← wireStep C k hk x]
        exact hval x
      · intro hh htrue
        have hv : gateVal n C k x = true := by
          unfold gateVal
          rw [prefixRead C (k+1) hk x (n+k) (by omega), wireStep C k hk x]
          simpa using (he (pv C k x)).symm.trans htrue
        by_cases e : C.output = n+k
        · rw [← hout]
          simpa [gateVal, circuitFun, Circuit.eval, e] using hv
        · apply hshare k hk _ x hv
          have bound := hcount k
          simp only [ite_eq_right e, Nat.zero_add] at bound
          exact le_trans (le_trans hh bound) (Finset.card_filter_le _ _)
  obtain ⟨t,hsize,_,hval⟩ := Nat.decreasingInduction' (motive := Inv)
    (m := 0) (n := C.gates.length) (fun k hk _ ih => step k hk ih) (Nat.zero_le _) start
  exact ⟨t,by simpa [Circuit.size] using hsize,hval⟩

def Pos {n : ℕ} : DMFormula n → Prop := DMFormula.rec (motive := fun _ => Prop)
  (fun _ b => b = true) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b)

set_option maxHeartbeats 1000000 in
theorem formulaRect (n : ℕ) (t : DMFormula n)
    (positive : DMFormula.rec (motive := fun _ => Prop) (fun _ b => b = true) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b) t) :
    ∃ (X Y : Fin t.leaves → (Fin n → Bool) → Prop) (lab : Fin t.leaves → Fin n),
      ∀ x y : Fin n → Bool, t.eval x = true → t.eval y = false →
      (∃! i, X i x ∧ Y i y) ∧
      ∀ i, X i x → Y i y → x (lab i) = true ∧ y (lab i) = false := by
  classical
  let Pos : DMFormula n → Prop := DMFormula.rec (motive := fun _ => Prop) (fun _ b => b = true) (fun _ _ a b => a ∧ b) (fun _ _ a b => a ∧ b)
  let Cert (t : DMFormula n) : Prop :=
    ∃ (X Y : Fin t.leaves → (Fin n → Bool) → Prop) (lab : Fin t.leaves → Fin n),
      ∀ x y : Fin n → Bool, t.eval x = true → t.eval y = false →
      (∃! i, X i x ∧ Y i y) ∧
      ∀ i, X i x → Y i y → x (lab i) = true ∧ y (lab i) = false
  have combine (p q t : DMFormula n) (e : Fin p.leaves ⊕ Fin q.leaves ≃ Fin t.leaves)
      (lx ly rx ry : (Fin n → Bool) → Prop)
      (route : ∀ x y, t.eval x = true → t.eval y = false →
        ((lx x ∧ ly y) ∧ ¬(rx x ∧ ry y) ∧ p.eval x = true ∧ p.eval y = false) ∨
        ((rx x ∧ ry y) ∧ ¬(lx x ∧ ly y) ∧ q.eval x = true ∧ q.eval y = false))
      (cp : Cert p) (cq : Cert q) : Cert t := by
    obtain ⟨xp, yp, lp, hp⟩ := cp
    obtain ⟨xq, yq, lq, hq⟩ := cq
    let X : Fin p.leaves ⊕ Fin q.leaves → (Fin n → Bool) → Prop :=
      Sum.elim (fun i x => lx x ∧ xp i x) (fun i x => rx x ∧ xq i x)
    let Y : Fin p.leaves ⊕ Fin q.leaves → (Fin n → Bool) → Prop :=
      Sum.elim (fun i y => ly y ∧ yp i y) (fun i y => ry y ∧ yq i y)
    let L : Fin p.leaves ⊕ Fin q.leaves → Fin n := Sum.elim lp lq
    refine ⟨fun i => X (e.symm i), fun i => Y (e.symm i), fun i => L (e.symm i), ?_⟩
    intro x y hx hy
    have localResult :
        (∃! i, X i x ∧ Y i y) ∧
        ∀ i, X i x → Y i y → x (L i) = true ∧ y (L i) = false := by
      rcases route x y hx hy with leftRoute | rightRoute
      · obtain ⟨⟨dx, dy⟩, excl, ax, ay⟩ := leftRoute
        obtain ⟨⟨i, ⟨ix, iy⟩, only⟩, label⟩ := hp x y ax ay
        constructor
        · refine ⟨.inl i, ⟨⟨dx, ix⟩, ⟨dy, iy⟩⟩, ?_⟩
          rintro (j | j) ⟨xj, yj⟩
          · exact congrArg Sum.inl (only j ⟨xj.2, yj.2⟩)
          · exact (excl ⟨xj.1, yj.1⟩).elim
        · rintro (j | j) xj yj
          · exact label j xj.2 yj.2
          · exact (excl ⟨xj.1, yj.1⟩).elim
      · obtain ⟨⟨dx, dy⟩, excl, ax, ay⟩ := rightRoute
        obtain ⟨⟨i, ⟨ix, iy⟩, only⟩, label⟩ := hq x y ax ay
        constructor
        · refine ⟨.inr i, ⟨⟨dx, ix⟩, ⟨dy, iy⟩⟩, ?_⟩
          rintro (j | j) ⟨xj, yj⟩
          · exact (excl ⟨xj.1, yj.1⟩).elim
          · exact congrArg Sum.inr (only j ⟨xj.2, yj.2⟩)
        · rintro (j | j) xj yj
          · exact (excl ⟨xj.1, yj.1⟩).elim
          · exact label j xj.2 yj.2
    obtain ⟨⟨i, hi, unq⟩, labels⟩ := localResult
    constructor
    · refine ⟨e i, by simpa using hi, ?_⟩
      intro j hj
      exact e.symm_apply_eq.mp (unq (e.symm j) hj)
    · exact fun j => labels (e.symm j)
  have go (t : DMFormula n) : Pos t → Cert t := by
    induction t with
    | lit i b =>
      intro hb
      change b = true at hb
      subst b
      refine ⟨fun _ x => x i = true, fun _ y => y i = false, fun _ => i, ?_⟩
      intro x y hx hy
      change x i = true at hx
      change y i = false at hy
      refine ⟨⟨⟨0, Nat.zero_lt_one⟩, ⟨hx,hy⟩, ?_⟩, ?_⟩
      · intro j _
        apply Fin.ext
        change j.val = 0
        have h : j.val < 1 := j.isLt
        omega
      · exact fun _ a b => ⟨a,b⟩
    | and p q ip iq =>
      intro h
      change Pos p ∧ Pos q at h
      apply combine p q (.and p q) finSumFinEquiv (fun _ => True) (fun y => p.eval y = false)
        (fun _ => True) (fun y => p.eval y = true) _ (ip h.1) (iq h.2)
      intro x y hx hy
      change (p.eval x && q.eval x) = true at hx
      change (p.eval y && q.eval y) = false at hy
      cases ax : p.eval x <;> cases bx : q.eval x <;> cases ay : p.eval y <;> cases byq : q.eval y <;>
        simp [ax,bx,ay,byq] at hx hy ⊢
    | or p q ip iq =>
      intro h
      change Pos p ∧ Pos q at h
      apply combine p q (.or p q) finSumFinEquiv (fun x => p.eval x = true) (fun _ => True)
        (fun x => p.eval x = false) (fun _ => True) _ (ip h.1) (iq h.2)
      intro x y hx hy
      change (p.eval x || q.eval x) = true at hx
      change (p.eval y || q.eval y) = false at hy
      cases ax : p.eval x <;> cases bx : q.eval x <;> cases ay : p.eval y <;> cases byq : q.eval y <;>
        simp [ax,bx,ay,byq] at hx hy ⊢
  exact go t positive

set_option maxHeartbeats 1000000 in
theorem tableBound (n m : ℕ) (H : SimpleGraph (Fin n)) (X Y : Fin m → Fin n → Fin n → Prop)
    (lab : Fin m → Fin n) (table : ∀ a b v w, H.Adj a b → (v = w ∨ H.Adj v w) →
        (∃! i, X i a b ∧ Y i v w) ∧
        (∀ i, X i a b → Y i v w → (lab i = a ∨ lab i = b) ∧
          ¬ ((H.Adj v (lab i) ∨ H.Adj w (lab i)) ∧ lab i ≠ v ∧ lab i ≠ w))) :
      ∃ T : Finset (Fin n), (∀ a b, H.Adj a b → a ∈ T ∨ b ∈ T) ∧
        H.edgeSet.ncard + T.card ≤ m := by
  classical
  let E := H.edgeSet
  let V := Fin n
  let p (e : E) : V := e.1.out.1
  let q (e : E) : V := e.1.out.2
  have ends (e : E) : s(p e,q e) = e.1 := Sym2.mk_fst_out_snd_out _
  have edge (e : E) : H.Adj (p e) (q e) := H.mem_edgeSet.mp (by rw [ends]; exact e.2)
  let pick (e : E) (a b : V) (h : a = b ∨ H.Adj a b) : Fin m :=
    (table _ _ a b (edge e) h).1.exists.choose
  have chosen (e : E) (a b : V) (h : a = b ∨ H.Adj a b) :
      X (pick e a b h) (p e) (q e) ∧ Y (pick e a b h) a b :=
    (table _ _ a b (edge e) h).1.exists.choose_spec
  let cell (e : E) (a b : V) (h : a = b ∨ H.Adj a b) := lab (pick e a b h)
  have cellProp (e : E) (a b : V) (h : a = b ∨ H.Adj a b) :
      cell e a b h ∈ e.1 ∧ ¬ ((H.Adj a (cell e a b h) ∨ H.Adj b (cell e a b h)) ∧
        cell e a b h ≠ a ∧ cell e a b h ≠ b) := by
    have rule := (table _ _ a b (edge e) h).2 _ (chosen e a b h).1 (chosen e a b h).2
    exact ⟨by rw [← ends e]; exact Sym2.mem_iff.mpr rule.1, rule.2⟩
  have near (e : E) (u v : V) (hu : u ∈ e.1) (hv : v ∈ e.1) (hne : u ≠ v) : H.Adj u v :=
    H.mem_edgeSet.mp (by rw [← (Sym2.mem_and_mem_iff hne).mp ⟨hu,hv⟩]; exact e.2)
  have single (e : E) (v : V) (hv : v ∈ e.1) : cell e v v (.inl rfl) = v := by
    obtain ⟨hr,hn⟩ := cellProp e v v (.inl rfl)
    by_contra ne
    exact hn ⟨Or.inl (near e v _ hv hr (Ne.symm ne)),ne,ne⟩
  have across (e d : E) (v : V) (hv : v ∈ e.1) (hd : v ∈ d.1) (diff : e ≠ d) :
      cell e (p d) (q d) (.inr (edge d)) = v := by
    let u := cell e (p d) (q d) (.inr (edge d))
    obtain ⟨hu,hn⟩ := cellProp e (p d) (q d) (.inr (edge d))
    change u ∈ e.1 at hu
    change u = v
    by_contra ne
    have ud : u ∉ d.1 := fun hud => diff (Subtype.ext
      (((Sym2.mem_and_mem_iff ne).mp ⟨hu,hv⟩).trans ((Sym2.mem_and_mem_iff ne).mp ⟨hud,hd⟩).symm))
    rw [← ends d, Sym2.mem_iff] at hd ud
    have adjacent := near e v u hv hu (Ne.symm ne)
    change ¬ ((H.Adj (p d) u ∨ H.Adj (q d) u) ∧ u ≠ p d ∧ u ≠ q d) at hn
    exact hn ⟨hd.elim (fun h => Or.inl ((congrArg (fun k => H.Adj k u) h).mp adjacent))
      (fun h => Or.inr ((congrArg (fun k => H.Adj k u) h).mp adjacent)),
      fun h => ud (Or.inl h),fun h => ud (Or.inr h)⟩
  let win (e : E) := cell e (p e) (q e) (.inr (edge e))
  have winMem (e : E) : win e ∈ e.1 := (cellProp e (p e) (q e) (.inr (edge e))).1
  let lose (e : E) := Sym2.Mem.other (winMem e)
  have loseMem (e : E) : lose e ∈ e.1 := Sym2.other_mem _
  have opposite (e : E) : lose e ≠ win e := Sym2.other_ne (H.not_isDiag_of_mem_edgeSet e.2) _
  let T : Finset V := Finset.univ.image win
  have cover (a b : V) (h : H.Adj a b) : a ∈ T ∨ b ∈ T := by
    let e : E := ⟨s(a,b), H.mem_edgeSet.mpr h⟩
    have memWin : win e ∈ T := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
    rcases Sym2.mem_iff.mp (winMem e) with eq | eq
    · exact Or.inl (eq ▸ memWin)
    · exact Or.inr (eq ▸ memWin)
  let col (v a b : V) : Fin m → ℚ := fun i => if lab i = v ∧ Y i a b then 1 else 0
  let obs (v : V) (e : E) : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
    ∑ i : Fin m, if X i (p e) (q e) ∧ lab i = v then LinearMap.proj i else 0
  have measure (v u : V) (e : E) (a b : V) (h : a = b ∨ H.Adj a b) :
      obs v e (col u a b) = if cell e a b h = v ∧ v = u then 1 else 0 := by
    let j := pick e a b h
    have hj := chosen e a b h
    have formula : obs v e (col u a b) =
        ∑ i : Fin m, if X i (p e) (q e) ∧ lab i = v then col u a b i else 0 := by
      dsimp only [obs]
      rw [LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all only [LinearMap.proj_apply, LinearMap.zero_apply]
    rw [formula, Finset.sum_eq_single j]
    · change (if X j (p e) (q e) ∧ lab j = v then col u a b j else 0) =
        if lab j = v ∧ v = u then 1 else 0
      change X j (p e) (q e) ∧ Y j a b at hj
      by_cases hv : lab j = v
      · simp [hj.1,hj.2,hv,col]
      · simp [hj.1,hv]
    · intro i _ ne
      by_cases hx : X i (p e) (q e) ∧ lab i = v
      · have hy : ¬ Y i a b := fun y => ne ((table _ _ a b (edge e) h).1.unique ⟨hx.1,y⟩ hj)
        simp [hx,col,hy]
      · simp [hx]
    · simp
  let ve (e : E) : Fin m → ℚ := col (lose e) (lose e) (lose e) - col (lose e) (p e) (q e)
  let vt (v : V) : Fin m → ℚ := col v v v
  have vtest (v u : V) (e : E) (hv : v ∈ e.1) :
      obs v e (vt u) = if v = u then 1 else 0 := by
    dsimp only [vt]
    rw [measure v u e u u (.inl rfl)]
    by_cases he : v = u
    · subst u
      simp [single e v hv]
    · simp [he]
  have etest (v : V) (e d : E) (hv : v ∈ e.1) :
      obs v e (ve d) = if v = lose d ∧ e = d then 1 else 0 := by
    dsimp only [ve]
    rw [map_sub, measure v (lose d) e (lose d) (lose d) (.inl rfl),
      measure v (lose d) e (p d) (q d) (.inr (edge d))]
    by_cases he : v = lose d
    · subst v
      by_cases ed : e = d
      · subst e
        have ne : cell d (p d) (q d) (.inr (edge d)) ≠ lose d := (opposite d).symm
        simp [single d (lose d) (loseMem d),ne]
      · simp [single e (lose d) hv,across e d (lose d) hv (loseMem d) ed,ed]
    · simp [he]
  let vec : E ⊕ T → Fin m → ℚ := Sum.elim ve (fun v => vt v.1)
  have independent : LinearIndependent ℚ vec := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have line (v : V) (e : E) (hv : v ∈ e.1) :
        (if v = lose e then c (.inl e) else 0) +
          (∑ t : T, if v = t.1 then c (.inr t) else 0) = 0 := by
      have z := congrArg (obs v e) hc
      simp only [map_add, map_sum, map_smul, map_zero, Fintype.sum_sum_type, vec, Sum.elim_inl, Sum.elim_inr] at z
      simp_rw [etest v e _ hv, vtest v _ e hv] at z
      have sx : (∑ d : E, c (.inl d) • (if v = lose d ∧ e = d then (1 : ℚ) else 0)) =
          (if v = lose e then c (.inl e) else 0) := by
        rw [Finset.sum_eq_single e]
        · by_cases he : v = lose e <;> simp [he]
        · intro d _ ne
          simp [Ne.symm ne]
        · simp
      rw [sx] at z
      simpa only [smul_eq_mul, mul_ite, mul_one, mul_zero] using z
    have zeroT (t : T) : c (.inr t) = 0 := by
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp t.2
      have mem : t.1 ∈ e.1 := he ▸ winMem e
      have neq : t.1 ≠ lose e := he ▸ (opposite e).symm
      have row := line t.1 e mem
      simp only [ite_eq_right neq,zero_add] at row
      rw [Finset.sum_eq_single t] at row
      · simpa using row
      · intro d _ ne
        have hn : t.1 ≠ d.1 := fun eq => ne (Subtype.ext eq.symm)
        simp [hn]
      · simp
    intro j
    cases j with
    | inl e => simpa [zeroT] using line (lose e) e (loseMem e)
    | inr t => exact zeroT t
  refine ⟨T,cover,?_⟩
  have count := independent.fintype_card_le_finrank
  have countE : Fintype.card E = H.edgeSet.ncard := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq _
  simpa [Fintype.card_sum,countE,Module.finrank_pi] using count

theorem formulaFloor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin n → Bool) (hs : ∀ i j, G.Adj i j → s i ≠ s j) (h4 : NoFourCycle G)
    (T : Finset (Fin n)) (ht : IsMinCover G T) (t : DMFormula n) (hp : Pos t)
    (hval : ∀ x, t.eval x = graphFun G ∅ x) : G.edgeFinset.card + T.card ≤ t.leaves := by
  classical
  obtain ⟨X,Y,lab,cert⟩ := formulaRect n t hp
  let row (a b : Fin n) : Fin n → Bool := fun z => decide (z = a ∨ z = b)
  let col (a b : Fin n) : Fin n → Bool := fun z => decide ((G.Adj a z ∨ G.Adj b z) ∧ z ≠ a ∧ z ≠ b)
  have tri {a b c : Fin n} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
    have H := hs a b ab
    have I := hs b c bc
    have J := hs c a ca
    have no3 : ∀ a b c : Bool, a ≠ b → b ≠ c → c ≠ a → False := by decide +kernel
    exact no3 _ _ _ H I J
  have sq {a b c d : Fin n} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
      (ac : a ≠ c) (bd : b ≠ d) : False := by
    exact bd ((Finset.card_le_one.mp (h4 a c ac)) b (by simp [ab,bc.symm]) d (by simp [da.symm,cd]))
  have onRow (a b : Fin n) (hab : G.Adj a b) : t.eval (row a b) = true := by
    rw [hval]
    simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false, Bool.false_or,
      decide_eq_true_eq]
    exact ⟨a,b,hab,by simp [row],by simp [row]⟩
  have offCol (v w : Fin n) (vw : v = w ∨ G.Adj v w) : t.eval (col v w) = false := by
    rw [hval]
    simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false, Bool.false_or]
    apply decide_eq_false_iff_not.mpr
    rintro ⟨i,j,ij,hi,hj⟩
    obtain ⟨nearI,iv,iw⟩ := of_decide_eq_true hi
    obtain ⟨nearJ,jv,jw⟩ := of_decide_eq_true hj
    rcases vw with rfl | vw
    · exact tri (nearI.elim id id) ij (nearJ.elim id id).symm
    · rcases nearI with vi | wi <;> rcases nearJ with vj | wj
      · exact tri vi ij vj.symm
      · exact sq vi ij wj.symm vw.symm jv.symm iw
      · exact sq wi ij vj.symm vw jw.symm iv
      · exact tri wi ij wj.symm
  obtain ⟨U,hu,hbound⟩ := tableBound n t.leaves G (fun i a b => X i (row a b))
    (fun i a b => Y i (col a b)) lab (by
      intro a b v w hab hvw
      obtain ⟨huniq,hlabel⟩ := cert _ _ (onRow a b hab) (offCol v w hvw)
      refine ⟨huniq,?_⟩
      intro i hx hy
      obtain ⟨h1,h2⟩ := hlabel i hx hy
      exact ⟨of_decide_eq_true h1, of_decide_eq_false h2⟩)
  have hm := ht.2 U hu
  have ec : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  omega

def optJoin {n : ℕ} : Bool → Option (DMFormula n) → Option (DMFormula n) → Option (DMFormula n)
  | true, some l, some r => some (.and l r)
  | true, _, _ => none
  | false, some l, some r => some (.or l r)
  | false, l, none => l
  | false, none, r => r

def optPos {n : ℕ} : Option (DMFormula n) → Prop
  | some t => Pos t
  | none => True

def optLeaves {n : ℕ} : Option (DMFormula n) → ℕ
  | some t => t.leaves
  | none => 0

def optVal {n : ℕ} (x : Fin n → Bool) : Option (DMFormula n) → Bool
  | some t => t.eval x
  | none => false

lemma optPosJoin {n : ℕ} (b : Bool) (p q : Option (DMFormula n)) (hp : optPos p) (hq : optPos q) :
    optPos (optJoin b p q) := by
  cases b <;> cases p <;> cases q <;> simp_all [optJoin,optPos,Pos]

lemma optCostJoin {n : ℕ} (b : Bool) (p q : Option (DMFormula n)) :
    optLeaves (optJoin b p q) ≤ optLeaves p + optLeaves q := by
  cases b <;> cases p <;> cases q <;> simp [optJoin,optLeaves,DMFormula.leaves]

lemma optValJoin {n : ℕ} (b : Bool) (p q : Option (DMFormula n)) (x : Fin n → Bool) :
    optVal x (optJoin b p q) = combine b (optVal x p) (optVal x q) := by
  cases b <;> cases p <;> cases q <;> simp [optJoin,optVal,DMFormula.eval,combine]

def inputForm (n : ℕ) : Expr → Option (DMFormula n)
  | .bot => none
  | .atom w => if h : w < n then some (.lit ⟨w,h⟩ true) else none
  | .join b l r => optJoin b (inputForm n l) (inputForm n r)

lemma inputFormSpec {n : ℕ} (t : Expr) : optPos (inputForm n t) ∧ optLeaves (inputForm n t) ≤ t.cost ∧
    ∀ x : Fin n → Bool, optVal x (inputForm n t) = t.run (fun w => (List.ofFn x).getD w false) := by
  induction t with
  | bot => simp [inputForm,optPos,optVal,optLeaves,Expr.cost,Expr.mass,Expr.run]
  | atom w =>
    by_cases hw : w < n
    · refine ⟨by simp [inputForm,hw,optPos,Pos],by simp [inputForm,hw,optLeaves,DMFormula.leaves,Expr.cost,Expr.mass],?_⟩
      intro x
      simp [inputForm,hw,optVal,DMFormula.eval,Expr.run]
    · refine ⟨by simp [inputForm,hw,optPos],by simp [inputForm,hw,optLeaves,Expr.cost,Expr.mass],?_⟩
      intro x
      simp [inputForm,hw,optVal,Expr.run]
  | join b l r hl hr =>
    refine ⟨optPosJoin b _ _ hl.1 hr.1, le_trans (optCostJoin b _ _) (Nat.add_le_add hl.2.1 hr.2.1),?_⟩
    intro x
    simp only [inputForm,optValJoin,Expr.run,hl.2.2 x,hr.2.2 x]

theorem finish {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Circuit)
    (s : Fin n → Bool) (T : Finset (Fin n)) (hs : ∀ a b, G.Adj a b → s a ≠ s b) (h4 : NoFourCycle G)
    (hc : IsAO2 n C) (hout : circuitFun n C = graphFun G ∅)
    (hshare : ∀ j < C.gates.length, 2 ≤ (readers n C j).card → BelowF G C j)
    (ht : IsMinCover G T) : G.edgeFinset.card + T.card ≤ C.size + 1 := by
  obtain ⟨t,sz,ev⟩ := eliminate C _ hc hout hshare
  obtain ⟨hp,hl,hv⟩ := inputFormSpec (n := n) t
  have hfull (x : Fin n → Bool) : optVal x (inputForm n t) = graphFun G ∅ x := by
    have pz : pv C 0 x = fun w => (List.ofFn x).getD w false := by
      funext w
      simp only [pv, prefixBits, List.take_zero, List.foldl_nil]
    rw [hv, ← pz]
    exact ev x
  cases h : inputForm n t with
  | none =>
    have noAdj (u v : Fin n) (huv : G.Adj u v) : False := by
      let x : Fin n → Bool := fun _ => true
      have hE : graphFun G ∅ x = true := by
        simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false, Bool.false_or,
          decide_eq_true_eq]
        exact ⟨u,v,huv,rfl,rfl⟩
      have hn := hfull x
      rw [h, hE] at hn
      contradiction
    have hZ := ht.2 ∅ (fun a b hab => (noAdj a b hab).elim)
    have ee : G.edgeFinset = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e
      induction e using Sym2.inductionOn with
      | _ a b => exact fun he => noAdj a b (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he))
    have tc : T.card = 0 := by simpa using hZ
    simp [ee, tc]
  | some u =>
    rw [h] at hp hl
    have bound := formulaFloor G s hs h4 T ht u hp (fun x => by simpa [h,optVal] using hfull x)
    exact le_trans bound (le_trans hl sz)

end PEqualNP.Outside.L_meta_115560

theorem PEqualNP.Outside.L_meta_115560 : (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : PEqualNP.CircuitLowerBounds.Circuit) (s : Fin n → Bool) (T : Finset (Fin n)), (∀ u v : Fin n, G.Adj u v → s u ≠ s v) → PEqualNP.TopForm.NoFourCycle G → PEqualNP.TopForm.IsAO2 n C → PEqualNP.MetaComplexity.circuitFun n C = PEqualNP.MetaComplexity.NestedCover.graphFun G ∅ → (∀ j < C.gates.length, 2 ≤ (PEqualNP.TopForm.readers n C j).card → PEqualNP.TopForm.BelowF G C j) → PEqualNP.MetaComplexity.NestedCover.IsMinCover G T → G.edgeFinset.card + T.card ≤ C.size + 1) := by
  intro n G _ C s T hs h4 hc hout hshare ht
  exact PEqualNP.Outside.L_meta_115560.finish G C s T hs h4 hc hout hshare ht
