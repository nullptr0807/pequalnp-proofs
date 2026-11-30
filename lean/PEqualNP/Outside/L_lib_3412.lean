import PEqualNP.Defs
import PEqualNP.Defs.Search

theorem PEqualNP.Outside.L_lib_3412 : (∀ (m : ℕ) (scope : Fin m → Fin 3 → ℕ) (S : Finset (Fin m)) (sgn : Fin m → Fin 3 → Bool),
  (∀ τ : Fin m → Fin 3 → Bool, (∀ c ∈ S, τ c = sgn c) →
      ¬ PEqualNP.Search.Satisfiable
        ((List.finRange m).map (fun c => (List.finRange 3).map (fun p => (scope c p, τ c p))))) ↔
    ¬ PEqualNP.Search.Satisfiable
      (((List.finRange m).filter (fun c => decide (c ∈ S))).map
        (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p))))) := by
  intro m scope S sgn
  simp [Search.Satisfiable, Search.CNF.eval, Search.Clause.eval, Search.Literal.eval,
    List.all_map, List.any_map, Function.comp_def, List.all_eq_true, List.any_eq_true,
    not_exists]
  constructor
  · intro h σ
    let τ : Fin m → Fin 3 → Bool := fun c => if c ∈ S then sgn c else fun p => σ (scope c p)
    obtain ⟨c, bad⟩ := h τ (fun c hc => by simp [τ, hc]) σ
    by_cases hc : c ∈ S
    · exact ⟨c, hc, by simpa [τ, hc] using bad⟩
    · exact False.elim (bad 0 (by simp [τ, hc]))
  · intro h τ ht σ
    obtain ⟨c, hc, bad⟩ := h σ
    exact ⟨c, by simpa [ht c hc] using bad⟩
