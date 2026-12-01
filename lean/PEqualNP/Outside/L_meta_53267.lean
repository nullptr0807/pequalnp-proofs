import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53267

open PEqualNP.CircuitLowerBounds

def witnessFrom23797 : Circuit :=
  ⟨[⟨.and, [2, 4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_53267

theorem PEqualNP.Outside.L_meta_53267 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (279519 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_53267.witnessFrom23797, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_53267.witnessFrom23797]
