import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53279

open PEqualNP.CircuitLowerBounds

def witnessFrom23821 : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_53279

theorem PEqualNP.Outside.L_meta_53279 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (197 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_53279.witnessFrom23821, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_53279.witnessFrom23821]
