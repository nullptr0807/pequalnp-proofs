import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53285

open PEqualNP.CircuitLowerBounds

def witnessFrom23837 : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_53285

theorem PEqualNP.Outside.L_meta_53285 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4298 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_53285.witnessFrom23837, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_53285.witnessFrom23837]
