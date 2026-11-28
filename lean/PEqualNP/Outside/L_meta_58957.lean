import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58957

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def network : Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [15, 0]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [17, 18]⟩], 19⟩

lemma fan : FanInTwo network := by
  intro g hg
  simp only [network, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide +kernel⟩

end PEqualNP.Outside.L_meta_58957

theorem PEqualNP.Outside.L_meta_58957 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6375868 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58957.network, PEqualNP.Outside.L_meta_58957.fan, by decide +kernel, by decide +kernel⟩
