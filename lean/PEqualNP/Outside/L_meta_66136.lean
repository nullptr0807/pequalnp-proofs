import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_66136 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430215 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [0,2]⟩, ⟨.or, [10,3]⟩, ⟨.or, [5,6]⟩, ⟨.or, [12,7]⟩,
    ⟨.and, [11,13]⟩, ⟨.or, [1,2]⟩, ⟨.or, [15,3]⟩, ⟨.or, [7,8]⟩,
    ⟨.and, [16,17]⟩, ⟨.or, [14,18]⟩, ⟨.or, [12,9]⟩, ⟨.and, [4,20]⟩,
    ⟨.or, [19,21]⟩], 22⟩
  refine ⟨C, ?_, ?_, by decide, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp [C, Set.mem_insert_iff, Set.mem_singleton_iff]
  · intro j hj
    exact (by decide +kernel : ∀ k : Fin C.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C k.val).inputs, i < 10 + k.val) ⟨j,hj⟩
  · decide +kernel
