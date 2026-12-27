import Family
namespace Higher.Family
open SnakeForestOrbit Q7.Orbit001247
set_option maxHeartbeats 80000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
theorem line7_11 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 11<y → adjacent 11 y = false → Banned 6 ([0, 40, 48, 7]++[11,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact (h7 (11,13) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,13) (by decide))
      decide +kernel
  · exact (h7 (11,19) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 4, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 0, 4, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact (h7 (11,24) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 0, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[11, 28, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact (h7 (11,31) (by decide))
  · exact (h7 (11,33) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact (h7 (11,35) (by decide))
  · exact (h7 (11,36) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 4, 1, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 4, 0, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact (h7 (11,47) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[11, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[11, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_13 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 13<y → adjacent 13 y = false → Banned 6 ([0, 40, 48, 7]++[13,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,13) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 3, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 0, 4, 1, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 2, 4, 3, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[13, 26, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 0, 4, 3, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 4, 1, 3, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,35) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 4, 0, 5, 1, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,47) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 3, 1, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[13, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[13, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_14 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 14<y → adjacent 14 y = false → Banned 6 ([0, 40, 48, 7]++[14,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 0, 3, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 0, 3, 1, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact capacity (t:=[14, 25, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 2, 4, 3, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 1, 4, 3, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 4, 0, 3, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 4, 0, 3, 1, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,35) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,47) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 3, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[14, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[14, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line7_19 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 19<y → adjacent 19 y = false → Banned 6 ([0, 40, 48, 7]++[19,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,13) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,13) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 0, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[19, 28, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,35) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 5, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 0, 5, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,47) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 4, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[19, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[19, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_21 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 21<y → adjacent 21 y = false → Banned 6 ([0, 40, 48, 7]++[21,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,13) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 2, 3, 4, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[21, 26, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 0, 3, 4, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 4, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,35) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 0, 5, 1, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,47) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 4, 1, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[21, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[21, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_22 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 22<y → adjacent 22 y = false → Banned 6 ([0, 40, 48, 7]++[22,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact capacity (t:=[22, 25, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 2, 3, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 1, 3, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 0, 4, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 0, 4, 1, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,35) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,47) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 4, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[22, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[22, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line7_24 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 24<y → adjacent 24 y = false → Banned 6 ([0, 40, 48, 7]++[24,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd ne (by decide)
  · exact absurd ne (by decide)
  · exact absurd ne (by decide)
  · exact (h7 (24,31) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (24,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (24,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact (h7 (24,59) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (24,59) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (24,59) (by decide))
      decide +kernel
theorem line7_25 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 25<y → adjacent 25 y = false → Banned 6 ([0, 40, 48, 7]++[25,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact capacity (t:=[25, 26, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[25, 28, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact (h7 (25,31) (by decide))
  · exact (h7 (25,33) (by decide))
  · exact (h7 (25,34) (by decide))
  · exact capacity (t:=[25, 35, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact capacity (t:=[25, 37, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[25, 38, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[25, 47, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[25, 55, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[25, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[25, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[25, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_26 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 26<y → adjacent 26 y = false → Banned 6 ([0, 40, 48, 7]++[26,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact capacity (t:=[26, 28, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
  · exact capacity (t:=[26, 35, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact capacity (t:=[26, 37, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[26, 38, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[26, 47, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[26, 55, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact absurd ne (by decide)
  · exact capacity (t:=[26, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[26, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[26, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_28 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 28<y → adjacent 28 y = false → Banned 6 ([0, 40, 48, 7]++[28,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,31) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact capacity (t:=[28, 35, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
  · exact capacity (t:=[28, 37, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[28, 38, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[28, 47, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[28, 55, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 4, 1, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[28, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact absurd ne (by decide)
  · exact capacity (t:=[28, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[28, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_31 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 31<y → adjacent 31 y = false → Banned 6 ([0, 40, 48, 7]++[31,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact (h7 (31,33) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact (h7 (31,47) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,47) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (31,55) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (31,55) (by decide))
      decide +kernel
  · exact (h7 (31,59) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (31,55) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,59) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,59) (by decide))
      decide +kernel
theorem line7_33 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 33<y → adjacent 33 y = false → Banned 6 ([0, 40, 48, 7]++[33,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact (h7 (33,34) (by decide))
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact absurd ne (by decide)
  · exact (h7 (33,38) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 3, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[33, 58, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 2, 3, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact capacity (t:=[33, 60, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 1, 3, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact (h7 (33,62) (by decide))
theorem line7_34 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 34<y → adjacent 34 y = false → Banned 6 ([0, 40, 48, 7]++[34,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 5, 4, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 5, 3, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact capacity (t:=[34, 57, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 1, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 2, 3, 4, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact capacity (t:=[34, 60, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,62) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 0, 3, 4, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
theorem line7_35 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 35<y → adjacent 35 y = false → Banned 6 ([0, 40, 48, 7]++[35,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
  · exact (h7 (35,37) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (35,37) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 3, 5, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 19 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 19 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[35, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[35, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_36 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 36<y → adjacent 36 y = false → Banned 6 ([0, 40, 48, 7]++[36,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd ne (by decide)
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact capacity (t:=[36, 57, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[36, 58, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,62) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 0, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
theorem line7_37 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 37<y → adjacent 37 y = false → Banned 6 ([0, 40, 48, 7]++[37,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (35,37) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 3, 5, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 19 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 19 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 5, 1, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[37, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 1, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[37, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_38 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 38<y → adjacent 38 y = false → Banned 6 ([0, 40, 48, 7]++[38,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 3, 5, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 19 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 5, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 19 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,19) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[38, 59, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[38, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 7 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line7_47 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 47<y → adjacent 47 y = false → Banned 6 ([0, 40, 48, 7]++[47,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact (h7 (47,55) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 55 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 55 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 55 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line7_55 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 55<y → adjacent 55 y = false → Banned 6 ([0, 40, 48, 7]++[55,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 55 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 55 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 55 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line7_57 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 57<y → adjacent 57 y = false → Banned 6 ([0, 40, 48, 7]++[57,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact capacity (t:=[57, 58, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact absurd ne (by decide)
  · exact capacity (t:=[57, 60, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line7_58 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 58<y → adjacent 58 y = false → Banned 6 ([0, 40, 48, 7]++[58,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd ne (by decide)
  · exact capacity (t:=[58, 60, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact absurd ne (by decide)
theorem line7_59 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 59<y → adjacent 59 y = false → Banned 6 ([0, 40, 48, 7]++[59,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[59, 61, 7]) (by decide) true (by decide) (by decide +kernel)
  · exact capacity (t:=[59, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_60 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 60<y → adjacent 60 y = false → Banned 6 ([0, 40, 48, 7]++[60,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd ne (by decide)
  · exact absurd ne (by decide)
theorem line7_61 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 61<y → adjacent 61 y = false → Banned 6 ([0, 40, 48, 7]++[61,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact capacity (t:=[61, 62, 7]) (by decide) true (by decide) (by decide +kernel)
theorem line7_62 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : ∀ y ∈ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62], 62<y → adjacent 62 y = false → Banned 6 ([0, 40, 48, 7]++[62,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
theorem cover7 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) : Banned 6 [0, 40, 48, 7] := by
  apply pickExtra 6 _ [11, 13, 14, 19, 21, 22, 24, 25, 26, 28, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62]
  · right
    refine ⟨by decide,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact line7_11 a7 a21 h9 h7
    · exact line7_13 a7 a21 h9 h7
    · exact line7_14 a7 a21 h9 h7
    · exact line7_19 a7 a21 h9 h7
    · exact line7_21 a7 a21 h9 h7
    · exact line7_22 a7 a21 h9 h7
    · exact line7_24 a7 a21 h9 h7
    · exact line7_25 a7 a21 h9 h7
    · exact line7_26 a7 a21 h9 h7
    · exact line7_28 a7 a21 h9 h7
    · exact line7_31 a7 a21 h9 h7
    · exact line7_33 a7 a21 h9 h7
    · exact line7_34 a7 a21 h9 h7
    · exact line7_35 a7 a21 h9 h7
    · exact line7_36 a7 a21 h9 h7
    · exact line7_37 a7 a21 h9 h7
    · exact line7_38 a7 a21 h9 h7
    · exact line7_47 a7 a21 h9 h7
    · exact line7_55 a7 a21 h9 h7
    · exact line7_57 a7 a21 h9 h7
    · exact line7_58 a7 a21 h9 h7
    · exact line7_59 a7 a21 h9 h7
    · exact line7_60 a7 a21 h9 h7
    · exact line7_61 a7 a21 h9 h7
    · exact line7_62 a7 a21 h9 h7
  intro x hx hn
  rw [show nextSlots [0, 40, 48, 7] = [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact (hn (by decide)).elim
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact (hn (by decide)).elim
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[27, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[29, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[30, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[43, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[45, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[46, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[51, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[53, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[54, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[63, 0, 40]) (by decide) false (by decide) (by decide +kernel)
#print axioms cover7
