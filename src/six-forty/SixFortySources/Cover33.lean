import Family
namespace Higher.Family
open SnakeForestOrbit Q7.Orbit001247
set_option maxHeartbeats 80000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
theorem line33_7 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 7<y → adjacent 7 y = false → Banned 6 ([0, 40, 48, 33]++[7,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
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
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 2, 3, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 1, 3, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,62) (by decide))
      decide +kernel
theorem line33_9 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 9<y → adjacent 9 y = false → Banned 6 ([0, 40, 48, 33]++[9,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd ne (by decide)
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact capacity (t:=[9, 34, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[9, 36, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 4, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 3, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line33_11 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 11<y → adjacent 11 y = false → Banned 6 ([0, 40, 48, 33]++[11,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (13,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 4, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 4, 2, 3, 5, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 4, 2, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
theorem line33_13 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 13<y → adjacent 13 y = false → Banned 6 ([0, 40, 48, 33]++[13,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 4, 1, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 4, 1, 3, 5, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 4, 1, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
theorem line33_14 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 14<y → adjacent 14 y = false → Banned 6 ([0, 40, 48, 33]++[14,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 1, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 1, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,62) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 3, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 2, 0, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 1, 0, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
theorem line33_17 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 17<y → adjacent 17 y = false → Banned 6 ([0, 40, 48, 33]++[17,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd ne (by decide)
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 5, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact capacity (t:=[17, 34, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[17, 36, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 3, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line33_19 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 19<y → adjacent 19 y = false → Banned 6 ([0, 40, 48, 33]++[19,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (13,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 4, 1, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 4, 5, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
theorem line33_21 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 21<y → adjacent 21 y = false → Banned 6 ([0, 40, 48, 33]++[21,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 2, 1, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 3, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 2, 1, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 4, 2, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 1, 4, 5, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 1, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
theorem line33_22 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 22<y → adjacent 22 y = false → Banned 6 ([0, 40, 48, 33]++[22,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 3, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 3, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 2, 1, 3, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 4, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 4, 1, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,62) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 4, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 5, 2, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 5, 1, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
theorem line33_24 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 24<y → adjacent 24 y = false → Banned 6 ([0, 40, 48, 33]++[24,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact capacity (t:=[24, 34, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[24, 36, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line33_25 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 25<y → adjacent 25 y = false → Banned 6 ([0, 40, 48, 33]++[25,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h25 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 4, 1, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 4, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h25 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (25,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,33) (by decide))
      decide +kernel
theorem line33_26 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 26<y → adjacent 26 y = false → Banned 6 ([0, 40, 48, 33]++[26,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (13,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 4, 1, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
theorem line33_28 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 28<y → adjacent 28 y = false → Banned 6 ([0, 40, 48, 33]++[28,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 4, 2, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 1, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (25,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (21,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (19,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
theorem line33_31 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 31<y → adjacent 31 y = false → Banned 6 ([0, 40, 48, 33]++[31,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact (h33 (31,34) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h33 (31,34) (by decide))
      decide +kernel
  · exact (h33 (31,38) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([5, 1, 2, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 9 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (31,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (31,33) (by decide))
      decide +kernel
theorem line33_34 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 34<y → adjacent 34 y = false → Banned 6 ([0, 40, 48, 33]++[34,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact (h33 (34,36) (by decide))
  · exact absurd ne (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact capacity (t:=[34, 57, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
theorem line33_36 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 36<y → adjacent 36 y = false → Banned 6 ([0, 40, 48, 33]++[36,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact capacity (t:=[36, 57, 0]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,34) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 3, 1, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,34) (by decide))
      decide +kernel
theorem line33_38 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 38<y → adjacent 38 y = false → Banned 6 ([0, 40, 48, 33]++[38,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (33,38) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (33,38) (by decide))
      decide +kernel
theorem line33_47 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 47<y → adjacent 47 y = false → Banned 6 ([0, 40, 48, 33]++[47,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 5, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
theorem line33_55 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 55<y → adjacent 55 y = false → Banned 6 ([0, 40, 48, 33]++[55,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,36) (by decide))
      decide +kernel
theorem line33_57 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 57<y → adjacent 57 y = false → Banned 6 ([0, 40, 48, 33]++[57,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line33_59 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 59<y → adjacent 59 y = false → Banned 6 ([0, 40, 48, 33]++[59,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h11 (13,33) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
theorem line33_61 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 61<y → adjacent 61 y = false → Banned 6 ([0, 40, 48, 33]++[61,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h7 (11,33) (by decide))
      decide +kernel
theorem line33_62 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : ∀ y ∈ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62], 62<y → adjacent 62 y = false → Banned 6 ([0, 40, 48, 33]++[62,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
theorem cover33 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) (h7 : Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)]) (h11 : Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)]) (h25 : Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)]) (h33 : Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)]) : Banned 6 [0, 40, 48, 33] := by
  apply pickExtra 6 _ [7, 9, 11, 13, 14, 17, 19, 21, 22, 24, 25, 26, 28, 31, 34, 36, 38, 47, 55, 57, 59, 61, 62]
  · right
    refine ⟨by decide,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact line33_7 a7 a21 h9 h7 h11 h25 h33
    · exact line33_9 a7 a21 h9 h7 h11 h25 h33
    · exact line33_11 a7 a21 h9 h7 h11 h25 h33
    · exact line33_13 a7 a21 h9 h7 h11 h25 h33
    · exact line33_14 a7 a21 h9 h7 h11 h25 h33
    · exact line33_17 a7 a21 h9 h7 h11 h25 h33
    · exact line33_19 a7 a21 h9 h7 h11 h25 h33
    · exact line33_21 a7 a21 h9 h7 h11 h25 h33
    · exact line33_22 a7 a21 h9 h7 h11 h25 h33
    · exact line33_24 a7 a21 h9 h7 h11 h25 h33
    · exact line33_25 a7 a21 h9 h7 h11 h25 h33
    · exact line33_26 a7 a21 h9 h7 h11 h25 h33
    · exact line33_28 a7 a21 h9 h7 h11 h25 h33
    · exact line33_31 a7 a21 h9 h7 h11 h25 h33
    · exact line33_34 a7 a21 h9 h7 h11 h25 h33
    · exact line33_36 a7 a21 h9 h7 h11 h25 h33
    · exact line33_38 a7 a21 h9 h7 h11 h25 h33
    · exact line33_47 a7 a21 h9 h7 h11 h25 h33
    · exact line33_55 a7 a21 h9 h7 h11 h25 h33
    · exact line33_57 a7 a21 h9 h7 h11 h25 h33
    · exact line33_59 a7 a21 h9 h7 h11 h25 h33
    · exact line33_61 a7 a21 h9 h7 h11 h25 h33
    · exact line33_62 a7 a21 h9 h7 h11 h25 h33
  intro x hx hn
  rw [show nextSlots [0, 40, 48, 33] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity (t:=[3, 40, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[5, 40, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[6, 40, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[10, 48, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[12, 48, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[15, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[18, 40, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[20, 40, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[23, 0, 40]) (by decide) false (by decide) (by decide +kernel)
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
  · exact capacity (t:=[39, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[43, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[45, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[46, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[51, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[53, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[54, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[58, 0, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[60, 0, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[63, 0, 40]) (by decide) false (by decide) (by decide +kernel)
#print axioms cover33
