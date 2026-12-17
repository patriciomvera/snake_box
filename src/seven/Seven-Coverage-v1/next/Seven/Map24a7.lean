import CoverMore
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
theorem map24a7 (bA : Banned 7 [6, 40, 48]) (h : Done [0, 24, 40, 48, 7] [(9, 14), (9, 17), (9, 19), (9, 22), (9, 31), (9, 55), (9, 57), (9, 59), (9, 62), (11, 13), (11, 19), (11, 21), (11, 31), (11, 55), (11, 57), (11, 59), (11, 60), (31, 47), (57, 62)]) : Banned 7 [0, 24, 40, 48, 7] := by
  apply Seven.lift (l:=[9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62]) (by decide)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 9 = [10, 12, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (9, 14) (by decide)
      · exact h (9, 17) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (9, 19) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · exact h (9, 22) (by decide)
      · exact h (9, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · exact h (9, 55) (by decide)
      · exact h (9, 57) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (9, 59) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · exact h (9, 62) (by decide)
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 10 = [12, 13, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 11 = [12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · exact h (11, 13) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · exact h (11, 19) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · exact h (11, 21) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · exact h (11, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · exact h (11, 55) (by decide)
      · exact h (11, 57) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · exact h (11, 59) (by decide)
      · exact h (11, 60) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 12 = [17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 13 = [14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 14 = [17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 17 = [18, 20, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 18 = [20, 21, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 19 = [20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 20 = [31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 21 = [22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 22 = [31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 31 = [33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · exact h (31, 47) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (31, 47) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 33 = [34, 36, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 34 = [36, 37, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 35 = [36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 36 = [47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 62) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 37 = [38, 47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 38 = [47, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 57) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 59) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 47 = [55, 57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (31, 47) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 55 = [57, 58, 59, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (9, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 57 = [58, 60, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (57, 62) (by decide)
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 58 = [60, 61] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (57, 62) (by decide))
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 59 = [60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (57, 62) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 60 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 61 = [62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] 62 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  · rw [show dropped [0, 24, 40, 48, 7] [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37, 38, 47, 55, 57, 58, 59, 60, 61, 62] = [27, 29, 30, 43, 45, 46, 51, 53, 54, 63] by decide +kernel]
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact capacity (t:=[0, 40, 48, 27]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 40, 48, 29]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 40, 48, 30]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 48, 43]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 48, 45]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 48, 46]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 40, 51]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 40, 53]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 40, 54]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms map24a7
