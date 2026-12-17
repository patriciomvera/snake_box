import CoverMore
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
theorem map36a7 (bA : Banned 7 [6, 40, 48]) (bB : Banned 7 [0, 3, 63]) (b24a9 : Banned 7 [0, 24, 40, 48, 9]) (h : Done [0, 36, 40, 48, 7] [(11, 13), (11, 19), (11, 21), (11, 31), (11, 33), (11, 35), (11, 47), (11, 55), (13, 14), (13, 21), (13, 22), (13, 25), (13, 28), (13, 31), (13, 33), (13, 35), (25, 31), (25, 33), (25, 34), (28, 31), (31, 33), (31, 35), (31, 59), (33, 34), (35, 59)]) : Banned 7 [0, 36, 40, 48, 7] := by
  apply Seven.lift (l:=[11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62]) (by decide)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 11 = [13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (11, 13) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · exact h (11, 19) (by decide)
      · exact h (11, 21) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (11, 31) (by decide)
      · exact h (11, 33) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · exact h (11, 35) (by decide)
      · exact h (11, 47) (by decide)
      · exact h (11, 55) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 13 = [14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (13, 14) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · exact h (13, 21) (by decide)
      · exact h (13, 22) (by decide)
      · exact h (13, 25) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 2, 1, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (13, 28) (by decide)
      · exact h (13, 31) (by decide)
      · exact h (13, 33) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · exact h (13, 35) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 14 = [19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([5, 1, 2, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 28) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 25) (by decide))
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 19 = [21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 47) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 21 = [22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 14) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 2, 1, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 28) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 22 = [25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([5, 1, 2, 0, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 28) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 13) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (13, 25) (by decide))
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 25 = [26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([5, 2, 3, 0, 1, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 28 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([5, 1, 3, 0, 2, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 28 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (25, 31) (by decide)
      · exact h (25, 33) (by decide)
      · exact h (25, 34) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 35 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact capacity (t:=[7, 25, 62]) (by decide) true (by decide) (by decide +kernel)
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 26 = [28, 31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 3, 1, 2, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 28 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 34) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 35 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact capacity (t:=[7, 26, 61]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 28 = [31, 33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (28, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 5, 0, 1, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 14 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact capacity (t:=[7, 28, 59]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 31 = [33, 34, 35, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (31, 33) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (31, 33) (by decide))
        decide +kernel
      · exact h (31, 35) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 31) (by decide))
        decide +kernel
      · exact h (31, 59) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 31) (by decide))
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 33 = [34, 47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (33, 34) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 3, 4, 0] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 34) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 34) (by decide))
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 34 = [47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 3, 4, 1] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 34) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 34) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 33) (by decide))
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 35 = [47, 55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 35) (by decide))
        decide +kernel
      · exact h (35, 59) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 47 = [55, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 55 = [59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 55) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (11, 21) (by decide))
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 59 = [61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 61 = [62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] 62 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  · rw [show dropped [0, 36, 40, 48, 7] [11, 13, 14, 19, 21, 22, 25, 26, 28, 31, 33, 34, 35, 47, 55, 59, 61, 62] = [9, 10, 12, 17, 18, 20, 24, 27, 29, 30, 43, 45, 46, 51, 53, 54, 57, 58, 60, 63] by decide +kernel]
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 1, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · exact capacity (t:=[0, 36, 40, 27]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 36, 40, 29]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 36, 40, 30]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 36, 48, 43]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · exact capacity (t:=[0, 36, 40, 51]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 9 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · exact capacity (t:=[0, 36, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms map36a7
