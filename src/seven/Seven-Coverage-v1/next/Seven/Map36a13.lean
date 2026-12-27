import CoverMore
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
theorem map36a13 (b36a7 : Banned 7 [0, 36, 40, 48, 7]) (bA : Banned 7 [6, 40, 48]) (bB : Banned 7 [0, 3, 63]) (b24a9 : Banned 7 [0, 24, 40, 48, 9]) (h : Done [0, 36, 40, 48, 13] [(14, 21), (14, 28), (14, 31), (21, 25), (21, 28), (21, 31), (21, 33), (22, 28), (22, 31), (28, 31), (31, 33)]) : Banned 7 [0, 36, 40, 48, 13] := by
  apply Seven.lift (l:=[14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62]) (by decide)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 14 = [21, 22, 25, 26, 28, 31, 33, 35, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (14, 21) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
      · exact h (14, 28) (by decide)
      · exact h (14, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([4, 2, 3, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 21 = [22, 25, 26, 28, 31, 33, 35, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
      · exact h (21, 25) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 26 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (21, 28) (by decide)
      · exact h (21, 31) (by decide)
      · exact h (21, 33) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 37 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 22 = [25, 26, 28, 31, 33, 35, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 26 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 28 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (22, 28) (by decide)
      · exact h (22, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
        decide +kernel
      · exact capacity (t:=[13, 22, 35]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 11 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 25 = [26, 28, 31, 33, 35, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 28) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 37 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 26 = [28, 31, 33, 35, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 28) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 3, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
        decide +kernel
      · exact capacity (t:=[13, 26, 35]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 4, 5, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 11 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 28 = [31, 33, 35, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · exact h (28, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 1, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 26 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 28) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 28) (by decide))
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 31 = [33, 35, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact h (31, 33) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 31) (by decide))
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 33 = [61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (21, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 2, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 35 = [61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact capacity (t:=[13, 35, 62]) (by decide) true (by decide) (by decide +kernel)
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 61 = [62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 21) (by decide))
        decide +kernel
    · rw [show options [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] 62 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  · rw [show dropped [0, 36, 40, 48, 13] [14, 21, 22, 25, 26, 28, 31, 33, 35, 61, 62] = [3, 6, 7, 10, 11, 17, 18, 19, 20, 23, 24, 27, 30, 34, 39, 43, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 63] by decide +kernel]
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact capacity (t:=[36, 40, 48, 3]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · exact capacity (t:=[0, 36, 40, 23]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · exact capacity (t:=[0, 36, 40, 27]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 36, 40, 30]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
      decide +kernel
    · exact capacity (t:=[0, 40, 48, 39]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 36, 48, 43]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
      decide +kernel
    · exact capacity (t:=[0, 36, 40, 51]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b36a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 9 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · exact capacity (t:=[0, 36, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms map36a13
