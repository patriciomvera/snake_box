import CoverMore
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
theorem map20a13 (bA : Banned 7 [6, 40, 48]) (b20a7 : Banned 7 [0, 20, 40, 48, 7]) (bB : Banned 7 [0, 3, 63]) (b24a9 : Banned 7 [0, 24, 40, 48, 9]) (h : Done [0, 20, 40, 48, 13] [(14, 25), (14, 31), (14, 60), (14, 61), (19, 25), (19, 31), (25, 26), (25, 31), (25, 37), (25, 47), (25, 60), (25, 61), (26, 31), (26, 60), (31, 47), (31, 61), (31, 62)]) : Banned 7 [0, 20, 40, 48, 13] := by
  apply Seven.lift (l:=[14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62]) (by decide)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 14 = [19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([5, 2, 3, 0, 1, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (14, 25) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 25) (by decide))
        decide +kernel
      · exact h (14, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([4, 2, 3, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 62 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 31) (by decide))
        decide +kernel
      · exact h (14, 60) (by decide)
      · exact h (14, 61) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 61) (by decide))
        decide +kernel
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 19 = [25, 26, 31, 35, 37, 38, 47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (19, 25) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([5, 1, 2, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 26 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (19, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 35 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 37 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact capacity (t:=[13, 19, 38]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact capacity (t:=[13, 19, 62]) (by decide) true (by decide) (by decide +kernel)
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 25 = [26, 31, 35, 37, 38, 47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (25, 26) (by decide)
      · exact h (25, 31) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 37 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (25, 37) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 4, 0, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 22 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
      · exact h (25, 47) (by decide)
      · exact h (25, 60) (by decide)
      · exact h (25, 61) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 26 = [31, 35, 37, 38, 47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (26, 31) (by decide)
      · exact capacity (t:=[13, 26, 35]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([3, 5, 0, 1, 2, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 22 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
      · exact capacity (t:=[13, 26, 38]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 2, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (26, 60) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 4, 5, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 11 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 31 = [35, 37, 38, 47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 47) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 47 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact h (31, 47) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
        decide +kernel
      · exact h (31, 61) (by decide)
      · exact h (31, 62) (by decide)
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 35 = [37, 38, 47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 3, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 26 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 3, 5, 2] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · exact capacity (t:=[13, 35, 62]) (by decide) true (by decide) (by decide +kernel)
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 37 = [38, 47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 26) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 61) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 59 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 38 = [47, 60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (26, 31) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (26, 60) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 19 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 13 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
        decide +kernel
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 47 = [60, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (31, 61) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (31, 62) (by decide))
        decide +kernel
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 60 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 61 = [62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 61) (by decide))
        decide +kernel
    · rw [show options [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] 62 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  · rw [show dropped [0, 20, 40, 48, 13] [14, 19, 25, 26, 31, 35, 37, 38, 47, 60, 61, 62] = [3, 6, 7, 10, 11, 17, 18, 23, 24, 27, 30, 33, 34, 36, 39, 43, 46, 51, 53, 54, 55, 57, 58, 59, 63] by decide +kernel]
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact capacity (t:=[20, 40, 3]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · exact capacity (t:=[0, 40, 48, 23]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · exact capacity (t:=[20, 40, 27]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 40, 48, 30]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a9
      decide +kernel
    · exact capacity (t:=[20, 40, 39]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 20, 48, 43]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 20, 48, 46]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[20, 40, 51]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a7
      decide +kernel
    · exact capacity (t:=[20, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms map20a13
