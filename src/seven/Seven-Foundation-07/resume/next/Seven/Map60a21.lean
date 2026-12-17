import CoverMore
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
theorem map60a21 (bB : Banned 7 [0, 3, 63]) (bA : Banned 7 [6, 40, 48]) (b60a7 : Banned 7 [0, 60, 12, 48, 7]) (b20a25 : Banned 7 [0, 20, 40, 48, 25]) (b20a13 : Banned 7 [0, 20, 40, 48, 13]) (h : Done [0, 60, 12, 48, 21] [(22, 25), (25, 37)]) : Banned 7 [0, 60, 12, 48, 21] := by
  apply Seven.lift (l:=[22, 25, 26, 37, 38, 41, 42]) (by decide)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show options [22, 25, 26, 37, 38, 41, 42] 22 = [25, 26, 37, 38, 41, 42] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (22, 25) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 22 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
    · rw [show options [22, 25, 26, 37, 38, 41, 42] 25 = [26, 37, 38, 41, 42] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 25) (by decide))
        decide +kernel
      · exact h (25, 37) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 0, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 22 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 37) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 0, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
    · rw [show options [22, 25, 26, 37, 38, 41, 42] 26 = [37, 38, 41, 42] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 22 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
      · exact capacity (t:=[21, 26, 38]) (by decide) true (by decide) (by decide +kernel)
      · exact capacity (t:=[21, 26, 41]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 42 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
    · rw [show options [22, 25, 26, 37, 38, 41, 42] 37 = [38, 41, 42] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 25) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (25, 37) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 21 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
    · rw [show options [22, 25, 26, 37, 38, 41, 42] 38 = [41, 42] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · exact capacity (t:=[21, 38, 41]) (by decide) true (by decide) (by decide +kernel)
      · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 0, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 42 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
    · rw [show options [22, 25, 26, 37, 38, 41, 42] 41 = [42] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 42 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bB
        decide +kernel
    · rw [show options [22, 25, 26, 37, 38, 41, 42] 42 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  · rw [show dropped [0, 60, 12, 48, 21] [22, 25, 26, 37, 38, 41, 42] = [3, 6, 7, 9, 10, 11, 15, 18, 19, 24, 27, 30, 31, 33, 34, 35, 36, 39, 40, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 63] by decide +kernel]
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact capacity (t:=[12, 48, 3]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · exact capacity (t:=[0, 60, 15]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a25
      decide +kernel
    · exact capacity (t:=[0, 60, 27]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a25
      decide +kernel
    · exact capacity (t:=[0, 60, 39]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b20a13
      decide +kernel
    · exact capacity (t:=[0, 60, 43]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 60 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · exact capacity (t:=[0, 60, 51]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 60 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b60a7
      decide +kernel
    · exact capacity (t:=[12, 48, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms map60a21
