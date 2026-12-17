import Fifth
namespace Higher.Fifth
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
theorem direct4033  (d409 : Done [0, 40, 48, 9] [17, 24]) (h : Done [0, 40, 48, 33] [7, 11, 25, 31, 34, 38]) : Banned 5 [0, 40, 48, 33] := by
  apply pickExtra 5 _ [] (.inl (by decide))
  rw [show nextSlots [0, 40, 48, 33] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity (t:=[40, 48, 3]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[40, 48, 5]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[40, 48, 6]) (by decide) false (by decide) (by decide +kernel)
  · exact h 7 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d409 24 (by decide))
    decide +kernel
  · exact capacity (t:=[48, 33, 10]) (by decide) false (by decide) (by decide +kernel)
  · exact h 11 (by decide)
  · exact capacity (t:=[48, 33, 12]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 15]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d409 24 (by decide))
    decide +kernel
  · exact capacity (t:=[40, 33, 18]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · exact capacity (t:=[40, 33, 20]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 23]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d409 24 (by decide))
    decide +kernel
  · exact h 25 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 27]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 4, 0, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 29]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 30]) (by decide) false (by decide) (by decide +kernel)
  · exact h 31 (by decide)
  · exact h 34 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 34 (by decide))
    decide +kernel
  · exact h 38 (by decide)
  · exact capacity (t:=[0, 40, 39]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 43]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 53]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 54]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([5, 1, 2, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 9 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d409 24 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 33, 58]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 33, 60]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms direct4033
