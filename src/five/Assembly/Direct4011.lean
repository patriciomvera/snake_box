import Fifth
namespace Higher.Fifth
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
theorem direct4011 (bold : Banned 5 [0, 12, 48, 61]) (d127 : Done [0, 12, 48, 7] [11, 19, 20]) (d1231 : Done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60]) (d40351 : Done [0, 40, 48, 35] [24]) (d40251 : Done [0, 40, 48, 25] [11, 26, 31]) (d40252 : Done [0, 40, 48, 25] [7, 14, 35, 38]) (d40332 : Done [0, 40, 48, 33] [7, 11]) (d40352 : Done [0, 40, 48, 35] [7, 11, 37]) (d40353 : Done [0, 40, 48, 35] [13, 31]) (h : Done [0, 40, 48, 11] [7, 13, 19, 21, 31, 55]) : Banned 5 [0, 40, 48, 11] := by
  apply pickExtra 5 _ [] (.inl (by decide))
  rw [show nextSlots [0, 40, 48, 11] = [5, 6, 7, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity (t:=[40, 48, 5]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[40, 48, 6]) (by decide) false (by decide) (by decide +kernel)
  · exact h 7 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d127 20 (by decide))
    decide +kernel
  · exact h 13 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 13 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · exact h 19 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 3, 5, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · exact h 21 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 23]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40351 24 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40251 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40251 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40252 14 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 29]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 30]) (by decide) false (by decide) (by decide +kernel)
  · exact h 31 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40332 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40332 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40352 11 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 1, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40332 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40353 13 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40353 13 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 39]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 53]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 54]) (by decide) false (by decide) (by decide +kernel)
  · exact h 55 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 19 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms direct4011
