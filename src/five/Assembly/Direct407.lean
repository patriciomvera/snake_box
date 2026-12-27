import Fifth
namespace Higher.Fifth
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
theorem direct407  (d1231 : Done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60]) (d40111 : Done [0, 40, 48, 11] [7, 13, 19, 31]) (d40252 : Done [0, 40, 48, 25] [7, 14, 35, 38]) (d40332 : Done [0, 40, 48, 33] [7, 11]) (d40352 : Done [0, 40, 48, 35] [7, 11, 37]) (d40112 : Done [0, 40, 48, 11] [21, 55]) (h : Done [0, 40, 48, 7] [24, 31, 47]) : Banned 5 [0, 40, 48, 7] := by
  apply pickExtra 5 _ [] (.inl (by decide))
  rw [show nextSlots [0, 40, 48, 7] = [9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 1, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40111 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40111 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40111 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 0, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 1, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40111 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40111 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40111 7 (by decide))
    decide +kernel
  · exact h 24 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40252 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40252 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 27]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40252 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 29]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 30]) (by decide) false (by decide) (by decide +kernel)
  · exact h 31 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40332 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40332 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40352 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40332 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40352 7 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40352 7 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 48, 43]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · exact h 47 (by decide)
  · exact capacity (t:=[0, 40, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 53]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 54]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 47 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 36 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 5, 1, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 36 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40112 55 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 2, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d1231 36 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40112 55 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (d40112 55 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms direct407
