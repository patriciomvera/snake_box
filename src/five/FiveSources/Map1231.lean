import Fifth
namespace Higher.Fifth
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
theorem cover1231 (bbase : Banned 5 [0, 12, 31, 47, 48]) (bold : Banned 5 [0, 12, 48, 61]) (h : Done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60]) : Banned 5 [0, 12, 48, 31] := by
  apply pickExtra 5 _ [] (.inl (by decide))
  rw [show nextSlots [0, 12, 48, 31] = [3, 5, 6, 7, 9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity (t:=[12, 48, 3]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[12, 48, 5]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[12, 48, 6]) (by decide) false (by decide) (by decide +kernel)
  · exact h 7 (by decide)
  · exact capacity (t:=[12, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[12, 48, 10]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 7 (by decide))
    decide +kernel
  · exact capacity (t:=[12, 48, 17]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[12, 48, 18]) (by decide) false (by decide) (by decide +kernel)
  · exact h 19 (by decide)
  · exact h 20 (by decide)
  · exact h 21 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 20 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 21 (by decide))
    decide +kernel
  · exact capacity (t:=[12, 48, 33]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[12, 48, 34]) (by decide) false (by decide) (by decide +kernel)
  · exact h 35 (by decide)
  · exact h 36 (by decide)
  · exact h 37 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 37 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 12, 39]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 36 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 37 (by decide))
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 37 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 12, 43]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bbase
    decide +kernel
  · exact capacity (t:=[0, 12, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 12, 53]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 12, 54]) (by decide) false (by decide) (by decide +kernel)
  · exact h 55 (by decide)
  · exact capacity (t:=[0, 12, 57]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 12, 58]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 2, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 55 (by decide))
    decide +kernel
  · exact h 60 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
#print axioms cover1231
