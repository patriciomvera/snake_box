import Fifth
namespace Higher.Fifth
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
theorem cover409 (b127 : Banned 5 [0, 12, 48, 7]) (b1221 : Banned 5 [0, 12, 48, 21]) (b1231 : Banned 5 [0, 12, 48, 31]) (bold : Banned 5 [0, 12, 48, 61]) (h : Done [0, 40, 48, 9] [17, 24]) : Banned 5 [0, 40, 48, 9] := by
  apply pickExtra 5 _ [] (.inl (by decide))
  rw [show nextSlots [0, 40, 48, 9] = [3, 5, 6, 7, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel]
  intro x hx _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity (t:=[40, 48, 3]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[40, 48, 5]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[40, 48, 6]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b127
    decide +kernel
  · exact capacity (t:=[48, 9, 10]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[48, 9, 12]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b127
    decide +kernel
  · exact capacity (t:=[0, 40, 15]) (by decide) false (by decide) (by decide +kernel)
  · exact h 17 (by decide)
  · exact capacity (t:=[40, 9, 18]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · exact capacity (t:=[40, 9, 20]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 0, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b127
    decide +kernel
  · exact capacity (t:=[0, 40, 23]) (by decide) false (by decide) (by decide +kernel)
  · exact h 24 (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · exact capacity (t:=[0, 40, 27]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · exact capacity (t:=[0, 40, 29]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 30]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 24 (by decide))
    decide +kernel
  · exact capacity (t:=[48, 9, 34]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · exact capacity (t:=[48, 9, 36]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1221
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 4, 0, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b127
    decide +kernel
  · exact capacity (t:=[0, 40, 39]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 43]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 45]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 48, 46]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity (t:=[0, 40, 51]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 53]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[0, 40, 54]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 0, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h 17 (by decide))
    decide +kernel
  · exact capacity (t:=[0, 9, 58]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · exact capacity (t:=[0, 9, 60]) (by decide) false (by decide) (by decide +kernel)
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bold
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 3, 0] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b1231
    decide +kernel
  · exact capacity (t:=[0, 40, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms cover409
