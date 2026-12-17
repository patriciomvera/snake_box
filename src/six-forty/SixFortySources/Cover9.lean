import Family
namespace Higher.Family
open SnakeForestOrbit Q7.Orbit001247
set_option maxHeartbeats 80000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
theorem line9_17 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 17<y → adjacent 17 y = false → Banned 6 ([0, 40, 48, 9]++[17,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact (h9 (17,24) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 3, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact (h9 (17,57) (by decide))
theorem line9_24 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 24<y → adjacent 24 y = false → Banned 6 ([0, 40, 48, 9]++[24,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
  · exact (h9 (24,55) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
theorem line9_31 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 31<y → adjacent 31 y = false → Banned 6 ([0, 40, 48, 9]++[31,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (24,55) (by decide))
      decide +kernel
  · exact (h9 (31,55) (by decide))
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line9_33 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 33<y → adjacent 33 y = false → Banned 6 ([0, 40, 48, 9]++[33,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h9 (17,24) (by decide))
      decide +kernel
theorem line9_55 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 55<y → adjacent 55 y = false → Banned 6 ([0, 40, 48, 9]++[55,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
theorem line9_57 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) : ∀ y ∈ [17, 24, 31, 33, 55, 57], 57<y → adjacent 57 y = false → Banned 6 ([0, 40, 48, 9]++[57,y]) := by
  intro y hy lt ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
  · exact absurd lt (by decide)
theorem cover9 (a7 : Banned 6 [0,12,48,7]) (a21 : Banned 6 [0,12,48,21]) (h9 : Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)]) : Banned 6 [0, 40, 48, 9] := by
  apply pickExtra 6 _ [17, 24, 31, 33, 55, 57]
  · right
    refine ⟨by decide,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact line9_17 a7 a21 h9
    · exact line9_24 a7 a21 h9
    · exact line9_31 a7 a21 h9
    · exact line9_33 a7 a21 h9
    · exact line9_55 a7 a21 h9
    · exact line9_57 a7 a21 h9
  intro x hx hn
  rw [show nextSlots [0, 40, 48, 9] = [3, 5, 6, 7, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact capacity (t:=[3, 40, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[5, 40, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[6, 40, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[10, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[12, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[15, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact capacity (t:=[18, 40, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[20, 40, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 5, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[23, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[27, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[29, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[30, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[34, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[36, 48, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 4, 0, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[39, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[43, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[45, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[46, 0, 48]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[51, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[53, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact capacity (t:=[54, 0, 40]) (by decide) false (by decide) (by decide +kernel)
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · exact capacity (t:=[58, 0, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact capacity (t:=[60, 0, 9]) (by decide) false (by decide) (by decide +kernel)
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a21
      decide +kernel
  · exact by
      let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 3, 0, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ a7
      decide +kernel
  · exact capacity (t:=[63, 0, 40]) (by decide) false (by decide) (by decide +kernel)
#print axioms cover9
