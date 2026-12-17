import NextChoice
namespace Higher
open SnakeForestOrbit
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
theorem select60
    (b0 : Banned 7 [0, 6, 40, 48])
    (b11 : Banned 7 [0, 20, 40, 48, 12])
    (b15 : Banned 7 [0, 60, 12, 48, 7])
    (b16 : Banned 7 [0, 60, 12, 48, 21])
    : Banned 7 [0, 60, 12, 48] := by
  apply pick7 _ [] (by decide)
  rw [show nextSlots [0, 60, 12, 48] = [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 63] by decide +kernel]
  intro x hx hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply overfull (t:=[12, 48, 3]) (by decide +kernel) false (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 5, 0, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exact b15
  · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 5, 0, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b15
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 60, 15]) (by decide +kernel) false (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b15
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b11
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exact b16
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b16
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 60, 23]) (by decide +kernel) false (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b11
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b16
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b16
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 60, 27]) (by decide +kernel) false (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 54 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 54 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b15
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b15
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b11
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b16
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b16
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 60, 39]) (by decide +kernel) false (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b11
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 60 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b16
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 60 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b16
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 60, 43]) (by decide +kernel) false (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 60 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b15
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 60, 51]) (by decide +kernel) false (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 5, 0, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 54 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 54 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b15
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 5, 0, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 6 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 60 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b15
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[12, 48, 63]) (by decide +kernel) false (by decide)
    decide +kernel
#print axioms select60
