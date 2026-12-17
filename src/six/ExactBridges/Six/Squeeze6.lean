import PickExtra
namespace Higher
open Q7.Orbit001247 SnakeForestOrbit
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
def reduced6 : List (List Nat) := [[0, 40, 48, 7], [0, 40, 48, 9], [0, 40, 48, 11], [0, 40, 48, 25], [0, 40, 48, 33], [0, 12, 48, 7], [0, 12, 48, 21]]
theorem removed6_5 (b100 : Banned 6 [0, 31, 11, 40, 12, 48]) (ex : ∀ s ∈ reduced6, Banned 6 s) : Banned 6 [0, 40, 48, 35] := by
  have b0 := ex [0, 40, 48, 7] (by unfold reduced6; decide)
  have b1 := ex [0, 40, 48, 9] (by unfold reduced6; decide)
  have b2 := ex [0, 40, 48, 11] (by unfold reduced6; decide)
  have b3 := ex [0, 40, 48, 25] (by unfold reduced6; decide)
  have b4 := ex [0, 40, 48, 33] (by unfold reduced6; decide)
  have b6 := ex [0, 12, 48, 7] (by unfold reduced6; decide)
  have b7 := ex [0, 12, 48, 21] (by unfold reduced6; decide)
  apply pickExtra 6 _ [31, 37, 38]
  · right
    refine ⟨by decide,?_⟩
    intro x hx y hy lt adj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    · exact absurd lt (by decide)
    · apply overfull (t:=[35, 31, 37]) (by decide +kernel) (true) (by decide)
      decide +kernel
    · apply overfull (t:=[35, 31, 38]) (by decide +kernel) (true) (by decide)
      decide +kernel
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · let q : Fin 6 → Fin 6 := fun i => ([5, 4, 3, 2, 1, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 25 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
  rw [show nextSlots [0, 40, 48, 35] = [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] by decide +kernel]
  intro x hx hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 5, 3, 0, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 3, 1, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 2, 5, 3, 0] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 2, 5, 3, 1] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 40, 15]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 3, 0, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 5, 3, 1, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 3, 4, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 40, 23]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 40, 27]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 40, 29]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · apply overfull (t:=[0, 40, 30]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · exact (hn (by decide)).elim
  · let q : Fin 6 → Fin 6 := fun i => ([5, 1, 0, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 33 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b4
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
  · let q : Fin 6 → Fin 6 := fun i => ([1, 4, 3, 5, 0, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 4, 3, 5, 1, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 5, 0, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 5, 0, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 5, 1, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 5, 4, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 12 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 40, 63]) (by decide +kernel) (false) (by decide)
    decide +kernel
#print axioms removed6_5
theorem removed6_8 (b100 : Banned 6 [0, 31, 11, 40, 12, 48]) (ex : ∀ s ∈ reduced6, Banned 6 s) : Banned 6 [0, 12, 48, 31] := by
  have b0 := ex [0, 40, 48, 7] (by unfold reduced6; decide)
  have b1 := ex [0, 40, 48, 9] (by unfold reduced6; decide)
  have b2 := ex [0, 40, 48, 11] (by unfold reduced6; decide)
  have b3 := ex [0, 40, 48, 25] (by unfold reduced6; decide)
  have b4 := ex [0, 40, 48, 33] (by unfold reduced6; decide)
  have b6 := ex [0, 12, 48, 7] (by unfold reduced6; decide)
  have b7 := ex [0, 12, 48, 21] (by unfold reduced6; decide)
  apply pickExtra 6 _ [47, 55, 59, 61, 62]
  · right
    refine ⟨by decide,?_⟩
    intro x hx y hy lt adj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact absurd lt (by decide)
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 5, 2, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 5, 4, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 2, 5, 4, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 0, 3, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 2, 5, 3, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 5, 3, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 3, 5, 2, 1] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 3, 5, 2, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · let q : Fin 6 → Fin 6 := fun i => ([4, 3, 2, 5, 1, 0] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 31 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
      simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
      decide +kernel
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
    · exact absurd lt (by decide)
  rw [show nextSlots [0, 12, 48, 31] = [3, 5, 6, 7, 9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
  intro x hx hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply overfull (t:=[12, 48, 3]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 5, 3, 2, 0] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 5, 3, 2, 1] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 5, 2, 3, 0] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 5, 2, 3, 1] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 3, 2, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 5, 4, 0] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 2, 0, 5, 4, 1] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 4, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[12, 48, 33]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · apply overfull (t:=[12, 48, 34]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 0, 5, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 4, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 4, 2, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 12, 39]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 0, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 5, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b7
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 12, 43]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 0, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 1, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exact (hn (by decide)).elim
  · apply overfull (t:=[0, 12, 51]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · apply overfull (t:=[0, 12, 53]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · apply overfull (t:=[0, 12, 54]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · exact (hn (by decide)).elim
  · apply overfull (t:=[0, 12, 57]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · apply overfull (t:=[0, 12, 58]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · exact (hn (by decide)).elim
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · exact (hn (by decide)).elim
  · exact (hn (by decide)).elim
#print axioms removed6_8
theorem squeeze6 (done : Banned 6 [0, 31, 11, 40, 12, 48]) (rest : Left 6 reduced6 [0, 31, 11, 40, 12, 48]) : open6 := by
  have ex := useDonor done rest
  apply short6 done
  rintro d _ ⟨r,hr,sub⟩ _ p g e dbl
  have lift (a : Banned 6 r) := a p g e (fun x hx => dbl x (sub hx))
  apply lift
  simp only [shortlist6,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ex _ (by unfold reduced6; decide)
  · exact ex _ (by unfold reduced6; decide)
  · exact ex _ (by unfold reduced6; decide)
  · exact ex _ (by unfold reduced6; decide)
  · exact ex _ (by unfold reduced6; decide)
  · exact removed6_5 done ex
  · exact ex _ (by unfold reduced6; decide)
  · exact ex _ (by unfold reduced6; decide)
  · exact removed6_8 done ex
#print axioms squeeze6
