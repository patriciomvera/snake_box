import PickExtra
namespace Higher
open Q7.Orbit001247 SnakeForestOrbit
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
def reduced5 : List (List Nat) := [[0, 40, 48, 7], [0, 40, 48, 9], [0, 40, 48, 11], [0, 40, 48, 25], [0, 40, 48, 33], [0, 40, 48, 35], [0, 12, 48, 7], [0, 12, 48, 21], [0, 12, 48, 31], [0, 12, 48, 61]]
theorem removed5_4 (b100 : Banned 5 [0, 12, 31, 47, 48]) (ex : ∀ s ∈ reduced5, Banned 5 s) : Banned 5 [0, 40, 48, 31] := by
  have b0 := ex [0, 40, 48, 7] (by unfold reduced5; decide)
  have b1 := ex [0, 40, 48, 9] (by unfold reduced5; decide)
  have b2 := ex [0, 40, 48, 11] (by unfold reduced5; decide)
  have b3 := ex [0, 40, 48, 25] (by unfold reduced5; decide)
  have b5 := ex [0, 40, 48, 33] (by unfold reduced5; decide)
  have b6 := ex [0, 40, 48, 35] (by unfold reduced5; decide)
  have b7 := ex [0, 12, 48, 7] (by unfold reduced5; decide)
  have b8 := ex [0, 12, 48, 21] (by unfold reduced5; decide)
  have b9 := ex [0, 12, 48, 31] (by unfold reduced5; decide)
  have b10 := ex [0, 12, 48, 61] (by unfold reduced5; decide)
  apply pickExtra 5 _ []
  · left; decide
  rw [show nextSlots [0, 40, 48, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 33, 34, 35, 36, 37, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62] by decide +kernel]
  intro x hx hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · let q : Fin 6 → Fin 6 := fun i => ([4, 2, 1, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 2, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 2, 1, 5, 3, 0] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 2, 0, 5, 3, 1] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 0, 5, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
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
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 4, 1, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 3, 5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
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
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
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
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b3
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([5, 2, 1, 4, 3, 0] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 33 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b5
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([5, 2, 0, 4, 3, 1] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 33 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b5
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([5, 1, 0, 4, 3, 2] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 33 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b5
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b6
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · apply overfull (t:=[0, 40, 39]) (by decide +kernel) (false) (by decide)
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 2, 1, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 1, 2, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([4, 0, 2, 1, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 2, 1, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 1, 2, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([3, 0, 2, 1, 5, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 0, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b0
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([2, 0, 4, 1, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b2
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,List.cons_append,List.nil_append,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([1, 0, 4, 2, 5, 3] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b9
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
#print axioms removed5_4
theorem squeeze5 (done : Banned 5 [0, 12, 31, 47, 48]) (rest : Left 5 reduced5 [0, 12, 31, 47, 48]) : open5 := by
  have ex := useDonor done rest
  apply short5 done
  rintro d _ ⟨r,hr,sub⟩ _ p g e dbl
  have lift (a : Banned 5 r) := a p g e (fun x hx => dbl x (sub hx))
  apply lift
  simp only [shortlist5,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
  · exact removed5_4 done ex
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
  · exact ex _ (by unfold reduced5; decide)
#print axioms squeeze5
