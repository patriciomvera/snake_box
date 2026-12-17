import CoverMore
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384
theorem map24a9 (b24a7 : Banned 7 [0, 24, 40, 48, 7]) (bA : Banned 7 [6, 40, 48]) (h : Done [0, 24, 40, 48, 9] [(14, 17), (14, 19), (14, 22), (17, 33), (17, 35), (19, 21), (19, 22), (19, 35), (19, 37), (19, 38), (22, 38)]) : Banned 7 [0, 24, 40, 48, 9] := by
  apply Seven.lift (l:=[14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62]) (by decide)
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 14 = [17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (14, 17) (by decide)
      · exact h (14, 19) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 19) (by decide))
        decide +kernel
      · exact h (14, 22) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 19) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 22) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 17 = [22, 33, 35, 37, 38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 17) (by decide))
        decide +kernel
      · exact h (17, 33) (by decide)
      · exact h (17, 35) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 5, 0, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 19 = [21, 22, 33, 35, 37, 38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h (19, 21) (by decide)
      · exact h (19, 22) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · exact h (19, 35) (by decide)
      · exact h (19, 37) (by decide)
      · exact h (19, 38) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 37) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 21 = [22, 33, 35, 37, 38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 37) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 37) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 22 = [33, 35, 37, 38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
      · exact h (22, 38) (by decide)
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 20 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 38) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 33 = [38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 17) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 33) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 35 = [37, 38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 37) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 37 = [38, 57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 3, 5, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 22) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (17, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 37) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 35) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 38 = [57, 59, 61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 5, 4, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 38) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (22, 38) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 57 = [62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (14, 17) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 59 = [61, 62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 21) (by decide))
        decide +kernel
      · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 22) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 61 = [62] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl
      · let q : Fin 6 → Fin 6 := fun i => ([0, 2, 1, 4, 5, 3] : List (Fin 6))[i.val]'(by simp)
        apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h (19, 22) (by decide))
        decide +kernel
    · rw [show options [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] 62 = [] by decide +kernel]
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  · rw [show dropped [0, 24, 40, 48, 9] [14, 17, 19, 21, 22, 33, 35, 37, 38, 57, 59, 61, 62] = [3, 5, 6, 7, 10, 12, 15, 18, 20, 23, 27, 29, 30, 31, 34, 36, 39, 43, 45, 46, 47, 51, 53, 54, 55, 58, 60, 63] by decide +kernel]
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact capacity (t:=[24, 40, 48, 3]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[24, 40, 48, 5]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[48, 9, 6]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 0, 2, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 34 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · exact capacity (t:=[0, 24, 40, 15]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 5, 4] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · exact capacity (t:=[48, 9, 23]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 40, 48, 27]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 40, 48, 29]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[48, 9, 30]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 24 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 0, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 36 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · exact capacity (t:=[48, 9, 39]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 48, 43]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 48, 45]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[48, 9, 46]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 40 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
      decide +kernel
    · exact capacity (t:=[0, 24, 40, 51]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 40, 53]) (by decide) false (by decide) (by decide +kernel)
    · exact capacity (t:=[0, 24, 40, 54]) (by decide) false (by decide) (by decide +kernel)
    · let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ b24a7
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([2, 1, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · let q : Fin 6 → Fin 6 := fun i => ([1, 2, 4, 0, 3, 5] : List (Fin 6))[i.val]'(by simp)
      apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ bA
      decide +kernel
    · exact capacity (t:=[48, 9, 63]) (by decide) false (by decide) (by decide +kernel)
#print axioms map24a9
