import Roots
namespace Higher.K5
open SnakeForestOrbit SnakeAllCrossings
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def kept := [[0,40,48],[0,12,48],[0,60,48],[0,48,60]]
def reps := [[0,40,48],[0,12,48]]
theorem computed : roots 5 = kept := by decide +kernel
theorem sizes : (raw 5).length = 14 ∧ kept.length = 4 ∧ reps.length = 2 ∧ reps.Nodup := by decide +kernel
theorem counts : (residual 5).length = 129 ∧ (residual 5).Nodup := by decide +kernel
theorem reduce (h : ∀ s ∈ reps, Banned 5 s) : ¬ CaseWitness 5 := by
  apply discharge (by decide) (by decide)
  rw [computed]
  intro s hs
  simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact h [0,40,48] (by decide)
  · exact h [0,12,48] (by decide)
  · let q : Fin 6 → Fin 6 := fun i => ([0,1,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h [0,12,48] (by decide))
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
  · let q : Fin 6 → Fin 6 := fun i => ([0,1,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
    apply transfer (move_iso q 48 (by unfold Function.Injective; decide +kernel) (by unfold Function.Surjective; decide +kernel)) _ (h [0,12,48] (by decide))
    simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,List.map_nil,forall_eq_or_imp,forall_eq]
    decide +kernel
#print axioms reduce
#print axioms counts
#print axioms sizes
