import ShortSix
namespace Higher
open SnakeForestOrbit
set_option maxHeartbeats 8000000
theorem donorSixOfSeven (r7 : Banned 6 [0,12,48,7]) :
    Banned 6 [0,31,11,40,12,48] := by
  let q : Fin 6 → Fin 6 := fun i => ([0,1,3,2,4,5] : List (Fin 6))[i.val]'(by simp)
  apply transfer (move_iso q 0 (by unfold Function.Injective; decide +kernel)
    (by unfold Function.Surjective; decide +kernel)) _ r7
  simp only [List.subset_def,List.mem_cons,List.not_mem_nil,or_false,List.map_cons,
    List.map_nil,forall_eq_or_imp,forall_eq]
  decide +kernel

theorem sixAfterPair (r21 : Banned 6 [0,12,48,21]) (r7 : Banned 6 [0,12,48,7])
    (rest : Left 6 fiveSix [0,31,11,40,12,48]) : ¬ SnakeAllCrossings.CaseWitness 6 :=
  reduce6 (donorSixOfSeven r7) (open6AfterPair r21 r7 (donorSixOfSeven r7) rest)
#print axioms donorSixOfSeven
#print axioms sixAfterPair
