import Extra452
import Far0140
import Far0367
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨26,6701214906749031424,2801827979,5⟩,6412984530597056512)
def values : List Nat := [43697085976187019, 584126979676344459, 584161064536801419, 5195863575638605963, 6344281532157689995, 6348503605268742283, 6352956627361235083, 6352973171575259275, 6383969452334284939, 6388422474426777739, 6388439018640801931]
theorem ready43697085976187019 : Closed 43697085976187019 := by
  intro r x y z mark
  exact kai4 mark
theorem ready584126979676344459 : Closed 584126979676344459 := by
  intro r x y z mark
  exact C24Far.donor140 mark
theorem ready584161064536801419 : Closed 584161064536801419 := by
  intro r x y z mark
  exact kai143 mark
theorem ready5195863575638605963 : Closed 5195863575638605963 := by
  intro r x y z mark
  exact C24Far.donor367 mark
theorem ready6344281532157689995 : Closed 6344281532157689995 := by
  intro r x y z mark
  exact C24Far.donor503 mark
theorem ready6348503605268742283 : Closed 6348503605268742283 := by
  intro r x y z mark
  exact C24Far.donor504 mark
theorem ready6352956627361235083 : Closed 6352956627361235083 := by
  intro r x y z mark
  exact C24Far.donor508 mark
theorem ready6352973171575259275 : Closed 6352973171575259275 := by
  intro r x y z mark
  exact C24Far.donor510 mark
theorem ready6383969452334284939 : Closed 6383969452334284939 := by
  intro r x y z mark
  exact C24Far.donor520 mark
theorem ready6388422474426777739 : Closed 6388422474426777739 := by
  intro r x y z mark
  exact C24Far.donor522 mark
theorem ready6388439018640801931 : Closed 6388439018640801931 := by
  intro r x y z mark
  exact C24Far.donor523 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready43697085976187019 h) ?_
  refine add (fun h => ready584126979676344459 h) ?_
  refine add (fun h => ready584161064536801419 h) ?_
  refine add (fun h => ready5195863575638605963 h) ?_
  refine add (fun h => ready6344281532157689995 h) ?_
  refine add (fun h => ready6348503605268742283 h) ?_
  refine add (fun h => ready6352956627361235083 h) ?_
  refine add (fun h => ready6352973171575259275 h) ?_
  refine add (fun h => ready6383969452334284939 h) ?_
  refine add (fun h => ready6388422474426777739 h) ?_
  refine add (fun h => ready6388439018640801931 h) ?_
  exact empty
end C24Bank.F241
