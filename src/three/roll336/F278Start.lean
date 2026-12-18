import Extra452
import Far0028
import Far0031
import Far0309
import Far0310
import Far0311
import Far0312
import Far0313
import Far0314
import Far0446
import Far0447
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,8430597163661399040,72057596369993867,6⟩,6989162708414501888)
def values : List Nat := [118569480853161099, 120821280666584203, 2388436469606027403, 3534873192071201931, 3534881988164223115, 3534884049748525195, 3570339039136744587, 3570347835229765771, 3570349896814067851, 5840722798354661515, 5840726921523265675, 5846915196302689419, 5846915196302692491, 5849171102105112715, 5849734052056436875, 5876188645420204171, 5876192768588808331, 5885199899121979531]
theorem ready118569480853161099 : Closed 118569480853161099 := by
  intro r x y z mark
  exact C24Far.donor28 mark
theorem ready120821280666584203 : Closed 120821280666584203 := by
  intro r x y z mark
  exact C24Far.donor31 mark
theorem ready2388436469606027403 : Closed 2388436469606027403 := by
  intro r x y z mark
  exact kai264 mark
theorem ready3534873192071201931 : Closed 3534873192071201931 := by
  intro r x y z mark
  exact C24Far.donor309 mark
theorem ready3534881988164223115 : Closed 3534881988164223115 := by
  intro r x y z mark
  exact C24Far.donor310 mark
theorem ready3534884049748525195 : Closed 3534884049748525195 := by
  intro r x y z mark
  exact C24Far.donor311 mark
theorem ready3570339039136744587 : Closed 3570339039136744587 := by
  intro r x y z mark
  exact C24Far.donor312 mark
theorem ready3570347835229765771 : Closed 3570347835229765771 := by
  intro r x y z mark
  exact C24Far.donor313 mark
theorem ready3570349896814067851 : Closed 3570349896814067851 := by
  intro r x y z mark
  exact C24Far.donor314 mark
theorem ready5840722798354661515 : Closed 5840722798354661515 := by
  intro r x y z mark
  exact C24Far.donor446 mark
theorem ready5840726921523265675 : Closed 5840726921523265675 := by
  intro r x y z mark
  exact C24Far.donor447 mark
theorem ready5846915196302689419 : Closed 5846915196302689419 := by
  intro r x y z mark
  exact C24Far.donor449 mark
theorem ready5846915196302692491 : Closed 5846915196302692491 := by
  intro r x y z mark
  exact C24Far.donor450 mark
theorem ready5849171102105112715 : Closed 5849171102105112715 := by
  intro r x y z mark
  exact kai451 mark
theorem ready5849734052056436875 : Closed 5849734052056436875 := by
  intro r x y z mark
  exact C24Far.donor455 mark
theorem ready5876188645420204171 : Closed 5876188645420204171 := by
  intro r x y z mark
  exact C24Far.donor471 mark
theorem ready5876192768588808331 : Closed 5876192768588808331 := by
  intro r x y z mark
  exact C24Far.donor472 mark
theorem ready5885199899121979531 : Closed 5885199899121979531 := by
  intro r x y z mark
  exact C24Far.donor476 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready118569480853161099 h) ?_
  refine add (fun h => ready120821280666584203 h) ?_
  refine add (fun h => ready2388436469606027403 h) ?_
  refine add (fun h => ready3534873192071201931 h) ?_
  refine add (fun h => ready3534881988164223115 h) ?_
  refine add (fun h => ready3534884049748525195 h) ?_
  refine add (fun h => ready3570339039136744587 h) ?_
  refine add (fun h => ready3570347835229765771 h) ?_
  refine add (fun h => ready3570349896814067851 h) ?_
  refine add (fun h => ready5840722798354661515 h) ?_
  refine add (fun h => ready5840726921523265675 h) ?_
  refine add (fun h => ready5846915196302689419 h) ?_
  refine add (fun h => ready5846915196302692491 h) ?_
  refine add (fun h => ready5849171102105112715 h) ?_
  refine add (fun h => ready5849734052056436875 h) ?_
  refine add (fun h => ready5876188645420204171 h) ?_
  refine add (fun h => ready5876192768588808331 h) ?_
  refine add (fun h => ready5885199899121979531 h) ?_
  exact empty
end C24Bank.F278
