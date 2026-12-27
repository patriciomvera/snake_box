import Extra452
import Far0203
import Far0226
namespace C24Bank.F085
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,10299503048323760128,1224979098913263755,6⟩,9866874909607854080)
def values : List Nat := [1246140729437507723, 1246140780977115275, 1252895991441707147, 1282169251578564747, 1282169303118172299, 1282169320264487051, 1282169526452277387, 1282169577991884939, 10476268165699784843, 11052720121910186123]
theorem ready1246140729437507723 : Closed 1246140729437507723 := by
  intro r x y z mark
  exact kai194 mark
theorem ready1246140780977115275 : Closed 1246140780977115275 := by
  intro r x y z mark
  exact kai195 mark
theorem ready1252895991441707147 : Closed 1252895991441707147 := by
  intro r x y z mark
  exact kai198 mark
theorem ready1282169251578564747 : Closed 1282169251578564747 := by
  intro r x y z mark
  have a : Bank [1264155181737870475] := add (fun t => C24Far.donor203 t) empty
  have b := transport (images:=[(1282169251578564747,1264155181737870475,38,[(0, 1), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 1282169251578564747 (by decide +kernel) mark
theorem ready1282169303118172299 : Closed 1282169303118172299 := by
  intro r x y z mark
  exact kai222 mark
theorem ready1282169320264487051 : Closed 1282169320264487051 := by
  intro r x y z mark
  exact kai223 mark
theorem ready1282169526452277387 : Closed 1282169526452277387 := by
  intro r x y z mark
  exact C24Far.donor226 mark
theorem ready1282169577991884939 : Closed 1282169577991884939 := by
  intro r x y z mark
  have a : Bank [93219276907139211] := add (fun t => kai13 t) empty
  have b := transport (images:=[(1282169577991884939,93219276907139211,42,[])]) a (by decide +kernel)
  exact b 1282169577991884939 (by decide +kernel) mark
theorem ready10476268165699784843 : Closed 10476268165699784843 := by
  intro r x y z mark
  have a : Bank [5849171102105112715] := add (fun t => kai451 t) empty
  have b := transport (images:=[(10476268165699784843,5849171102105112715,51,[(1, 3), (3, 5)])]) a (by decide +kernel)
  exact b 10476268165699784843 (by decide +kernel) mark
theorem ready11052720121910186123 : Closed 11052720121910186123 := by
  intro r x y z mark
  exact C24Far.donor997 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready1246140729437507723 h) ?_
  refine add (fun h => ready1246140780977115275 h) ?_
  refine add (fun h => ready1252895991441707147 h) ?_
  refine add (fun h => ready1282169251578564747 h) ?_
  refine add (fun h => ready1282169303118172299 h) ?_
  refine add (fun h => ready1282169320264487051 h) ?_
  refine add (fun h => ready1282169526452277387 h) ?_
  refine add (fun h => ready1282169577991884939 h) ?_
  refine add (fun h => ready10476268165699784843 h) ?_
  refine add (fun h => ready11052720121910186123 h) ?_
  exact empty
end C24Bank.F085
