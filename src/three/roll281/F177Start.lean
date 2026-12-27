import Extra452
namespace C24Bank.F177
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨37,16090621859342844928,9007337232703627,6⟩,16090621790623368192)
def values : List Nat := [5270701885066880139, 5272672209786414219, 6423271563132707979, 9468077353686048907, 9470047678405582987, 10620647031751876747, 10622898814251476107, 14493722095263196299]
theorem ready5270701885066880139 : Closed 5270701885066880139 := by
  intro r x y z mark
  exact kai394 mark
theorem ready5272672209786414219 : Closed 5272672209786414219 := by
  intro r x y z mark
  exact kai402 mark
theorem ready6423271563132707979 : Closed 6423271563132707979 := by
  intro r x y z mark
  exact C24Far.donor538 mark
theorem ready9468077353686048907 : Closed 9468077353686048907 := by
  intro r x y z mark
  exact C24Far.donor752 mark
theorem ready9470047678405582987 : Closed 9470047678405582987 := by
  intro r x y z mark
  have a : Bank [5277175672006288523] := add (fun t => kai408 t) empty
  have b := transport (images:=[(9470047678405582987,5277175672006288523,53,[(1, 2), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9470047678405582987 (by decide +kernel) mark
theorem ready10620647031751876747 : Closed 10620647031751876747 := by
  intro r x y z mark
  exact C24Far.donor968 mark
theorem ready10622898814251476107 : Closed 10622898814251476107 := by
  intro r x y z mark
  have a : Bank [5277175620467467403] := add (fun t => kai407 t) empty
  have b := transport (images:=[(10622898814251476107,5277175620467467403,53,[(1, 2), (2, 5)])]) a (by decide +kernel)
  exact b 10622898814251476107 (by decide +kernel) mark
theorem ready14493722095263196299 : Closed 14493722095263196299 := by
  intro r x y z mark
  have a : Bank [5312078517579588747] := add (fun t => kai438 t) empty
  have b := transport (images:=[(14493722095263196299,5312078517579588747,34,[(0, 5), (1, 4), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14493722095263196299 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready5270701885066880139 h) ?_
  refine add (fun h => ready5272672209786414219 h) ?_
  refine add (fun h => ready6423271563132707979 h) ?_
  refine add (fun h => ready9468077353686048907 h) ?_
  refine add (fun h => ready9470047678405582987 h) ?_
  refine add (fun h => ready10620647031751876747 h) ?_
  refine add (fun h => ready10622898814251476107 h) ?_
  refine add (fun h => ready14493722095263196299 h) ?_
  exact empty
end C24Bank.F177
