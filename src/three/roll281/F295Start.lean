import Extra452
import Far0312
import Far0309
namespace C24Bank.F295
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨41,8212157188856353792,576471749701435531,6⟩,8212120904972637184)
def values : List Nat := [5306730682890096779, 6423375948572558475, 6423375948572561547, 7576544895084826763]
theorem ready5306730682890096779 : Closed 5306730682890096779 := by
  intro r x y z mark
  have a : Bank [3570339039136744587] := add (fun t => C24Far.donor312 t) empty
  have b := transport (images:=[(5306730682890096779,3570339039136744587,10,[(0, 4), (1, 3), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 5306730682890096779 (by decide +kernel) mark
theorem ready6423375948572558475 : Closed 6423375948572558475 := by
  intro r x y z mark
  have a : Bank [6416620601073766539] := add (fun t => C24Far.donor535 t) empty
  have b := transport (images:=[(6423375948572558475,6416620601073766539,24,[(0, 5), (1, 2), (3, 4)])]) a (by decide +kernel)
  exact b 6423375948572558475 (by decide +kernel) mark
theorem ready6423375948572561547 : Closed 6423375948572561547 := by
  intro r x y z mark
  have a : Bank [6416620601073763467] := add (fun t => C24Far.donor534 t) empty
  have b := transport (images:=[(6423375948572561547,6416620601073763467,24,[(0, 5), (1, 2), (3, 4)])]) a (by decide +kernel)
  exact b 6423375948572561547 (by decide +kernel) mark
theorem ready7576544895084826763 : Closed 7576544895084826763 := by
  intro r x y z mark
  have a : Bank [3534873192071201931] := add (fun t => C24Far.donor309 t) empty
  have b := transport (images:=[(7576544895084826763,3534873192071201931,10,[(0, 4), (1, 3), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 7576544895084826763 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready5306730682890096779 h) ?_
  refine add (fun h => ready6423375948572558475 h) ?_
  refine add (fun h => ready6423375948572561547 h) ?_
  refine add (fun h => ready7576544895084826763 h) ?_
  exact empty
end C24Bank.F295
