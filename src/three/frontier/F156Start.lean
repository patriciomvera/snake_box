import Extra452
namespace C24Bank.F156
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨26,14915745442833892352,889233547,5⟩,14627515066547699712)
def values : List Nat := [14439414741325881483]
theorem ready14439414741325881483 : Closed 14439414741325881483 := by
  intro r x y z mark
  have a : Bank [9342028240121000139] := add (fun t => C24Direct.donor702 t) empty
  have b := transport (images:=[(14439414741325881483,9342028240121000139,36,[(1, 2), (2, 4)])]) a (by decide +kernel)
  exact b 14439414741325881483 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready14439414741325881483 h) ?_
  exact empty
end C24Bank.F156
