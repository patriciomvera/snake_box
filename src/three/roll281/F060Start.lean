import Extra452
namespace C24Bank.F060
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨59,233975198942240768,14411518808659345611,6⟩,87599414825459712)
def values : List Nat := [14417754363146813643, 14489246807687979211, 14498842108624134347]
theorem ready14417754363146813643 : Closed 14417754363146813643 := by
  intro r x y z mark
  have a : Bank [11034957582328693899] := add (fun t => C24Far.donor991 t) empty
  have b := transport (images:=[(14417754363146813643,11034957582328693899,10,[(0, 5), (1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14417754363146813643 (by decide +kernel) mark
theorem ready14489246807687979211 : Closed 14489246807687979211 := by
  intro r x y z mark
  exact C24Far.donor1257 mark
theorem ready14498842108624134347 : Closed 14498842108624134347 := by
  intro r x y z mark
  exact C24Far.donor1264 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready14417754363146813643 h) ?_
  refine add (fun h => ready14489246807687979211 h) ?_
  refine add (fun h => ready14498842108624134347 h) ?_
  exact empty
end C24Bank.F060
