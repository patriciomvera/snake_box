import Extra452
namespace C24Bank.F124
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨38,13775173378537160704,18014674465374347,6⟩,13775173292637814784)
def values : List Nat := [9611594544841801867, 9613564869561335947, 10476285621757329547, 10478255946476863627]
theorem ready9611594544841801867 : Closed 9611594544841801867 := by
  intro r x y z mark
  exact C24Far.donor810 mark
theorem ready9613564869561335947 : Closed 9613564869561335947 := by
  intro r x y z mark
  have a : Bank [5272672209817871499] := add (fun t => kai403 t) empty
  have b := transport (images:=[(9613564869561335947,5272672209817871499,53,[(0, 1), (1, 2), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9613564869561335947 (by decide +kernel) mark
theorem ready10476285621757329547 : Closed 10476285621757329547 := by
  intro r x y z mark
  have a : Bank [6423271563164165259] := add (fun t => C24Far.donor539 t) empty
  have b := transport (images:=[(10476285621757329547,6423271563164165259,53,[(0, 1), (1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10476285621757329547 (by decide +kernel) mark
theorem ready10478255946476863627 : Closed 10478255946476863627 := by
  intro r x y z mark
  have a : Bank [5270701885098337419] := add (fun t => kai395 t) empty
  have b := transport (images:=[(10478255946476863627,5270701885098337419,53,[(0, 1), (1, 2), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10478255946476863627 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9611594544841801867 h) ?_
  refine add (fun h => ready9613564869561335947 h) ?_
  refine add (fun h => ready10476285621757329547 h) ?_
  refine add (fun h => ready10478255946476863627 h) ?_
  exact empty
end C24Bank.F124
