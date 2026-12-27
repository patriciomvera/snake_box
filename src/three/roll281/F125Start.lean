import Extra452
namespace C24Bank.F125
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨61,233975473820139520,16140901065569648779,6⟩,80817901580582912)
def values : List Nat := [16221441752780816523, 16221443814365118603]
theorem ready16221441752780816523 : Closed 16221441752780816523 := by
  intro r x y z mark
  have a : Bank [13946042141142982795] := add (fun t => C24Far.donor1142 t) empty
  have b := transport (images:=[(16221441752780816523,13946042141142982795,43,[(0, 1), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 16221441752780816523 (by decide +kernel) mark
theorem ready16221443814365118603 : Closed 16221443814365118603 := by
  intro r x y z mark
  have a : Bank [9339492783755379915] := add (fun t => C24Far.donor688 t) empty
  have b := transport (images:=[(16221443814365118603,9339492783755379915,37,[(1, 5), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 16221443814365118603 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready16221441752780816523 h) ?_
  refine add (fun h => ready16221443814365118603 h) ?_
  exact empty
end C24Bank.F125
