import Extra452
namespace C24Bank.F333
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,1185983218318578688,9943947979415126155,6⟩,1185983218301801472)
def values : List Nat := [9971308656348664971, 11124230160955507851]
theorem ready9971308656348664971 : Closed 9971308656348664971 := by
  intro r x y z mark
  have a : Bank [676434191669579915] := add (fun t => kai166 t) empty
  have b := transport (images:=[(9971308656348664971,676434191669579915,36,[(0, 5), (1, 5), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9971308656348664971 (by decide +kernel) mark
theorem ready11124230160955507851 : Closed 11124230160955507851 := by
  intro r x y z mark
  have a : Bank [9450422376022167755] := add (fun t => C24Far.donor743 t) empty
  have b := transport (images:=[(11124230160955507851,9450422376022167755,45,[(0, 4), (1, 4), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 11124230160955507851 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9971308656348664971 h) ?_
  refine add (fun h => ready11124230160955507851 h) ?_
  exact empty
end C24Bank.F333
