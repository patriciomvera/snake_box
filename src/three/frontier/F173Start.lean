import Extra452
namespace C24Bank.F173
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,16127213743749989376,4503600167428235,6⟩,14955996296937473024)
def values : List Nat := [14095239976332600459, 14095239976466817163]
theorem ready14095239976332600459 : Closed 14095239976332600459 := by
  intro r x y z mark
  have a : Bank [14025690574358623371] := add (fun t => C24Far.donor1199 t) empty
  have b := transport (images:=[(14095239976332600459,14025690574358623371,48,[(0, 4), (1, 4)])]) a (by decide +kernel)
  exact b 14095239976332600459 (by decide +kernel) mark
theorem ready14095239976466817163 : Closed 14095239976466817163 := by
  intro r x y z mark
  have a : Bank [14025698270940017803] := add (fun t => C24Far.donor1202 t) empty
  have b := transport (images:=[(14095239976466817163,14025698270940017803,48,[(0, 4), (1, 4)])]) a (by decide +kernel)
  exact b 14095239976466817163 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready14095239976332600459 h) ?_
  refine add (fun h => ready14095239976466817163 h) ?_
  exact empty
end C24Bank.F173
