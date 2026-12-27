import Extra452
namespace C24Bank.F175
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨55,16090621859342844928,45035996812714123,6⟩,6846983624164901888)
def values : List Nat := [14097707539116631179]
theorem ready14097707539116631179 : Closed 14097707539116631179 := by
  intro r x y z mark
  exact C24Far.donor1237 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready14097707539116631179 h) ?_
  exact empty
end C24Bank.F175
