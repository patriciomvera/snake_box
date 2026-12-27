import Extra452
namespace C24Bank.F149
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨61,10299538232695849984,3458764514089021579,6⟩,923043808510477312)
def values : List Nat := [13279716104189817995]
theorem ready13279716104189817995 : Closed 13279716104189817995 := by
  intro r x y z mark
  exact C24Far.donor1076 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready13279716104189817995 h) ?_
  exact empty
end C24Bank.F149
