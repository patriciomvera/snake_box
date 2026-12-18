import Extra452
namespace C24Bank.F280
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨61,6124189005739463680,2449958199604838539,6⟩,4962225117505786880)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F280
