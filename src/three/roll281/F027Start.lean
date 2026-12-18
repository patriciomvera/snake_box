import Extra452
namespace C24Bank.F027
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,12897107792907739136,289356276125680843,6⟩,12876560102427992064)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F027
