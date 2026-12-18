import Extra452
namespace C24Bank.F035
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨59,1693141477539192832,9799832792379441355,6⟩,1258535317404917760)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F035
