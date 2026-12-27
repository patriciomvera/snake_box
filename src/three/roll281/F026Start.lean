import Extra452
namespace C24Bank.F026
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨62,12897107792907739136,4899916394646226123,6⟩,2502799852936634368)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F026
