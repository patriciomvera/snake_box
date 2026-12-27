import Extra452
namespace C24Bank.F123
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,13775173378537160704,19140299494310027,6⟩,13484409710415183872)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F123
