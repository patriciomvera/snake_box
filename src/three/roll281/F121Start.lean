import Extra452
namespace C24Bank.F121
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨55,13775173378537160704,54043196606431371,6⟩,4540542342613958656)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F121
