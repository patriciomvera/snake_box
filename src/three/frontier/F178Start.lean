import Extra452
namespace C24Bank.F178
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨62,923043809566393344,8070450532784840843,6⟩,616728665087280128)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F178
