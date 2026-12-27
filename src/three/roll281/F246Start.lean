import Extra452
namespace C24Bank.F246
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨41,6124189005536039936,144117389817053323,6⟩,6124143925559301120)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F246
