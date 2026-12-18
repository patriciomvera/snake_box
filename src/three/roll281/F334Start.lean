import Extra452
namespace C24Bank.F334
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,1256917111506473984,9803210491026243723,6⟩,1238621220840150016)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F334
