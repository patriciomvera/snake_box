import Extra452
namespace C24Bank.F332
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨41,1185983218318578688,9943950178404827275,6⟩,1185946934434862080)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F332
