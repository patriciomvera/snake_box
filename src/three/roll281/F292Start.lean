import Extra452
namespace C24Bank.F292
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨49,8174446139046892544,579275504352264331,6⟩,8165157464815440896)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F292
