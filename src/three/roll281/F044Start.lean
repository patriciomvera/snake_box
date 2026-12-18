import Extra452
namespace C24Bank.F044
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨21,12677561706298482688,1345339595,5⟩,12668554507043741696)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F044
