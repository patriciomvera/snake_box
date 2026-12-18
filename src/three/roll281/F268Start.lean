import Extra452
namespace C24Bank.F268
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨28,8286481975585280000,2634055819,5⟩,7133560470977380352)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F268
