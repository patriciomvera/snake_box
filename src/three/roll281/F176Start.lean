import Extra452
namespace C24Bank.F176
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨49,16090621859342844928,9570149747171467,6⟩,15943973396476593152)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F176
