import Extra452
namespace C24Bank.F037
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨47,1693141477539192832,9223512777564373195,6⟩,1693097497074081792)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F037
