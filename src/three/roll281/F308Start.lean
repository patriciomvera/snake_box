import Extra452
namespace C24Bank.F308
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨44,233953208378332160,13835146018359902347,6⟩,233916855775134720)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F308
