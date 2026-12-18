import Extra452
namespace C24Bank.F309
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨42,233953208378332160,13835132824220369035,6⟩,233943295593811968)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F309
