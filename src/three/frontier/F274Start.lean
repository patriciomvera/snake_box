import Extra452
namespace C24Bank.F274
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨62,3673665659472973824,4899916396927942795,6⟩,2502659387612467200)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F274
