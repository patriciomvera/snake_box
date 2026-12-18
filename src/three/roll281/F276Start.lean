import Extra452
namespace C24Bank.F276
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨42,3673665659472973824,288234776547065995,6⟩,3673585377944276992)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F276
