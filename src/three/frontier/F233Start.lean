import Extra452
namespace C24Bank.F233
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,5692408590216987648,72057597007528075,6⟩,5259780451501081600)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F233
