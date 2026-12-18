import Extra452
namespace C24Bank.F086
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,10299503048323760128,1157425104502706315,6⟩,10272199906863349760)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F086
