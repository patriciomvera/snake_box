import Extra452
namespace C24Bank.F043
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,12610007711856467968,72057595396899019,6⟩,12177379573140561920)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F043
