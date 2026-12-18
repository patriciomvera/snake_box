import Extra452
namespace C24Bank.F232
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨26,5692408590216987648,3036709003,5⟩,5404178214065012736)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F232
