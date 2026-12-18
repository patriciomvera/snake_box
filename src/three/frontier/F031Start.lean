import Extra452
namespace C24Bank.F031
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨61,2305771764314275840,2305843012971806923,6⟩,999692688004743168)
def values : List Nat := []
theorem haveAll : Bank values := by
  unfold values
  exact empty
end C24Bank.F031
