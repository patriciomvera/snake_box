import SplitMore
import F052Start
namespace C24Bank.F052
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨20,11015733443630727168,1731215563,5⟩,11011229844003356672)
theorem early0 : (extremalMasks literal6 12 24 0 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F052
