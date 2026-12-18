import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23 : State × Nat := (⟨60,3108252510661386240,5783747821517948107,6⟩,730334314955284480)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F023
