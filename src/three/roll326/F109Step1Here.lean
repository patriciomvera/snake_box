import SplitMore
import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1 : State × Nat := (⟨53,10511189822754783232,9007201102381195,6⟩,10470094338716073984)
theorem early1 : (extremalMasks literal6 12 24 0 v1.1 v1.2).all values.contains = true := by decide +kernel
end C24Bank.F109
