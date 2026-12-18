import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22 : State × Nat := (⟨51,6971711259858441216,75153821113811083,6⟩,6935682462839477248)
theorem early22 : (extremalMasks literal6 12 24 0 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F278
