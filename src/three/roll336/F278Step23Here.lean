import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23 : State × Nat := (⟨53,6971711259858441216,81909220554866827,6⟩,4629839316184732672)
theorem early23 : (extremalMasks literal6 12 24 0 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F278
