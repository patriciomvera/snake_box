import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_1 : State × Nat := (⟨62,2308233502113666048,4706543087910944907,6⟩,2308163133369488384)
theorem scan29_1 : (Fast.scan 11 v29_1.1 v29_1.2).all values.contains = true := by decide +kernel
end C24Bank.F278
