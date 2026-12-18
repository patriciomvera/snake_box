import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_2 : State × Nat := (⟨38,2308233502113666048,94857344361463947,6⟩,2308163116189619200)
theorem scan29_2 : (Fast.scan 11 v29_2.1 v29_2.2).all values.contains = true := by decide +kernel
end C24Bank.F278
