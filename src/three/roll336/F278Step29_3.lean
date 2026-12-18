import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_3 : State × Nat := (⟨22,2308233502113666048,94857069487751307,6⟩,2308233502113403904)
theorem scan29_3 : (Fast.scan 11 v29_3.1 v29_3.2).all values.contains = true := by decide +kernel
end C24Bank.F278
