import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_0 : State × Nat := (⟨55,2314988953095115776,127508166781993099,6⟩,2305981753840374784)
theorem scan25_0 : (Fast.scan 11 v25_0.1 v25_0.2).all values.contains = true := by decide +kernel
end C24Bank.F278
