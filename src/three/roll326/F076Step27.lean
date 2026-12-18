import SplitMore
import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27 : State × Nat := (⟨40,5611208419756474368,2305881492926025867,6⟩,5539146427672035328)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F076
