import SplitMore
import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_0 : State × Nat := (⟨38,5606714372136370176,2305878675427479691,6⟩,5588699956447019008)
theorem scan29_0 : (Fast.scan 11 v29_0.1 v29_0.2).all values.contains = true := by decide +kernel
end C24Bank.F076
