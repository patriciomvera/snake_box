import SplitMore
import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22 : State × Nat := (⟨54,5549858969461456896,2368893404802240651,6⟩,937046776245125120)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F076
