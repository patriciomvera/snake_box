import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1_0 : State × Nat := (⟨60,50528280194056192,6629298652194042059,6⟩,46024680566685696)
theorem scan8_1_0 : (Fast.scan 10 v8_1_0.1 v8_1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F001
