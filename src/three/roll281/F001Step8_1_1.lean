import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1_1 : State × Nat := (⟨54,50528280194056192,5494391546096677067,6⟩,9995883547721728)
theorem scan8_1_1 : (Fast.scan 10 v8_1_1.1 v8_1_1.2).all values.contains = true := by decide +kernel
end C24Bank.F001
