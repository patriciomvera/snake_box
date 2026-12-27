import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v28_0 : State × Nat := (⟨41,12948464862083678208,1141311327748235,6⟩,12804314489635733504)
theorem scan28_0 : (Fast.scan 11 v28_0.1 v28_0.2).all values.contains = true := by decide +kernel
end C24Bank.F120
