import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_2 : State × Nat := (⟨59,15001595293413146624,579838452678566027,6⟩,5778214460465348608)
theorem scan8_2 : (Fast.scan 11 v8_2.1 v8_2.2).all values.contains = true := by decide +kernel
end C24Bank.F164
