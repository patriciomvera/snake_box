import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_0 : State × Nat := (⟨59,11718976940575555584,865817028635971723,6⟩,2351480919417683968)
theorem scan4_0 : (Fast.scan 11 v4_0.1 v4_0.2).all values.contains = true := by decide +kernel
end C24Bank.F081
