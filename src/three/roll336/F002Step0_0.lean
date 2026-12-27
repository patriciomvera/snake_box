import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨55,10307208082190761984,58546795695861963,6⟩,1081584245522300928)
theorem scan0_0 : (Fast.scan 11 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F002
