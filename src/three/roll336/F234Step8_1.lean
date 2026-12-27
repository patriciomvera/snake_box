import SplitMore
import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1 : State × Nat := (⟨59,225319825570792448,597852853491499147,6⟩,81195841401914368)
theorem scan8_1 : (Fast.scan 11 v8_1.1 v8_1.2).all values.contains = true := by decide +kernel
end C24Bank.F234
