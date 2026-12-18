import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v38_1 : State × Nat := (⟨50,14481887759000928256,73189009270022283,6⟩,14461621560677498880)
theorem scan38_1 : (Fast.scan 11 v38_1.1 v38_1.2).all values.contains = true := by decide +kernel
end C24Bank.F165
