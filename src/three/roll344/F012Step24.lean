import SplitMore
import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v24 : State × Nat := (⟨40,16755833885656612864,76843768423141579,6⟩,16755827288586846208)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
end C24Bank.F012
