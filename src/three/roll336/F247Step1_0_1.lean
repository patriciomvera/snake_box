import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0_1 : State × Nat := (⟨40,6596421535831953408,5500317238411,6⟩,6524344150584725504)
theorem scan1_0_1 : (Fast.scan 10 v1_0_1.1 v1_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F247
