import SplitMore
import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_0 : State × Nat := (⟨62,32973752428134400,14555633995980263563,6⟩,14959353918652416)
theorem scan5_0 : (Fast.scan 11 v5_0.1 v5_0.2).all values.contains = true := by decide +kernel
end C24Bank.F077
