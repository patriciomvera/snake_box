import SplitMore
import F005Start
namespace C24Bank.F005
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_2 : State × Nat := (⟨50,68577863074578432,865817029335077067,6⟩,50281972408254464)
theorem scan2_2 : (Fast.scan 11 v2_2.1 v2_2.2).all values.contains = true := by decide +kernel
end C24Bank.F005
