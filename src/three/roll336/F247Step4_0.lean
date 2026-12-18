import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_0 : State × Nat := (⟨49,6521352379462325248,1970327528964235,6⟩,6377237191386469376)
theorem scan4_0 : (Fast.scan 11 v4_0.1 v4_0.2).all values.contains = true := by decide +kernel
end C24Bank.F247
