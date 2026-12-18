import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_1 : State × Nat := (⟨60,5227129354198192128,1224979101420650635,6⟩,615425743584759808)
theorem scan0_0_1 : (Fast.scan 10 v0_0_1.1 v0_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F247
