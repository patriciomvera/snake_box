import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨56,6524448621369233408,72057596813803659,6⟩,5227129354198192128)
theorem early0_0 : (extremalMasks literal6 11 24 0 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F247
