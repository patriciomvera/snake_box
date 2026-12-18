import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1 : State × Nat := (⟨62,1221464183310385152,5476377147587195083,6⟩,50528280194056192)
theorem early8_1 : (extremalMasks literal6 11 24 0 v8_1.1 v8_1.2).all values.contains = true := by decide +kernel
end C24Bank.F001
