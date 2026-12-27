import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0 : State × Nat := (⟨50,15130844826583433216,1125900678885579,6⟩,15110297136103686144)
theorem early6_0 : (extremalMasks literal6 11 24 0 v6_0.1 v6_0.2).all values.contains = true := by decide +kernel
end C24Bank.F001
