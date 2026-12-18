import SplitMore
import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_2 : State × Nat := (⟨42,67872251493744640,1008810714896322699,6⟩,67871134802247680)
theorem scan4_2 : (Fast.scan 11 v4_2.1 v4_2.2).all values.contains = true := by decide +kernel
end C24Bank.F077
