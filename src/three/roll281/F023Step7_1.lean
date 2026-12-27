import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_1 : State × Nat := (⟨61,15564645992573706240,2316820533372798155,6⟩,5188317266203123712)
theorem scan7_1 : (Fast.scan 11 v7_1.1 v7_1.2).all values.contains = true := by decide +kernel
end C24Bank.F023
