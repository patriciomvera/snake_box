import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_3 : State × Nat := (⟨25,15024211975673487360,146085513013773515,6⟩,15024211975136616448)
theorem scan8_3 : (Fast.scan 11 v8_3.1 v8_3.2).all values.contains = true := by decide +kernel
end C24Bank.F023
