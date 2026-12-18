import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_1 : State × Nat := (⟨41,5906190759187709952,576471750238302411,6⟩,5906189659676082176)
theorem scan6_1 : (Fast.scan 11 v6_1.1 v6_1.2).all values.contains = true := by decide +kernel
end C24Bank.F000
