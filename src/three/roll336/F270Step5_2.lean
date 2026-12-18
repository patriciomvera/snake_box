import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_2 : State × Nat := (⟨56,183081210149343232,1229482700626493579,6⟩,38964922561859584)
theorem scan5_2 : (Fast.scan 11 v5_2.1 v5_2.2).all values.contains = true := by decide +kernel
end C24Bank.F270
