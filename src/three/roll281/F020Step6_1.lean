import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_1 : State × Nat := (⟨55,5209990854140231680,2350879006141727947,6⟩,5189724655817064448)
theorem scan6_1 : (Fast.scan 11 v6_1.1 v6_1.2).all values.contains = true := by decide +kernel
end C24Bank.F020
