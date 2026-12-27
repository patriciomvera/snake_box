import SplitMore
import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_2 : State × Nat := (⟨49,93765612883410944,2315413160267399307,6⟩,91232338093015040)
theorem scan4_2 : (Fast.scan 11 v4_2.1 v4_2.2).all values.contains = true := by decide +kernel
end C24Bank.F109
