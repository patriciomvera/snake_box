import SplitMore
import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_2 : State × Nat := (⟨37,134841168273866752,2305878332870279307,6⟩,134841099554390016)
theorem scan5_2 : (Fast.scan 11 v5_2.1 v5_2.2).all values.contains = true := by decide +kernel
end C24Bank.F109
