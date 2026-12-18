import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_3 : State × Nat := (⟨37,93906075493859328,2314850347752898763,6⟩,93906006774382592)
theorem scan5_3 : (Fast.scan 11 v5_3.1 v5_3.2).all values.contains = true := by decide +kernel
end C24Bank.F050
