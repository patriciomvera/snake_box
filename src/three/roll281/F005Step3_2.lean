import SplitMore
import F005Start
namespace C24Bank.F005
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_2 : State × Nat := (⟨47,105596220558540800,9799973527619653835,6⟩,105561036186451968)
theorem scan3_2 : (Fast.scan 11 v3_2.1 v3_2.2).all values.contains = true := by decide +kernel
end C24Bank.F005
