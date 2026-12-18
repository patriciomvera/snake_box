import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_2 : State × Nat := (⟨47,1258482540794347520,9799973527351226571,6⟩,1258482540794347520)
theorem scan9_2 : (Fast.scan 11 v9_2.1 v9_2.2).all values.contains = true := by decide +kernel
end C24Bank.F001
