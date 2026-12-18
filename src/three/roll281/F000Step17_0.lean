import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_0 : State × Nat := (⟨42,1693073307849719808,9223525971167047883,6⟩,1404841815006511104)
theorem scan17_0 : (Fast.scan 11 v17_0.1 v17_0.2).all values.contains = true := by decide +kernel
end C24Bank.F000
