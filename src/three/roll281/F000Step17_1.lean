import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_1 : State × Nat := (⟨41,1693073307849719808,9223523772143792331,6⟩,1548957020262236160)
theorem scan17_1 : (Fast.scan 11 v17_1.1 v17_1.2).all values.contains = true := by decide +kernel
end C24Bank.F000
