import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_3 : State × Nat := (⟨37,4830250530389364736,13510938675413131,6⟩,4830215346017275904)
theorem scan3_3 : (Fast.scan 11 v3_3.1 v3_3.2).all values.contains = true := by decide +kernel
end C24Bank.F270
