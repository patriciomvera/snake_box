import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_3 : State × Nat := (⟨26,160734529686077440,14123288434185367755,6⟩,160734529669038080)
theorem scan8_3 : (Fast.scan 11 v8_3.1 v8_3.2).all values.contains = true := by decide +kernel
end C24Bank.F000
