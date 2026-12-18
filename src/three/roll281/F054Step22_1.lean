import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_1 : State × Nat := (⟨47,12948464861933740032,1279849855729867,6⟩,3725057640706875392)
theorem scan22_1 : (Fast.scan 11 v22_1.1 v22_1.2).all values.contains = true := by decide +kernel
end C24Bank.F054
