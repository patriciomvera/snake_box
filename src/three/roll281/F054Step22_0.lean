import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_0 : State × Nat := (⟨41,12948464861933740032,1141311390630091,6⟩,12804314489485795328)
theorem scan22_0 : (Fast.scan 11 v22_0.1 v22_0.2).all values.contains = true := by decide +kernel
end C24Bank.F054
