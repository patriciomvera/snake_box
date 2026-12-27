import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_2 : State × Nat := (⟨59,12948464861933740032,577599864670798027,6⟩,3580977637003108352)
theorem scan22_2 : (Fast.scan 11 v22_2.1 v22_2.2).all values.contains = true := by decide +kernel
end C24Bank.F054
