import SplitMore
import F005Start
namespace C24Bank.F005
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_3 : State × Nat := (⟨26,9293362772371046400,504403159171485899,6⟩,9293362772370784256)
theorem scan6_3 : (Fast.scan 11 v6_3.1 v6_3.2).all values.contains = true := by decide +kernel
end C24Bank.F005
