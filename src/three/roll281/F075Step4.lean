import SplitMore
import F075Start
namespace C24Bank.F075
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4 : State × Nat := (⟨51,5694009341909401600,47287796894847115,6⟩,5116422689699135488)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F075
