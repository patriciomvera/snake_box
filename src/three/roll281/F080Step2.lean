import SplitMore
import F080Start
namespace C24Bank.F080
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2 : State × Nat := (⟨63,5694009341938761728,9268408033400115339,6⟩,505862571207950336)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
end C24Bank.F080
