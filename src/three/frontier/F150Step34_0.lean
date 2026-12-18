import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v34_0 : State × Nat := (⟨37,769846156172985344,5764678373083230347,6⟩,760838956918244352)
theorem scan34_0 : (Fast.scan 11 v34_0.1 v34_0.2).all values.contains = true := by decide +kernel
end C24Bank.F150
