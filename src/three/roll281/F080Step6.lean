import SplitMore
import F080Start
namespace C24Bank.F080
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨63,5570125167813984256,11538222245594845323,6⟩,381978397083172864)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F080
