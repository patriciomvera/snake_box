import SplitMore
import F011Start
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨63,5570265632571916288,11538222245594812619,6⟩,381978122205265920)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F011
