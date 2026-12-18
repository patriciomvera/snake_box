import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v31 : State × Nat := (⟨54,16755728605176398848,94857067436748939,6⟩,12108013514847945728)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
end C24Bank.F145
