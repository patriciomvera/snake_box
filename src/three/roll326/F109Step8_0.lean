import SplitMore
import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0 : State × Nat := (⟨42,9294348209670324224,216178280980594827,6⟩,9294339396397432832)
theorem scan8_0 : (Fast.scan 11 v8_0.1 v8_0.2).all values.contains = true := by decide +kernel
end C24Bank.F109
