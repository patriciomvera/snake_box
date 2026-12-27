import SplitMore
import F158Start
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_1 : State × Nat := (⟨56,9413186707886441472,361413870907334795,6⟩,9269070420298957824)
theorem scan5_1 : (Fast.scan 11 v5_1.1 v5_1.2).all values.contains = true := by decide +kernel
end C24Bank.F158
