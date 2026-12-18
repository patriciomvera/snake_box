import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_1 : State × Nat := (⟨44,9293820444091088896,360306662659104907,6⟩,9293750006627434496)
theorem scan18_1 : (Fast.scan 11 v18_1.1 v18_1.2).all values.contains = true := by decide +kernel
end C24Bank.F166
