import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_0 : State × Nat := (⟨41,9293820444091088896,360291269496316043,6⟩,9293811647998066688)
theorem scan18_0 : (Fast.scan 11 v18_0.1 v18_0.2).all values.contains = true := by decide +kernel
end C24Bank.F166
