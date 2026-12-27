import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_1 : State × Nat := (⟨55,14577372800835649536,45035997165044875,6⟩,5333734565657706496)
theorem scan0_1 : (Fast.scan 11 v0_1.1 v0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F090
