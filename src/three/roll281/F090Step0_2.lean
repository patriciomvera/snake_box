import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_2 : State × Nat := (⟨49,14577372800835649536,9570150099502219,6⟩,14430724337969397760)
theorem scan0_2 : (Fast.scan 11 v0_2.1 v0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F090
