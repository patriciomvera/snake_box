import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_1 : State × Nat := (⟨49,14577372800831455232,9570149563679883,6⟩,14430724337965203456)
theorem scan5_1 : (Fast.scan 11 v5_1.1 v5_1.2).all values.contains = true := by decide +kernel
end C24Bank.F090
