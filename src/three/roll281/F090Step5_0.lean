import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_0 : State × Nat := (⟨55,14577372800831455232,45035996629222539,6⟩,5333734565653512192)
theorem scan5_0 : (Fast.scan 11 v5_0.1 v5_0.2).all values.contains = true := by decide +kernel
end C24Bank.F090
