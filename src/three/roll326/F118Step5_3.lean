import SplitMore
import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_3 : State × Nat := (⟨41,327950732072321024,2449960397930807435,6⟩,327940836467671040)
theorem scan5_3 : (Fast.scan 11 v5_3.1 v5_3.2).all values.contains = true := by decide +kernel
end C24Bank.F118
