import SplitMore
import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_1 : State × Nat := (⟨56,11241054300111110144,81909219303932043,6⟩,9799901319824146432)
theorem scan9_1 : (Fast.scan 11 v9_1.1 v9_1.2).all values.contains = true := by decide +kernel
end C24Bank.F118
