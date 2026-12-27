import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_1 : State × Nat := (⟨59,225808009508429824,14430659106069300427,6⟩,81684025339551744)
theorem scan22_1 : (Fast.scan 11 v22_1.1 v22_1.2).all values.contains = true := by decide +kernel
end C24Bank.F023
