import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_2 : State × Nat := (⟨47,225808009508429824,13854339091254232267,6⟩,225764029043318784)
theorem scan22_2 : (Fast.scan 11 v22_2.1 v22_2.2).all values.contains = true := by decide +kernel
end C24Bank.F023
