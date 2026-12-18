import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_0 : State × Nat := (⟨61,225808009508429824,16160041362979570891,6⟩,72650437268873216)
theorem scan22_0 : (Fast.scan 11 v22_0.1 v22_0.2).all values.contains = true := by decide +kernel
end C24Bank.F023
