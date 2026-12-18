import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_3 : State × Nat := (⟨44,58277913028460544,3458782106778387595,6⟩,58276744797356032)
theorem scan4_3 : (Fast.scan 11 v4_3.1 v4_3.2).all values.contains = true := by decide +kernel
end C24Bank.F087
