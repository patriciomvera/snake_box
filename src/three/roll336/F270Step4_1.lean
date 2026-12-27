import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_1 : State × Nat := (⟨56,7100064880023048192,76842670996357259,6⟩,6955948592435564544)
theorem scan4_1 : (Fast.scan 11 v4_1.1 v4_1.2).all values.contains = true := by decide +kernel
end C24Bank.F270
