import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_0_0 : State × Nat := (⟨54,15100353444998807552,18014399288624267,6⟩,10451512454767706112)
theorem scan2_0_0 : (Fast.scan 10 v2_0_0.1 v2_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F087
