import SplitMore
import F050Start
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_1 : State × Nat := (⟨47,10520141634112323584,175923705962699,6⟩,1296760801164525568)
theorem scan2_1 : (Fast.scan 11 v2_1.1 v2_1.2).all values.contains = true := by decide +kernel
end C24Bank.F050
