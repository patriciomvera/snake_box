import SplitMore
import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_1 : State × Nat := (⟨52,16906565159233781760,5910974863560843,6⟩,16897557891259564032)
theorem scan6_1 : (Fast.scan 11 v6_1.1 v6_1.2).all values.contains = true := by decide +kernel
end C24Bank.F078
