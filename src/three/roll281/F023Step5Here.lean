import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5 : State × Nat := (⟨63,8156215946897268736,9803210488946115787,6⟩,1238546179620347904)
theorem early5 : (extremalMasks literal6 12 24 0 v5.1 v5.2).all values.contains = true := by decide +kernel
end C24Bank.F023
