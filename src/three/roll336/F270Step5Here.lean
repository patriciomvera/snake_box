import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5 : State × Nat := (⟨60,7172685424014397440,1157425106588565643,6⟩,183081210149343232)
theorem early5 : (extremalMasks literal6 12 24 0 v5.1 v5.2).all values.contains = true := by decide +kernel
end C24Bank.F270
