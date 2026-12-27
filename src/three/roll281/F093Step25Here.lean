import SplitMore
import F093Start
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25 : State × Nat := (⟨36,18136623658841407488,1126260751516811,6⟩,18132102329589039104)
theorem early25 : (extremalMasks literal6 12 24 0 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F093
