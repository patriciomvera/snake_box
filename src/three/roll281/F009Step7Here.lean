import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7 : State × Nat := (⟨54,16911772173572505600,19140298768928971,6⟩,12259553758498783232)
theorem early7 : (extremalMasks literal6 12 24 0 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F009
