import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5 : State × Nat := (⟨60,4746683179913445376,3458764516706239691,6⟩,58418375634714624)
theorem early5 : (extremalMasks literal6 12 24 0 v5.1 v5.2).all values.contains = true := by decide +kernel
end C24Bank.F018
