import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4 : State × Nat := (⟨60,4746542717307191296,3458764514592343179,6⟩,58277913028460544)
theorem early4 : (extremalMasks literal6 12 24 0 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F087
