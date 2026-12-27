import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v35 : State × Nat := (⟨34,769846293611938816,5764678184104669323,6⟩,768720393705096192)
theorem early35 : (extremalMasks literal6 12 24 0 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F150
