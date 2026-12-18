import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3 : State × Nat := (⟨60,630257055932874752,5764607524762329227,6⟩,625735864119459840)
theorem early3 : (extremalMasks literal6 12 24 0 v3.1 v3.2).all values.contains = true := by decide +kernel
end C24Bank.F164
