import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨63,4680829032628224000,9943947977552842955,6⟩,32973477546033152)
theorem early6 : (extremalMasks literal6 12 24 0 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F008
