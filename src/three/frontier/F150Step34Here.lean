import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v34 : State × Nat := (⟨36,769846293611938816,5764678235644276875,6⟩,769846156172985344)
theorem early34 : (extremalMasks literal6 12 24 0 v34.1 v34.2).all values.contains = true := by decide +kernel
end C24Bank.F150
