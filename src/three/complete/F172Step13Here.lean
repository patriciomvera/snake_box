import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v13 : State × Nat := (⟨60,832919039314494464,5764607524652228747,6⟩,760843853090522112)
theorem early13 : (extremalMasks literal6 12 24 0 v13.1 v13.2).all values.contains = true := by decide +kernel
end C24Bank.F172
