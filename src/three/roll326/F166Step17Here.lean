import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17 : State × Nat := (⟨48,9293840235300388864,360569445938143371,6⟩,9288773685719597056)
theorem early17 : (extremalMasks literal6 12 24 0 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F166
