import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18 : State × Nat := (⟨40,9293840235300388864,360289070473060491,6⟩,9293820444091088896)
theorem early18 : (extremalMasks literal6 12 24 0 v18.1 v18.2).all values.contains = true := by decide +kernel
end C24Bank.F166
