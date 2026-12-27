import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨56,5980656283673427968,72057596940415179,6⟩,4683337016502386688)
theorem early0_0 : (extremalMasks literal6 11 24 0 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F000
