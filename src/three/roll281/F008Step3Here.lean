import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3 : State × Nat := (⟨51,6987237188671111168,578712552570114251,6⟩,6949519541791883264)
theorem early3 : (extremalMasks literal6 12 24 0 v3.1 v3.2).all values.contains = true := by decide +kernel
end C24Bank.F008
