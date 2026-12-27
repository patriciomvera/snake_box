import SplitMore
import F074Start
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2 : State × Nat := (⟨58,4753311310886993920,864691129428267147,6⟩,68437400468324352)
theorem early2 : (extremalMasks literal6 12 24 0 v2.1 v2.2).all values.contains = true := by decide +kernel
end C24Bank.F074
