import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8 : State × Nat := (⟨58,233922421744467968,14123288434118258891,6⟩,160734529686077440)
theorem early8 : (extremalMasks literal6 12 24 0 v8.1 v8.2).all values.contains = true := by decide +kernel
end C24Bank.F000
