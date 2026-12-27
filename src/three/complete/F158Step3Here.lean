import SplitMore
import F158Start
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3 : State × Nat := (⟨51,14673395470701691904,3377700531380363,6⟩,14060342971425883136)
theorem early3 : (extremalMasks literal6 12 24 0 v3.1 v3.2).all values.contains = true := by decide +kernel
end C24Bank.F158
