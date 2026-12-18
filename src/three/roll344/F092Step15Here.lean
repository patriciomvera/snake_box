import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15 : State × Nat := (⟨63,3110645062994755584,13853072453863261323,6⟩,228341301477638144)
theorem early15 : (extremalMasks literal6 12 24 0 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F092
