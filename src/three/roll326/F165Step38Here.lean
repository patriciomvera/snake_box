import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v38 : State × Nat := (⟨34,14483013933785677824,72063109363179659,6⟩,14481887759000928256)
theorem early38 : (extremalMasks literal6 12 24 0 v38.1 v38.2).all values.contains = true := by decide +kernel
end C24Bank.F165
