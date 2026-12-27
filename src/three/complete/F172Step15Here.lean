import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15 : State × Nat := (⟨46,832919039314494464,4611756388789559435,6⟩,832896774204032000)
theorem early15 : (extremalMasks literal6 12 24 0 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F172
