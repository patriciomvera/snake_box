import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15_1 : State × Nat := (⟨59,228341301477638144,14429533206166684811,6⟩,81965517495074816)
theorem scan15_1 : (Fast.scan 11 v15_1.1 v15_1.2).all values.contains = true := by decide +kernel
end C24Bank.F092
