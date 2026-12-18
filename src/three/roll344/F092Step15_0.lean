import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15_0 : State × Nat := (⟨61,228341301477638144,16158915463076955275,6⟩,75183729238081536)
theorem scan15_0 : (Fast.scan 11 v15_0.1 v15_0.2).all values.contains = true := by decide +kernel
end C24Bank.F092
