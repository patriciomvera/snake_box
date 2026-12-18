import SplitMore
import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27 : State × Nat := (⟨34,9844955028616381440,1226386490976678027,6⟩,9844950355691963392)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F151
