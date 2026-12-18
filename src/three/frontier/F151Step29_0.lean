import SplitMore
import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_0 : State × Nat := (⟨59,9290433948513731584,1801451945844584587,6⟩,64810111711052800)
theorem scan29_0 : (Fast.scan 11 v29_0.1 v29_0.2).all values.contains = true := by decide +kernel
end C24Bank.F151
