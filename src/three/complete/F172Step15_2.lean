import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15_2 : State × Nat := (⟨38,832896774204032000,4611756663667466379,6⟩,832896688304686080)
theorem scan15_2 : (Fast.scan 11 v15_2.1 v15_2.2).all values.contains = true := by decide +kernel
end C24Bank.F172
