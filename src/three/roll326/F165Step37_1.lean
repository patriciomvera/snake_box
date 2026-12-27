import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v37_1 : State × Nat := (⟨62,9871327640480382976,4683819479354876043,6⟩,629941204042383360)
theorem scan37_1 : (Fast.scan 11 v37_1.1 v37_1.2).all values.contains = true := by decide +kernel
end C24Bank.F165
