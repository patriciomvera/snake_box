import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v37_0 : State × Nat := (⟨38,9871327640480382976,72133735805395083,6⟩,9853313173251424256)
theorem scan37_0 : (Fast.scan 11 v37_0.1 v37_0.2).all values.contains = true := by decide +kernel
end C24Bank.F165
