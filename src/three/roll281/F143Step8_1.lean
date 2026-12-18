import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_1 : State × Nat := (⟨55,314492709603902464,11709359031482101899,6⟩,294226511280735232)
theorem scan8_1 : (Fast.scan 11 v8_1.1 v8_1.2).all values.contains = true := by decide +kernel
end C24Bank.F143
