import SplitMore
import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_2 : State × Nat := (⟨62,1801195965530509312,4611760788019905675,6⟩,630260062414180352)
theorem scan8_2 : (Fast.scan 11 v8_2.1 v8_2.2).all values.contains = true := by decide +kernel
end C24Bank.F241
