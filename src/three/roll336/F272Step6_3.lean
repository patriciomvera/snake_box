import SplitMore
import F272Start
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_3 : State × Nat := (⟨28,211388119833903104,1152944596968309899,6⟩,211388119832854528)
theorem scan6_3 : (Fast.scan 11 v6_3.1 v6_3.2).all values.contains = true := by decide +kernel
end C24Bank.F272
