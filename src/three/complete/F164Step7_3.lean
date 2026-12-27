import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_3 : State × Nat := (⟨38,10964962394706542592,18014674046197899,6⟩,10964891940063019008)
theorem scan7_3 : (Fast.scan 11 v7_3.1 v7_3.2).all values.contains = true := by decide +kernel
end C24Bank.F164
