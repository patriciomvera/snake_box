import SplitMore
import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_3 : State × Nat := (⟨38,12259413018862944256,19140573646868619,6⟩,12259412950143467520)
theorem scan7_3 : (Fast.scan 11 v7_3.1 v7_3.2).all values.contains = true := by decide +kernel
end C24Bank.F078
