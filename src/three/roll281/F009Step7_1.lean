import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_1 : State × Nat := (⟨52,12259553758498783232,23643898396299467,6⟩,12250546490524565504)
theorem scan7_1 : (Fast.scan 11 v7_1.1 v7_1.2).all values.contains = true := by decide +kernel
end C24Bank.F009
