import SplitMore
import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_1 : State × Nat := (⟨55,5796468569695846400,758856537329419403,6⟩,5769446971931623424)
theorem scan7_1 : (Fast.scan 11 v7_1.1 v7_1.2).all values.contains = true := by decide +kernel
end C24Bank.F089
