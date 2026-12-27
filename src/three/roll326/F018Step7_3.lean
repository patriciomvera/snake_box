import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_3 : State × Nat := (⟨37,4705587695874736128,2314850348793087179,6⟩,4705587627155259392)
theorem scan7_3 : (Fast.scan 11 v7_3.1 v7_3.2).all values.contains = true := by decide +kernel
end C24Bank.F018
