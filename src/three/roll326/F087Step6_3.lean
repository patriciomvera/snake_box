import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_3 : State × Nat := (⟨37,4705447233268482048,2314850346679190667,6⟩,4705447164549005312)
theorem scan6_3 : (Fast.scan 11 v6_3.1 v6_3.2).all values.contains = true := by decide +kernel
end C24Bank.F087
