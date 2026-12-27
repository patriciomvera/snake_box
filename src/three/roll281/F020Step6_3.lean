import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_3 : State × Nat := (⟨37,5209990854140231680,2314850346561717451,6⟩,5209990785420754944)
theorem scan6_3 : (Fast.scan 11 v6_3.1 v6_3.2).all values.contains = true := by decide +kernel
end C24Bank.F020
