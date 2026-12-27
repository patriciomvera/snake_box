import SplitMore
import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_1 : State × Nat := (⟨55,4837006118808978432,39406499697819787,6⟩,4827998919554237440)
theorem scan2_1 : (Fast.scan 11 v2_1.1 v2_1.2).all values.contains = true := by decide +kernel
end C24Bank.F234
