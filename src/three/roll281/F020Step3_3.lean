import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_3 : State × Nat := (⟨37,15636226412758695936,35322465379531,6⟩,15627219144784478208)
theorem scan3_3 : (Fast.scan 11 v3_3.1 v3_3.2).all values.contains = true := by decide +kernel
end C24Bank.F020
