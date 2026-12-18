import SplitMore
import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_2 : State × Nat := (⟨37,977014298742095872,2305878332642738315,6⟩,977014230022619136)
theorem scan6_2 : (Fast.scan 11 v6_2.1 v6_2.2).all values.contains = true := by decide +kernel
end C24Bank.F118
