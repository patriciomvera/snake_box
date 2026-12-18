import SplitMore
import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨56,11281305359035138048,72057595706261643,6⟩,9839870903788240896)
theorem scan0_0 : (Fast.scan 11 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F118
