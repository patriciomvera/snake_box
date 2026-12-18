import SplitMore
import F158Start
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0 : State × Nat := (⟨59,14099468010234314752,576460753315602571,6⟩,4729720189396975616)
theorem scan0_0 : (Fast.scan 11 v0_0.1 v0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F158
