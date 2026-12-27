import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_3 : State × Nat := (⟨47,33538626522447872,9799973527133114571,6⟩,33503442150359040)
theorem scan2_3 : (Fast.scan 11 v2_3.1 v2_3.2).all values.contains = true := by decide +kernel
end C24Bank.F009
