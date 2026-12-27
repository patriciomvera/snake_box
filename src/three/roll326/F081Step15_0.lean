import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15_0 : State × Nat := (⟨37,12622234057917333504,18014879819550859,6⟩,12613191674290503680)
theorem scan15_0 : (Fast.scan 11 v15_0.1 v15_0.2).all values.contains = true := by decide +kernel
end C24Bank.F081
