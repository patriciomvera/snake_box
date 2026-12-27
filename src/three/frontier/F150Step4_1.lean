import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_1 : State × Nat := (⟨37,145539416650417152,15033015693870149771,6⟩,145539347930940416)
theorem scan4_1 : (Fast.scan 11 v4_1.1 v4_1.2).all values.contains = true := by decide +kernel
end C24Bank.F150
