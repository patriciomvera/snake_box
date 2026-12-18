import SplitMore
import F141Start
namespace C24Bank.F141
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_1 : State × Nat := (⟨52,12294914325346255872,5910975857602699,6⟩,12285907057372038144)
theorem scan1_1 : (Fast.scan 11 v1_1.1 v1_1.2).all values.contains = true := by decide +kernel
end C24Bank.F141
