import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v36_0 : State × Nat := (⟨38,16787730767276146688,72063383939100811,6⟩,16769716300047187968)
theorem scan36_0 : (Fast.scan 11 v36_0.1 v36_0.2).all values.contains = true := by decide +kernel
end C24Bank.F145
