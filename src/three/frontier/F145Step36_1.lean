import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v36_1 : State × Nat := (⟨50,16787730767276146688,73189008968036491,6⟩,16767464568952717312)
theorem scan36_1 : (Fast.scan 11 v36_1.1 v36_1.2).all values.contains = true := by decide +kernel
end C24Bank.F145
