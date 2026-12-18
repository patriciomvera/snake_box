import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v35_1 : State × Nat := (⟨62,12177170648755601408,4683819479052890251,6⟩,2935784213391343616)
theorem scan35_1 : (Fast.scan 11 v35_1.1 v35_1.2).all values.contains = true := by decide +kernel
end C24Bank.F145
