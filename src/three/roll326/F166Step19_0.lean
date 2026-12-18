import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_0 : State × Nat := (⟨55,16637208661327872,14159317229224632459,6⟩,5378209592901632)
theorem scan19_0 : (Fast.scan 11 v19_0.1 v19_0.2).all values.contains = true := by decide +kernel
end C24Bank.F166
