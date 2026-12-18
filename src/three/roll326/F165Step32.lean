import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v32 : State × Nat := (⟨54,14449903189086176256,94857067738734731,6⟩,9802188098757723136)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
end C24Bank.F165
