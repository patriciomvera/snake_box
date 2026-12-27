import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v27_1 : State × Nat := (⟨44,13520416311043162112,1143853948387467,6⟩,12367458522552598528)
theorem scan27_1 : (Fast.scan 11 v27_1.1 v27_1.2).all values.contains = true := by decide +kernel
end C24Bank.F120
