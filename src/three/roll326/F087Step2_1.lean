import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_1 : State × Nat := (⟨52,15118367843508289536,4503600402318475,6⟩,13947150396695773184)
theorem scan2_1 : (Fast.scan 11 v2_1.1 v2_1.2).all values.contains = true := by decide +kernel
end C24Bank.F087
