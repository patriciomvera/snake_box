import SplitMore
import F164Start
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_1 : State × Nat := (⟨42,630234790822412288,4611760786946171019,6⟩,630224878037893120)
theorem scan5_1 : (Fast.scan 11 v5_1.1 v5_1.2).all values.contains = true := by decide +kernel
end C24Bank.F164
