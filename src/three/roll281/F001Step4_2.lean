import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_2 : State × Nat := (⟨52,14476977356173213696,76842669229240523,6⟩,14449955689688465408)
theorem scan4_2 : (Fast.scan 11 v4_2.1 v4_2.2).all values.contains = true := by decide +kernel
end C24Bank.F001
