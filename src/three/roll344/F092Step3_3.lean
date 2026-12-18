import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_3 : State × Nat := (⟨44,9992127975501332480,1152939097133991051,6⟩,9992091622898139136)
theorem scan3_3 : (Fast.scan 11 v3_3.1 v3_3.2).all values.contains = true := by decide +kernel
end C24Bank.F092
