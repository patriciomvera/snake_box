import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_0 : State × Nat := (⟨41,13452850428163129344,1133614746353803,6⟩,13308700055715184640)
theorem scan29_0 : (Fast.scan 11 v29_0.1 v29_0.2).all values.contains = true := by decide +kernel
end C24Bank.F120
