import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_1 : State × Nat := (⟨44,13452850428163129344,1149007909142667,6⟩,12299893670464716800)
theorem scan29_1 : (Fast.scan 11 v29_1.1 v29_1.2).all values.contains = true := by decide +kernel
end C24Bank.F120
