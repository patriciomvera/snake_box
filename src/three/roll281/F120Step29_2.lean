import SplitMore
import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_2 : State × Nat := (⟨56,13452850428163129344,73189009761026187,6⟩,12155813735463649280)
theorem scan29_2 : (Fast.scan 11 v29_2.1 v29_2.2).all values.contains = true := by decide +kernel
end C24Bank.F120
