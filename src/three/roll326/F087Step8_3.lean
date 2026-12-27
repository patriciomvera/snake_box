import SplitMore
import F087Start
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_3 : State × Nat := (⟨28,9289844610047148032,1369094287223997579,6⟩,9289844610046099456)
theorem scan8_3 : (Fast.scan 11 v8_3.1 v8_3.2).all values.contains = true := by decide +kernel
end C24Bank.F087
