import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_3 : State × Nat := (⟨38,12252670762019717120,22518273368179851,6⟩,12252670744839847936)
theorem scan8_3 : (Fast.scan 11 v8_3.1 v8_3.2).all values.contains = true := by decide +kernel
end C24Bank.F090
