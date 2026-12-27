import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_0 : State × Nat := (⟨52,15081916421707399168,13510799655978187,6⟩,13910698974894882816)
theorem scan3_0 : (Fast.scan 11 v3_0.1 v3_0.2).all values.contains = true := by decide +kernel
end C24Bank.F017
