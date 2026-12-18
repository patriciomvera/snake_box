import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_0 : State × Nat := (⟨62,1373662964534484992,13874464552089044171,6⟩,220741459927638016)
theorem scan3_0 : (Fast.scan 11 v3_0.1 v3_0.2).all values.contains = true := by decide +kernel
end C24Bank.F023
