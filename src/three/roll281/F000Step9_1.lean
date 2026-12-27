import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_1 : State × Nat := (⟨50,228292922210254848,13854198356382871755,6⟩,225759630239727616)
theorem scan9_1 : (Fast.scan 11 v9_1.1 v9_1.2).all values.contains = true := by decide +kernel
end C24Bank.F000
