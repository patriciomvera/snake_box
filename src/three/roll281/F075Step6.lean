import SplitMore
import F075Start
namespace C24Bank.F075
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨48,14790999114221092864,9851624992329867,6⟩,14717815620276322304)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F075
