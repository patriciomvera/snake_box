import SplitMore
import F016Start
namespace C24Bank.F016
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_1 : State × Nat := (⟨41,10272162113294434304,1157462694056448203,6⟩,10128037029613928448)
theorem scan17_1 : (Fast.scan 11 v17_1.1 v17_1.2).all values.contains = true := by decide +kernel
end C24Bank.F016
