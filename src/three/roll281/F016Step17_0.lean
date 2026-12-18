import SplitMore
import F016Start
namespace C24Bank.F016
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_0 : State × Nat := (⟨47,10272162113294434304,1157601232521547979,6⟩,1048781280346636288)
theorem scan17_0 : (Fast.scan 11 v17_0.1 v17_0.2).all values.contains = true := by decide +kernel
end C24Bank.F016
