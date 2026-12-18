import SplitMore
import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29_1 : State × Nat := (⟨52,5606714372136370176,2310382000176943243,6⟩,5588418498650177536)
theorem scan29_1 : (Fast.scan 11 v29_1.1 v29_1.2).all values.contains = true := by decide +kernel
end C24Bank.F076
