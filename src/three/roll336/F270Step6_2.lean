import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_2 : State × Nat := (⟨44,7172667419511492608,4521262887239819,6⟩,7172560766883594240)
theorem scan6_2 : (Fast.scan 11 v6_2.1 v6_2.2).all values.contains = true := by decide +kernel
end C24Bank.F270
