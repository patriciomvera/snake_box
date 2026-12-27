import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0 : State × Nat := (⟨44,4746522513776836608,2305895788657525963,6⟩,4746521345545732096)
theorem scan8_0 : (Fast.scan 11 v8_0.1 v8_0.2).all values.contains = true := by decide +kernel
end C24Bank.F018
