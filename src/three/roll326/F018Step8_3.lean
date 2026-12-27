import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_3 : State × Nat := (⟨37,4746522513776836608,2305878333910435019,6⟩,4746522445057359872)
theorem scan8_3 : (Fast.scan 11 v8_3.1 v8_3.2).all values.contains = true := by decide +kernel
end C24Bank.F018
