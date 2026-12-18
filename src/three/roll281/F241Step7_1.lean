import SplitMore
import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_1 : State × Nat := (⟨44,6412880059812548608,23092546012299,6⟩,5259923302114131968)
theorem scan7_1 : (Fast.scan 11 v7_1.1 v7_1.2).all values.contains = true := by decide +kernel
end C24Bank.F241
