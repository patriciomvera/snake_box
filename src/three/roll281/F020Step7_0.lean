import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_0 : State × Nat := (⟨44,5250925672042332160,2305895786426156235,6⟩,5250924503811227648)
theorem scan7_0 : (Fast.scan 11 v7_0.1 v7_0.2).all values.contains = true := by decide +kernel
end C24Bank.F020
