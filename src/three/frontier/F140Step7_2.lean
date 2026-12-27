import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_2 : State × Nat := (⟨38,12331505797306515456,19140574703825035,6⟩,12331435359842861056)
theorem scan7_2 : (Fast.scan 11 v7_2.1 v7_2.2).all values.contains = true := by decide +kernel
end C24Bank.F140
