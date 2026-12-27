import SplitMore
import F093Start
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_2 : State × Nat := (⟨52,18132102329589039104,5629860378887307,6⟩,16970173625726402560)
theorem scan25_2 : (Fast.scan 11 v25_2.1 v25_2.2).all values.contains = true := by decide +kernel
end C24Bank.F093
