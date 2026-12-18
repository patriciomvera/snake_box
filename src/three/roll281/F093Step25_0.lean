import SplitMore
import F093Start
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_0 : State × Nat := (⟨37,18132102329589039104,1126398190470283,6⟩,18123059945962209280)
theorem scan25_0 : (Fast.scan 11 v25_0.1 v25_0.2).all values.contains = true := by decide +kernel
end C24Bank.F093
