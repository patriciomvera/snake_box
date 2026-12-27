import SplitMore
import F093Start
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_1 : State × Nat := (⟨44,18132102329589039104,1143852937561227,6⟩,16979144541098475520)
theorem scan25_1 : (Fast.scan 11 v25_1.1 v25_1.2).all values.contains = true := by decide +kernel
end C24Bank.F093
