import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_2 : State × Nat := (⟨37,1369515485841854464,63050534575440011,6⟩,1369480232750288896)
theorem scan7_2 : (Fast.scan 11 v7_2.1 v7_2.2).all values.contains = true := by decide +kernel
end C24Bank.F270
