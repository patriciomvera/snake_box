import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_2 : State × Nat := (⟨37,1081197148726362112,63050532495872139,6⟩,1081161895634796544)
theorem scan6_2 : (Fast.scan 11 v6_2.1 v6_2.2).all values.contains = true := by decide +kernel
end C24Bank.F081
