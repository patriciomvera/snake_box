import SplitMore
import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_0 : State × Nat := (⟨49,6386244390625480704,1970327639064715,6⟩,6377237191370739712)
theorem scan3_0 : (Fast.scan 11 v3_0.1 v3_0.2).all values.contains = true := by decide +kernel
end C24Bank.F241
