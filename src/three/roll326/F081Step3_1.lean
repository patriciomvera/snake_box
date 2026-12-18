import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_1 : State × Nat := (⟨56,16906565159399456768,73464969195475083,6⟩,16762448871811973120)
theorem scan3_1 : (Fast.scan 11 v3_1.1 v3_1.2).all values.contains = true := by decide +kernel
end C24Bank.F081
