import SplitMore
import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_0 : State × Nat := (⟨62,634738665331884032,8070450532902290571,6⟩,616724266822402048)
theorem scan2_0 : (Fast.scan 11 v2_0.1 v2_0.2).all values.contains = true := by decide +kernel
end C24Bank.F089
