import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_3 : State × Nat := (⟨37,6002659572928479232,9007339581490379,6⟩,6002624319836913664)
theorem scan3_3 : (Fast.scan 11 v3_3.1 v3_3.2).all values.contains = true := by decide +kernel
end C24Bank.F018
