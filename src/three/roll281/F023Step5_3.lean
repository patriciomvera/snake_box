import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_3 : State × Nat := (⟨31,1238546179620347904,9803210491093599435,6⟩,1238546179083476992)
theorem scan5_3 : (Fast.scan 11 v5_3.1 v5_3.2).all values.contains = true := by decide +kernel
end C24Bank.F023
