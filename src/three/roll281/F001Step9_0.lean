import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_0 : State × Nat := (⟨62,1258482540794347520,14411518808290259147,6⟩,87546637678018560)
theorem scan9_0 : (Fast.scan 11 v9_0.1 v9_0.2).all values.contains = true := by decide +kernel
end C24Bank.F001
