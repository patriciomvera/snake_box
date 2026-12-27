import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18_1 : State × Nat := (⟨59,10592570983556580352,597852851077685387,6⟩,1225074962398708736)
theorem scan18_1 : (Fast.scan 11 v18_1.1 v18_1.2).all values.contains = true := by decide +kernel
end C24Bank.F172
