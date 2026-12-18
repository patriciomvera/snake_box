import SplitMore
import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_2 : State × Nat := (⟨55,6949379079185629184,614741349589110923,6⟩,6922357481421406208)
theorem scan2_2 : (Fast.scan 11 v2_2.1 v2_2.2).all values.contains = true := by decide +kernel
end C24Bank.F077
