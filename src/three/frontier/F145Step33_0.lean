import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v33_0 : State × Nat := (⟨59,16212466575681520640,648530441254514827,6⟩,6986842738878841856)
theorem scan33_0 : (Fast.scan 11 v33_0.1 v33_0.2).all values.contains = true := by decide +kernel
end C24Bank.F145
