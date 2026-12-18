import SplitMore
import F272Start
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_2 : State × Nat := (⟨49,5835838765640192000,144693533540910219,6⟩,5824298291595055104)
theorem scan1_2 : (Fast.scan 11 v1_2.1 v1_2.2).all values.contains = true := by decide +kernel
end C24Bank.F272
