import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_0 : State × Nat := (⟨50,15042226388678483968,146085513147729099,6⟩,15024211972989132800)
theorem scan16_0 : (Fast.scan 11 v16_0.1 v16_0.2).all values.contains = true := by decide +kernel
end C24Bank.F017
