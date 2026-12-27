import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16_1 : State × Nat := (⟨52,15042226388678483968,149463212868256971,6⟩,13871290416841629696)
theorem scan16_1 : (Fast.scan 11 v16_1.1 v16_1.2).all values.contains = true := by decide +kernel
end C24Bank.F017
