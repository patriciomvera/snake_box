import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_1 : State × Nat := (⟨55,98827626978738176,11565243843859203275,6⟩,78561428655570944)
theorem scan6_1 : (Fast.scan 11 v6_1.1 v6_1.2).all values.contains = true := by decide +kernel
end C24Bank.F017
