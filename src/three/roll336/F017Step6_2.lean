import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_2 : State × Nat := (⟨47,98827626978738176,11529355784328594635,6⟩,98818830885715968)
theorem scan6_2 : (Fast.scan 11 v6_2.1 v6_2.2).all values.contains = true := by decide +kernel
end C24Bank.F017
