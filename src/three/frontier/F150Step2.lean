import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2 : State × Nat := (⟨43,10985718996534272,15564449108553937035,6⟩,10979121926767616)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
end C24Bank.F150
