import SplitMore
import F000Start
namespace C24Bank.F000
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_2 : State × Nat := (⟨50,1221464183327162368,865817031180579019,6⟩,1203168292660838400)
theorem scan3_2 : (Fast.scan 11 v3_2.1 v3_2.2).all values.contains = true := by decide +kernel
end C24Bank.F000
