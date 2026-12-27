import SplitMore
import F141Start
namespace C24Bank.F141
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_2 : State × Nat := (⟨56,12294914325346255872,73464970268160139,6⟩,12150798037758772224)
theorem scan1_2 : (Fast.scan 11 v1_2.1 v1_2.2).all values.contains = true := by decide +kernel
end C24Bank.F141
