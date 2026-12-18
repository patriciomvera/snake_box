import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v15 : State × Nat := (⟨34,15131833545239035904,4415998174347,6⟩,15130707370454286336)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F166
