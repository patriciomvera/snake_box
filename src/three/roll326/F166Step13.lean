import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v13 : State × Nat := (⟨40,15131833545239035904,5498329932939,6⟩,15059756159991808000)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
end C24Bank.F166
