import SplitMore
import F150Start
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v35_0 : State × Nat := (⟨50,768720393705096192,5765804084011511947,6⟩,766187118914438144)
theorem scan35_0 : (Fast.scan 11 v35_0.1 v35_0.2).all values.contains = true := by decide +kernel
end C24Bank.F150
