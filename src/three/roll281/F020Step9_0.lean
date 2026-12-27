import SplitMore
import F020Start
namespace C24Bank.F020
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_0 : State × Nat := (⟨50,5796609034449592320,723953640217265355,6⟩,5778313143783530496)
theorem scan9_0 : (Fast.scan 11 v9_0.1 v9_0.2).all values.contains = true := by decide +kernel
end C24Bank.F020
