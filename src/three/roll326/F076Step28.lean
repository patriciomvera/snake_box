import SplitMore
import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v28 : State × Nat := (⟨43,5611208419756474368,2305889189507420299,6⟩,5034743269406539776)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
end C24Bank.F076
