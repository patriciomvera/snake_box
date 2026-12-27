import SplitMore
import F074Start
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_3 : State × Nat := (⟨26,9293222309764792320,504403159171518603,6⟩,9293222309764530176)
theorem scan6_3 : (Fast.scan 11 v6_3.1 v6_3.2).all values.contains = true := by decide +kernel
end C24Bank.F074
