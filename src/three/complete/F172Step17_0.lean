import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_0 : State × Nat := (⟨59,1658273764963517440,9853875985230897291,6⟩,1225919404508709888)
theorem scan17_0 : (Fast.scan 11 v17_0.1 v17_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
