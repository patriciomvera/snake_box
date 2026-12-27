import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14_3 : State × Nat := (⟨42,183270395019789312,4899920794243604619,6⟩,183260482235269120)
theorem scan14_3 : (Fast.scan 11 v14_3.1 v14_3.2).all values.contains = true := by decide +kernel
end C24Bank.F172
