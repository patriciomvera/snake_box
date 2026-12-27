import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v35_0 : State × Nat := (⟨38,12177170648755601408,72133735503409291,6⟩,12159156181526642688)
theorem scan35_0 : (Fast.scan 11 v35_0.1 v35_0.2).all values.contains = true := by decide +kernel
end C24Bank.F145
