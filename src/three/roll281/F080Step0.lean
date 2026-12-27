import SplitMore
import F080Start
namespace C24Bank.F080
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,5694009341938761728,63050395054821515,6⟩,1081197148726624256)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F080
