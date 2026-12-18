import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26_1 : State × Nat := (⟨56,8139975350524313600,648530441170633867,6⟩,6986772370940755968)
theorem scan26_1 : (Fast.scan 11 v26_1.1 v26_1.2).all values.contains = true := by decide +kernel
end C24Bank.F088
