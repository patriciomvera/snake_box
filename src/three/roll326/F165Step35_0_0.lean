import SplitMore
import F165Start
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v35_0_0 : State × Nat := (⟨63,4680999730737841152,9871902478411276427,6⟩,33284915291489280)
theorem scan35_0_0 : (Fast.scan 10 v35_0_0.1 v35_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F165
