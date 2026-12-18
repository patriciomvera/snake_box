import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_0 : State × Nat := (⟨56,49275111816036352,5836665118917697675,6⟩,48992537327697920)
theorem scan3_0 : (Fast.scan 11 v3_0.1 v3_0.2).all values.contains = true := by decide +kernel
end C24Bank.F166
