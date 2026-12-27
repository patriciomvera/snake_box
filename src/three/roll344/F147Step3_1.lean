import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_1 : State × Nat := (⟨55,16366168388487087104,39406497013477515,6⟩,7133789152377570304)
theorem scan3_1 : (Fast.scan 11 v3_1.1 v3_1.2).all values.contains = true := by decide +kernel
end C24Bank.F147
