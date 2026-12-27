import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_3 : State × Nat := (⟨37,5209850391532929024,2314850346796631179,6⟩,5209850322813452288)
theorem scan3_3 : (Fast.scan 11 v3_3.1 v3_3.2).all values.contains = true := by decide +kernel
end C24Bank.F090
