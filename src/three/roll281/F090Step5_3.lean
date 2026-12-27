import SplitMore
import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_3 : State × Nat := (⟨37,14577372800831455232,9007337049212043,6⟩,14577337547739889664)
theorem scan5_3 : (Fast.scan 11 v5_3.1 v5_3.2).all values.contains = true := by decide +kernel
end C24Bank.F090
