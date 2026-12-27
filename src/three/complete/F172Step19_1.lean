import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_1 : State × Nat := (⟨56,11096974141822075904,91479367975215243,6⟩,9799936349610968064)
theorem scan19_1 : (Fast.scan 11 v19_1.1 v19_1.2).all values.contains = true := by decide +kernel
end C24Bank.F172
