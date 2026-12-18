import SplitMore
import F184Start
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_1 : State × Nat := (⟨56,288335329269908480,11640397662406090891,6⟩,103853589791744)
theorem scan17_1 : (Fast.scan 11 v17_1.1 v17_1.2).all values.contains = true := by decide +kernel
end C24Bank.F184
