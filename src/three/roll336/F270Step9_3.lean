import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_3 : State × Nat := (⟨21,218564237352505344,31525199746990219,6⟩,218564237352505344)
theorem scan9_3 : (Fast.scan 11 v9_3.1 v9_3.2).all values.contains = true := by decide +kernel
end C24Bank.F270
