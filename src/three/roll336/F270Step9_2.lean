import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_2 : State × Nat := (⟨37,218564237352505344,31525337183846539,6⟩,218529052980416512)
theorem scan9_2 : (Fast.scan 11 v9_2.1 v9_2.2).all values.contains = true := by decide +kernel
end C24Bank.F270
