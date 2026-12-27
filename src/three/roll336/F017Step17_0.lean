import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_0 : State × Nat := (⟨50,15010701191286890496,148055837984703691,6⟩,14992686775597539328)
theorem scan17_0 : (Fast.scan 11 v17_0.1 v17_0.2).all values.contains = true := by decide +kernel
end C24Bank.F017
