import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_2 : State × Nat := (⟨59,16366168388487087104,579838452297937035,6⟩,6998672367329215488)
theorem scan3_2 : (Fast.scan 11 v3_2.1 v3_2.2).all values.contains = true := by decide +kernel
end C24Bank.F147
