import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_1 : State × Nat := (⟨44,13486920788932034560,18032334364525707,6⟩,12333963000441470976)
theorem scan17_1 : (Fast.scan 11 v17_1.1 v17_1.2).all values.contains = true := by decide +kernel
end C24Bank.F092
