import SplitMore
import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0 : State × Nat := (⟨49,1081285109488813056,63613347694674059,6⟩,936888446436246528)
theorem scan6_0 : (Fast.scan 11 v6_0.1 v6_0.2).all values.contains = true := by decide +kernel
end C24Bank.F234
