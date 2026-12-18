import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_0 : State × Nat := (⟨57,15675688297395388416,144115188721042571,6⟩,15026604802077360128)
theorem scan0_0_0 : (Fast.scan 10 v0_0_0.1 v0_0_0.2).all values.contains = true := by decide +kernel
end C24Bank.F092
