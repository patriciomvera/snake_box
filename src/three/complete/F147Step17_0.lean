import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v17_0 : State × Nat := (⟨37,12622198873545245696,18014879819542667,6⟩,12613191674290504704)
theorem scan17_0 : (Fast.scan 11 v17_0.1 v17_0.2).all values.contains = true := by decide +kernel
end C24Bank.F147
