import SplitMore
import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v33_1 : State × Nat := (⟨56,5834202710321398784,648530441673941131,6⟩,4680999730737841152)
theorem scan33_1 : (Fast.scan 11 v33_1.1 v33_1.2).all values.contains = true := by decide +kernel
end C24Bank.F167
