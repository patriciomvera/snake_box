import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0_2 : State × Nat := (⟨46,6596421535831953408,74769549788299,6⟩,1984717650340614144)
theorem scan1_0_2 : (Fast.scan 10 v1_0_2.1 v1_0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F247
