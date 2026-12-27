import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_2 : State × Nat := (⟨62,12259553758498783232,4630826317196316875,6⟩,3036181721644007424)
theorem scan7_2 : (Fast.scan 11 v7_2.1 v7_2.2).all values.contains = true := by decide +kernel
end C24Bank.F009
