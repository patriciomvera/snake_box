import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7_2 : State × Nat := (⟨44,16972425442449424384,4521260605555851,6⟩,16972389158565707776)
theorem scan7_2 : (Fast.scan 11 v7_2.1 v7_2.2).all values.contains = true := by decide +kernel
end C24Bank.F092
