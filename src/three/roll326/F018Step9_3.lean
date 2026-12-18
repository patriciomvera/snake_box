import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_3 : State × Nat := (⟨28,157392014322704384,14987979562506273995,6⟩,157392014321655808)
theorem scan9_3 : (Fast.scan 11 v9_3.1 v9_3.2).all values.contains = true := by decide +kernel
end C24Bank.F018
