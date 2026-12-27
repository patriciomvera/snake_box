import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_2 : State × Nat := (⟨44,157392014322704384,14987997154423882955,6⟩,157355661719511040)
theorem scan9_2 : (Fast.scan 11 v9_2.1 v9_2.2).all values.contains = true := by decide +kernel
end C24Bank.F018
