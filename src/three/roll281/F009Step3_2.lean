import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v3_2 : State × Nat := (⟨55,6949519541791621120,614741349622632651,6⟩,6922497944027398144)
theorem scan3_2 : (Fast.scan 11 v3_2.1 v3_2.2).all values.contains = true := by decide +kernel
end C24Bank.F009
