import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_1 : State × Nat := (⟨56,10235713300667301888,1238489898065883339,6⟩,9803366636911329280)
theorem scan6_1 : (Fast.scan 11 v6_1.1 v6_1.2).all values.contains = true := by decide +kernel
end C24Bank.F002
