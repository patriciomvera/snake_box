import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0 : State × Nat := (⟨62,10235713300667301888,5778118322455343307,6⟩,724110887660814336)
theorem scan6_0 : (Fast.scan 11 v6_0.1 v6_0.2).all values.contains = true := by decide +kernel
end C24Bank.F002
