import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_0_1 : State × Nat := (⟨57,1260744236482961408,9367638959884092619,6⟩,1188123692491612160)
theorem scan19_0_1 : (Fast.scan 10 v19_0_1.1 v19_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F018
