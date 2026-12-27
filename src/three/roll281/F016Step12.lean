import SplitMore
import F016Start
namespace C24Bank.F016
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v12 : State × Nat := (⟨57,10124284533867282432,1302384717508661451,6⟩,9547821582507048960)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
end C24Bank.F016
