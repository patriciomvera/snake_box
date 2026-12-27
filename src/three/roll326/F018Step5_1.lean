import SplitMore
import F018Start
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v5_1 : State × Nat := (⟨56,58418375634714624,3530822110744167627,6⟩,58135801146376192)
theorem scan5_1 : (Fast.scan 11 v5_1.1 v5_1.2).all values.contains = true := by decide +kernel
end C24Bank.F018
