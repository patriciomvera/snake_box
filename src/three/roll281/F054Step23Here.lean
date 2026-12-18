import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23 : State × Nat := (⟨40,13525068550748774400,1131415785980107,6⟩,13452991165501546496)
theorem early23 : (extremalMasks literal6 12 24 0 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F054
