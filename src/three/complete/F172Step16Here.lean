import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16 : State × Nat := (⟨51,2234734517266940928,56294995886383243,6⟩,1657710815010096128)
theorem early16 : (extremalMasks literal6 12 24 0 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F172
