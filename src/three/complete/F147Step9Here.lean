import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9 : State × Nat := (⟨63,3387638429704520704,9277415232656945291,6⟩,505334668187403264)
theorem early9 : (extremalMasks literal6 12 24 0 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F147
