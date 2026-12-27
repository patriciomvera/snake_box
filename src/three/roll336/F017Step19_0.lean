import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19_0 : State × Nat := (⟨44,15059333690095050752,144136079031682251,6⟩,13906412116768727040)
theorem scan19_0 : (Fast.scan 11 v19_0.1 v19_0.2).all values.contains = true := by decide +kernel
end C24Bank.F017
