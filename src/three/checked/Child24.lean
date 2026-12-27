import ExtraMasks
namespace C3Stem
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram SnakeForestSearch
set_option maxRecDepth 20000
set_option maxHeartbeats 400000000
def masks24 : List Nat := []
theorem covers24 :
    (extremalMasks literal6 12 25 5 ⟨24,17293593269630140416,285266059,5⟩
      (excludeSite literal6 24 17293593269630140416)).all masks24.contains = true := by
  decide +kernel
#print axioms covers24
end C3Stem
