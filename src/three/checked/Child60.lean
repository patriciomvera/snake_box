import ExtraMasks
namespace C3Stem
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram SnakeForestSearch
set_option maxRecDepth 20000
set_option maxHeartbeats 400000000
def masks60 : List Nat := []
theorem covers60 :
    (extremalMasks literal6 12 25 5 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (excludeSite literal6 60 17293593269630140416)).all masks60.contains = true := by
  decide +kernel
#print axioms covers60
end C3Stem
