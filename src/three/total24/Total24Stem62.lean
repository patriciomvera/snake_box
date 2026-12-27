import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root248 : State × Nat := (⟨52,6903876890059346944,4503602314903691,6⟩,5732659443246830592)
def list248 : List Nat := []
theorem cover248 : (collect 15 root248.1 root248.2).all list248.contains = true := by
  decide +kernel
#print axioms cover248
def root249 : State × Nat := (⟨52,6867285005652202496,13510801568596107,6⟩,5696067558839686144)
def list249 : List Nat := []
theorem cover249 : (collect 15 root249.1 root249.2).all list249.contains = true := by
  decide +kernel
#print axioms cover249
def root250 : State × Nat := (⟨55,6867285005652202496,45035998960189579,6⟩,6847018807329035264)
def list250 : List Nat := []
theorem cover250 : (collect 15 root250.1 root250.2).all list250.contains = true := by
  decide +kernel
#print axioms cover250
def root251 : State × Nat := (⟨49,6867285005652202496,9570151894646923,6⟩,6720636542785950720)
def list251 : List Nat := []
theorem cover251 : (collect 15 root251.1 root251.2).all list251.contains = true := by
  decide +kernel
#print axioms cover251
end C24
