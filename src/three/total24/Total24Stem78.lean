import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root312 : State × Nat := (⟨52,310554259071702016,12686640152450203787,6⟩,292258316864984064)
def list312 : List Nat := []
theorem cover312 : (collect 15 root312.1 root312.2).all list312.contains = true := by
  decide +kernel
#print axioms cover312
def root313 : State × Nat := (⟨44,310554259071702016,12682154145008877707,6⟩,310482722096415744)
def list313 : List Nat := []
theorem cover313 : (collect 15 root313.1 root313.2).all list313.contains = true := by
  decide +kernel
#print axioms cover313
def root314 : State × Nat := (⟨28,310554259071702016,12682136553091268747,6⟩,310554259053872128)
def list314 : List Nat := []
theorem cover314 : (collect 15 root314.1 root314.2).all list314.contains = true := by
  decide +kernel
#print axioms cover314
def root315 : State × Nat := (⟨56,314510302143321088,11745387830329770123,6⟩,25997351486493696)
def list315 : List Nat := []
theorem cover315 : (collect 15 root315.1 root315.2).all list315.contains = true := by
  decide +kernel
#print axioms cover315
end C24
