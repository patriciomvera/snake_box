import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root316 : State × Nat := (⟨49,314510302143321088,11673893186245263499,6⟩,311977027352925184)
def list316 : List Nat := []
theorem cover316 : (collect 15 root316.1 root316.2).all list316.contains = true := by
  decide +kernel
#print axioms cover316
def root317 : State × Nat := (⟨41,314510302143321088,11673332435315097739,6⟩,314500406538671104)
def list317 : List Nat := []
theorem cover317 : (collect 15 root317.1 root317.2).all list317.contains = true := by
  decide +kernel
#print axioms cover317
def root318 : State × Nat := (⟨25,314510302143321088,11673330236325396619,6⟩,314510302126543872)
def list318 : List Nat := []
theorem cover318 : (collect 15 root318.1 root318.2).all list318.contains = true := by
  decide +kernel
#print axioms cover318
def root319 : State × Nat := (⟨52,382066358169637888,11542725847098097803,6⟩,363770415962919936)
def list319 : List Nat := []
theorem cover319 : (collect 15 root319.1 root319.2).all list319.contains = true := by
  decide +kernel
#print axioms cover319
end C24
