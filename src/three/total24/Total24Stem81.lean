import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root324 : State × Nat := (⟨41,387113116543226880,11529252431611330699,6⟩,387103220938576896)
def list324 : List Nat := []
theorem cover324 : (collect 15 root324.1 root324.2).all list324.contains = true := by
  decide +kernel
#print axioms cover324
def root325 : State × Nat := (⟨37,387113116543226880,11529250370027028619,6⟩,387113047823750144)
def list325 : List Nat := []
theorem cover325 : (collect 15 root325.1 root325.2).all list325.contains = true := by
  decide +kernel
#print axioms cover325
def root326 : State × Nat := (⟨56,1185418069308347392,10160120761495355531,6⟩,32213990196384768)
def list326 : List Nat := []
theorem cover326 : (collect 15 root326.1 root326.2).all list326.contains = true := by
  decide +kernel
#print axioms cover326
def root327 : State × Nat := (⟨50,1185418069308347392,10089189067364270219,6⟩,1167122178642023424)
def list327 : List Nat := []
theorem cover327 : (collect 15 root327.1 root327.2).all list327.contains = true := by
  decide +kernel
#print axioms cover327
end C24
