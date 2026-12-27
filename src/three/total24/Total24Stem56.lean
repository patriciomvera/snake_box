import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root224 : State × Nat := (⟨42,2502659387390432256,4899920795846869131,6⟩,2502649474605912064)
def list224 : List Nat := []
theorem cover224 : (collect 15 root224.1 root224.2).all list224.contains = true := by
  decide +kernel
#print axioms cover224
def root225 : State × Nat := (⟨55,3110649460254053376,4665729217177092235,6⟩,3099390461185627136)
def list225 : List Nat := []
theorem cover225 : (collect 15 root225.1 root225.2).all list225.contains = true := by
  decide +kernel
#print axioms cover225
def root226 : State × Nat := (⟨52,3110649460254053376,4634204019785498763,6⟩,3101360717302076416)
def list226 : List Nat := []
theorem cover226 : (collect 15 root226.1 root226.2).all list226.contains = true := by
  decide +kernel
#print axioms cover226
def root227 : State × Nat := (⟨50,3110649460254053376,4630826320064970891,6⟩,3108116168283526144)
def list227 : List Nat := []
theorem cover227 : (collect 15 root227.1 root227.2).all list227.contains = true := by
  decide +kernel
#print axioms cover227
end C24
