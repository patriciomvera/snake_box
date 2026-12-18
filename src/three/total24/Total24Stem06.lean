import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root024 : State × Nat := (⟨59,12897107792907739136,864691128522261707,6⟩,3527359972070400000)
def list024 : List Nat := []
theorem cover024 : (collect 15 root024.1 root024.2).all list024.contains = true := by
  decide +kernel
#print axioms cover024
def root025 : State × Nat := (⟨56,12897107792907739136,360287970256766155,6⟩,11599788525736697856)
def list025 : List Nat := []
theorem cover025 : (collect 15 root025.1 root025.2).all list025.contains = true := by
  decide +kernel
#print axioms cover025
def root026 : State × Nat := (⟨62,12897107792907739136,4899916394646226123,6⟩,2502799852936634368)
def list026 : List Nat := []
theorem cover026 : (collect 15 root026.1 root026.2).all list026.contains = true := by
  decide +kernel
#print axioms cover026
def root027 : State × Nat := (⟨50,12897107792907739136,289356276125680843,6⟩,12876560102427992064)
def list027 : List Nat := []
theorem cover027 : (collect 15 root027.1 root027.2).all list027.contains = true := by
  decide +kernel
#print axioms cover027
end C24
