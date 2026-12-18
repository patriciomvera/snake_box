import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root204 : State × Nat := (⟨50,4322188403621761024,1125903195472011,6⟩,4301640713142013952)
def list204 : List Nat := []
theorem cover204 : (collect 15 root204.1 root204.2).all list204.contains = true := by
  decide +kernel
#print axioms cover204
def root205 : State × Nat := (⟨42,4323309905482092544,4401334879371,6⟩,4323229623953395712)
def list205 : List Nat := []
theorem cover205 : (collect 15 root205.1 root205.2).all list205.contains = true := by
  decide +kernel
#print axioms cover205
def root206 : State × Nat := (⟨59,3673665659233898496,864691131743502475,6⟩,3527289875251335168)
def list206 : List Nat := []
theorem cover206 : (collect 15 root206.1 root206.2).all list206.contains = true := by
  decide +kernel
#print axioms cover206
def root207 : State × Nat := (⟨56,3673665659233898496,360287973478006923,6⟩,2376346392062857216)
def list207 : List Nat := []
theorem cover207 : (collect 15 root207.1 root207.2).all list207.contains = true := by
  decide +kernel
#print axioms cover207
end C24
