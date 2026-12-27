import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root028 : State × Nat := (⟨25,2305771764314275840,3791667403,5⟩,2161656576221642752)
def list028 : List Nat := []
theorem cover028 : (collect 15 root028.1 root028.2).all list028.contains = true := by
  decide +kernel
#print axioms cover028
def root029 : State × Nat := (⟨21,2305771764314275840,3760210123,5⟩,2296764565058486272)
def list029 : List Nat := []
theorem cover029 : (collect 15 root029.1 root029.2).all list029.contains = true := by
  decide +kernel
#print axioms cover029
def root030 : State × Nat := (⟨13,2305771764314275840,3758121163,5⟩,2305736579942187008)
def list030 : List Nat := []
theorem cover030 : (collect 15 root030.1 root030.2).all list030.contains = true := by
  decide +kernel
#print axioms cover030
def root031 : State × Nat := (⟨61,2305771764314275840,2305843012971806923,6⟩,999692688004743168)
def list031 : List Nat := []
theorem cover031 : (collect 15 root031.1 root031.2).all list031.contains = true := by
  decide +kernel
#print axioms cover031
end C24
