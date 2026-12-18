import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root252 : State × Nat := (⟨37,6867285005652202496,9007339380179083,6⟩,6867249752560636928)
def list252 : List Nat := [678139621865197707, 6425593715513136267, 6425627748850504843, 6425627748854695051]
theorem cover252 : (collect 15 root252.1 root252.2).all list252.contains = true := by
  decide +kernel
#print axioms cover252
def root253 : State × Nat := (⟨62,923043808358437888,8070450534932316299,6⟩,616728664953066496)
def list253 : List Nat := []
theorem cover253 : (collect 15 root253.1 root253.2).all list253.contains = true := by
  decide +kernel
#print axioms cover253
def root254 : State × Nat := (⟨56,923043808358437888,3530822110542856331,6⟩,634530857701610496)
def list254 : List Nat := []
theorem cover254 : (collect 15 root254.1 root254.2).all list254.contains = true := by
  decide +kernel
#print axioms cover254
def root255 : State × Nat := (⟨52,923043808358437888,3463268116132298891,6⟩,904747866151719936)
def list255 : List Nat := []
theorem cover255 : (collect 15 root255.1 root255.2).all list255.contains = true := by
  decide +kernel
#print axioms cover255
end C24
