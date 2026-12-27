import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root068 : State × Nat := (⟨56,2502799850671972352,4971973989690785995,6⟩,2358402088091000832)
def list068 : List Nat := []
theorem cover068 : (collect 15 root068.1 root068.2).all list068.contains = true := by
  decide +kernel
#print axioms cover068
def root069 : State × Nat := (⟨50,2502799850671972352,4901042295559700683,6⟩,2500266558701445120)
def list069 : List Nat := []
theorem cover069 : (collect 15 root069.1 root069.2).all list069.contains = true := by
  decide +kernel
#print axioms cover069
def root070 : State × Nat := (⟨42,2502799850671972352,4899920793699369163,6⟩,2502789937887453184)
def list070 : List Nat := []
theorem cover070 : (collect 15 root070.1 root070.2).all list070.contains = true := by
  decide +kernel
#print axioms cover070
def root071 : State × Nat := (⟨55,3110790198413500416,4665729215029592267,6⟩,3099531199345074176)
def list071 : List Nat := [4740933835274862795, 4740951290021953739, 4741072373739962571, 4741073456189161675, 4741089828487053515]
theorem cover071 : (collect 15 root071.1 root071.2).all list071.contains = true := by
  decide +kernel
#print axioms cover071
end C24
