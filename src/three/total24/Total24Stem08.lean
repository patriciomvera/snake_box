import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root032 : State × Nat := (⟨25,4035154021226651648,3389014219,5⟩,3891038833134018560)
def list032 : List Nat := [80692268418482379, 116158115484025035, 260273303543103691]
theorem cover032 : (collect 15 root032.1 root032.2).all list032.contains = true := by
  decide +kernel
#print axioms cover032
def root033 : State × Nat := (⟨59,4035154021226651648,576460755658883275,6⟩,3600547861092376576)
def list033 : List Nat := []
theorem cover033 : (collect 15 root033.1 root033.2).all list033.contains = true := by
  decide +kernel
#print axioms cover033
def root034 : State × Nat := (⟨61,1693141477539192832,11529215049289711819,6⟩,387062401229660160)
def list034 : List Nat := []
theorem cover034 : (collect 15 root034.1 root034.2).all list034.contains = true := by
  decide +kernel
#print axioms cover034
def root035 : State × Nat := (⟨59,1693141477539192832,9799832792379441355,6⟩,1258535317404917760)
def list035 : List Nat := []
theorem cover035 : (collect 15 root035.1 root035.2).all list035.contains = true := by
  decide +kernel
#print axioms cover035
end C24
