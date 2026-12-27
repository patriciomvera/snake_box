import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root096 : State × Nat := (⟨62,12896967328153993216,4899916394646258827,6⟩,2502659388182888448)
def list096 : List Nat := []
theorem cover096 : (collect 15 root096.1 root096.2).all list096.contains = true := by
  decide +kernel
#print axioms cover096
def root097 : State × Nat := (⟨50,12896967328153993216,289356276125713547,6⟩,12876419637674246144)
def list097 : List Nat := []
theorem cover097 : (collect 15 root097.1 root097.2).all list097.contains = true := by
  decide +kernel
#print axioms cover097
def root098 : State × Nat := (⟨25,10376081834068148224,1912651915,5⟩,10231966645858074624)
def list098 : List Nat := []
theorem cover098 : (collect 15 root098.1 root098.2).all list098.contains = true := by
  decide +kernel
#print axioms cover098
def root099 : State × Nat := (⟨21,10376081834068148224,1881194635,5⟩,10367074634813407232)
def list099 : List Nat := []
theorem cover099 : (collect 15 root099.1 root099.2).all list099.contains = true := by
  decide +kernel
#print axioms cover099
end C24
