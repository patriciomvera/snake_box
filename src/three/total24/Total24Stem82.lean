import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root328 : State × Nat := (⟨42,1185418069308347392,10088067565503938699,6⟩,1185346583872671744)
def list328 : List Nat := []
theorem cover328 : (collect 15 root328.1 root328.2).all list328.contains = true := by
  decide +kernel
#print axioms cover328
def root329 : State × Nat := (⟨26,1185418069308347392,10088063167524536459,6⟩,1185418069291307008)
def list329 : List Nat := []
theorem cover329 : (collect 15 root329.1 root329.2).all list329.contains = true := by
  decide +kernel
#print axioms cover329
def root330 : State × Nat := (⟨56,1185983218318578688,10016005573419499659,6⟩,32779139206616064)
def list330 : List Nat := []
theorem cover330 : (collect 15 root330.1 root330.2).all list330.contains = true := by
  decide +kernel
#print axioms cover330
def root331 : State × Nat := (⟨49,1185983218318578688,9944510929334993035,6⟩,1176694544087127040)
def list331 : List Nat := []
theorem cover331 : (collect 15 root331.1 root331.2).all list331.contains = true := by
  decide +kernel
#print axioms cover331
end C24
