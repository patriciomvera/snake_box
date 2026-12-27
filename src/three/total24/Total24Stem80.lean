import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root320 : State × Nat := (⟨49,382066358169637888,11538785197424148619,6⟩,379533083379241984)
def list320 : List Nat := []
theorem cover320 : (collect 15 root320.1 root320.2).all list320.contains = true := by
  decide +kernel
#print axioms cover320
def root321 : State × Nat := (⟨37,382066358169637888,11538222384909680779,6⟩,382066289450161152)
def list321 : List Nat := []
theorem cover321 : (collect 15 root321.1 root321.2).all list321.contains = true := by
  decide +kernel
#print axioms cover321
def root322 : State × Nat := (⟨21,382066358169637888,11538222247472824459,6⟩,382066358168589312)
def list322 : List Nat := []
theorem cover322 : (collect 15 root322.1 root322.2).all list322.contains = true := by
  decide +kernel
#print axioms cover322
def root323 : State × Nat := (⟨44,387113116543226880,11529267824774119563,6⟩,387041579567940608)
def list323 : List Nat := []
theorem cover323 : (collect 15 root323.1 root323.2).all list323.contains = true := by
  decide +kernel
#print axioms cover323
end C24
