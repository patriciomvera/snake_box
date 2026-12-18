import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root128 : State × Nat := (⟨61,769886237291184128,8070450533321719947,6⟩,616728665051627520)
def list128 : List Nat := []
theorem cover128 : (collect 15 root128.1 root128.2).all list128.contains = true := by
  decide +kernel
#print axioms cover128
def root129 : State × Nat := (⟨56,769886237291184128,5836665118145953931,6⟩,625488474710212608)
def list129 : List Nat := [6416264375559045259, 6450608720764256395]
theorem cover129 : (collect 15 root129.1 root129.2).all list129.contains = true := by
  decide +kernel
#print axioms cover129
def root130 : State × Nat := (⟨52,769886237291184128,5769111123735396491,6⟩,760597494339207168)
def list130 : List Nat := []
theorem cover130 : (collect 15 root130.1 root130.2).all list130.contains = true := by
  decide +kernel
#print axioms cover130
def root131 : State × Nat := (⟨44,769886237291184128,5764625116294070411,6⟩,769849884687990784)
def list131 : List Nat := []
theorem cover131 : (collect 15 root131.1 root131.2).all list131.contains = true := by
  decide +kernel
#print axioms cover131
end C24
