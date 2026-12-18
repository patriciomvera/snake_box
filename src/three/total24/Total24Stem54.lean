import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root216 : State × Nat := (⟨38,4551871709755479040,18014676612841611,6⟩,4551801255111955456)
def list216 : List Nat := []
theorem cover216 : (collect 15 root216.1 root216.2).all list216.contains = true := by
  decide +kernel
#print axioms cover216
def root217 : State × Nat := (⟨61,769886236620100608,8070450535469187211,6⟩,616728664917414912)
def list217 : List Nat := []
theorem cover217 : (collect 15 root217.1 root217.2).all list217.contains = true := by
  decide +kernel
#print axioms cover217
def root218 : State × Nat := (⟨56,769886236620100608,5836665120293421195,6⟩,625488474039129088)
def list218 : List Nat := []
theorem cover218 : (collect 15 root218.1 root218.2).all list218.contains = true := by
  decide +kernel
#print axioms cover218
def root219 : State × Nat := (⟨52,769886236620100608,5769111125882863755,6⟩,760597493668123648)
def list219 : List Nat := []
theorem cover219 : (collect 15 root219.1 root219.2).all list219.contains = true := by
  decide +kernel
#print axioms cover219
end C24
