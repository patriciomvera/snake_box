import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root212 : State × Nat := (⟨50,4592404381279720448,1125903132557451,6⟩,4301640713157743616)
def list212 : List Nat := []
theorem cover212 : (collect 15 root212.1 root212.2).all list212.contains = true := by
  decide +kernel
#print axioms cover212
def root213 : State × Nat := (⟨55,4551871709755479040,54043198753898635,6⟩,4540612710687052800)
def list213 : List Nat := []
theorem cover213 : (collect 15 root213.1 root213.2).all list213.contains = true := by
  decide +kernel
#print axioms cover213
def root214 : State × Nat := (⟨52,4551871709755479040,22518001362305163,6⟩,3389661462197703680)
def list214 : List Nat := []
theorem cover214 : (collect 15 root214.1 root214.2).all list214.contains = true := by
  decide +kernel
#print axioms cover214
def root215 : State × Nat := (⟨50,4551871709755479040,19140301641777291,6⟩,4261108041633502208)
def list215 : List Nat := []
theorem cover215 : (collect 15 root215.1 root215.2).all list215.contains = true := by
  decide +kernel
#print axioms cover215
end C24
