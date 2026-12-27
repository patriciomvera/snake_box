import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root288 : State × Nat := (⟨61,5833698033697821696,3026418951874707595,6⟩,4671734145464144896)
def list288 : List Nat := []
theorem cover288 : (collect 15 root288.1 root288.2).all list288.contains = true := by
  decide +kernel
#print axioms cover288
def root289 : State × Nat := (⟨49,5833698033697821696,721138892614434955,6⟩,5824409359466370048)
def list289 : List Nat := []
theorem cover289 : (collect 15 root289.1 root289.2).all list289.contains = true := by
  decide +kernel
#print axioms cover289
def root290 : State × Nat := (⟨41,5833698033697821696,720578141684269195,6⟩,5833661749814105088)
def list290 : List Nat := []
theorem cover290 : (collect 15 root290.1 root290.2).all list290.contains = true := by
  decide +kernel
#print axioms cover290
def root291 : State × Nat := (⟨50,8174446139046892544,579838454305685643,6⟩,8156150248380568576)
def list291 : List Nat := []
theorem cover291 : (collect 15 root291.1 root291.2).all list291.contains = true := by
  decide +kernel
#print axioms cover291
end C24
