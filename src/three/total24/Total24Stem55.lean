import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root220 : State × Nat := (⟨44,769886236620100608,5764625118441537675,6⟩,769849884016903168)
def list220 : List Nat := []
theorem cover220 : (collect 15 root220.1 root220.2).all list220.contains = true := by
  decide +kernel
#print axioms cover220
def root221 : State × Nat := (⟨59,2502659387390432256,5476377150103781515,6⟩,2356283603407868928)
def list221 : List Nat := []
theorem cover221 : (collect 15 root221.1 root221.2).all list221.contains = true := by
  decide +kernel
#print axioms cover221
def root222 : State × Nat := (⟨56,2502659387390432256,4971973991838285963,6⟩,2358261624809460736)
def list222 : List Nat := []
theorem cover222 : (collect 15 root222.1 root222.2).all list222.contains = true := by
  decide +kernel
#print axioms cover222
def root223 : State × Nat := (⟨50,2502659387390432256,4901042297707200651,6⟩,2500126095419905024)
def list223 : List Nat := []
theorem cover223 : (collect 15 root223.1 root223.2).all list223.contains = true := by
  decide +kernel
#print axioms cover223
end C24
