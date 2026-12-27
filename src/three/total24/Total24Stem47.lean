import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root188 : State × Nat := (⟨41,4962225118527095808,2449960396849717387,6⟩,4962215222922445824)
def list188 : List Nat := []
theorem cover188 : (collect 15 root188.1 root188.2).all list188.contains = true := by
  decide +kernel
#print axioms cover188
def root189 : State × Nat := (⟨52,5570213129806414848,2319353808632717451,6⟩,5551917187599696896)
def list189 : List Nat := [7583018629647606923, 7583018681186428043]
theorem cover189 : (collect 15 root189.1 root189.2).all list189.contains = true := by
  decide +kernel
#print axioms cover189
def root190 : State × Nat := (⟨55,5570213129806414848,2350879006024310923,6⟩,5549946931483247616)
def list190 : List Nat := []
theorem cover190 : (collect 15 root190.1 root190.2).all list190.contains = true := by
  decide +kernel
#print axioms cover190
def root191 : State × Nat := (⟨49,5570213129806414848,2315413158958768267,6⟩,5567679855016018944)
def list191 : List Nat := []
theorem cover191 : (collect 15 root191.1 root191.2).all list191.contains = true := by
  decide +kernel
#print axioms cover191
end C24
