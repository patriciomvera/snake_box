import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root280 : State × Nat := (⟨61,6124189005739463680,2449958199604838539,6⟩,4962225117505786880)
def list280 : List Nat := []
theorem cover280 : (collect 15 root280.1 root280.2).all list280.contains = true := by
  decide +kernel
#print axioms cover280
def root281 : State × Nat := (⟨49,6124189005739463680,144678140344565899,6⟩,6112648531694326784)
def list281 : List Nat := []
theorem cover281 : (collect 15 root281.1 root281.2).all list281.contains = true := by
  decide +kernel
#print axioms cover281
def root282 : State × Nat := (⟨41,6124189005739463680,144117389414400139,6⟩,6124143925762724864)
def list282 : List Nat := [5957144587311285387, 5957152283892679819]
theorem cover282 : (collect 15 root282.1 root282.2).all list282.contains = true := by
  decide +kernel
#print axioms cover282
def root283 : State × Nat := (⟨56,3527289875507450880,936748724774797451,6⟩,2374085796395488256)
def list283 : List Nat := []
theorem cover283 : (collect 15 root283.1 root283.2).all list283.contains = true := by
  decide +kernel
#print axioms cover283
end C24
