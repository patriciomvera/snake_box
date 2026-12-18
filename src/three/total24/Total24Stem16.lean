import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root064 : State × Nat := (⟨56,770026699901640704,5836665118145921227,6⟩,625628937320669184)
def list064 : List Nat := []
theorem cover064 : (collect 15 root064.1 root064.2).all list064.contains = true := by
  decide +kernel
#print axioms cover064
def root065 : State × Nat := (⟨52,770026699901640704,5769111123735363787,6⟩,760737956949663744)
def list065 : List Nat := []
theorem cover065 : (collect 15 root065.1 root065.2).all list065.contains = true := by
  decide +kernel
#print axioms cover065
def root066 : State × Nat := (⟨44,770026699901640704,5764625116294037707,6⟩,769990347298447360)
def list066 : List Nat := []
theorem cover066 : (collect 15 root066.1 root066.2).all list066.contains = true := by
  decide +kernel
#print axioms cover066
def root067 : State × Nat := (⟨59,2502799850671972352,5476377147956281547,6⟩,2356424066555191296)
def list067 : List Nat := []
theorem cover067 : (collect 15 root067.1 root067.2).all list067.contains = true := by
  decide +kernel
#print axioms cover067
end C24
