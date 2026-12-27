import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root23 : State × Nat := (⟨25,6917387688946701312,2717941899,5⟩,6773272500854068224)
def list23 : List Nat := []
open SnakeForestSearch
theorem leaf23_0 :
    (collect 17 ⟨24,6773272500854068224,2734719115,5⟩
      (excludeSite literal6 24 root23.2)).all list23.contains = true := by
  decide +kernel
theorem leaf23_1 :
    (collect 17 ⟨57,6773272500854068224,144115190793797771,6⟩
      (excludeSite literal6 57 root23.2)).all list23.contains = true := by
  decide +kernel
theorem cover23 :
    (collect 18 root23.1 root23.2).all list23.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root23.1 = [⟨24,6773272500854068224,2734719115,5⟩,⟨57,6773272500854068224,144115190793797771,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf23_0
  · exact leaf23_1
#print axioms cover23
end C3Low
