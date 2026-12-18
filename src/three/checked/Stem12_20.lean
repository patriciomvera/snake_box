import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root20 : State × Nat := (⟨62,4611544679697355776,4611686021648646283,6⟩,3152308031685137408)
def list20 : List Nat := []
open SnakeForestSearch
theorem leaf20_0 :
    (extremalMasks literal6 12 25 5 ⟨60,3152308031685137408,5764607526255493259,6⟩
      (excludeSite literal6 60 root20.2)).all list20.contains = true := by
  decide +kernel
theorem leaf20_1 :
    (extremalMasks literal6 12 25 5 ⟨58,3152308031685137408,4899916397800358027,6⟩
      (excludeSite literal6 58 root20.2)).all list20.contains = true := by
  decide +kernel
theorem leaf20_2 :
    (extremalMasks literal6 12 25 5 ⟨54,3152308031685137408,4629700420158128267,6⟩
      (excludeSite literal6 54 root20.2)).all list20.contains = true := by
  decide +kernel
theorem leaf20_3 :
    (extremalMasks literal6 12 25 5 ⟨46,3152308031685137408,4611756390392823947,6⟩
      (excludeSite literal6 46 root20.2)).all list20.contains = true := by
  decide +kernel
theorem cover20 :
    (extremalMasks literal6 12 25 6 root20.1 root20.2).all list20.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root20.1 = [⟨60,3152308031685137408,5764607526255493259,6⟩,⟨58,3152308031685137408,4899916397800358027,6⟩,⟨54,3152308031685137408,4629700420158128267,6⟩,⟨46,3152308031685137408,4611756390392823947,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf20_0
  · exact leaf20_1
  · exact leaf20_2
  · exact leaf20_3
#print axioms cover20
end C3Rank12
