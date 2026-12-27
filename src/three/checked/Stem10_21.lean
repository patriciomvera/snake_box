import Split10
namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root21 : State × Nat := (⟨62,4611544679697355776,4611686021648646283,6⟩,3152308031685137408)
def list21 : List Nat := []
open SnakeForestSearch
theorem leaf21_0 :
    (extremalMasks literal6 10 25 7 ⟨60,3152308031685137408,5764607526255493259,6⟩
      (excludeSite literal6 60 root21.2)).all list21.contains = true := by
  decide +kernel
theorem leaf21_1 :
    (extremalMasks literal6 10 25 7 ⟨58,3152308031685137408,4899916397800358027,6⟩
      (excludeSite literal6 58 root21.2)).all list21.contains = true := by
  decide +kernel
theorem leaf21_2 :
    (extremalMasks literal6 10 25 7 ⟨54,3152308031685137408,4629700420158128267,6⟩
      (excludeSite literal6 54 root21.2)).all list21.contains = true := by
  decide +kernel
theorem leaf21_3 :
    (extremalMasks literal6 10 25 7 ⟨46,3152308031685137408,4611756390392823947,6⟩
      (excludeSite literal6 46 root21.2)).all list21.contains = true := by
  decide +kernel
theorem cover21 :
    (extremalMasks literal6 10 25 8 root21.1 root21.2).all list21.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root21.1 = [⟨60,3152308031685137408,5764607526255493259,6⟩,⟨58,3152308031685137408,4899916397800358027,6⟩,⟨54,3152308031685137408,4629700420158128267,6⟩,⟨46,3152308031685137408,4611756390392823947,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf21_0
  · exact leaf21_1
  · exact leaf21_2
  · exact leaf21_3
#print axioms cover21
end C3Rank10
