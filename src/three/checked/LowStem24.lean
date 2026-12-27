import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root24 : State × Nat := (⟨21,6917387688946701312,2686484619,5⟩,6908380489690911744)
def list24 : List Nat := [6416057651187454091, 6451523498252996747, 5263417621557317771, 5875841200165258379, 5875832421252105355, 6416264376536564875]
open SnakeForestSearch
theorem leaf24_0 :
    (collect 17 ⟨20,6908380489690911744,2687533195,5⟩
      (excludeSite literal6 20 root24.2)).all list24.contains = true := by
  decide +kernel
theorem leaf24_1 :
    (collect 17 ⟨53,6908380489690911744,9007201941225611,6⟩
      (excludeSite literal6 53 root24.2)).all list24.contains = true := by
  decide +kernel
theorem cover24 :
    (collect 18 root24.1 root24.2).all list24.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root24.1 = [⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact leaf24_0
  · exact leaf24_1
#print axioms cover24
end C3Low
