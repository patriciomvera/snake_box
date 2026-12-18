import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root29 : State × Nat := (⟨62,1693212121501012992,13835058057429680267,6⟩,233975473488794624)
def list29 : List Nat := []
open SnakeForestSearch
theorem leaf29_0 :
    (collect 17 ⟨60,233975473488794624,14987979562036527243,6⟩
      (excludeSite literal6 60 root29.2)).all list29.contains = true := by
  decide +kernel
theorem leaf29_1 :
    (collect 17 ⟨58,233975473488794624,14123288433581392011,6⟩
      (excludeSite literal6 58 root29.2)).all list29.contains = true := by
  decide +kernel
theorem leaf29_2 :
    (collect 17 ⟨54,233975473488794624,13853072455939162251,6⟩
      (excludeSite literal6 54 root29.2)).all list29.contains = true := by
  decide +kernel
theorem leaf29_3 :
    (collect 17 ⟨46,233975473488794624,13835128426173857931,6⟩
      (excludeSite literal6 46 root29.2)).all list29.contains = true := by
  decide +kernel
theorem cover29 :
    (collect 18 root29.1 root29.2).all list29.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root29.1 = [⟨60,233975473488794624,14987979562036527243,6⟩,⟨58,233975473488794624,14123288433581392011,6⟩,⟨54,233975473488794624,13853072455939162251,6⟩,⟨46,233975473488794624,13835128426173857931,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf29_0
  · exact leaf29_1
  · exact leaf29_2
  · exact leaf29_3
#print axioms cover29
end C3Low
