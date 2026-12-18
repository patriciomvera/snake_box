import SplitStem
namespace C3Rank12
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root28 : State × Nat := (⟨62,1693212121501012992,13835058057429680267,6⟩,233975473488794624)
def list28 : List Nat := []
open SnakeForestSearch
theorem leaf28_0 :
    (extremalMasks literal6 12 25 5 ⟨60,233975473488794624,14987979562036527243,6⟩
      (excludeSite literal6 60 root28.2)).all list28.contains = true := by
  decide +kernel
theorem leaf28_1 :
    (extremalMasks literal6 12 25 5 ⟨58,233975473488794624,14123288433581392011,6⟩
      (excludeSite literal6 58 root28.2)).all list28.contains = true := by
  decide +kernel
theorem leaf28_2 :
    (extremalMasks literal6 12 25 5 ⟨54,233975473488794624,13853072455939162251,6⟩
      (excludeSite literal6 54 root28.2)).all list28.contains = true := by
  decide +kernel
theorem leaf28_3 :
    (extremalMasks literal6 12 25 5 ⟨46,233975473488794624,13835128426173857931,6⟩
      (excludeSite literal6 46 root28.2)).all list28.contains = true := by
  decide +kernel
theorem cover28 :
    (extremalMasks literal6 12 25 6 root28.1 root28.2).all list28.contains = true := by
  apply byChildren
  intro t ht
  rw [show next literal6 root28.1 = [⟨60,233975473488794624,14987979562036527243,6⟩,⟨58,233975473488794624,14123288433581392011,6⟩,⟨54,233975473488794624,13853072455939162251,6⟩,⟨46,233975473488794624,13835128426173857931,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf28_0
  · exact leaf28_1
  · exact leaf28_2
  · exact leaf28_3
#print axioms cover28
end C3Rank12
