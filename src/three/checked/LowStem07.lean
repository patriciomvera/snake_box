import SharedLow
namespace C3Low
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram
set_option maxRecDepth 25000
set_option maxHeartbeats 900000000
def root07 : State × Nat := (⟨28,18446514774791684096,268488843,5⟩,17293593269630140416)
def list07 : List Nat := [129247816228065419, 9323346661663363211, 7501632847057571979, 7569184779883827339, 14089552614883905675, 14018057970799399051, 14018065667380793483, 14024498909914910859, 14024506606496305291, 7569184779348005003, 15177428111102103691, 15177420414520709259, 15170979475405197451, 15170987171986591883, 1282169320298041483, 10476268165733339275]
open SnakeForestSearch
theorem leaf07_0 :
    (collect 17 ⟨29,17293593269630140416,805359755,5⟩
      (excludeSite literal6 29 root07.2)).all list07.contains = true := by
  decide +kernel
theorem leaf07_1 :
    (collect 17 ⟨24,17293593269630140416,285266059,5⟩
      (excludeSite literal6 24 root07.2)).all list07.contains = true := by
  decide +kernel
theorem leaf07_2 :
    (collect 17 ⟨20,17293593269630140416,269537419,5⟩
      (excludeSite literal6 20 root07.2)).all list07.contains = true := by
  decide +kernel
theorem leaf07_3 :
    (collect 17 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (excludeSite literal6 60 root07.2)).all list07.contains = true := by
  decide +kernel
theorem cover07 :
    (collect 18 root07.1 root07.2).all list07.contains = true := by
  apply children
  intro t ht
  rw [show next literal6 root07.1 = [⟨29,17293593269630140416,805359755,5⟩,⟨24,17293593269630140416,285266059,5⟩,⟨20,17293593269630140416,269537419,5⟩,⟨60,17293593269630140416,1152921504875335819,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact leaf07_0
  · exact leaf07_1
  · exact leaf07_2
  · exact leaf07_3
#print axioms cover07
end C3Low
