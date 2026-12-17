import RootForty9
import RootForty7
import RootForty11
import RootForty25
import RootForty33
namespace Higher
theorem fortyDischarged : Left 6 fiveSix [0,31,11,40,12,48] := by
  rintro d _ ⟨r,hr,sub⟩ _ p g e dbl
  have lift (a : Banned 6 r) := a p g e (fun x hx => dbl x (sub hx))
  apply lift
  rw [listFive] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact rootForty7
  · exact rootForty9
  · exact rootForty11
  · exact rootForty25
  · exact rootForty33
theorem six_crossings_impossible : ¬ SnakeAllCrossings.CaseWitness 6 :=
  sixOfFive fortyDischarged
#check six_crossings_impossible
#print axioms fortyDischarged
#print axioms six_crossings_impossible
