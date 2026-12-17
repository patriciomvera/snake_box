import After61
import ZH5Exclusion
import Map1231
import Map1221
import Map127
import Map409
import Map4033
import Map4025
import Map4035
import Map4011
import Map407

namespace Higher
open Fifth
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
theorem fiveOfGroups
    (h1231 : Done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60])
    (h1221 : Done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60])
    (h127 : Done [0, 12, 48, 7] [11, 19, 20])
    (h409 : Done [0, 40, 48, 9] [17, 24])
    (h4033 : Done [0, 40, 48, 33] [7, 11, 25, 31, 34, 38])
    (h4025 : Done [0, 40, 48, 25] [7, 11, 14, 26, 31, 35, 38])
    (h4035 : Done [0, 40, 48, 35] [7, 11, 13, 24, 31, 37])
    (h4011 : Done [0, 40, 48, 11] [7, 13, 19, 21, 31, 55])
    (h407 : Done [0, 40, 48, 7] [24, 31, 47])
    : ¬ SnakeAllCrossings.CaseWitness 5 := by
  have bbase := excludeH5
  have bold := banFive61
  have b1231 := cover1231 bbase bold h1231
  have b1221 := cover1221 b1231 bold h1221
  have b127 := cover127 b1221 b1231 bold h127
  have b409 := cover409 b127 b1221 b1231 bold h409
  have b4033 := cover4033 b409 h4033
  have b4025 := cover4025 b409 b4033 h4025
  have b4035 := cover4035 b409 b4025 b4033 h4035
  have b4011 := cover4011 b409 b4035 b4025 b4033 h4011
  have b407 := cover407 b409 b4011 b4025 b4033 b4035 h407
  apply after61 bbase
  rintro d _ ⟨r,hr,sub⟩ _ p g e dbl
  have lift (a : Banned 5 r) := a p g e (fun x hx => dbl x (sub hx))
  apply lift
  rw [show nine = [[0, 40, 48, 7], [0, 40, 48, 9], [0, 40, 48, 11], [0, 40, 48, 25], [0, 40, 48, 33], [0, 40, 48, 35], [0, 12, 48, 7], [0, 12, 48, 21], [0, 12, 48, 31]] by decide] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b407
  · exact b409
  · exact b4011
  · exact b4025
  · exact b4033
  · exact b4035
  · exact b127
  · exact b1221
  · exact b1231
#print axioms fiveOfGroups
