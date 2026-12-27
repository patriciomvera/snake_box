import F009Step2Here
import F009Step2_0
import F009Step2_1
import F009Step2_2
import F009Step2_3
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v2) early2
  intro w hw
  rw [show C3Rank12.front 1 v2 = [v2_0,v2_1,v2_2,v2_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan2_0
  · exact scan2_1
  · exact scan2_2
  · exact scan2_3
end C24Bank.F009
