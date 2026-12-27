import F109Step4Here
import F109Step4_0
import F109Step4_1
import F109Step4_2
import F109Step4_3
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v4) early4
  intro w hw
  rw [show C3Rank12.front 1 v4 = [v4_0,v4_1,v4_2,v4_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan4_0
  · exact scan4_1
  · exact scan4_2
  · exact scan4_3
end C24Bank.F109
