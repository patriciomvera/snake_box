import F118Step5Here
import F118Step5_0
import F118Step5_1
import F118Step5_2
import F118Step5_3
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v5) early5
  intro w hw
  rw [show C3Rank12.front 1 v5 = [v5_0,v5_1,v5_2,v5_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan5_0
  · exact scan5_1
  · exact scan5_2
  · exact scan5_3
end C24Bank.F118
