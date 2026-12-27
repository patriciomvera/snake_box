import F172Step14Here
import F172Step14_0
import F172Step14_1
import F172Step14_2
import F172Step14_3
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v14) early14
  intro w hw
  rw [show C3Rank12.front 1 v14 = [v14_0,v14_1,v14_2,v14_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan14_0
  · exact scan14_1
  · exact scan14_2
  · exact scan14_3
end C24Bank.F172
