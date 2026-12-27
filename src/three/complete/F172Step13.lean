import F172Step13Here
import F172Step13_0
import F172Step13_1
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v13) early13
  intro w hw
  rw [show C3Rank12.front 1 v13 = [v13_0,v13_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan13_0
  · exact scan13_1
end C24Bank.F172
