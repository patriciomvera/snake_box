import F167Step33Here
import F167Step33_0
import F167Step33_1
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v33) early33
  intro w hw
  rw [show C3Rank12.front 1 v33 = [v33_0,v33_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan33_0
  · exact scan33_1
end C24Bank.F167
