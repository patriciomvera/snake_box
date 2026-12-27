import F165Step37Here
import F165Step37_0
import F165Step37_1
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan37 : (Fast.scan 12 v37.1 v37.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v37) early37
  intro w hw
  rw [show C3Rank12.front 1 v37 = [v37_0,v37_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan37_0
  · exact scan37_1
end C24Bank.F165
