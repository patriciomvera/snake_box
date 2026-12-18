import F120Step29Here
import F120Step29_0
import F120Step29_1
import F120Step29_2
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v29) early29
  intro w hw
  rw [show C3Rank12.front 1 v29 = [v29_0,v29_1,v29_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan29_0
  · exact scan29_1
  · exact scan29_2
end C24Bank.F120
