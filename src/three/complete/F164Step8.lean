import F164Step8Here
import F164Step8_0
import F164Step8_1
import F164Step8_2
namespace C24Bank.F164
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v8) early8
  intro w hw
  rw [show C3Rank12.front 1 v8 = [v8_0,v8_1,v8_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan8_0
  · exact scan8_1
  · exact scan8_2
end C24Bank.F164
