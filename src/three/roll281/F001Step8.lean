import F001Step8Here
import F001Step8_0
import F001Step8_1
import F001Step8_2
import F001Step8_3
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v8) early8
  intro w hw
  rw [show C3Rank12.front 1 v8 = [v8_0,v8_1,v8_2,v8_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan8_0
  · exact scan8_1
  · exact scan8_2
  · exact scan8_3
end C24Bank.F001
