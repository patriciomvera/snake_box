import F001Step8_1Here
import F001Step8_1_0
import F001Step8_1_1
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan8_1 : (Fast.scan 11 v8_1.1 v8_1.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v8_1) early8_1
  intro w hw
  rw [show C3Rank12.front 1 v8_1 = [v8_1_0,v8_1_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan8_1_0
  · exact scan8_1_1
end C24Bank.F001
