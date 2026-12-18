import F146Step8_0Here
import F146Step8_0_0
import F146Step8_0_1
import F146Step8_0_2
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan8_0 : (Fast.scan 11 v8_0.1 v8_0.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v8_0) early8_0
  intro w hw
  rw [show C3Rank12.front 1 v8_0 = [v8_0_0,v8_0_1,v8_0_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan8_0_0
  · exact scan8_0_1
  · exact scan8_0_2
end C24Bank.F146
