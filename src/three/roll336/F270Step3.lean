import F270Step3Here
import F270Step3_0
import F270Step3_1
import F270Step3_2
import F270Step3_3
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v3) early3
  intro w hw
  rw [show C3Rank12.front 1 v3 = [v3_0,v3_1,v3_2,v3_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan3_0
  · exact scan3_1
  · exact scan3_2
  · exact scan3_3
end C24Bank.F270
