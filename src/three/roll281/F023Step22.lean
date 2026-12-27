import F023Step22Here
import F023Step22_0
import F023Step22_1
import F023Step22_2
import F023Step22_3
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v22) early22
  intro w hw
  rw [show C3Rank12.front 1 v22 = [v22_0,v22_1,v22_2,v22_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan22_0
  · exact scan22_1
  · exact scan22_2
  · exact scan22_3
end C24Bank.F023
