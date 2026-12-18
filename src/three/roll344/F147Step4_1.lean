import F147Step4_1Here
import F147Step4_1_0
import F147Step4_1_1
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan4_1 : (Fast.scan 11 v4_1.1 v4_1.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v4_1) early4_1
  intro w hw
  rw [show C3Rank12.front 1 v4_1 = [v4_1_0,v4_1_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan4_1_0
  · exact scan4_1_1
end C24Bank.F147
