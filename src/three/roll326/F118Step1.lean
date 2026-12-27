import F118Step1Here
import F118Step1_0
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v1) early1
  intro w hw
  rw [show C3Rank12.front 1 v1 = [v1_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan1_0
end C24Bank.F118
