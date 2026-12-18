import F272Step1Here
import F272Step1_0
import F272Step1_1
import F272Step1_2
namespace C24Bank.F272
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v1) early1
  intro w hw
  rw [show C3Rank12.front 1 v1 = [v1_0,v1_1,v1_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan1_0
  · exact scan1_1
  · exact scan1_2
end C24Bank.F272
