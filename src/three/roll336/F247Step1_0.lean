import F247Step1_0Here
import F247Step1_0_0
import F247Step1_0_1
import F247Step1_0_2
import F247Step1_0_3
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan1_0 : (Fast.scan 11 v1_0.1 v1_0.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v1_0) early1_0
  intro w hw
  rw [show C3Rank12.front 1 v1_0 = [v1_0_0,v1_0_1,v1_0_2,v1_0_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan1_0_0
  · exact scan1_0_1
  · exact scan1_0_2
  · exact scan1_0_3
end C24Bank.F247
