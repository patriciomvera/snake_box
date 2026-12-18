import F087Step2_0Here
import F087Step2_0_0
namespace C24Bank.F087
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan2_0 : (Fast.scan 11 v2_0.1 v2_0.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v2_0) early2_0
  intro w hw
  rw [show C3Rank12.front 1 v2_0 = [v2_0_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan2_0_0
end C24Bank.F087
