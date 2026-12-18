import F017Step2Here
import F017Step2_0
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v2) early2
  intro w hw
  rw [show C3Rank12.front 1 v2 = [v2_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan2_0
end C24Bank.F017
