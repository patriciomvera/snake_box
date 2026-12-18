import F145Step36Here
import F145Step36_0
import F145Step36_1
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan36 : (Fast.scan 12 v36.1 v36.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v36) early36
  intro w hw
  rw [show C3Rank12.front 1 v36 = [v36_0,v36_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan36_0
  · exact scan36_1
end C24Bank.F145
