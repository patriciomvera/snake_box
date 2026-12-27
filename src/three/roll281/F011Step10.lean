import F011Step10Here
import F011Step10_0
import F011Step10_1
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v10) early10
  intro w hw
  rw [show C3Rank12.front 1 v10 = [v10_0,v10_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan10_0
  · exact scan10_1
end C24Bank.F011
