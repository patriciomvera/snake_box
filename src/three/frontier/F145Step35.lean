import F145Step35Here
import F145Step35_0
import F145Step35_1
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v35) early35
  intro w hw
  rw [show C3Rank12.front 1 v35 = [v35_0,v35_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan35_0
  · exact scan35_1
end C24Bank.F145
