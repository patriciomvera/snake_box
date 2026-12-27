import F150Step35Here
import F150Step35_0
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v35) early35
  intro w hw
  rw [show C3Rank12.front 1 v35 = [v35_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan35_0
end C24Bank.F150
