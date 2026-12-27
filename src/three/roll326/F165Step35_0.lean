import F165Step35_0Here
import F165Step35_0_0
import F165Step35_0_1
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan35_0 : (Fast.scan 11 v35_0.1 v35_0.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v35_0) early35_0
  intro w hw
  rw [show C3Rank12.front 1 v35_0 = [v35_0_0,v35_0_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan35_0_0
  · exact scan35_0_1
end C24Bank.F165
