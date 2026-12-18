import F018Step19_0Here
import F018Step19_0_0
import F018Step19_0_1
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan19_0 : (Fast.scan 11 v19_0.1 v19_0.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v19_0) early19_0
  intro w hw
  rw [show C3Rank12.front 1 v19_0 = [v19_0_0,v19_0_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan19_0_0
  · exact scan19_0_1
end C24Bank.F018
