import F089Step9Here
import F089Step9_0
import F089Step9_1
import F089Step9_2
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v9) early9
  intro w hw
  rw [show C3Rank12.front 1 v9 = [v9_0,v9_1,v9_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan9_0
  · exact scan9_1
  · exact scan9_2
end C24Bank.F089
