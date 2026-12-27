import F172Step15Here
import F172Step15_0
import F172Step15_1
import F172Step15_2
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v15) early15
  intro w hw
  rw [show C3Rank12.front 1 v15 = [v15_0,v15_1,v15_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan15_0
  · exact scan15_1
  · exact scan15_2
end C24Bank.F172
