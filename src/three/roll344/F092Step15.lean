import F092Step15Here
import F092Step15_0
import F092Step15_1
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v15) early15
  intro w hw
  rw [show C3Rank12.front 1 v15 = [v15_0,v15_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan15_0
  · exact scan15_1
end C24Bank.F092
