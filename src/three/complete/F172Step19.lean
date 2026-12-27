import F172Step19Here
import F172Step19_0
import F172Step19_1
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v19) early19
  intro w hw
  rw [show C3Rank12.front 1 v19 = [v19_0,v19_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan19_0
  · exact scan19_1
end C24Bank.F172
