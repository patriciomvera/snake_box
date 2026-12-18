import F172Step6Here
import F172Step6_0
import F172Step6_1
import F172Step6_2
import F172Step6_3
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v6) early6
  intro w hw
  rw [show C3Rank12.front 1 v6 = [v6_0,v6_1,v6_2,v6_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan6_0
  · exact scan6_1
  · exact scan6_2
  · exact scan6_3
end C24Bank.F172
