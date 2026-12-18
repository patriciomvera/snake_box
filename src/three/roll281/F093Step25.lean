import F093Step25Here
import F093Step25_0
import F093Step25_1
import F093Step25_2
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v25) early25
  intro w hw
  rw [show C3Rank12.front 1 v25 = [v25_0,v25_1,v25_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan25_0
  · exact scan25_1
  · exact scan25_2
end C24Bank.F093
