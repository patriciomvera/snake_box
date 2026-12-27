import F017Step20Here
import F017Step20_0
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v20) early20
  intro w hw
  rw [show C3Rank12.front 1 v20 = [v20_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan20_0
end C24Bank.F017
