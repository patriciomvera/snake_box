import F120Step27Here
import F120Step27_0
import F120Step27_1
import F120Step27_2
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v27) early27
  intro w hw
  rw [show C3Rank12.front 1 v27 = [v27_0,v27_1,v27_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan27_0
  · exact scan27_1
  · exact scan27_2
end C24Bank.F120
