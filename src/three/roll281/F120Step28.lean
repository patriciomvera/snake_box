import F120Step28Here
import F120Step28_0
import F120Step28_1
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v28) early28
  intro w hw
  rw [show C3Rank12.front 1 v28 = [v28_0,v28_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan28_0
  · exact scan28_1
end C24Bank.F120
