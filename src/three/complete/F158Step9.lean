import F158Step9Here
import F158Step9_0
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v9) early9
  intro w hw
  rw [show C3Rank12.front 1 v9 = [v9_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan9_0
end C24Bank.F158
