import F158Step0Here
import F158Step0_0
namespace C24Bank.F158
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v0) early0
  intro w hw
  rw [show C3Rank12.front 1 v0 = [v0_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan0_0
end C24Bank.F158
