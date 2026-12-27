import F081Step0_0Here
import F081Step0_0_0
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan0_0 : (Fast.scan 11 v0_0.1 v0_0.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v0_0) early0_0
  intro w hw
  rw [show C3Rank12.front 1 v0_0 = [v0_0_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan0_0_0
end C24Bank.F081
