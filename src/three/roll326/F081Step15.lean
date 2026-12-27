import F081Step15Here
import F081Step15_0
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v15) early15
  intro w hw
  rw [show C3Rank12.front 1 v15 = [v15_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan15_0
end C24Bank.F081
