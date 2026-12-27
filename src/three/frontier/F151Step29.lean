import F151Step29Here
import F151Step29_0
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v29) early29
  intro w hw
  rw [show C3Rank12.front 1 v29 = [v29_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan29_0
end C24Bank.F151
