import F278Step24Here
import F278Step24_0
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v24) early24
  intro w hw
  rw [show C3Rank12.front 1 v24 = [v24_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan24_0
end C24Bank.F278
