import F278Step27Here
import F278Step27_0
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v27) early27
  intro w hw
  rw [show C3Rank12.front 1 v27 = [v27_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan27_0
end C24Bank.F278
