import F278Step28Here
import F278Step28_0
import F278Step28_1
import F278Step28_2
import F278Step28_3
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v28) early28
  intro w hw
  rw [show C3Rank12.front 1 v28 = [v28_0,v28_1,v28_2,v28_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan28_0
  · exact scan28_1
  · exact scan28_2
  · exact scan28_3
end C24Bank.F278
