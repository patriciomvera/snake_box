import F278Step23Here
import F278Step23_0
import F278Step23_1
import F278Step23_2
import F278Step23_3
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v23) early23
  intro w hw
  rw [show C3Rank12.front 1 v23 = [v23_0,v23_1,v23_2,v23_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan23_0
  · exact scan23_1
  · exact scan23_2
  · exact scan23_3
end C24Bank.F278
