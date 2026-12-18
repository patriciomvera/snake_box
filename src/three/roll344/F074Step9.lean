import F074Step9Here
import F074Step9_0
import F074Step9_1
import F074Step9_2
import F074Step9_3
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v9) early9
  intro w hw
  rw [show C3Rank12.front 1 v9 = [v9_0,v9_1,v9_2,v9_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan9_0
  · exact scan9_1
  · exact scan9_2
  · exact scan9_3
end C24Bank.F074
