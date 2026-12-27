import F172Step12Here
import F172Step12_0
import F172Step12_1
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v12) early12
  intro w hw
  rw [show C3Rank12.front 1 v12 = [v12_0,v12_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan12_0
  · exact scan12_1
end C24Bank.F172
