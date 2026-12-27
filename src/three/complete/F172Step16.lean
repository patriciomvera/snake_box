import F172Step16Here
import F172Step16_0
import F172Step16_1
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v16) early16
  intro w hw
  rw [show C3Rank12.front 1 v16 = [v16_0,v16_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan16_0
  · exact scan16_1
end C24Bank.F172
