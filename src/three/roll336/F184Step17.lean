import F184Step17Here
import F184Step17_0
import F184Step17_1
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v17) early17
  intro w hw
  rw [show C3Rank12.front 1 v17 = [v17_0,v17_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan17_0
  · exact scan17_1
end C24Bank.F184
