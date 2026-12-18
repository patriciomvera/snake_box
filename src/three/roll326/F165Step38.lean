import F165Step38Here
import F165Step38_0
import F165Step38_1
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan38 : (Fast.scan 12 v38.1 v38.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v38) early38
  intro w hw
  rw [show C3Rank12.front 1 v38 = [v38_0,v38_1] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact scan38_0
  · exact scan38_1
end C24Bank.F165
