import F147Step17Here
import F147Step17_0
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v17) early17
  intro w hw
  rw [show C3Rank12.front 1 v17 = [v17_0] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  · exact scan17_0
end C24Bank.F147
