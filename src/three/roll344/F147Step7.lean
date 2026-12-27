import F147Step7Here
import F147Step7_0
import F147Step7_1
import F147Step7_2
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v7) early7
  intro w hw
  rw [show C3Rank12.front 1 v7 = [v7_0,v7_1,v7_2] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact scan7_0
  · exact scan7_1
  · exact scan7_2
end C24Bank.F147
