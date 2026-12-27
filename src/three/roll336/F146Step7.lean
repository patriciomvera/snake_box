import F146Step7Here
import F146Step7_0
import F146Step7_1
import F146Step7_2
import F146Step7_3
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v7) early7
  intro w hw
  rw [show C3Rank12.front 1 v7 = [v7_0,v7_1,v7_2,v7_3] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact scan7_0
  · exact scan7_1
  · exact scan7_2
  · exact scan7_3
end C24Bank.F146
