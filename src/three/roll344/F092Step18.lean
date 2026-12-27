import F092Step18Here
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v18) early18
  intro w hw
  rw [show C3Rank12.front 1 v18 = [] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
end C24Bank.F092
