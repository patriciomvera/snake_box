import F002Step14Here
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v14) early14
  intro w hw
  rw [show C3Rank12.front 1 v14 = [] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
end C24Bank.F002
