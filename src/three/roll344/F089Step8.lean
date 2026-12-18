import F089Step8Here
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by
  apply Fast.branch (k:=11) (v:=v8) early8
  intro w hw
  rw [show C3Rank12.front 1 v8 = [] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
end C24Bank.F089
