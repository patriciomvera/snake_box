import F002Step3_0Here
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem scan3_0 : (Fast.scan 11 v3_0.1 v3_0.2).all values.contains = true := by
  apply Fast.branch (k:=10) (v:=v3_0) early3_0
  intro w hw
  rw [show C3Rank12.front 1 v3_0 = [] by rfl] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
end C24Bank.F002
