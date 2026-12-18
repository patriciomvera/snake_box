import F072Start
namespace C24Bank.F072
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,2884764623865913344,4706544186164265163,6⟩,2884740434610102272)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨24,2884764623865913344,4706543086669414603,6⟩,2884764623832358912)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨45,3101448541464436736,4634239408168517835,6⟩,795462595739123712)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨45,3101447441952808960,4634256862915608779,6⟩,795461496227495936)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨40,3101447441952808960,4634222778055147723,6⟩,3029383250845114368)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨29,3101501454922555392,4634204018178015435,6⟩,795658445675298816)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F072
