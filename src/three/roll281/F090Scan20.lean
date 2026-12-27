import F090Start
namespace C24Bank.F090
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨36,9983965132429983744,1157425173306066059,6⟩,9983964720113123328)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨45,10011231921287200768,1152974281517352075,6⟩,10011229584824991744)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨40,10011231921287200768,1152940196656891019,6⟩,10011229722263945216)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨36,10011231921287200768,1152939165864739979,6⟩,10011231508970340352)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F090
