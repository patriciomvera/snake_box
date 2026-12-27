import F149Start
namespace C24Bank.F149
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨48,343484632406426624,3603724127095009419,6⟩,342358732499584000)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,343484632406426624,3605694451931984011,6⟩,306329935480620032)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨40,346008011592172544,3602883000699760779,6⟩,346003613545661440)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,346008011592172544,3602890697281155211,6⟩,346003613545661440)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨27,346017907062604800,3602879702332649611,6⟩,346017906995495936)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨54,866185725773874176,3521814908872208523,6⟩,865059550984930304)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,866185725773874176,3506052310176411787,6⟩,288599073563608064)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨48,883918649306645504,3468616138273894539,6⟩,882792749399802880)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,883918649306645504,3470586463110869131,6⟩,306331997096379392)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨36,886451855377564672,3467771919502192779,6⟩,886451580499657728)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F149
