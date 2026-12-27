import F204Start
namespace C24Bank.F204
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,3535465826535608320,12947852217319563,6⟩,1225119080253493248)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,3535465826535608320,148055841038434443,6⟩,1157563024227176448)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,3679581014611464192,48413699282862219,6⟩,1369234268329349120)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,3544464229697327104,723953643388436619,6⟩,1166561427388895232)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨43,3544464229697327104,579847251405602955,6⟩,3544457632627560448)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,4071394182192697344,10977527380344971,6⟩,1729522238518988800)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨57,4071394182192697344,146085516201459851,6⟩,1189088221618769920)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨53,3062587796941180928,14918177054294155,6⟩,720715853267472384)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨60,3062587796941180928,1158832482406400139,6⟩,756727195541442560)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,3062587796941180928,5911046519029899,6⟩,3062569792438276096)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F204
