import F127Start
namespace C24Bank.F127
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,217368244032634880,13884879127233740939,6⟩,144184750087864320)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨36,217368244032634880,13884597720976507019,6⟩,217350376968683520)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨20,217368244032634880,13884597652258078859,6⟩,217368244032634880)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,73253124677304320,13880938477559791755,6⟩,69630732533760)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,73253124677304320,14024772190658936971,6⟩,1193331582566400)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨36,217614534638305280,13880094258788089995,6⟩,217596667574353920)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,217614534638305280,13880129374440702091,6⟩,217594743429005312)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨20,217649787191951360,13880094052632805515,6⟩,217649787191951360)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨29,217649787191951360,13880094053168627851,6⟩,217649787158396928)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨48,220746132734607360,13874746028072157323,6⟩,144184939069308928)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F127
