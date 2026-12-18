import F276Start
namespace C24Bank.F276
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨45,3529432806473076736,288280956035432587,6⟩,1223572067634384896)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,3529432806473076736,432360959739199627,6⟩,1223026847305961472)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨45,3529415214287032320,288273259454038155,6⟩,1223572067634384896)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,3529415214287032320,432353263157805195,6⟩,1223009255119917056)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨45,2520608829036560384,288288652616827019,6⟩,214765682383912960)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨36,2520608829036560384,288253536964214923,6⟩,2516104817092329472)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨60,2520608829036560384,1441174972851585163,6⟩,210262219927060480)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨12,2520608829036560384,288253468244742283,6⟩,2520608828768124928)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨45,2520610753181908992,288357921849376907,6⟩,214765407506006016)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,2520610753181908992,288322806196764811,6⟩,2516107016115585024)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F276
