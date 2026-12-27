import F072Start
namespace C24Bank.F072
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,648728370963816448,4646025966659846347,6⟩,72267618660392960)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,648728370963816448,4787889354922016971,6⟩,207825565655040)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨57,650944985868541952,7093169414182289611,6⟩,2424440470380544)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨45,650944985868541952,6949089410478522571,6⟩,650784457170878464)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨29,650944985868541952,6949054226643304651,6⟩,650944985834979328)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨45,795060174481268736,4643246538703782091,6⟩,794899645783605248)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨29,795095358316486656,4643211217431707851,6⟩,795095358282924032)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,2882513923580633088,4637300242381816011,6⟩,2306053171277209600)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨57,2882513923580633088,4779163630643986635,6⟩,207963006705664)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨57,2884764623865913344,4850658274728493259,6⟩,2458663291985920)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F072
