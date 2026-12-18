import F027Start
namespace C24Bank.F027
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,3603648469672140800,352406670908867787,6⟩,1297242373063974912)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,3603648469672140800,9566771508508902603,6⟩,1297664720822607872)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,11674098933199544320,320881473517274315,6⟩,9367692836591378432)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨60,11674098933199544320,1464795778869380299,6⟩,9368238331531370496)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,11674098933199544320,311874342982010059,6⟩,11674081203574546432)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨20,11674098933199544320,311874274263581899,6⟩,11674098932929011712)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F027
