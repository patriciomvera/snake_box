import F042Start
namespace C24Bank.F042
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,350609192670994432,2449993383054164171,6⟩,350450725557633024)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,9571483139107463168,144959614398513355,6⟩,9565853639573250048)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,9571483139107463168,146929939235487947,6⟩,9534328442181656576)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,9571483139107463168,153685338676543691,6⟩,9530950605020078080)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨40,9582978533175861248,144118488003264715,6⟩,9582956542943305728)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨43,9582978533175861248,144126184584659147,6⟩,9582833397640994816)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨45,9582978533175861248,144152572863725771,6⟩,9582820066062499840)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F042
