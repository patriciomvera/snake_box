import F170Start
namespace C24Bank.F170
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,15024111093671789568,164099911992778891,6⟩,10376396003343336448)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨58,15024111093671789568,434315889635008651,6⟩,10412420677130781696)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨34,15024111093671789568,146085530663166091,6⟩,15024106420747371520)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨18,15024111093671789568,146085513483559051,6⟩,15024111093600486400)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,14159419913676260352,167477611713306763,6⟩,9511704823347807232)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,14159419913676260352,1302384717810671755,6⟩,9547716303062828032)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨36,14159419913676260352,149463281923301515,6⟩,14159401909173355520)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨20,14159419913676260352,149463213204873355,6⟩,14159419913672066048)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,14992585896280196096,166070236829753483,6⟩,10376396003343336448)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨58,14992585896280196096,436286214471983243,6⟩,10380895479739188224)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F170
