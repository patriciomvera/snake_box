import F332Start
namespace C24Bank.F332
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨46,1185854558278258688,9944026044707143819,6⟩,1185854283400351744)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨34,1185854558278258688,9943955693142835339,6⟩,1184728383493509120)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨10,1185854558278258688,9943955675962967179,6⟩,1185854558211149824)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨46,32933002131801088,9944039238846677131,6⟩,32932727253894144)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨36,32933002131801088,9943968938821976203,6⟩,28428990187570176)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,32933002131801088,11096890374709346443,6⟩,28429402235995136)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨12,32933002131801088,9943968870102503563,6⟩,32933001863365632)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨46,32937262739358720,9944073323707138187,6⟩,32932589814940672)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨36,32937262739358720,9944003023682437259,6⟩,28433388234081280)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,32937262739358720,11096924459569807499,6⟩,28433662843552768)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F332
