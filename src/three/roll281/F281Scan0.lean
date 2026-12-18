import F281Start
namespace C24Bank.F281
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,5800774240318788608,164099913737601163,6⟩,1153059149990335488)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨58,5800774240318788608,434315891379830923,6⟩,1189083823844889600)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨34,5800774240318788608,146085532407988363,6⟩,5800769567394370560)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨18,5800774240318788608,146085515228381323,6⟩,5800774240314594304)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,4936083060323259392,167477613458129035,6⟩,288367969994806272)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,4936083060323259392,1302384719555494027,6⟩,324379449441391616)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨36,4936083060323259392,149463283668123787,6⟩,4936065055820354560)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨20,4936083060323259392,149463214949695627,6⟩,4936083060048532480)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,5769249042927195136,166070238574575755,6⟩,1153059149990335488)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨58,5769249042927195136,436286216216805515,6⟩,1157558626453296128)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F281
