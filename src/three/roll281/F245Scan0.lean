import F245Start
namespace C24Bank.F245
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,5800774240115364864,164099914140254347,6⟩,1153059149786911744)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨58,5800774240115364864,434315891782484107,6⟩,1189083823574356992)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨34,5800774240115364864,146085532810641547,6⟩,5800769567190946816)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨18,5800774240115364864,146085515631034507,6⟩,5800774240044061696)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,4936083060119835648,167477613860782219,6⟩,288367969791382528)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,4936083060119835648,1302384719958147211,6⟩,324379449506403328)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨36,4936083060119835648,149463284070776971,6⟩,4936065055616930816)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨20,4936083060119835648,149463215352348811,6⟩,4936083060115641344)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,5769249042723771392,166070238977228939,6⟩,1153059149786911744)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨58,5769249042723771392,436286216619458699,6⟩,1157558626182763520)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F245
