import F022Start
namespace C24Bank.F022
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,4680559652817084416,10016005571355886795,6⟩,32704097734893568)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,4680559652817084416,794885334314796235,6⟩,4643404955891277824)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,4680559652817084416,792642330594133195,6⟩,4680418915328729088)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨63,4673777864560091136,11745387828266157259,6⟩,25922309477900288)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨53,4673777864560091136,2531022990666122443,6⟩,4633245330472706048)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨45,4673777864560091136,2522050975783470283,6⟩,4673619397446729728)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨29,4673777864560091136,2522015791948252363,6⟩,4673777862410502144)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,13894933286510141440,218987531964794059,6⟩,13857778589584334848)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,13894933286510141440,225742931405849803,6⟩,13854400752422756352)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨43,13906148305113456640,216183777313965259,6⟩,13906007567625101312)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F022
