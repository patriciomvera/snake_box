import F156Start
namespace C24Bank.F156
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨57,4681306493406937088,720575941402730635,6⟩,4680741344430260224)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,4681306493406937088,9799832790181650571,6⟩,33591677960585216)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,4681306493406937088,578712553140560011,6⟩,4643588846527709184)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨43,4681306493406937088,576469549419896971,6⟩,4681299896337170432)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,14608374768127180800,18014399403171979,6⟩,9956156078175551488)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨51,14605841476156915712,3377700610023563,6⟩,13992788976881106944)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨48,14605841476156915712,1407375773048971,6⟩,14600774926576123904)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨54,14605841476156915712,19140299305820299,6⟩,9953622786205286400)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨34,14605841476156915712,1125917976207499,6⟩,14605836803232497664)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨43,14627430386972491776,13195028767883,6⟩,14050967435645812736)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F156
