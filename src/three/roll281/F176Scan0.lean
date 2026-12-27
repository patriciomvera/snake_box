import F176Start
namespace C24Bank.F176
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨54,15564545110690497536,28991923140206731,6⟩,10952858817381008384)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨58,15564545110690497536,299207900782436491,6⟩,10376393941846066176)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨34,15564545110690497536,10977541810593931,6⟩,15564540437766079488)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨18,15564545110690497536,10977524630986891,6⟩,15564545110619194368)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨58,14429636922244858880,370139594913521803,6⟩,9241485753400427520)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,14429636922244858880,1234830723368657035,6⟩,9817933311631426560)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨40,14429636922244858880,81910318273437835,6⟩,14429612732989047808)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨24,14429636922244858880,81909218778587275,6⟩,14429636922177750016)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,15060141952425001984,30962247977181323,6⟩,10448455659115512832)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨58,15060141952425001984,301178225619411083,6⟩,10376393941846066176)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F176
