import F031Start
namespace C24Bank.F031
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨58,62096242029887488,2810246171237302475,6⟩,60965944076533760)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,62096242029887488,2522297270062301387,6⟩,56466742495674368)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨40,62096242029887488,2522016894597218507,6⟩,62074251797331968)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨24,62096242029887488,2522015795102367947,6⟩,62096242029887488)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨58,60118220628295680,3314649329502798027,6⟩,58987922674941952)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,60118220628295680,3028670753164771531,6⟩,22963523702489088)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨43,60118220628295680,3026427749444108491,6⟩,59973085093429248)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨48,348075917896318976,2450802625977794763,6⟩,342446418362105856)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,348075917896318976,2452772950814769355,6⟩,310921220970512384)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨40,350599297082064896,2449961499582546123,6⟩,350577306849509376)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F031
