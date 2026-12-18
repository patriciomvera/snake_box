import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,5906338093729054720,578712552821780683,6⟩,5868620446849826816)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,5906338093729054720,576469549101117643,6⟩,5906190759170932736)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,13906143904447856640,504403158835949771,6⟩,9293327588000006144)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨60,13906143904447856640,1369094287291085003,6⟩,9289954286393098240)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨48,13906143904447856640,216454257660948683,6⟩,13900514404913643520)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,13906143904447856640,216173882195865803,6⟩,13906139506401345536)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨58,5833715350781558784,1008806317101445323,6⟩,1220899034333708288)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨63,5833715350781558784,9943947977804509387,6⟩,1185859797846851584)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,5833715350781558784,722827740763418827,6⟩,5796560653855752192)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,5833715350781558784,720584737042755787,6⟩,5833570215246692352)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F001
