import F035Start
namespace C24Bank.F035
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,32708495244795904,11168927079100072139,6⟩,28187303431380992)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨48,32708495244795904,10016287049469935819,6⟩,27078995710582784)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨40,32708495244795904,10016006674004852939,6⟩,32686505012240384)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨24,32708495244795904,10016005574510002379,6⟩,32708495244795904)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨48,1176623900125306880,9944792405385429195,6⟩,1170994400591093760)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,1176623900125306880,9953518129663459531,6⟩,1172120163056885760)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,1185876290473041920,9943951278990180555,6⟩,1185854300240486400)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨45,1185876290473041920,9943985363850641611,6⟩,1185858560848035840)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨24,1185912574339981312,9943947980505628875,6⟩,1185912574339981312)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨48,1238550576878329856,9803491967076679883,6⟩,1161989383213031424)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F035
