import F334Start
namespace C24Bank.F334
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨20,72188573748564992,9825728489164144779,6⟩,72188573478032384)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨36,1234046908867023872,9821225233133109387,6⟩,1234029179242025984)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨46,1234046908867023872,9821295533157810315,6⟩,1234024918634468352)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨20,1234117346329629696,9821224889540968587,6⟩,1234117346059097088)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,1238546110452077568,9803210851803496587,6⟩,1234024781199709184)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨46,1238546110452077568,9803281151828197515,6⟩,1238528518266033152)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,1238545079659925504,9803216005764251787,6⟩,1166467694412697600)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨46,1238545079659925504,9803285274996801675,6⟩,1238527487473881088)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨10,1238545079659925504,9803214906252625035,6⟩,1238545079592816640)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨20,1238621220767798272,9803210491031748747,6⟩,1234117620869895168)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F334
