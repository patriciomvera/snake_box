import F279Start
namespace C24Bank.F279
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨54,48462572729668608,5998794705972789387,6⟩,11307600921760768)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨46,48462572729668608,5980850676207485067,6⟩,48457899805250560)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,39525673498579968,1382605087918030987,6⟩,3496739038565376)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,39525673498579968,1391612287172771979,6⟩,2370701690672128)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,39525673498579968,1373597957382766731,6⟩,39525261181719552)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨20,39525673498579968,1373597888664338571,6⟩,39525673492288512)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨45,66441718147580928,1369147065594052747,6⟩,66441580708627456)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨46,66441718147580928,1369182249966141579,6⟩,66437045223162880)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨36,66441718147580928,1369111949941440651,6⟩,66441305830720512)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨12,66441718147580928,1369111881221968011,6⟩,66441718147580928)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F279
