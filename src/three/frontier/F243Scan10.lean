import F243Start
namespace C24Bank.F243
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨18,69938233841029120,504403161050808459,6⟩,69938233836834816)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨10,69938233841029120,504403161050547339,6⟩,69938233841029120)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨54,48462572794680320,5998794706375442571,6⟩,11307600986772480)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨46,48462572794680320,5980850676610138251,6⟩,48457899870262272)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨53,39525673563591680,1382605088320684171,6⟩,3496739105674240)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨54,39525673563591680,1391612287575425163,6⟩,2370701755683840)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨36,39525673563591680,1373597957785419915,6⟩,39525261246731264)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨20,39525673563591680,1373597889066991755,6⟩,39525673559397376)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨45,66441718212592640,1369147065996705931,6⟩,66441580773639168)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨46,66441718212592640,1369182250368794763,6⟩,66437045288174592)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F243
