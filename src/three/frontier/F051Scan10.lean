import F051Start
namespace C24Bank.F051
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,1222045825500192768,720613325049708747,6⟩,1221887358386831360)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨60,96571429120647168,13258597304253825227,6⟩,19992643269304320)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,96571429120647168,12114682998901719243,6⟩,91504742098804736)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨45,96571429120647168,12105710984019067083,6⟩,96551500472385536)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨29,96571429120647168,12105675800183849163,6⟩,96571429118541824)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨54,1231513720126971904,9853875985961730251,6⟩,1225884220592758784)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨53,1231513720126971904,9844868786706989259,6⟩,1226447033105129472)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨45,1258500133519106048,9800008712293728459,6⟩,1258480204870844416)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨48,3544534324066918400,580119928275747019,6⟩,3467973130401619968)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨54,3544534324066918400,597852851808518347,6⟩,3540030724439547904)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F051
