import F273Start
namespace C24Bank.F273
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨36,38960524521639936,1517713145492177035,6⟩,38960112204779520)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨20,38960524521639936,1517713076773748875,6⟩,38960524515348480)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨45,65876569170640896,1513262253703463051,6⟩,65874232708431872)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨46,65876569170640896,1513297438075551883,6⟩,65876294292733952)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,65876569170640896,1513227138050850955,6⟩,65876156853780480)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨12,65876569170640896,1513227069331378315,6⟩,65876569170640896)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨20,65982191005335552,1513209477414813835,6⟩,65982190999044096)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨12,65982191005335552,1513209477413769355,6⟩,65982191005335552)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,2360020843652714496,363384197282300043,6⟩,2323992046633750528)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨53,2360020843652714496,370139596723355787,6⟩,18148899979005952)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F273
