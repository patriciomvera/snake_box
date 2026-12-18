import F112Start
namespace C24Bank.F112
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,9294326219974639616,216210166666805387,6⟩,9294308490349641728)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,634460488887959552,12754194145870921867,6⟩,21970939565572096)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,634460488887959552,3539829308270887051,6⟩,597868604474523648)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨45,634460488887959552,3530857293388234891,6⟩,634458152425750528)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨29,634460488887959552,3530822109553016971,6⟩,634460488885862400)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,9839853243421687808,1238489898684563595,6⟩,9803261359008251904)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,9839853243421687808,1247497097939304587,6⟩,9802698271617974272)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨36,9839853243421687808,1229482768149299339,6⟩,9839852831104827392)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨20,9839853243421687808,1229482699430871179,6⟩,9839853243419590656)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨45,9866839656814870528,1225031876360585355,6⟩,9866837320352661504)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F112
