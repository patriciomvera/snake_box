import F280Start
namespace C24Bank.F280
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨12,345946370021262336,3602897296397734027,6⟩,345946370021262336)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨20,346017906995495936,3602879704481169547,6⟩,346017906989204480)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨12,346017906995495936,3602879704480125067,6⟩,346017906995495936)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,4903396641211683840,2481483396996432011,6⟩,290584447995352064)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨48,4903396641211683840,2463750473463660683,6⟩,4902270741304841216)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨36,4903396641211683840,2463469067206426763,6⟩,4903378774147732480)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨20,4903396641211683840,2463468998487998603,6⟩,4903396640939054080)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,4901426385095234560,2513008594388025483,6⟩,288614191878902784)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,4901426385095234560,2497245995692228747,6⟩,4900300485188391936)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨36,4921692514698925056,2458965605018009739,6⟩,4921674647634973696)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F280
