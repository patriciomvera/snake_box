import F095Start
namespace C24Bank.F095
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,56869438668931072,3828059683332080779,6⟩,20277554255495168)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨45,56869438668931072,3819087668449428619,6⟩,56867102206722048)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨29,56869438668931072,3819052484614210699,6⟩,56869438633279488)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,9262262193202659328,1526720273745757323,6⟩,9225670308789223424)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,9262262193202659328,1535727473000498315,6⟩,9226233121301594112)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨36,9262262193202659328,1517713143210493067,6⟩,9262261780885798912)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨20,9262262193202659328,1517713074492064907,6⟩,9262262193196367872)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨45,9289248606595842048,1513262251421779083,6⟩,9289246270133633024)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨36,9289248606595842048,1513227135769166987,6⟩,9289248194278981632)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨29,9289283859149488128,1513209475668952203,6⟩,9289283859113836544)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F095
