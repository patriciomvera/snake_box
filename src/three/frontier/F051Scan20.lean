import F051Start
namespace C24Bank.F051
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨34,3544534324066918400,579838470478905547,6⟩,3544529926020407296)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨48,3553541540501528576,579556978322325707,6⟩,3476980346836230144)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,3553541540501528576,588282702600356043,6⟩,1243194794219413504)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨54,3535808616968757248,632755748920639691,6⟩,3531305017341386752)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,3535808616968757248,623748549665898699,6⟩,1225461870686642176)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,3600399410362589184,576475047229669579,6⟩,3528324224138616832)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨34,3600399410362589184,576473964897910987,6⟩,3599273510455746560)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,3600364243170369536,576472848206414027,6⟩,3528289056946397184)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,3600364243170369536,576506933066875083,6⟩,1294503504331669504)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨45,3600365342681997312,576645471531974859,6⟩,1294504603843297280)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F051
