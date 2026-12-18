import F125Start
namespace C24Bank.F125
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨36,75469670861504512,16154411933171237003,6⟩,75451803797553152)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨20,75469670861504512,16154411864452808843,6⟩,75469670861504512)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨48,73217939768344576,16150752689754521739,6⟩,34445823574016)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨51,73217939768344576,16152723014591496331,6⟩,72092039861501952)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,75751145839263744,16149908470982819979,6⟩,75733278775312384)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨20,75751214557691904,16149908264827535499,6⟩,75751214557691904)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,80796804701224960,16140954941639409803,6⟩,8734812616785920)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨36,80796804701224960,16140953910847258763,6⟩,76292930195947520)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨40,80788077327679488,16140939548476620939,6⟩,8726085243240448)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,80788077327679488,16140947245058015371,6⟩,80783679281168384)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F125
