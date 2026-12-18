import F026Start
namespace C24Bank.F026
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨29,192435651103170560,6052837900058379467,6⟩,192435648920027136)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨20,192435651103170560,6052837899522557131,6⟩,192435651101073408)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,2451008457221873664,4962966789429413067,6⟩,144602360613707776)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,2451008457221873664,4956211389988357323,6⟩,2450445507268452352)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨53,2452978713338322944,4931441592037819595,6⟩,146572616730157056)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨48,2452978713338322944,4922715867759789259,6⟩,2452415763384901632)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨36,2452978713338322944,4922434461502555339,6⟩,2452960983713325056)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨20,2452978713338322944,4922434392784127179,6⟩,2452978713067790336)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F026
