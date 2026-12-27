import F013Start
namespace C24Bank.F013
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨51,883988745316204544,3470586463110844619,6⟩,306402093105938432)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨36,886521951387123712,3467771919502168267,6⟩,886521951387123712)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨43,922962034476449792,3458949232042463435,6⟩,346496884126515200)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨40,922960934964822016,3458802996995969227,6⟩,922956536918310912)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨43,922960934964822016,3458810693577363659,6⟩,346495784614887424)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨36,922970761849995264,3458799904619516107,6⟩,922970761849995264)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F013
