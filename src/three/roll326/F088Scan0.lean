import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨60,4680419188331773952,1945555039225431179,6⟩,64211977822535680)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨48,4680419188331773952,792915009595294859,6⟩,4674789688797560832)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨40,4680419188331773952,792634634130211979,6⟩,4680401596145729536)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨60,4671659378656411648,4179340454401197195,6⟩,55452168147173376)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨53,4671659378656411648,3035426149049091211,6⟩,4631126844569026560)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨45,4671659378656411648,3026454134166439051,6⟩,4671641649031413760)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨29,4671659378656411648,3026418950331221131,6⟩,4671659378385879040)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨48,5824334593195507712,721420365510788235,6⟩,5818705093661294592)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,5824334593195507712,730146089788818571,6⟩,5783802059108122624)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨40,5833586983543242752,720579239115539595,6⟩,5833569391357198336)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F088
