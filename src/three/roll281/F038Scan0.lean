import F038Start
namespace C24Bank.F038
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨58,141783347251904512,864691130501972171,6⟩,68595455260622848)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,141783347251904512,9799832791205036235,6⟩,105613812744585216)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,141783347251904512,578712554163945675,6⟩,104065700372676608)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨43,141783347251904512,576469550443282635,6⟩,141636012693782528)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨58,9294510662510444544,504403160178114763,6⟩,9293380364557090816)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨48,9294510662510444544,216454259003113675,6⟩,9288881162976231424)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨40,9294510662510444544,216173883538030795,6⟩,9294488672277889024)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨58,69160604237299712,1008806318443610315,6⟩,68030306283945984)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨63,69160604237299712,9943947979146674379,6⟩,32991069729980416)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨51,69160604237299712,722827742105583819,6⟩,32005907311493120)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F038
