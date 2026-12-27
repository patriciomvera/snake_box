import F042Start
namespace C24Bank.F042
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨58,2375568762429775872,864691129981878475,6⟩,2374438464476422144)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,2375568762429775872,9799832790684942539,6⟩,33556218708762624)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,2375568762429775872,578712553643851979,6⟩,2337851115550547968)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨43,2375568762429775872,576469549923188939,6⟩,2375421427871653888)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨58,69160604239405056,1008806317923516619,6⟩,68030306286051328)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨63,69160604239405056,9943947978626580683,6⟩,32991069732085760)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨51,69160604239405056,722827741585490123,6⟩,32005907313598464)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨43,69160604239405056,720584737864827083,6⟩,69015468704538624)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨63,350609192670994432,11673330235536851147,6⟩,314439658163675136)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨53,350609192670994432,2458965397936816331,6⟩,310076658583609344)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F042
