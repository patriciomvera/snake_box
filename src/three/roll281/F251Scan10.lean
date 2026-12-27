import F251Start
namespace C24Bank.F251
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨34,5836805098734359552,12947868795043979,6⟩,5836800425809941504)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨18,5836805098734359552,12947851615436939,6⟩,5836805098663056384)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,5854810718330950656,876513080163467403,6⟩,1171062707752014848)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,5854810718330950656,588291500104777867,6⟩,5854804121261184000)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨58,4630963017134380032,513973310160142475,6⟩,18146700686529536)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨60,4630963017134380032,1378664438615277707,6⟩,19259406520947712)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,4630963017134380032,225744033520058507,6⟩,4630941026901824512)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨24,4630963017134380032,225742934025207947,6⟩,4630963017067271168)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨58,5783876825176609792,1018376468425638027,6⟩,1171060508728759296)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,5783876825176609792,730154888366948491,6⟩,5783872427130098688)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F251
