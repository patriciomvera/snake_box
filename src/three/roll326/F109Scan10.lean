import F109Start
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨63,62238353909612544,11673330235452997771,6⟩,26209556890648576)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨53,62238353909612544,2458965397852962955,6⟩,21705819822227456)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨45,62238353909612544,2449993382970310795,6⟩,62220624284614656)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨48,10436033804952928256,144959614314659979,6⟩,10430404305418715136)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,10436033804952928256,146929939151634571,6⟩,10398879108027121664)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,10436033804952928256,153685338592690315,6⟩,10395501270865543168)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,10447529199021326336,144118487919411339,6⟩,10447507208788770816)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨43,10447529199021326336,144126184500805771,6⟩,10447524800974815232)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨45,10447529199021326336,144152572779872395,6⟩,10447511469396328448)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
end C24Bank.F109
