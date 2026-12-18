import F307Start
namespace C24Bank.F307
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,219338499545895936,13862079655201243275,6⟩,218775412153521152)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨24,228345698783855616,13853072456229617803,6⟩,156288104645264384)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨12,228345698783855616,13853072456212844683,6⟩,228328106597811200)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨24,228345698987282432,13853072456027504779,6⟩,156288104647364608)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨10,228345698987282432,13853072456010728587,6⟩,228341300940771328)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F307
