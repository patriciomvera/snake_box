import F024Start
namespace C24Bank.F024
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨53,3463746627333791744,911978924609651915,6⟩,1153399881051676672)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨40,3527180751675072512,864703223150167243,6⟩,3527163159489028096)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨45,3527180751675072512,864737308010628299,6⟩,1221320012836372480)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨45,3527181851186700288,864875846475728075,6⟩,1221321112348000256)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F024
