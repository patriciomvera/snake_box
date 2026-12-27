import F269Start
namespace C24Bank.F269
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,4673712166597038080,2531022992947839115,6⟩,4633179632509652992)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨45,4673712166597038080,2522050978065186955,6⟩,4673694436972040192)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,4671495551155441664,218987534246510731,6⟩,4634340854229635072)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨53,4671495551155441664,225742933687566475,6⟩,4630963017068056576)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨43,4682710569758756864,216183779595681931,6⟩,4682706171712245760)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨45,4682710569758756864,216210167874748555,6⟩,4682692840133758976)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨53,58070105332912128,3539829309478830219,6⟩,21478220919476224)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,58070105332912128,3530857294596178059,6⟩,58067768870703104)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,49027721706082304,5854679517947265163,6⟩,11872749898174464)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨46,49027721706082304,5836735488181960843,6⟩,49023048781664256)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F269
