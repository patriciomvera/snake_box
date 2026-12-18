import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root180 : State × Nat := (⟨52,923043809566393344,3463268113984823435,6⟩,904747867359675392)
def list180 : List Nat := []
theorem cover180 : (collect 15 root180.1 root180.2).all list180.contains = true := by
  decide +kernel
#print axioms cover180
def root181 : State × Nat := (⟨44,923043809566393344,3458782106543497355,6⟩,922972272591111168)
def list181 : List Nat := []
theorem cover181 : (collect 15 root181.1 root181.2).all list181.contains = true := by
  decide +kernel
#print axioms cover181
def root182 : State × Nat := (⟨62,387133046095348736,16140901065032769675,6⟩,80817901616235520)
def list182 : List Nat := []
theorem cover182 : (collect 15 root182.1 root182.2).all list182.contains = true := by
  decide +kernel
#print axioms cover182
def root183 : State × Nat := (⟨59,387133046095348736,12105675798908805259,6⟩,96642073902711808)
def list183 : List Nat := [12111687259620680843, 12111687259637457035]
theorem cover183 : (collect 15 root183.1 root183.2).all list183.contains = true := by
  decide +kernel
#print axioms cover183
end C24
