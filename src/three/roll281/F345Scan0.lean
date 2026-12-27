import F345Start
namespace C24Bank.F345
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨18,1658872036627321856,9268408035283599499,6⟩,1657746136653370368)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨24,505950532003955712,9268408035564355723,6⟩,433892937865364480)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨12,505950532003955712,9268408035547582603,6⟩,505932939817911296)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨60,505950532003955712,10421329540154425483,6⟩,433875345779983360)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
end C24Bank.F345
