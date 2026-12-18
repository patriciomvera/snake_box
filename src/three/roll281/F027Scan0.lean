import F027Start
namespace C24Bank.F027
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,12686845968125009920,301178225147528395,6⟩,10376499221842894848)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,12686845968125009920,436286213968643275,6⟩,10381000759854505984)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,3607589119346089984,336644072213071051,6⟩,1297242373063974912)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨63,3607589119346089984,9551008909813105867,6⟩,1301605370496557056)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨53,12718371165516603392,299207900310553803,6⟩,10376499221842894848)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨57,12718371165516603392,434315889131668683,6⟩,10412525957246099456)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨53,11709564780265086976,303148549984502987,6⟩,9367692836591378432)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨60,11709564780265086976,1447062855336608971,6⟩,9403704178596913152)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨36,11709564780265086976,294141419449238731,6⟩,11709547050640089088)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨20,11709564780265086976,294141350730810571,6⟩,11709564779994554368)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F027
