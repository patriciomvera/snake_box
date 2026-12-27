import F212Start
namespace C24Bank.F212
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,3535465826551337984,12947852154405003,6⟩,1225119080269222912)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,3535465826551337984,148055840975519883,6⟩,1157563024242906112)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,3679581014627193856,48413699219947659,6⟩,1369234268345078784)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,3544464229713056768,723953643325522059,6⟩,1166561427404624896)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨43,3544464229713056768,579847251342688395,6⟩,3544457632643290112)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,4071394182208427008,10977527317430411,6⟩,1729522238534718464)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨57,4071394182208427008,146085516138545291,6⟩,1189088221634499584)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨53,3062587796957959168,14918176991379595,6⟩,720715853284250624)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨60,3062587796957959168,1158832482343485579,6⟩,756727195558220800)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨36,3062587796957959168,5911046456115339,6⟩,3062569792455054336)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F212
