import F121Start
namespace C24Bank.F121
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,2089739582953226240,63894820791304331,6⟩,2017681988915298304)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,2089739582953226240,207728533890449547,6⟩,1441219037555064832)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨60,937064368414130176,3521814909681713291,6⟩,864989182190157824)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,937064368414130176,2513008593150722187,6⟩,288543823015968768)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨45,937064368414130176,2368928589446955147,6⟩,937044577204830208)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨29,937064368414130176,2368893405611737227,6⟩,937064368380575744)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨36,2234100992914227200,63050602019602571,6⟩,2234083400728182784)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,2234100992914227200,63085717672214667,6⟩,2234081201704927232)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨29,2234136245468921856,63050396400140427,6⟩,2234136245435367424)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨48,3819121977304547328,57139421350248587,6⟩,3747064383266619392)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F121
