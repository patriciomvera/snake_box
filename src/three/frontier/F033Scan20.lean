import F033Start
namespace C24Bank.F033
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨45,1222045824980361216,720613327130083531,6⟩,1221887357866999808)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨48,3544534323546824704,580119930356121803,6⟩,3467973129881526272)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨54,3544534323546824704,597852853888893131,6⟩,3540030723919454208)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨34,3544534323546824704,579838472559280331,6⟩,3544529925500313600)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨18,3544534323546824704,579838455379673291,6⟩,3544534323546824704)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨48,3553541539981697024,579556980402700491,6⟩,3476980346316398592)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨53,3553541539981697024,588282704680730827,6⟩,1243194793699581952)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨54,3535808616448925696,632755751001014475,6⟩,3531305016821555200)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨53,3535808616448925696,623748551746273483,6⟩,1225461870166810624)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨40,3600399409842757632,576475049310044363,6⟩,3528324223618785280)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F033
