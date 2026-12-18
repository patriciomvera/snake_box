import F235Start
namespace C24Bank.F235
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨58,5226566335592662016,365073047747592331,6⟩,38415166748230656)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨40,5226566335592662016,76843771107508363,6⟩,5226542146336850944)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨45,5732606254355055616,4538993111761035,6⟩,5732604055331800064)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨34,5732571052803097600,4503963358494859,6⟩,5731440754849743872)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨46,5732571052803097600,4574314922803339,6⟩,1120880636329198592)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨45,5732534786099250176,4556447858851979,6⟩,5732532587075994624)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨46,5732534786099250176,4591632230940811,6⟩,1120844369625351168)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,5732534786099250176,4522362998390923,6⟩,5660470594991555584)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F235
