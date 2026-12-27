import F175Start
namespace C24Bank.F175
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨27,5837042611499828224,623748549064040587,6⟩,5837042611432719360)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨60,217614602857612288,15033015556701724811,6⟩,145539416633639936)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨58,217614602857612288,14168324428246589579,6⟩,144426710799221760)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨46,217614602857612288,13880164420839055499,6⟩,217592337747149824)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨30,217614602857612288,13880094053168619659,6⟩,217614602786309120)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨58,1226482492979282944,10133099162122625163,6⟩,1153294600920892416)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨57,1226482492979282944,9988983974046769291,6⟩,1154422699918099456)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,1226482492979282944,9844877582063935627,6⟩,1226475895909516288)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨27,1226482492979282944,9844868786105131147,6⟩,1226482492912174080)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
end C24Bank.F175
