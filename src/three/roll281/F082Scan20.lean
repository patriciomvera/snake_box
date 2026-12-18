import F082Start
namespace C24Bank.F082
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨58,16897557891492347904,294141350932172939,6⟩,11709406722647916544)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,16897557891492347904,5910991960330379,6⟩,16897553218567929856)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨18,16897557891492347904,5910974780723339,6⟩,16897557891425239040)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨57,16755693420898680832,220957856987402379,6⟩,13873387460324753408)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨58,16755693420898680832,365073045063258251,6⟩,11567542252054249472)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,16755693420898680832,76843768423174283,6⟩,16755686823828914176)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨45,17261750931847118848,4538990427426955,6⟩,14955905723610169344)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,17261786099039338496,4503960674160779,6⟩,17260655801085984768)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
end C24Bank.F082
