import F093Start
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,16897571086237958144,1158832479185192075,6⟩,9980024466142396416)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨36,16897571086237958144,5911043297821835,6⟩,16897553081735053312)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨20,16897571086237958144,5910974579393675,6⟩,16897571085967425536)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,16762462066625740800,217580157064758411,6⟩,13880156106051813376)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,16762462066625740800,1226386473595749515,6⟩,9844915446530179072)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,16762462066625740800,73466068500530315,6⟩,16762442275416440832)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨53,4252026076377645056,64176294757450891,6⟩,1945619979769479168)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨63,4252026076377645056,9278541132357485707,6⟩,1369722314860527616)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨53,12322476539905048576,32651097365857419,6⟩,10016070443296882688)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨60,12322476539905048576,1176565402717963403,6⟩,9944558344198946816)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F093
