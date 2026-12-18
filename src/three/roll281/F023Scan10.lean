import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,16897711550995898368,1158832479185159371,6⟩,9980164930900336640)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨36,16897711550995898368,5911043297789131,6⟩,16897693821370900480)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨20,16897711550995898368,5910974579360971,6⟩,16897711550725365760)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,16762602531383681024,217580157064725707,6⟩,13880296570809753600)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,16762602531383681024,1226386473595716811,6⟩,9845055911288119296)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,16762602531383681024,73466068500497611,6⟩,16762582740174381056)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨53,4252166816013492224,64176294757418187,6⟩,1945760719405326336)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨63,4252166816013492224,9278541132357453003,6⟩,1369722314860535808)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨53,12322617279540895744,32651097365824715,6⟩,10016211182932729856)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨60,12322617279540895744,1176565402717930699,6⟩,9944699083834793984)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F023
