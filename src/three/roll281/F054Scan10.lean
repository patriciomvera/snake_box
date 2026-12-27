import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,12286029928199102464,1158832480258900171,6⟩,9980169326799364096)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨36,12286029928199102464,5911044371529931,6⟩,12286012198574104576)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨20,12286029928199102464,5910975653101771,6⟩,12286029928197005312)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,12150920908586885120,217580158138466507,6⟩,9268614948012957696)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,12150920908586885120,1226386474669457611,6⟩,9845060307187146752)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨40,12150920908586885120,73466069574238411,6⟩,12150896719331074048)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨53,4252171211644084224,64176295831158987,6⟩,1945765115035918336)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨63,4252171211644084224,9278541133431193803,6⟩,1369726712638611456)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨53,12322621675171487744,32651098439565515,6⟩,10016215578563321856)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨60,12322621675171487744,1176565403791671499,6⟩,9944703479733821440)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F054
