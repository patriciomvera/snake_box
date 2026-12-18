import F093Start
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,17370449115832385536,12947848996111499,6⟩,15060102369550270464)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,17370449115832385536,148055837817226379,6⟩,14992546313523953664)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,8291192267053465600,48413696061654155,6⟩,5980845520771350528)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨63,8291192267053465600,9262778533661688971,6⟩,1373663239412383744)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,8156075482139328512,723953640167228555,6⟩,5778172679830896640)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨63,8156075482139328512,9803210488946148491,6⟩,1238546454498246656)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,8156075482139328512,579847248184394891,6⟩,8156073283116072960)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨53,17906377471489474560,10977524159136907,6⟩,15564505527815766016)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨57,17906377471489474560,146085512980251787,6⟩,15024071510915547136)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨53,16897571086237958144,14918173833086091,6⟩,14555699142564249600)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F093
