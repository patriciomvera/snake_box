import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,12758907957793529856,12947850069819595,6⟩,10448561211511414784)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,12758907957793529856,148055838890934475,6⟩,10381005155485097984)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,3679651109014609920,48413697135362251,6⟩,1369304362732494848)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨63,3679651109014609920,9262778534735397067,6⟩,1373667362312560640)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,3544534324100472832,723953641240936651,6⟩,1166631521792040960)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨63,3544534324100472832,9803210490019856587,6⟩,1238550577398423552)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,3544534324100472832,579847249258102987,6⟩,3544386989542350848)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨53,13294836313450618880,10977525232845003,6⟩,10952964369776910336)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨57,13294836313450618880,146085514053959883,6⟩,10412530352876691456)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨53,12286029928199102464,14918174906794187,6⟩,9944157984525393920)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F054
