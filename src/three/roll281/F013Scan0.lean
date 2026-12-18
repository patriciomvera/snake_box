import F013Start
namespace C24Bank.F013
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨58,19992643369172992,13546827679398908107,6⟩,18862345348710400)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,19992643369172992,13260849103060881611,6⟩,18303793508909056)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,19992643369172992,13258606099340218571,6⟩,19986046299406336)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨27,19992643369172992,13258597303381414091,6⟩,19992643268509696)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,290217417238642688,12736179746472218827,6⟩,289091517331800064)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨51,290217417238642688,12720417147776422091,6⟩,288528567378378752)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,310474819468787712,12682286084525150411,6⟩,310468222399021056)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨27,310483615427592192,12682136553225474251,6⟩,310483615326928896)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨58,55597031013744640,4467570830619988171,6⟩,54466732993282048)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨51,55597031013744640,4181592254281961675,6⟩,18442334087938048)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F013
