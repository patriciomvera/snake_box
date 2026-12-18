import F016Start
namespace C24Bank.F016
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,1010124650535190528,1204712900590063819,6⟩,432537998324924416)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,1010124650535190528,10425833137631154379,6⟩,433523158595928064)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,10089381499314110464,1169247053524521163,6⟩,9511794847103844352)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,10089381499314110464,1311110441786691787,6⟩,9512918547953876992)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨45,10235713302831562752,1166467625568456907,6⟩,10235570366319951872)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨51,1009561838022819840,1213720099844804811,6⟩,432538135765975040)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨63,1009561838022819840,10434840336885895371,6⟩,432960346083557376)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,9944703481545752576,1178817202732683467,6⟩,9367679779288907776)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨58,9944703481545752576,1464795779070709963,6⟩,9368238331128709120)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨34,9944703481545752576,1176565420098867403,6⟩,9944699083499241472)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F016
