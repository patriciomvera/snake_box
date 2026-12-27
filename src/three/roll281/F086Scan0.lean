import F086Start
namespace C24Bank.F086
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨51,1009984185781452800,1204712900590096523,6⟩,432397533571186688)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨63,1009984185781452800,10425833137631187083,6⟩,433523433478029312)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨51,10089241034560372736,1169247053524553867,6⟩,9511654382350106624)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨57,10089241034560372736,1311110441786724491,6⟩,9512778083200139264)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨45,10235572838077825024,1166467625568489611,6⟩,10235570639054569472)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨51,1009421098386980864,1213720099844837515,6⟩,432397396130136064)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨63,1009421098386980864,10434840336885928075,6⟩,432960346083557376)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,9944562741909913600,1178817202732716171,6⟩,9367539039653068800)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨58,9944562741909913600,1464795779070742667,6⟩,9368097591492870144)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨34,9944562741909913600,1176565420098900107,6⟩,9944558343863402496)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F086
