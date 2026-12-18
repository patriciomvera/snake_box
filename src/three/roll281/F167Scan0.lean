import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨60,68207603612910592,2089670227804594315,6⟩,63686411799495680)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨48,68207603612910592,937030198174457995,6⟩,63141054032118784)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨40,68207603612910592,936749822709375115,6⟩,68187812403610624)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨60,50405409773847552,6629298652194054283,6⟩,45884217960432640)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨54,50405409773847552,5494391546096689291,6⟩,9872738245411840)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨46,50405409773847552,5476447516331384971,6⟩,50387542709896192)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨30,50405409773847552,5476377148660949131,6⟩,50405409769653248)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨48,1203115792041772032,866098504043372683,6⟩,1198049242460980224)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨54,1203115792041772032,883831427576144011,6⟩,1162583120513336320)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨34,1203115792041772032,865817046246531211,6⟩,1203115517163865088)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F167
