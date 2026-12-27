import F095Start
namespace C24Bank.F095
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,60825481740550144,12033618204401124491,6⟩,24796684721586176)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨53,60825481740550144,2819253366801089675,6⟩,20292947653165056)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨45,60825481740550144,2810281351918437515,6⟩,60807752115552256)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨29,60825481740550144,2810246168083219595,6⟩,60825481470017536)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨51,9281980903690600448,507217908099761291,6⟩,9245952106671636480)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,9281980903690600448,513973307540817035,6⟩,9241448369603215360)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,9293195922293915648,504414153448932491,6⟩,9293195922293915648)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨45,9293195922293915648,504440541727999115,6⟩,9293178192668917760)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨29,9293239902222155776,504403158903080075,6⟩,9293239901951623168)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨63,56869438668931072,13042424520932115595,6⟩,20840641649967104)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F095
