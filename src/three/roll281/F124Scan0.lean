import F124Start
namespace C24Bank.F124
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨45,13766113179385987072,18050064995893387,6⟩,11460267971149037568)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨53,13766113179385987072,27022079878545547,6⟩,11459707220216774656)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨45,12622197774522253312,18067519742984331,6⟩,10316352566285303808)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨40,12622197774522253312,18033434882523275,6⟩,12550133583414558720)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨60,12622197774522253312,1170953839977742475,6⟩,10244297171270631424)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨43,13486928622834941952,18027885784776843,6⟩,12910465671508262912)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨40,13486928622834941952,18020189203382411,6⟩,13414851237587714048)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨58,13486928622834941952,306249465843466379,6⟩,12838410276493590528)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F124
