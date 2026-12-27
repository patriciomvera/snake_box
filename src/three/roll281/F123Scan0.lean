import F123Start
namespace C24Bank.F123
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,12754263620827742208,30962248516157579,6⟩,10448420474172997632)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,12754263620827742208,166070237337272459,6⟩,10376360818519310336)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨57,3539889987000467456,741968039687274635,6⟩,1161987184692035584)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨63,3539889987000467456,9821224888466194571,6⟩,1234046977786773504)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨43,3539889987000467456,597861647704440971,6⟩,3539883389930700800)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨27,3539889987000467456,597852851745636491,6⟩,3539889986966913024)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨53,13258666779093237760,28991923679182987,6⟩,10952823632438493184)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨57,13258666779093237760,164099912500297867,6⟩,10376360818519310336)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨57,12114751374212726784,235594556584804491,6⟩,9232445413638799360)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,12114751374212726784,1244400873115795595,6⟩,9808890772812988416)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F123
