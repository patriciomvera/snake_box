import F236Start
namespace C24Bank.F236
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨53,5750830659589637120,9025000552042635,6⟩,5714238912617251840)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,5741823443155026944,17955916124299,6⟩,5740693145201673216)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨54,5741823443155026944,18032337245737099,6⟩,1092982727797638144)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨53,5732534786103444480,13528462740459659,6⟩,5695943039131059200)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,5732534786103444480,22535661995200651,6⟩,1083694070746055680)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨48,5732534786103444480,4802738462429323,6⟩,5658788342205252608)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F236
