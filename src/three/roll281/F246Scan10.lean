import F246Start
namespace C24Bank.F246
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨58,5835838765437030400,432360960108298379,6⟩,1223026847035691008)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨10,5835838765437030400,144130583956587659,6⟩,5835838765369921536)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨46,4971134253863797760,144240535119364235,6⟩,359443562511991808)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨36,4971134253863797760,144170235094663307,6⟩,4966630379358520320)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,4971134253863797760,1297091670982033547,6⟩,354944635809039360)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨12,4971134253863797760,144170166375190667,6⟩,4971134253863797760)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨36,6115118927960085504,144152780347572363,6⟩,6110615053454808064)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨53,6115118927960085504,153159910882836619,6⟩,6074586531313751040)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F246
