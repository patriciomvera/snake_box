import F236Start
namespace C24Bank.F236
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨54,846406404775609344,4629788380819918987,6⟩,804748108218237952)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,5548153695512036352,29689766776971,6⟩,4971692943208612864)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨57,5548153695512036352,144136081749610635,6⟩,4971129993255191552)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,5404038490256310272,31888790032523,6⟩,4827577737952886784)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨34,5404038490256310272,23109876879499,6⟩,5402912315471560704)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨58,5404038490256310272,288253468848722059,6⟩,214765819551547392)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨10,5404038490256310272,23092697011339,6⟩,5404038490189201408)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨57,5259650640476636160,216191476764283019,6⟩,4682626938219791360)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨58,5259650640476636160,360306664840138891,6⟩,70377969771873280)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨48,5259650640476636160,72357763665137803,6⟩,5253458190989001728)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F236
