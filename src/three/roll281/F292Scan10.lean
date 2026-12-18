import F292Start
namespace C24Bank.F292
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨20,4683874746696471552,592786303235424395,6⟩,4683874746423841792)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨60,4701854029554390016,4047047217427546251,6⟩,18092824634594304)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨45,4701854029554390016,2894160897192788107,6⟩,4701834238345090048)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨36,5854775465441760256,588282909765435531,6⟩,5854757598377808896)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨45,5854775465441760256,588318025418047627,6⟩,5854755674232460288)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨20,5854810718532277248,588282703610151051,6⟩,5854810718259647488)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F292
