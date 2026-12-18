import F276Start
namespace C24Bank.F276
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,2520610753181908992,1441244242084135051,6⟩,210264144072409088)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨12,2520610753181908992,288322737477292171,6⟩,2520610752913473536)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨36,3655553043651366912,288305488888627339,6⟩,3651049306585042944)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,3655553043651366912,306319818678632587,6⟩,3615020647000838144)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,3655570635837411328,288235137324318859,6⟩,3651049306585042944)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨54,3655570635837411328,306249467114324107,6⟩,3615038239186882560)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
end C24Bank.F276
