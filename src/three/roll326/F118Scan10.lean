import F118Start
namespace C24Bank.F118
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,11314237794055880704,11821950102978699,6⟩,10736651141845614592)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨57,11314237794055880704,153685338365149323,6⟩,10665717248657719296)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨60,940442343012564992,3467771714156413067,6⟩,868367156788592640)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨63,940442343012564992,11538222246404341899,6⟩,363981590709141504)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨57,940442343012564992,2458965397625421963,6⟩,291921797614403584)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨45,940442343012564992,2314885393921654923,6⟩,940422551803265024)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨36,11460851003830566912,9007406494302347,6⟩,11460833136766615552)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨45,11460851003830566912,9042522146914443,6⟩,11460831212621266944)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
end C24Bank.F118
