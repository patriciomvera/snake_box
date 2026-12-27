import F036Start
namespace C24Bank.F036
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨18,1373667361792466944,9262778536815771851,6⟩,1373667361792466944)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨48,1517782567048454144,9262497061838799051,6⟩,1441221373383155712)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨57,1517782567048454144,9406330774937944267,6⟩,1445722773953716224)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F036
