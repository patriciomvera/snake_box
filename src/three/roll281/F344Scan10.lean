import F344Start
namespace C24Bank.F344
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,1514691908919890944,9268446655621922955,6⟩,1442629916835451904)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,1514691908919890944,9268454352203317387,6⟩,1514687510873379840)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨57,1514691908919890944,9412560744186151051,6⟩,1442634314848408576)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
end C24Bank.F344
