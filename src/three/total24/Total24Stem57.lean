import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root228 : State × Nat := (⟨38,3110649460254053376,4629700695036035211,6⟩,3110649374354707456)
def list228 : List Nat := []
theorem cover228 : (collect 15 root228.1 root228.2).all list228.contains = true := by
  decide +kernel
#print axioms cover228
def root229 : State × Nat := (⟨44,3152285766574674944,4611773982578868363,6⟩,3152249413971477504)
def list229 : List Nat := []
theorem cover229 : (collect 15 root229.1 root229.2).all list229.contains = true := by
  decide +kernel
#print axioms cover229
def root230 : State × Nat := (⟨42,3152285766574674944,4611760788439335051,6⟩,3152275853790154752)
def list230 : List Nat := []
theorem cover230 : (collect 15 root230.1 root230.2).all list230.contains = true := by
  decide +kernel
#print axioms cover230
def root231 : State × Nat := (⟨38,3152285766574674944,4611756665270730891,6⟩,3152285680675329024)
def list231 : List Nat := []
theorem cover231 : (collect 15 root231.1 root231.2).all list231.contains = true := by
  decide +kernel
#print axioms cover231
end C24
