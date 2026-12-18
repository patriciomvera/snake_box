import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root260 : State × Nat := (⟨41,4962225117319140352,2449960398997192843,6⟩,4962215221714490368)
def list260 : List Nat := []
theorem cover260 : (collect 15 root260.1 root260.2).all list260.contains = true := by
  decide +kernel
#print axioms cover260
def root261 : State × Nat := (⟨52,5570213128598459392,2319353810780192907,6⟩,5551917186391741440)
def list261 : List Nat := []
theorem cover261 : (collect 15 root261.1 root261.2).all list261.contains = true := by
  decide +kernel
#print axioms cover261
def root262 : State × Nat := (⟨55,5570213128598459392,2350879008171786379,6⟩,5549946930275292160)
def list262 : List Nat := [3001961776495759499]
theorem cover262 : (collect 15 root262.1 root262.2).all list262.contains = true := by
  decide +kernel
#print axioms cover262
def root263 : State × Nat := (⟨49,5570213128598459392,2315413161106243723,6⟩,5567679853808063488)
def list263 : List Nat := []
theorem cover263 : (collect 15 root263.1 root263.2).all list263.contains = true := by
  decide +kernel
#print axioms cover263
end C24
