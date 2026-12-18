import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root208 : State × Nat := (⟨50,3673665659233898496,289356279346921611,6⟩,3653117968754151424)
def list208 : List Nat := []
theorem cover208 : (collect 15 root208.1 root208.2).all list208.contains = true := by
  decide +kernel
#print axioms cover208
def root209 : State × Nat := (⟨42,3673665659233898496,288234777486590091,6⟩,3673585377705201664)
def list209 : List Nat := []
theorem cover209 : (collect 15 root209.1 root209.2).all list209.contains = true := by
  decide +kernel
#print axioms cover209
def root210 : State × Nat := (⟨21,4589026681557095424,3228598411,5⟩,4580019482302354432)
def list210 : List Nat := [120821281606108299, 2967094047081006219]
theorem cover210 : (collect 15 root210.1 root210.2).all list210.contains = true := by
  decide +kernel
#print axioms cover210
def root211 : State × Nat := (⟨52,4589026681557095424,4503602853871755,6⟩,3426816433999320064)
def list211 : List Nat := []
theorem cover211 : (collect 15 root211.1 root211.2).all list211.contains = true := by
  decide +kernel
#print axioms cover211
end C24
