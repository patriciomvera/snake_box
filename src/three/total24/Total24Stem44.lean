import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root176 : State × Nat := (⟨49,16090621859342844928,9570149747171467,6⟩,15943973396476593152)
def list176 : List Nat := []
theorem cover176 : (collect 15 root176.1 root176.2).all list176.contains = true := by
  decide +kernel
#print axioms cover176
def root177 : State × Nat := (⟨37,16090621859342844928,9007337232703627,6⟩,16090621790623368192)
def list177 : List Nat := [5270701885066880139, 5272672209786414219, 6423271563132707979, 9468077353686048907, 9470047678405582987, 10620647031751876747, 10622898814251476107, 14493722095263196299]
theorem cover177 : (collect 15 root177.1 root177.2).all list177.contains = true := by
  decide +kernel
#print axioms cover177
def root178 : State × Nat := (⟨62,923043809566393344,8070450532784840843,6⟩,616728665087280128)
def list178 : List Nat := []
theorem cover178 : (collect 15 root178.1 root178.2).all list178.contains = true := by
  decide +kernel
#print axioms cover178
def root179 : State × Nat := (⟨56,923043809566393344,3530822108395380875,6⟩,634530858909565952)
def list179 : List Nat := []
theorem cover179 : (collect 15 root179.1 root179.2).all list179.contains = true := by
  decide +kernel
#print axioms cover179
end C24
