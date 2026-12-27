import Extra452
import Far0110
import Far0181
import Far0182
import Far0184
namespace C24Bank.F236
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨44,5764448592135980032,17595138871435,6⟩,5764341870788609024)
def values : List Nat := [268305321515324555, 772708479780820107, 808735215215481995, 840260412607075467]
theorem ready268305321515324555 : Closed 268305321515324555 := by
  intro r x y z mark
  exact C24Far.donor110 mark
theorem ready772708479780820107 : Closed 772708479780820107 := by
  intro r x y z mark
  exact C24Far.donor181 mark
theorem ready808735215215481995 : Closed 808735215215481995 := by
  intro r x y z mark
  exact C24Far.donor182 mark
theorem ready840260412607075467 : Closed 840260412607075467 := by
  intro r x y z mark
  exact C24Far.donor184 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready268305321515324555 h) ?_
  refine add (fun h => ready772708479780820107 h) ?_
  refine add (fun h => ready808735215215481995 h) ?_
  refine add (fun h => ready840260412607075467 h) ?_
  exact empty
end C24Bank.F236
