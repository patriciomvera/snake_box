module
public import BatchBase
import Fifth
import P1231Closed
import P1221Closed
import P127Closed
import P409Closed

private theorem changeEq (b : Bool) (l : List Bool) :
    Chunks.changes b l = SnakeCut.changes b l := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [Chunks.changes, SnakeCut.changes, ih]

private theorem equiv (r xs : List Nat) :
    Chunks.done r xs ↔ Higher.Fifth.Done r xs := by
  have h : Chunks.count = Higher.crossings := by
    funext p
    exact changeEq _ _
  unfold Chunks.done Chunks.ban
  rw [h]
  rfl

public theorem port1231 : Chunks.done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] :=
  (equiv _ _).mpr Higher.checkedP1231
#print axioms port1231
public theorem port1221 : Chunks.done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] :=
  (equiv _ _).mpr Higher.checkedP1221
#print axioms port1221
public theorem port127 : Chunks.done [0, 12, 48, 7] [11, 19, 20] :=
  (equiv _ _).mpr Higher.checkedP127
#print axioms port127
public theorem port409 : Chunks.done [0, 40, 48, 9] [17, 24] :=
  (equiv _ _).mpr Higher.checkedP409
#print axioms port409
