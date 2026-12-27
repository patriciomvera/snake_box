module
public import BatchBase
import Fifth
import P40351Closed
import P40352Closed
import P40353Closed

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

public theorem port40351 : Chunks.done [0, 40, 48, 35] [24] :=
  (equiv _ _).mpr Higher.checkedP40351
#print axioms port40351
public theorem port40352 : Chunks.done [0, 40, 48, 35] [7, 11, 37] :=
  (equiv _ _).mpr Higher.checkedP40352
#print axioms port40352
public theorem port40353 : Chunks.done [0, 40, 48, 35] [13, 31] :=
  (equiv _ _).mpr Higher.checkedP40353
#print axioms port40353
