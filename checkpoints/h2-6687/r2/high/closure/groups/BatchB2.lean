module
public import BatchBase
import Fifth
import P40333Closed
import P40334Closed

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

public theorem port40333 : Chunks.done [0, 40, 48, 33] [25, 38] :=
  (equiv _ _).mpr Higher.checkedP40333
#print axioms port40333
public theorem port40334 : Chunks.done [0, 40, 48, 33] [31] :=
  (equiv _ _).mpr Higher.checkedP40334
#print axioms port40334
