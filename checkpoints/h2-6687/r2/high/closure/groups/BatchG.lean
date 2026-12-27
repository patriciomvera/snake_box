module
public import BatchBase
import Fifth
import P407Closed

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

public theorem port407 : Chunks.done [0, 40, 48, 7] [24, 31, 47] :=
  (equiv _ _).mpr Higher.checkedP407
#print axioms port407
