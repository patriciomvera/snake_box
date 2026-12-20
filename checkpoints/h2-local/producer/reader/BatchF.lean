module
public import BatchBase
import Fifth
import P40111Closed
import P40112Closed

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

public theorem port40111 : Chunks.done [0, 40, 48, 11] [7, 13, 19, 31] :=
  (equiv _ _).mpr Higher.checkedP40111
#print axioms port40111
public theorem port40112 : Chunks.done [0, 40, 48, 11] [21, 55] :=
  (equiv _ _).mpr Higher.checkedP40112
#print axioms port40112
