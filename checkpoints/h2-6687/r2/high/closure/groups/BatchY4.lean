module
public import BatchBase
import Cover
import U60a7Closed
import U60a21Closed

private theorem changeEq (b : Bool) (l : List Bool) :
    Chunks.changes b l = SnakeCut.changes b l := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [Chunks.changes, SnakeCut.changes, ih]

private theorem both (r : List Nat) (ps : List (Nat × Nat)) :
    (∀ pair ∈ ps, Chunks.ban 7 (r ++ [pair.1,pair.2])) ↔ Higher.Seven.Done r ps := by
  have h : Chunks.count = Higher.crossings := by
    funext p
    exact changeEq _ _
  unfold Chunks.ban
  rw [h]
  rfl

public theorem pair60a7 : (∀ pair ∈ ([(11, 19), (11, 21), (11, 55), (19, 21), (19, 25), (19, 31), (19, 47), (21, 22), (21, 25), (21, 37), (21, 38), (21, 55)] : List (Nat × Nat)), Chunks.ban 7 ([0, 60, 12, 48, 7] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU60a7
#print axioms pair60a7
public theorem pair60a21 : (∀ pair ∈ ([(22, 25), (25, 37)] : List (Nat × Nat)), Chunks.ban 7 ([0, 60, 12, 48, 21] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU60a21
#print axioms pair60a21
