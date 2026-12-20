module
public import BatchBase
import Cover
import U36a7Closed
import U36a13Closed
import V36a33Closed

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

public theorem pair36a7 : (∀ pair ∈ ([(11, 13), (11, 19), (11, 21), (11, 31), (11, 33), (11, 35), (11, 47), (11, 55), (13, 14), (13, 21), (13, 22), (13, 25), (13, 28), (13, 31), (13, 33), (13, 35), (25, 31), (25, 33), (25, 34), (28, 31), (31, 33), (31, 35), (31, 59), (33, 34), (35, 59)] : List (Nat × Nat)), Chunks.ban 7 ([0, 36, 40, 48, 7] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU36a7
#print axioms pair36a7
public theorem pair36a13 : (∀ pair ∈ ([(14, 21), (14, 28), (14, 31), (21, 25), (21, 28), (21, 31), (21, 33), (22, 28), (22, 31), (28, 31), (31, 33)] : List (Nat × Nat)), Chunks.ban 7 ([0, 36, 40, 48, 13] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU36a13
#print axioms pair36a13
public theorem pair36a33 : (∀ pair ∈ ([(31, 34)] : List (Nat × Nat)), Chunks.ban 7 ([0, 36, 40, 48, 33] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedV36a33
#print axioms pair36a33
