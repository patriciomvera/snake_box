module
public import BatchBase
import Cover
import U24a7Closed
import U24a9Closed
import U24a11Closed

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

public theorem pair24a7 : (∀ pair ∈ ([(9, 14), (9, 17), (9, 19), (9, 22), (9, 31), (9, 55), (9, 57), (9, 59), (9, 62), (11, 13), (11, 19), (11, 21), (11, 31), (11, 55), (11, 57), (11, 59), (11, 60), (31, 47), (57, 62)] : List (Nat × Nat)), Chunks.ban 7 ([0, 24, 40, 48, 7] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU24a7
#print axioms pair24a7
public theorem pair24a9 : (∀ pair ∈ ([(14, 17), (14, 19), (14, 22), (17, 33), (17, 35), (19, 21), (19, 22), (19, 35), (19, 37), (19, 38), (22, 38)] : List (Nat × Nat)), Chunks.ban 7 ([0, 24, 40, 48, 9] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU24a9
#print axioms pair24a9
public theorem pair24a11 : (∀ pair ∈ ([(13, 14), (13, 19), (19, 35)] : List (Nat × Nat)), Chunks.ban 7 ([0, 24, 40, 48, 11] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU24a11
#print axioms pair24a11
