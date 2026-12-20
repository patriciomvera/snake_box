module
public import BatchBase
import Cover
import U20a7Closed
import U20a13Closed
import U20a19Closed
import U20a25Closed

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

public theorem pair20a7 : (∀ pair ∈ ([(11, 12), (11, 13), (11, 19), (11, 25), (11, 31), (11, 55), (11, 60), (12, 25), (12, 31), (12, 35), (12, 37), (12, 47), (12, 59), (12, 60), (12, 61), (13, 14), (13, 19), (13, 25), (13, 31), (13, 35), (13, 37), (13, 38), (13, 47), (13, 55), (13, 60), (13, 61), (19, 25), (19, 31), (19, 35), (19, 37), (19, 47), (19, 55), (19, 59), (25, 31), (25, 60), (31, 35), (31, 37), (31, 47), (31, 55), (31, 59), (31, 61), (35, 37), (35, 47), (35, 55), (37, 38), (37, 47), (37, 55), (37, 60), (37, 61), (47, 55), (47, 60), (47, 61)] : List (Nat × Nat)), Chunks.ban 7 ([0, 20, 40, 48, 7] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU20a7
#print axioms pair20a7
public theorem pair20a13 : (∀ pair ∈ ([(14, 25), (14, 31), (14, 60), (14, 61), (19, 25), (19, 31), (25, 26), (25, 31), (25, 37), (25, 47), (25, 60), (25, 61), (26, 31), (26, 60), (31, 47), (31, 61), (31, 62)] : List (Nat × Nat)), Chunks.ban 7 ([0, 20, 40, 48, 13] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU20a13
#print axioms pair20a13
public theorem pair20a19 : (∀ pair ∈ ([(25, 26), (25, 31), (25, 35), (31, 35), (31, 47)] : List (Nat × Nat)), Chunks.ban 7 ([0, 20, 40, 48, 19] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU20a19
#print axioms pair20a19
public theorem pair20a25 : (∀ pair ∈ ([(12, 26), (12, 37), (12, 38), (12, 60), (26, 31), (31, 47)] : List (Nat × Nat)), Chunks.ban 7 ([0, 20, 40, 48, 25] ++ [pair.1,pair.2])) :=
  (both _ _).mpr Higher.checkedU20a25
#print axioms pair20a25
