import AllCover
namespace Census
open Batch
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
def SetClosed (d : List Nat) (B : Nat → Prop) :=
  ∀ u : List Nat, (∀ x, x ∈ u ↔ x ∈ d) → Excluded u B

def targets : List (List Nat) := [[0, 20, 36, 56], [0, 34, 36, 56], [0, 6, 36, 56], [0, 18, 36, 56], [0, 54, 6, 56], [0, 5, 6, 56], [0, 17, 33, 62], [0, 3, 36, 56], [0, 39, 6, 56]]
theorem hit0_28_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 28, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 20, 36] ↔ x ∈ [0, 20, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 20, 36, 56] (by decide) [0, 56, 20, 36] same)
  decide +revert
theorem hit0_24_44_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 24, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 20, 56, 36] ↔ x ∈ [0, 20, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 20, 36, 56] (by decide) [0, 20, 56, 36] same)
  decide +revert
theorem hit0_20_36_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 20, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 20, 36, 56] ↔ x ∈ [0, 20, 36, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 20, 36, 56] (by decide) [0, 20, 36, 56] same)
  decide +revert
theorem hit0_44_52_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 44, 52, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 20, 36] ↔ x ∈ [0, 20, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 4, 2, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 20, 36, 56] (by decide) [56, 0, 20, 36] same)
  decide +revert
theorem hit0_38_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 38, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 34, 36] ↔ x ∈ [0, 34, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 34, 36, 56] (by decide) [0, 56, 34, 36] same)
  decide +revert
theorem hit0_34_44_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 34, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 34, 56, 36] ↔ x ∈ [0, 34, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 34, 36, 56] (by decide) [0, 34, 56, 36] same)
  decide +revert
theorem hit0_34_36_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 34, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 34, 36, 56] ↔ x ∈ [0, 34, 36, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 34, 36, 56] (by decide) [0, 34, 36, 56] same)
  decide +revert
theorem hit0_50_52_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 50, 52, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 34, 36] ↔ x ∈ [0, 34, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 34, 36, 56] (by decide) [56, 0, 34, 36] same)
  decide +revert
theorem hit0_22_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 22, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 6, 36] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 5, 1, 2, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 5, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 6, 36, 56] (by decide) [0, 56, 6, 36] same)
  decide +revert
theorem hit0_14_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 14, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 36, 6] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 6, 36, 56] (by decide) [0, 56, 36, 6] same)
  decide +revert
theorem hit0_62_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 62, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 56, 0, 36] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 3, 1, 2, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 2, 5, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 6, 36, 56] (by decide) [6, 56, 0, 36] same)
  decide +revert
theorem hit0_18_44_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 18, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 6, 56, 36] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 6, 36, 56] (by decide) [0, 6, 56, 36] same)
  decide +revert
theorem hit0_6_36_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 6, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 6, 36, 56] ↔ x ∈ [0, 6, 36, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 6, 36, 56] (by decide) [0, 6, 36, 56] same)
  decide +revert
theorem hit0_62_52_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 62, 52, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 6, 0, 36] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 6, 36, 56] (by decide) [56, 6, 0, 36] same)
  decide +revert
theorem hit0_40_14_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 40, 14, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 36, 56, 6] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 6, 36, 56] (by decide) [0, 36, 56, 6] same)
  decide +revert
theorem hit0_40_62_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 40, 62, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 56, 36] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 3, 1, 2, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 2, 5, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 6, 36, 56] (by decide) [6, 0, 56, 36] same)
  decide +revert
theorem hit0_36_6_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 36, 6, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 36, 6, 56] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 6, 36, 56] (by decide) [0, 36, 6, 56] same)
  decide +revert
theorem hit0_52_62_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 52, 62, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 6, 36] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 6, 36, 56] (by decide) [56, 0, 6, 36] same)
  decide +revert
theorem hit0_40_48_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 40, 48, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 36, 56] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 3, 1, 2, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 2, 5, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 6, 36, 56] (by decide) [6, 0, 36, 56] same)
  decide +revert
theorem hit0_52_56_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 52, 56, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 36, 6] ↔ x ∈ [0, 6, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 6, 36, 56] (by decide) [56, 0, 36, 6] same)
  decide +revert
theorem hit0_42_12_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 42, 12, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 18, 36] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 1, 3, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 4, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 18, 36, 56] (by decide) [0, 56, 18, 36] same)
  decide +revert
theorem hit0_10_44_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 10, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 18, 56, 36] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 18, 36, 56] (by decide) [0, 18, 56, 36] same)
  decide +revert
theorem hit0_58_44_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 58, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [18, 36, 56, 0] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 2, 4, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 5, 4, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 18 false _
    (donors [0, 18, 36, 56] (by decide) [18, 36, 56, 0] same)
  decide +revert
theorem hit0_42_60_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 42, 60, 48] B := by
  have same : ∀ x : Nat, x ∈ [18, 56, 36, 0] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 2, 1, 4, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 5, 4, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 18 false _
    (donors [0, 18, 36, 56] (by decide) [18, 56, 36, 0] same)
  decide +revert
theorem hit0_18_36_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 18, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 18, 36, 56] ↔ x ∈ [0, 18, 36, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 18, 36, 56] (by decide) [0, 18, 36, 56] same)
  decide +revert
theorem hit0_42_52_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 42, 52, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 18, 36, 0] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 18, 36, 56] (by decide) [56, 18, 36, 0] same)
  decide +revert
theorem hit0_54_36_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 54, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [18, 36, 0, 56] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 3, 2, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 3, 5, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 18 false _
    (donors [0, 18, 36, 56] (by decide) [18, 36, 0, 56] same)
  decide +revert
theorem hit0_38_52_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 38, 52, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 18, 0, 36] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 4, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 18, 36, 56] (by decide) [56, 18, 0, 36] same)
  decide +revert
theorem hit0_42_48_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 42, 48, 60] B := by
  have same : ∀ x : Nat, x ∈ [18, 56, 0, 36] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 2, 1, 4, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 5, 4, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 18 false _
    (donors [0, 18, 36, 56] (by decide) [18, 56, 0, 36] same)
  decide +revert
theorem hit0_52_38_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 52, 38, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 18, 36] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 5, 4, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 4, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 18, 36, 56] (by decide) [56, 0, 18, 36] same)
  decide +revert
theorem hit0_36_54_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 36, 54, 56] B := by
  have same : ∀ x : Nat, x ∈ [18, 0, 36, 56] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 3, 2, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 2, 4, 3, 5, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 18 false _
    (donors [0, 18, 36, 56] (by decide) [18, 0, 36, 56] same)
  decide +revert
theorem hit0_40_50_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 40, 50, 60] B := by
  have same : ∀ x : Nat, x ∈ [18, 0, 56, 36] ↔ x ∈ [0, 18, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 5, 2, 1, 3, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 2, 4, 5, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 18 false _
    (donors [0, 18, 36, 56] (by decide) [18, 0, 56, 36] same)
  decide +revert
theorem hit0_62_12_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 62, 12, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 56, 0, 54] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 2, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 54, 6, 56] (by decide) [6, 56, 0, 54] same)
  decide +revert
theorem hit0_14_60_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 14, 60, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 54, 6] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 54, 6, 56] (by decide) [0, 56, 54, 6] same)
  decide +revert
theorem hit0_14_48_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 14, 48, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 6, 54] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 54, 6, 56] (by decide) [0, 56, 6, 54] same)
  decide +revert
theorem hit0_60_14_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 60, 14, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 54, 56, 6] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 54, 6, 56] (by decide) [0, 54, 56, 6] same)
  decide +revert
theorem hit0_12_62_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 12, 62, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 56, 54] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 2, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 54, 6, 56] (by decide) [6, 0, 56, 54] same)
  decide +revert
theorem hit0_12_50_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 12, 50, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 6, 56, 54] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 2, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 54, 6, 56] (by decide) [0, 6, 56, 54] same)
  decide +revert
theorem hit0_54_6_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 54, 6, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 54, 6, 56] ↔ x ∈ [0, 54, 6, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 54, 6, 56] (by decide) [0, 54, 6, 56] same)
  decide +revert
theorem hit0_6_54_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 6, 54, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 6, 54, 56] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 54, 6, 56] (by decide) [0, 6, 54, 56] same)
  decide +revert
theorem hit0_62_38_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 62, 38, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 6, 0, 54] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 54, 6, 56] (by decide) [56, 6, 0, 54] same)
  decide +revert
theorem hit0_38_62_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 38, 62, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 6, 54] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 54, 6, 56] (by decide) [56, 0, 6, 54] same)
  decide +revert
theorem hit0_12_48_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 12, 48, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 54, 56] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 1, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 1, 2, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 54, 6, 56] (by decide) [6, 0, 54, 56] same)
  decide +revert
theorem hit0_38_56_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 38, 56, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 54, 6] ↔ x ∈ [0, 54, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 54, 6, 56] (by decide) [56, 0, 54, 6] same)
  decide +revert
theorem hit0_7_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 7, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 5, 6] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 0, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 0, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 5, 6, 56] (by decide) [0, 56, 5, 6] same)
  decide +revert
theorem hit0_55_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 55, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [5, 56, 6, 0] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 3, 4, 0, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 1, 2, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 5 false _
    (donors [0, 5, 6, 56] (by decide) [5, 56, 6, 0] same)
  decide +revert
theorem hit0_47_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 47, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [5, 56, 0, 6] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 4, 3, 0, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 2, 1, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 5 false _
    (donors [0, 5, 6, 56] (by decide) [5, 56, 0, 6] same)
  decide +revert
theorem hit0_33_14_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 33, 14, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 5, 56, 6] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 5, 6, 56] (by decide) [0, 5, 56, 6] same)
  decide +revert
theorem hit0_33_62_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 33, 62, 48] B := by
  have same : ∀ x : Nat, x ∈ [5, 6, 56, 0] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 0, 4, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 5, 2, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 5 false _
    (donors [0, 5, 6, 56] (by decide) [5, 6, 56, 0] same)
  decide +revert
theorem hit0_5_6_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 5, 6, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 5, 6, 56] ↔ x ∈ [0, 5, 6, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 5, 6, 56] (by decide) [0, 5, 6, 56] same)
  decide +revert
theorem hit0_61_62_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 61, 62, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 5, 6, 0] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 5, 6, 56] (by decide) [56, 5, 6, 0] same)
  decide +revert
theorem hit0_33_48_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 33, 48, 62] B := by
  have same : ∀ x : Nat, x ∈ [5, 6, 0, 56] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 0, 4, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 5, 2, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 5 false _
    (donors [0, 5, 6, 56] (by decide) [5, 6, 0, 56] same)
  decide +revert
theorem hit0_61_56_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 61, 56, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 5, 0, 6] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 5, 6, 56] (by decide) [56, 5, 0, 6] same)
  decide +revert
theorem hit0_40_47_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 40, 47, 48] B := by
  have same : ∀ x : Nat, x ∈ [5, 0, 56, 6] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 4, 3, 0, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 2, 1, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 5 false _
    (donors [0, 5, 6, 56] (by decide) [5, 0, 56, 6] same)
  decide +revert
theorem hit0_48_33_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 48, 33, 62] B := by
  have same : ∀ x : Nat, x ∈ [5, 0, 6, 56] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 0, 4, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 3, 4, 5, 2, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 5 false _
    (donors [0, 5, 6, 56] (by decide) [5, 0, 6, 56] same)
  decide +revert
theorem hit0_56_61_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 56, 61, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 5, 6] ↔ x ∈ [0, 5, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 5, 6, 56] (by decide) [56, 0, 5, 6] same)
  decide +revert
theorem hit0_31_40_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 31, 40, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 62, 17, 33] ↔ x ∈ [0, 17, 33, 62] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 5, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 17, 33, 62] (by decide) [0, 62, 17, 33] same)
  decide +revert
theorem hit0_24_47_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 24, 47, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 17, 62, 33] ↔ x ∈ [0, 17, 33, 62] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 0, 1, 2, 3, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 0, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 17, 33, 62] (by decide) [0, 17, 62, 33] same)
  decide +revert
theorem hit0_17_33_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 17, 33, 62] B := by
  have same : ∀ x : Nat, x ∈ [0, 17, 33, 62] ↔ x ∈ [0, 17, 33, 62] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 17, 33, 62] (by decide) [0, 17, 33, 62] same)
  decide +revert
theorem hit0_59_61_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 59, 61, 62] B := by
  have same : ∀ x : Nat, x ∈ [62, 0, 17, 33] ↔ x ∈ [0, 17, 33, 62] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 5, 1, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 4, 0, 1, 2, 3] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 false _
    (donors [0, 17, 33, 62] (by decide) [62, 0, 17, 33] same)
  decide +revert
theorem hit0_35_12_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 35, 12, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 3, 36] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 1, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 3, 36, 56] (by decide) [0, 56, 3, 36] same)
  decide +revert
theorem hit0_3_44_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 3, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 3, 56, 36] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 4, 2, 3, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 3, 36, 56] (by decide) [0, 3, 56, 36] same)
  decide +revert
theorem hit0_51_44_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 51, 44, 48] B := by
  have same : ∀ x : Nat, x ∈ [36, 3, 56, 0] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _
    (donors [0, 3, 36, 56] (by decide) [36, 3, 56, 0] same)
  decide +revert
theorem hit0_35_60_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 35, 60, 48] B := by
  have same : ∀ x : Nat, x ∈ [36, 56, 3, 0] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 3, 5, 0, 1, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 1, 5, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _
    (donors [0, 3, 36, 56] (by decide) [36, 56, 3, 0] same)
  decide +revert
theorem hit0_11_12_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 11, 12, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 36, 3] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 2, 0, 1, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 2, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 3, 36, 56] (by decide) [0, 56, 36, 3] same)
  decide +revert
theorem hit0_59_60_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 59, 60, 48] B := by
  have same : ∀ x : Nat, x ∈ [3, 56, 36, 0] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 2, 0, 1, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 2, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _
    (donors [0, 3, 36, 56] (by decide) [3, 56, 36, 0] same)
  decide +revert
theorem hit0_3_36_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 3, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 3, 36, 56] ↔ x ∈ [0, 3, 36, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 3, 36, 56] (by decide) [0, 3, 36, 56] same)
  decide +revert
theorem hit0_59_52_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 59, 52, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 3, 36, 0] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 3, 36, 56] (by decide) [56, 3, 36, 0] same)
  decide +revert
theorem hit0_39_36_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 39, 36, 56] B := by
  have same : ∀ x : Nat, x ∈ [36, 3, 0, 56] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _
    (donors [0, 3, 36, 56] (by decide) [36, 3, 0, 56] same)
  decide +revert
theorem hit0_55_52_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 55, 52, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 3, 0, 36] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 3, 36, 56] (by decide) [56, 3, 0, 36] same)
  decide +revert
theorem hit0_35_48_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 35, 48, 60] B := by
  have same : ∀ x : Nat, x ∈ [36, 56, 0, 3] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 3, 5, 0, 1, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 1, 5, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _
    (donors [0, 3, 36, 56] (by decide) [36, 56, 0, 3] same)
  decide +revert
theorem hit0_59_48_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 59, 48, 60] B := by
  have same : ∀ x : Nat, x ∈ [3, 56, 0, 36] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 2, 0, 1, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 2, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _
    (donors [0, 3, 36, 56] (by decide) [3, 56, 0, 36] same)
  decide +revert
theorem hit0_9_14_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 9, 14, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 36, 56, 3] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 3, 36, 56] (by decide) [0, 36, 56, 3] same)
  decide +revert
theorem hit0_57_62_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 57, 62, 48] B := by
  have same : ∀ x : Nat, x ∈ [3, 36, 56, 0] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _
    (donors [0, 3, 36, 56] (by decide) [3, 36, 56, 0] same)
  decide +revert
theorem hit0_33_6_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 33, 6, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 36, 3, 56] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 3, 36, 56] (by decide) [0, 36, 3, 56] same)
  decide +revert
theorem hit0_49_62_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 49, 62, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 36, 3, 0] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 3, 36, 56] (by decide) [56, 36, 3, 0] same)
  decide +revert
theorem hit0_57_48_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 57, 48, 62] B := by
  have same : ∀ x : Nat, x ∈ [3, 36, 0, 56] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _
    (donors [0, 3, 36, 56] (by decide) [3, 36, 0, 56] same)
  decide +revert
theorem hit0_49_56_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 49, 56, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 36, 0, 3] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 3, 36, 56] (by decide) [56, 36, 0, 3] same)
  decide +revert
theorem hit0_36_39_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 36, 39, 56] B := by
  have same : ∀ x : Nat, x ∈ [36, 0, 3, 56] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 3, 4, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _
    (donors [0, 3, 36, 56] (by decide) [36, 0, 3, 56] same)
  decide +revert
theorem hit0_52_55_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 52, 55, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 3, 36] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 3, 36, 56] (by decide) [56, 0, 3, 36] same)
  decide +revert
theorem hit0_48_35_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 48, 35, 60] B := by
  have same : ∀ x : Nat, x ∈ [36, 0, 56, 3] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 3, 5, 0, 1, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 1, 5, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _
    (donors [0, 3, 36, 56] (by decide) [36, 0, 56, 3] same)
  decide +revert
theorem hit0_48_59_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 48, 59, 60] B := by
  have same : ∀ x : Nat, x ∈ [3, 0, 56, 36] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 2, 0, 1, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 2, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _
    (donors [0, 3, 36, 56] (by decide) [3, 0, 56, 36] same)
  decide +revert
theorem hit0_56_49_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 56, 49, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 36, 3] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 3, 36, 56] (by decide) [56, 0, 36, 3] same)
  decide +revert
theorem hit0_48_57_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 48, 57, 62] B := by
  have same : ∀ x : Nat, x ∈ [3, 0, 36, 56] ↔ x ∈ [0, 3, 36, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 5, 0, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 5, 0, 1] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 3 false _
    (donors [0, 3, 36, 56] (by decide) [3, 0, 36, 56] same)
  decide +revert
theorem hit0_59_12_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 59, 12, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 56, 39, 0] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 4, 5, 0, 1, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 39, 6, 56] (by decide) [6, 56, 39, 0] same)
  decide +revert
theorem hit0_11_60_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 11, 60, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 39, 6] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 4, 5, 0, 1, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 39, 6, 56] (by decide) [0, 56, 39, 6] same)
  decide +revert
theorem hit0_47_12_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 47, 12, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 56, 0, 39] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 2, 3, 0, 1, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 1, 2, 0, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 39, 6, 56] (by decide) [6, 56, 0, 39] same)
  decide +revert
theorem hit0_47_60_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 47, 60, 48] B := by
  have same : ∀ x : Nat, x ∈ [39, 56, 0, 6] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 2, 3, 0, 1, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 1, 2, 5, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 39 false _
    (donors [0, 39, 6, 56] (by decide) [39, 56, 0, 6] same)
  decide +revert
theorem hit0_11_48_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 11, 48, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 56, 6, 39] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 4, 5, 0, 1, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 39, 6, 56] (by decide) [0, 56, 6, 39] same)
  decide +revert
theorem hit0_47_48_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 47, 48, 60] B := by
  have same : ∀ x : Nat, x ∈ [39, 56, 6, 0] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 2, 3, 0, 1, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 1, 2, 5, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 39 false _
    (donors [0, 39, 6, 56] (by decide) [39, 56, 6, 0] same)
  decide +revert
theorem hit0_57_14_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 57, 14, 48] B := by
  have same : ∀ x : Nat, x ∈ [0, 39, 56, 6] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 39, 6, 56] (by decide) [0, 39, 56, 6] same)
  decide +revert
theorem hit0_9_62_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 9, 62, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 39, 56, 0] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 39, 6, 56] (by decide) [6, 39, 56, 0] same)
  decide +revert
theorem hit0_39_6_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 39, 6, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 39, 6, 56] ↔ x ∈ [0, 39, 6, 56] := fun _ => Iff.rfl
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 39, 6, 56] (by decide) [0, 39, 6, 56] same)
  decide +revert
theorem hit0_55_62_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 55, 62, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 39, 6, 0] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 39, 6, 56] (by decide) [56, 39, 6, 0] same)
  decide +revert
theorem hit0_9_48_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 9, 48, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 39, 0, 56] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 39, 6, 56] (by decide) [6, 39, 0, 56] same)
  decide +revert
theorem hit0_55_56_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 55, 56, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 39, 0, 6] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 39, 6, 56] (by decide) [56, 39, 0, 6] same)
  decide +revert
theorem hit0_12_47_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 12, 47, 48] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 56, 39] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([4, 2, 3, 0, 1, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 1, 2, 0, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 39, 6, 56] (by decide) [6, 0, 56, 39] same)
  decide +revert
theorem hit0_60_47_48 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 60, 47, 48] B := by
  have same : ∀ x : Nat, x ∈ [39, 0, 56, 6] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 2, 3, 0, 1, 4] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 1, 2, 5, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 39 false _
    (donors [0, 39, 6, 56] (by decide) [39, 0, 56, 6] same)
  decide +revert
theorem hit0_24_35_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 24, 35, 60] B := by
  have same : ∀ x : Nat, x ∈ [0, 6, 56, 39] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([2, 3, 4, 0, 1, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 0, 1, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 39, 6, 56] (by decide) [0, 6, 56, 39] same)
  decide +revert
theorem hit0_36_59_60 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 36, 59, 60] B := by
  have same : ∀ x : Nat, x ∈ [39, 6, 56, 0] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 3, 4, 0, 1, 2] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([3, 4, 5, 1, 2, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 39 false _
    (donors [0, 39, 6, 56] (by decide) [39, 6, 56, 0] same)
  decide +revert
theorem hit0_6_39_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 6, 39, 56] B := by
  have same : ∀ x : Nat, x ∈ [0, 6, 39, 56] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _
    (donors [0, 39, 6, 56] (by decide) [0, 6, 39, 56] same)
  decide +revert
theorem hit0_62_55_56 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 62, 55, 56] B := by
  have same : ∀ x : Nat, x ∈ [56, 6, 39, 0] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 39, 6, 56] (by decide) [56, 6, 39, 0] same)
  decide +revert
theorem hit0_24_33_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 24, 33, 62] B := by
  have same : ∀ x : Nat, x ∈ [6, 0, 39, 56] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 3, 4, 1, 2, 5] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 6 false _
    (donors [0, 39, 6, 56] (by decide) [6, 0, 39, 56] same)
  decide +revert
theorem hit0_50_61_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 50, 61, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 39, 6] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([0, 5, 1, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 39, 6, 56] (by decide) [56, 0, 39, 6] same)
  decide +revert
theorem hit0_57_33_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 57, 33, 62] B := by
  have same : ∀ x : Nat, x ∈ [39, 0, 6, 56] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 3, 4, 1, 2, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 3, 4, 1, 2, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 39 false _
    (donors [0, 39, 6, 56] (by decide) [39, 0, 6, 56] same)
  decide +revert
theorem hit0_33_57_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 33, 57, 62] B := by
  have same : ∀ x : Nat, x ∈ [39, 6, 0, 56] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([5, 3, 4, 1, 2, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 3, 4, 1, 2, 0] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 39 false _
    (donors [0, 39, 6, 56] (by decide) [39, 6, 0, 56] same)
  decide +revert
theorem hit0_61_49_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 61, 49, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 6, 0, 39] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 5, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 39, 6, 56] (by decide) [56, 6, 0, 39] same)
  decide +revert
theorem hit0_49_61_62 (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : Excluded [0, 49, 61, 62] B := by
  have same : ∀ x : Nat, x ∈ [56, 0, 6, 39] ↔ x ∈ [0, 39, 6, 56] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; intros; omega
  let p : Fin 6 → Fin 6 := fun i => ([1, 2, 3, 4, 5, 0] : List (Fin 6))[i.val]!
  let q : Fin 6 → Fin 6 := fun i => ([5, 0, 1, 2, 3, 4] : List (Fin 6))[i.val]!
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _
    (donors [0, 39, 6, 56] (by decide) [56, 0, 6, 39] same)
  decide +revert
theorem routeOdd (B : Nat → Prop) (donors : ∀ v ∈ targets, SetClosed v B) : ∀ u ∈ oddRows, Excluded u B :=
  (consAll (hit0_28_40_48 B donors) (consAll (hit0_24_44_48 B donors) (consAll (hit0_20_36_56 B donors) (consAll (hit0_44_52_56 B donors) (consAll (hit0_38_40_48 B donors) (consAll (hit0_22_40_48 B donors) (consAll (hit0_14_40_48 B donors) (consAll (hit0_62_40_48 B donors) (consAll (hit0_34_44_48 B donors) (consAll (hit0_18_44_48 B donors) (consAll (hit0_42_12_48 B donors) (consAll (hit0_10_44_48 B donors) (consAll (hit0_58_44_48 B donors) (consAll (hit0_42_60_48 B donors) (consAll (hit0_34_36_56 B donors) (consAll (hit0_18_36_56 B donors) (consAll (hit0_50_52_56 B donors) (consAll (hit0_42_52_56 B donors) (consAll (hit0_62_12_48 B donors) (consAll (hit0_14_60_48 B donors) (consAll (hit0_6_36_56 B donors) (consAll (hit0_54_36_56 B donors) (consAll (hit0_38_52_56 B donors) (consAll (hit0_62_52_56 B donors) (consAll (hit0_42_48_60 B donors) (consAll (hit0_14_48_60 B donors) (consAll (hit0_40_14_48 B donors) (consAll (hit0_40_62_48 B donors) (consAll (hit0_60_14_48 B donors) (consAll (hit0_12_62_48 B donors) (consAll (hit0_36_6_56 B donors) (consAll (hit0_52_38_56 B donors) (consAll (hit0_36_54_56 B donors) (consAll (hit0_52_62_56 B donors) (consAll (hit0_40_50_60 B donors) (consAll (hit0_12_50_60 B donors) (consAll (hit0_54_6_56 B donors) (consAll (hit0_6_54_56 B donors) (consAll (hit0_62_38_56 B donors) (consAll (hit0_38_62_56 B donors) (consAll (hit0_40_48_62 B donors) (consAll (hit0_12_48_62 B donors) (consAll (hit0_52_56_62 B donors) (consAll (hit0_38_56_62 B donors) (consAll (hit0_7_40_48 B donors) (consAll (hit0_55_40_48 B donors) (consAll (hit0_47_40_48 B donors) (consAll (hit0_31_40_48 B donors) (consAll (hit0_35_12_48 B donors) (consAll (hit0_3_44_48 B donors) (consAll (hit0_51_44_48 B donors) (consAll (hit0_35_60_48 B donors) (consAll (hit0_11_12_48 B donors) (consAll (hit0_59_12_48 B donors) (consAll (hit0_11_60_48 B donors) (consAll (hit0_59_60_48 B donors) (consAll (hit0_3_36_56 B donors) (consAll (hit0_59_52_56 B donors) (consAll (hit0_47_12_48 B donors) (consAll (hit0_47_60_48 B donors) (consAll (hit0_39_36_56 B donors) (consAll (hit0_55_52_56 B donors) (consAll (hit0_35_48_60 B donors) (consAll (hit0_11_48_60 B donors) (consAll (hit0_59_48_60 B donors) (consAll (hit0_47_48_60 B donors) (consAll (hit0_33_14_48 B donors) (consAll (hit0_33_62_48 B donors) (consAll (hit0_9_14_48 B donors) (consAll (hit0_57_14_48 B donors) (consAll (hit0_9_62_48 B donors) (consAll (hit0_57_62_48 B donors) (consAll (hit0_33_6_56 B donors) (consAll (hit0_49_62_56 B donors) (consAll (hit0_5_6_56 B donors) (consAll (hit0_61_62_56 B donors) (consAll (hit0_39_6_56 B donors) (consAll (hit0_55_62_56 B donors) (consAll (hit0_33_48_62 B donors) (consAll (hit0_9_48_62 B donors) (consAll (hit0_57_48_62 B donors) (consAll (hit0_49_56_62 B donors) (consAll (hit0_61_56_62 B donors) (consAll (hit0_55_56_62 B donors) (consAll (hit0_40_47_48 B donors) (consAll (hit0_24_47_48 B donors) (consAll (hit0_12_47_48 B donors) (consAll (hit0_60_47_48 B donors) (consAll (hit0_36_39_56 B donors) (consAll (hit0_52_55_56 B donors) (consAll (hit0_48_35_60 B donors) (consAll (hit0_24_35_60 B donors) (consAll (hit0_48_59_60 B donors) (consAll (hit0_36_59_60 B donors) (consAll (hit0_6_39_56 B donors) (consAll (hit0_62_55_56 B donors) (consAll (hit0_48_33_62 B donors) (consAll (hit0_24_33_62 B donors) (consAll (hit0_56_49_62 B donors) (consAll (hit0_48_57_62 B donors) (consAll (hit0_56_61_62 B donors) (consAll (hit0_50_61_62 B donors) (consAll (hit0_17_33_62 B donors) (consAll (hit0_57_33_62 B donors) (consAll (hit0_33_57_62 B donors) (consAll (hit0_61_49_62 B donors) (consAll (hit0_49_61_62 B donors) (consAll (hit0_59_61_62 B donors) (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
#print axioms routeOdd
