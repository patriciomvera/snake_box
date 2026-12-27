import JoinRight

namespace Q6TwoAxis.Mid25
open Stabilizer
inductive Keys where
  | tip (v : Nat)
  | fork (p : Nat) (l r : Keys)

def Keys.vals : Keys → List Nat
  | .tip v => [v]
  | .fork _ l r => l.vals ++ r.vals

def Keys.has (n : Nat) : Keys → Bool
  | .tip v => n == v
  | .fork p l r => if n < p then l.has n else r.has n

theorem Keys.sound (n : Nat) (t : Keys) (h : t.has n) : n ∈ t.vals := by
  induction t with
  | tip v => simpa [has,vals] using h
  | fork p l r il ir =>
    rw [vals,List.mem_append]
    rw [has] at h
    split at h
    · exact Or.inl (il h)
    · exact Or.inr (ir h)

def indexedRow (t : Keys) (ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some a => t.has (bitmap a l)

def indexedSegment (t : Keys) (ts : List Nat) (ls : List (List N)) (refs : List Nat) : Bool :=
  ls.length == refs.length && (ls.zip refs).all (fun p => indexedRow t ts p.1 p.2)

theorem fromIndex {t : Keys} {ids ts : List Nat} {ls : List (List N)} {refs : List Nat}
    (eq : t.vals = ids) (ok : indexedSegment t ts ls refs) : Segment ids ts ls refs := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨beq_iff_eq.mp len,List.all_eq_true.mpr ?_⟩
  intro p hp
  have h := List.all_eq_true.mp all p hp
  change indexedRow t ts p.1 p.2 = true at h
  change rowM ids ts p.1 p.2 = true
  unfold indexedRow at h
  unfold rowM
  cases e : ts[p.2]? with
  | none => simp [e] at h
  | some a =>
    rw [e] at h
    exact List.contains_iff_mem.mpr (eq ▸ Keys.sound (bitmap a p.1) t h)
#print axioms fromIndex
end Q6TwoAxis.Mid25
