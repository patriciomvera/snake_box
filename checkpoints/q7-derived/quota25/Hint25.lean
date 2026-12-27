import Index25
namespace Q6TwoAxis.Mid25
open Stabilizer
def Keys.readAt (x : Nat) : Keys → Nat
  | .tip v => v
  | .fork p l r => if x < p then l.readAt x else r.readAt x

theorem Keys.memRead (x : Nat) (t : Keys) : t.readAt x ∈ t.vals := by
  induction t with
  | tip v => simp [readAt,vals]
  | fork p a b ha hb =>
    rw [vals,List.mem_append, readAt]
    split
    · exact Or.inl ha
    · exact Or.inr hb

def hintedRow (t h : Keys) (ts : List Nat) (l : List N) (j : Nat) : Bool :=
  match ts[j]? with
  | none => false
  | some a => t.readAt (h.readAt (bitmap a l)) == bitmap a l

def hintedSegment (t h : Keys) (ts : List Nat) (ls : List (List N)) (refs : List Nat) : Bool :=
  ls.length == refs.length && (ls.zip refs).all (fun p => hintedRow t h ts p.1 p.2)

theorem fromHint {t h : Keys} {ids ts : List Nat} {ls : List (List N)} {refs : List Nat}
    (eq : t.vals = ids) (ok : hintedSegment t h ts ls refs) : Segment ids ts ls refs := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨beq_iff_eq.mp len,List.all_eq_true.mpr ?_⟩
  intro p hp
  have test := List.all_eq_true.mp all p hp
  change hintedRow t h ts p.1 p.2 = true at test
  change rowM ids ts p.1 p.2 = true
  unfold hintedRow at test
  unfold rowM
  cases e : ts[p.2]? with
  | none => simp [e] at test
  | some a =>
    rw [e] at test
    have mem := Keys.memRead (h.readAt (bitmap a p.1)) t
    rw [beq_iff_eq.mp test,eq] at mem
    exact List.contains_iff_mem.mpr mem
#print axioms fromHint
end Q6TwoAxis.Mid25
