import SixGraph
namespace Higher.Glued
open Q7.Orbit001247 Higher.Six
set_option maxHeartbeats 3000000
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))
#print axioms noThree
#print axioms holeC
#print axioms dblC
