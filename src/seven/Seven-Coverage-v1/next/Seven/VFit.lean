import VOrient
import Cover
namespace Q7.VReach
open CertV Q7.Orbit001247
set_option maxHeartbeats 3000000
variable {p : Path} {d t r : List Nat} {ps : List (Nat × Nat)}
def Fit (r : List Nat) (ps : List (Nat × Nat)) (d : List Nat) :=
  ∃ a ∈ ps, ∀ x, x ∈ d ↔ x ∈ r ++ [a.1,a.2]
theorem pc (fit : Fit r ps d) (xs ys : List Nat)
    (ok : ∀ a ∈ ps, (∃ x ∈ xs, x<64 ∧ x ∉ r++[a.1,a.2]) ∨
      (∃ y ∈ ys, y<64 ∧ y ∈ r++[a.1,a.2])) :
    Valid (total t p d) (lits (fun x => neg (D x)) xs ||| lits (fun x => pos (D x)) ys) := by
  obtain ⟨a,b,e⟩ := fit
  rcases ok a b with ⟨x,u,l,v⟩|⟨x,u,l,v⟩
  · apply left;apply anyOk (g:=fun x => neg (D x)) u
    exact negOk (fun h => v ((e x).mp ((delta x l).mp h)))
  apply right;apply anyOk (g:=fun x => pos (D x)) u
  exact posOk ((delta x l).mpr ((e x).mpr v))
variable (h : Physical d t p)
include h in
theorem bothC (x : Nat) (b : x<64) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| pos (D x)) := by
  by_cases a : x ∈ d
  · exact right (posOk ((delta x b).mpr a))
  exact left (absent h x b a)
include h in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Higher.Glued.VCount.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

theorem finish (len : r.length = 5) (nd : ∀ a ∈ ps, (r++[a.1,a.2]).Nodup)
    (sub : ports ⊆ r)
    (f : ∀ {p d t}, Physical d t p → oriented p → r ⊆ d → Fit r ps d → False) :
    Higher.Seven.Done r ps := by
  intro a ha p g e dbl
  obtain ⟨t,d,h⟩ := Higher.sheetOf g
  rw [e] at h
  have incl : r++[a.1,a.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have eq : ∀ x, x ∈ d ↔ x ∈ r++[a.1,a.2] := by
    intro x; refine ⟨?_, fun hx => incl hx⟩
    intro hx; apply Classical.byContradiction;intro no
    have u := (List.nodup_cons.mpr ⟨no,nd _ ha⟩).length_le_of_subset
      (show x::(r++[a.1,a.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | h1
        · exact hx
        · exact incl h1)
    simp [len,h.size] at u
  have phy : Physical d t p := ⟨g,h,e,fun i hi => dbl i (List.mem_append.mpr (.inl (sub hi)))⟩
  obtain ⟨q,m,o⟩ := orient phy
  exact f m o (fun _ hx => incl (List.mem_append.mpr (.inl hx))) ⟨a,ha,eq⟩
#print axioms finish
#print axioms pc
#print axioms bothC
