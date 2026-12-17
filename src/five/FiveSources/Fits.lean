import Fifth
import FivePorts
namespace Higher.Fifth
open Q7.Orbit001247 CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)
theorem finish (nd : ∀ x ∈ xs, (r ++ [x]).Nodup) (len : r.length=4)
    (small : ports ⊆ r)
    (f : ∀ {p d t}, Physical d t p → r ⊆ d → Fits r xs d → False) : Done r xs := by
  intro x a p g e dbl
  obtain ⟨t,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [x] ⊆ d := fun y hy => (h.ports y).mpr (dbl y hy)
  have z : d ⊆ r ++ [x] := by
    intro y hy
    apply Classical.byContradiction; intro bad
    have u := (List.nodup_cons.mpr ⟨bad,nd _ a⟩).length_le_of_subset
      (show y :: (r ++ [x]) ⊆ d from fun i hi => by
        rcases List.mem_cons.mp hi with rfl | m
        · exact hy
        · exact sub m)
    simp [len,h.size] at u
  exact f ⟨g,h,e,fun i hi => dbl i (List.mem_append.mpr (.inl (small hi)))⟩
    (fun _ m => sub (List.mem_append.mpr (.inl m))) ⟨x,a,sub (by simp),z⟩
#print axioms finish
