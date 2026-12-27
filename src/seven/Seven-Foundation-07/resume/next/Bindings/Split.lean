import Route40
import Route12
namespace Higher
open Q7.Orbit001247
def Next (k a : Nat) (donor choices : List Nat) :=
  Left k (choices.map (fun x => [0,a,48,x])) donor

theorem stepMore (k a : Nat) (hk : k=5 ∨ k=6) (ha : a=40 ∨ a=12)
    (ban : ∀ x ∈ extras a, Banned k [0,a,48,x]) : Banned k [0,a,48] := by
  intro p g e ports
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : [0,a,48] ⊆ d := fun x hx => (h.ports x).mpr (ports x hx)
  have ex : ∃ x ∈ d, x ∉ [0,a,48] := by
    apply Classical.byContradiction
    intro n
    have t : d ⊆ [0,a,48] := by
      intro x hx; exact Classical.byContradiction (fun a => n ⟨x,hx,a⟩)
    have b := h.distinct.length_le_of_subset t
    rw [h.size] at b
    simp at b
    omega
  obtain ⟨x,hx,out⟩ := ex
  apply ban x (nextCut hk (compatible h) ha sub x hx out) p g e
  intro y hy
  apply (h.ports y).mp
  simp at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact sub (by simp)
  · exact sub (by simp)
  · exact sub (by simp)
  · exact hx
theorem branch {k a donor choices} (done : Banned k donor)
    (rest : Next k a donor choices) : ∀ x ∈ choices, Banned k [0,a,48,x] := by
  intro x hx
  apply useDonor (rs:=choices.map (fun y => [0,a,48,y])) done rest
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

theorem splitPair {k donor} (hk : k=5 ∨ k=6) (done : Banned k donor)
    (a : Next k 40 donor choices40) (b : Next k 12 donor choices12) :
    Left k [[0,40,48],[0,12,48]] donor := by
  have u := stepMore k 40 hk (.inl rfl) (route40 k (branch done a))
  have v := stepMore k 12 hk (.inr rfl) (route12 k (branch done b))
  rintro d _ ⟨r,hr,sub⟩ _ p g e dbl
  simp at hr
  rcases hr with rfl|rfl
  · exact u p g e (fun x hx => dbl x (sub hx))
  · exact v p g e (fun x hx => dbl x (sub hx))

theorem splitFive (done : Banned 5 [0,12,31,47,48])
    (a : Next 5 40 [0,12,31,47,48] choices40)
    (b : Next 5 12 [0,12,31,47,48] choices12) : open5 :=
  splitPair (.inl rfl) done a b
theorem splitSix (done : Banned 6 [0,31,11,40,12,48])
    (a : Next 6 40 [0,31,11,40,12,48] choices40)
    (b : Next 6 12 [0,31,11,40,12,48] choices12) : open6 :=
  splitPair (.inr rfl) done a b
#print axioms splitFive
#print axioms splitSix
