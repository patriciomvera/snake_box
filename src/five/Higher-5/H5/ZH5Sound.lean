import ZH5Model
import ZH5Link
namespace Q7.OrbitH5
open Higher CertH5 Orbit001247

theorem sound (refute : ∀ f, Roots f → False) : Banned 5 [0, 12, 31, 47, 48] := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : ports.Nodup := by decide
  have r : d ⊆ ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx,sub⟩)
    rw [h.size] at a
    exact (show ¬ (x::ports).length ≤ 5 by simp [ports]) a
  have sh : Sheet p 5 w ports :=
    ⟨g,h.nd,nd,h.seen,fun x => ⟨dbl x,fun z => r ((h.ports x).mpr z)⟩,rfl,h.area,h.balance⟩
  have ph : Physical w p := ⟨g,sh,e,dbl⟩
  exact refute (assign p) (linkRoots (ph.model (geometry sh (by simp [ports,List.subset_def]))))
#print axioms sound
