import TriangleCoverBase
namespace TriangleCover
open Wedge Higher
theorem finishPicked (r eligible skip : List Nat) (len : r.length=4)
    (cover : ∀ x : Fin 64, x.val ∉ r → (∀ z ∈ r, adjacent z x.val = false) → x.val ∈ eligible)
    (single : ∀ x ∈ eligible, x ∉ skip → Banned 6 (r++[x]))
    (pairs : ∀ x ∈ skip, ∀ y ∈ skip, x<y → Banned 6 (r++[x,y])) :
    Banned 6 r := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  obtain ⟨x,hx,nx⟩ := extra h r (by omega)
  obtain ⟨y,hy,ny⟩ := extra h (x::r) (by simp [len])
  have yn : y ∉ r := fun m => ny (List.mem_cons_of_mem _ m)
  have xa : ∀ z ∈ r, adjacent z x = false :=
    fun z hz => Higher.independent g (dbl z hz) ((h.ports x).mp hx)
  have ya : ∀ z ∈ r, adjacent z y = false :=
    fun z hz => Higher.independent g (dbl z hz) ((h.ports y).mp hy)
  have xe : x∈eligible := cover ⟨x,validPort h x hx⟩ nx xa
  have ye : y∈eligible := cover ⟨y,validPort h y hy⟩ yn ya
  have dx := (h.ports x).mp hx
  have dy := (h.ports y).mp hy
  by_cases sx : x ∈ skip
  · by_cases sy : y ∈ skip
    · by_cases lt : x<y
      · apply pairs x sx y sy lt p g e
        intro z hz
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with hz|hz|hz
        · exact dbl _ hz
        · rw [hz]; exact dx
        · rw [hz]; exact dy
      · have ne : y≠x := fun same => ny (by simp [same])
        have lt' : y<x := by omega
        apply pairs y sy x sx lt' p g e
        intro z hz
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with hz|hz|hz
        · exact dbl _ hz
        · rw [hz]; exact dy
        · rw [hz]; exact dx
    · apply single y ye sy p g e
      intro z hz
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with hz|hz
      · exact dbl _ hz
      · rw [hz]; exact dy
  · apply single x xe sx p g e
    intro z hz
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with hz|hz
    · exact dbl _ hz
    · rw [hz]; exact dx
end TriangleCover
#print axioms TriangleCover.finishPicked
