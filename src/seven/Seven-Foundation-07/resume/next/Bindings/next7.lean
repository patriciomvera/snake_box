import Ledger
namespace Higher
open SnakeAllCrossings
def lastFour : List (List Nat) := [[0,24,40,48],[0,36,40,48],[0,20,40,48],[0,60,12,48]]
theorem joinSeven (x : Banned 7 [0,6,40,48]) (y : Banned 7 [0,58,12,48])
    (z : Banned 7 [0,51,12,48]) (donor : Banned 7 [0,12,21,31,47,48,51])
    (rest : Left 7 lastFour [0,12,21,31,47,48,51]) : ¬ CaseWitness 7 := by
  apply sevenRemaining
  intro s hs
  have closed := useDonor donor rest
  simp only [open7,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed _ (by decide)
  · exact closed _ (by decide)
  · exact closed _ (by decide)
  · exact closed _ (by decide)
  · exact x
  · exact y
  · exact z
#print axioms joinSeven

theorem pending7 (x : Banned 7 [0,6,40,48]) (y : Banned 7 [0,58,12,48])
    (z : Banned 7 [0,51,12,48])
    (rest : Left 7 lastFour [0,12,21,31,47,48,51]) : remaining7 := by
  rintro d c ⟨s,hs,sub⟩ ne
  have lift (a : Banned 7 s) : Banned 7 d := by
    intro p g k dbl
    exact a p g k (fun i hi => dbl i (sub hi))
  simp only [open7,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rest d c ⟨_,by decide,sub⟩ ne
  · exact rest d c ⟨_,by decide,sub⟩ ne
  · exact rest d c ⟨_,by decide,sub⟩ ne
  · exact rest d c ⟨_,by decide,sub⟩ ne
  · exact lift x
  · exact lift y
  · exact lift z
#print axioms pending7
