import Case5
import Case6
import Case7
namespace Higher
open Q7.Orbit001247 SnakeAllCrossings SnakeCut SnakeCrossingCaps SnakeOneCrossing
set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem overfull {k} {s t : List Nat} (sub : t ⊆ s) (b : Bool) (same : ∀ y ∈ t, odd6 y = b)
    (over : cube.countP (near t) > 2*t.length + cap k) : Banned k s := by
  intro p g e h
  obtain ⟨w,d,sh⟩ := sheetOf g
  have a := sh.cut t (fun x hx => (sh.ports x).mpr (h x (sub hx))) b same
  rw [e] at a
  omega

theorem disjointTriple {k} (h : k ≤ 7) : Banned k [0,3,12,48] := by
  apply overfull (t:=[3,12,48]) (by simp [List.subset_def]) false (by decide)
  rw [show cube.countP (near [3,12,48]) = 18 by decide +kernel]
  simp [cap]; omega

def open7 : List (List Nat) :=
  [[0,24,40,48],[0,36,40,48],[0,20,40,48],[0,60,12,48],[0,6,40,48],[0,58,12,48],[0,51,12,48]]
theorem sevenRemaining (h : ∀ s ∈ open7, Banned 7 s) : ¬ CaseWitness 7 := by
  apply K7.reduce
  intro s hs
  by_cases e : s = [0,3,12,48]
  · exact e.symm ▸ disjointTriple (by decide)
  exact h s (by simp [K7.reps] at hs; simp [open7]; grind)
theorem sevenSize : open7.length = 7 ∧ open7.Nodup := by decide

theorem coverProfile {k} (low : Below k) (h : CaseWitness k) :
    ∃ w : Snake, Ordered (@wordAdj 7) w ∧ Minimum k w ∧ profile w ∈ residual k := by
  obtain ⟨a,w,g,e⟩ := h
  exact ⟨w,g,minimum g low,survivors g (minimum g low) a e⟩

theorem assemble (low : Below 5)
    (five : ∀ s ∈ K5.reps, Banned 5 s)
    (six : ∀ s ∈ K6.reps, Banned 6 s)
    (seven : ∀ s ∈ open7, Banned 7 s) :
    ¬ ∃ w : Snake, Ordered (@wordAdj 7) w := by
  rintro ⟨w,g⟩
  obtain ⟨a,h⟩ := few_crossings w g
  have c : CaseWitness (count a w) := ⟨a,w,g,rfl⟩
  by_cases e : count a w < 5
  · exact low _ e c
  rcases (show count a w = 5 ∨ count a w = 6 ∨ count a w = 7 by omega) with t|t|t
  · exact K5.reduce five (t ▸ c)
  · exact K6.reduce six (t ▸ c)
  · exact sevenRemaining seven (t ▸ c)
#print axioms disjointTriple
#print axioms sevenRemaining
#print axioms coverProfile
#print axioms assemble
