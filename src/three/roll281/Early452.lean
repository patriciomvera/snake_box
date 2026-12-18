import FastSplit
namespace C24.Fast
open SnakeForestExtremalFast SnakePairProgram SnakePairLiteral LeftToSolvePilot
def starts (a : Nat) := (List.range 64).filter a.testBit
noncomputable def handles (v : C3Rank12.Node) (r : Nat) (ms : List Nat) (z : Nat) :=
  (sideMasks literal6 r z (v.2 &&& (literal6.all ^^^ oneBit z))).all
    (fun m => ms.contains (v.1.selected ||| m))
theorem atStarts {r : Nat} {v : C3Rank12.Node} {ms : List Nat}
    (ok : (starts v.2).all (handles v r ms) = true) :
    (extremalMasks literal6 r 24 0 v.1 v.2).all ms.contains = true := by
  apply List.all_eq_true.mpr
  intro m hm
  rw [extremalMasks] at hm
  split at hm
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hn
    split at h
    · rename_i ht
      have b := List.all_eq_true.mp ok z (List.mem_filter.mpr ⟨hz,ht⟩)
      exact List.all_eq_true.mp b n h
    · contradiction
  · contradiction
#print axioms atStarts
end C24.Fast
