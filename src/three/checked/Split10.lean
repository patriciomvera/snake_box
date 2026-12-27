import ForestExtremalFast
import PairLiteralConfig

namespace C3Rank10
open SnakeForestExtremalFast SnakePairLiteral SnakePairProgram SnakeForestSearch

theorem byChildren {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next literal6 s,
      (extremalMasks literal6 10 25 7 t (excludeSite literal6 t.x a)).all l.contains = true) :
    (extremalMasks literal6 10 25 8 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [extremalMasks] at mem
  split at mem
  · obtain ⟨t,h,u⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (kids t h) m u
  · simp at mem

end C3Rank10
