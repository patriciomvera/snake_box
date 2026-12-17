import PairPrunedFirst

namespace SnakePairUnfolded
open SnakePairProgram SnakePairSecond SnakePairFirst SnakePairTail
open SnakePairRoute SnakePairLink SnakePairPrunedFirst SnakePairLiteral

theorem unfold_frontier (c : Config) (tail d inner : Nat) (s : State) :
    frontier c tail (inner+d) s =
      (frontier c (tail+inner) d s).flatMap (frontier c tail inner) := by
  induction d generalizing s with
  | zero => simp [frontier]
  | succ k ih =>
    change (if stay c (tail+(inner+k)+1) s then (next c s).flatMap (frontier c tail (inner+k)) else []) =
      (if stay c ((tail+inner)+k+1) s then (next c s).flatMap (frontier c (tail+inner) k) else []).flatMap
        (frontier c tail inner)
    rw [Nat.add_assoc tail inner k]
    by_cases h : stay c (tail+(inner+k)+1) s = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (next c s).flatMap f) (funext ih)
    · simp [h]

-- Every sheet of the search carries a list of children and the verifier checks
-- that the list is not missing any generated state.
theorem unfolded {a b d : Nat} {s : State} {children : List State}
    (edges : frontier literal6 a d s = children)
    (leaves : ∀ t ∈ children,
      (SnakePairPrunedFirst.candidates literal6 a t).all (safePass b) = true) :
    (SnakePairPrunedFirst.candidates literal6 (a+d) s).all (safePass b) = true := by
  rw [coverage,edges,List.all_flatMap]
  exact List.all_eq_true.mpr leaves

-- Keep candidate coverage and right-side exclusion as separate obligations.
theorem excluded_by_sheet {a b : Nat} {s : State} {masks : List Nat}
    (coverage : SnakePairPrunedFirst.candidates literal6 a s = masks)
    (checked : masks.all (safePass b) = true) :
    (SnakePairPrunedFirst.candidates literal6 a s).all (safePass b) = true :=
  coverage ▸ checked

theorem rooted_pair_of_unfolded {a b : Nat}
    (complete : (SnakePairPrunedFirst.candidates literal6 a (starting literal6)).all
      (safePass b) = true) :
    ¬ SnakeOneCrossing.RootedPair 6 a b := by
  apply rooted_pair_of_normalized_exclusion
  intro l r llen rlen path norm right nodup clean
  have m := traced path norm (selected := 1)
  change 1 ||| drawn l ∈ SnakePairPrunedFirst.candidates cfg l.length (starting cfg) at m
  rw [llen,show cfg=literal6 by exact configure6_exact] at m
  have passed := List.all_eq_true.mp complete _ m
  have fail := passes_contradicted_by_right l r right nodup clean
  rw [rlen] at fail
  rw [fail] at passed
  cases passed

#print axioms unfold_frontier
#print axioms unfolded
#print axioms excluded_by_sheet
#print axioms rooted_pair_of_unfolded
end SnakePairUnfolded
