module
public import Lean
import Four
import CountTransport

#check Census.four_crossings_impossible
#print axioms Census.four_crossings_impossible
public theorem noFour :
    ¬ ∃ (a : Fin 7) (p : Fin 52 → Fin 7 → Bool),
      (Function.Injective p ∧ ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = 4 :=
  fun h => Census.four_crossings_impossible ((portable_cases 4).mpr h)
#print axioms noFour
