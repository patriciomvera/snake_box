module
public import Lean
import ThroughThree

#check low_from_four
#print axioms low_from_four
public theorem throughThreeApplication (h :
    ¬ ∃ (a : Fin 7) (p : Fin 52 → Fin 7 → Bool),
      (Function.Injective p ∧ ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = 4) : (
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (2 ≤ c 0 ∧ c 0 ≤ 4))) :=
  low_from_four (fun w => h ((portable_cases 4).mp w))
#print axioms throughThreeApplication
