import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2
import Mathlib

/- Keep the minimum axis fixed. For seven flips the normalized witness
   already includes the profile of the two excess flips. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (c 0 = 5))

def H2 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (c 0 = 6))

def H3 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ (c 0 = 7 ∧ (∃ a b : Fin 7, ∀ i, c i = 7 + (if i = a then 1 else 0) + (if i = b then 1 else 0))))

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2 := by
  rintro five six seven ⟨p, ordered, start, least, lo, hi, prof⟩
  let n := (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
    (fun t => t.1 0 != t.2 0)
  change 5 ≤ n at lo
  change n ≤ 7 at hi
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 by omega) with e | e | e
  · exact five ⟨p, ordered, start, least, e⟩
  · exact six ⟨p, ordered, start, least, e⟩
  · exact seven ⟨p, ordered, start, least, e, prof e⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1
