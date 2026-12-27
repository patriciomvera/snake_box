import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2
import Mathlib

/- A refinement of the low-minimum step. Keep the very same normalized
   path and its chosen axis. No second coordinate choice is needed. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ c 0 = 2)

def H2 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ c 0 = 3)

def H3 : Prop :=
  ¬ ∃ p : Fin 52 → Fin 7 → Bool, (Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (let c := fun a : Fin 7 => (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a)
     (∀ a, c 0 ≤ c a) ∧ c 0 = 4)

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1 := by
  rintro two three four ⟨p, ordered, start, least, lo, hi⟩
  let n := (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
    (fun t => t.1 0 != t.2 0)
  change 2 ≤ n at lo
  change n ≤ 4 at hi
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with e | e | e
  · exact two ⟨p, ordered, start, least, e⟩
  · exact three ⟨p, ordered, start, least, e⟩
  · exact four ⟨p, ordered, start, least, e⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1
