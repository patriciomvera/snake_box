module
public import Lean

@[expose] public section
namespace Chunks

abbrev Path := Fin 52 → Bool × (Fin 6 → Bool)

def good (p : Path) := Function.Injective p ∧ ∀ i j,
    (((p i).1 = (p j).1 ∧ (∃ a, (p i).2 a ≠ (p j).2 a ∧ ∀ b, b ≠ a → (p i).2 b = (p j).2 b)) ∨
     ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1 = j.val ∨ j.val+1 = i.val

def changes : Bool → List Bool → Nat
  | _, [] => 0
  | b, c :: rest => (if b = c then 0 else 1) + changes c rest

def count (p : Path) := changes (p 0).1
  (List.ofFn fun j : Fin 51 => (p ⟨0+j.val+1,by omega⟩).1)

def col (p : Path) (i : Fin 52) := (BitVec.ofBoolListLE (List.ofFn (p i).2)).toNat

def ban (k : Nat) (s : List Nat) := ∀ p : Path, good p → count p = k →
    (∀ x ∈ s, ∃ i j : Fin 52, i.val+1 = j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) → False
def done (r xs : List Nat) := ∀ x ∈ xs, ban 5 (r ++ [x])
end Chunks
