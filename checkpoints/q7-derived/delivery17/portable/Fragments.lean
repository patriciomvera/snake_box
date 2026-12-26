import Std

namespace Boundary

def holds (f : Nat → Bool) (words : List Nat) : Prop :=
  ∀ w ∈ words, ∃ j : Nat, let k := (w >>> (13*j)) % 8192; k ≠ 0 ∧ f (k / 2) = (k % 2 == 0)

theorem assemble (f : Nat → Bool) (parts : List (List Nat)) :
    holds f parts.flatten ↔ ∀ part ∈ parts, holds f part := by
  constructor
  · intro h part hp w hw
    exact h w (List.mem_flatten.mpr ⟨part, hp, hw⟩)
  · intro h w hw
    obtain ⟨part, hp, hw⟩ := List.mem_flatten.mp hw
    exact h part hp w hw

#print axioms assemble
end Boundary
