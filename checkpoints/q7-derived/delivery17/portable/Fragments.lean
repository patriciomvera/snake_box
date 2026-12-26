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
theorem indexed (f : Nat → Bool) (parts : List (List Nat)) :
    holds f parts.flatten ↔ ∀ i : Fin parts.length, holds f (parts.get i) := by
  rw [assemble]
  constructor
  · intro h i
    exact h _ (List.get_mem parts i)
  · intro h part hp
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    rw [← hi]
    exact h i

theorem transfer {W : Prop} {roots parts : List (List Nat)}
    (link : W → ∃ f, holds f roots.flatten)
    (step : ∀ f, holds f roots.flatten → ∀ i : Fin parts.length, holds f (parts.get i))
    (close : ∀ f, holds f roots.flatten → holds f parts.flatten → False) : ¬ W := by
  intro witness
  obtain ⟨f, h⟩ := link witness
  exact close f h ((indexed f parts).mpr (step f h))

#print axioms indexed
#print axioms transfer
end Boundary
