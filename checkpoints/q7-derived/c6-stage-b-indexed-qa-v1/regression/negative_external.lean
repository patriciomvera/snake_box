import Lean
example (bank idx : Nat → Nat) (j : Fin 64) : (bank) (idx) (192+j.val) = bank (idx (192 + j.val)) := rfl
