import Lean
example (bank : Nat → Nat) (j : Fin 64) : (bank) 192+j.val = bank (192 + j.val) := rfl
