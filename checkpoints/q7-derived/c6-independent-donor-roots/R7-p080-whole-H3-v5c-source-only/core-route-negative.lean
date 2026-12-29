import Lean
example : ∀ k : Fin 47, k.val < 46 := by
  decide +kernel
