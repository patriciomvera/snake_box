import Lean
theorem boolFalse (py : false = true) : False := by exact Bool.noConfusion py
theorem eqPorts (l : List Nat) (x y z : Nat) (P : Nat → Prop)
    (dbl : ∀ t ∈ l, P t) (hx : P x) (hy : P y)
    (hz : z ∈ l ∨ z=x ∨ z=y) : P z := by
  rcases hz with hz|hxz|hyz
  · exact dbl _ hz
  · subst z; exact hx
  · subst z; exact hy
theorem proj {n : Nat} (p : Fin n → Bool × Nat) (hgood : Function.Injective p)
    (i j : Fin n) (h : ((p i).1,(p i).2+1) = ((p j).1,(p j).2+1)) : i=j := by
  let z (k : Fin n) := ((p k).1,(p k).2+1)
  change z i=z j at h
  have zeq : (z i).2=(z j).2 ↔ (p i).2=(p j).2 := by simp [z]
  apply hgood
  have hside : (z i).1 = (z j).1 := congrArg Prod.fst h
  have hword : (z i).2 = (z j).2 := congrArg Prod.snd h
  change (p i).1 = (p j).1 at hside
  exact Prod.ext hside (zeq.mp hword)
#print axioms boolFalse
#print axioms eqPorts
#print axioms proj
