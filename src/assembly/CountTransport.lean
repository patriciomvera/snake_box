import AllCrossings

open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings

theorem bit_changes_eq {n : Nat} (p : Fin (n+1) → Word 7) (a : Fin 7) :
    changes (p 0 a) (List.ofFn (fun i : Fin n => p i.succ a)) =
      (List.ofFn (fun i : Fin n => (p i.castSucc, p i.succ))).countP (fun t => t.1 a != t.2 a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, changes, List.countP_cons]
    change (if p 0 a = p (Fin.succ 0) a then 0 else 1) +
        changes (p (Fin.succ 0) a) (List.ofFn fun i : Fin n => p i.succ.succ a) = _
    rw [ih (fun i => p i.succ)]
    simp [Nat.add_comm] <;> rfl

theorem portable_count (p : Fin 52 → Word 7) (a : Fin 7) :
    count a p = (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) := by
  rw [← bit_changes_eq]
  simp [count, sideSequence, splitWord, swapWord, swapZero, Fin.succ]

theorem portable_cases (k : Nat) :
    CaseWitness k ↔ ∃ (a : Fin 7) (p : Fin 52 → Fin 7 → Bool),
      (Function.Injective p ∧ ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
        (fun t => t.1 a != t.2 a) = k := by
  unfold CaseWitness
  simp only [portable_count]
  rfl
#print axioms portable_cases
