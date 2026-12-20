namespace Wedge

def swap (a i : Fin 7) : Fin 7 := if i = 0 then a else if i = a then 0 else i

def pathAt (p : Fin 52 → Word 7) (a : Fin 7) : Path :=
  fun i => (p i a, fun j => p i (swap a j.succ))

theorem swapTwice (a i : Fin 7) : swap a (swap a i) = i := by
  by_cases h : i = 0
  · subst i
    by_cases e : a = 0 <;> simp [swap,e]
  by_cases e : i = a <;> simp [swap,h,e]

theorem swapAdj (x y : Word 7) (a : Fin 7) :
    wordAdj x y ↔ wordAdj (fun i => x (swap a i)) (fun i => y (swap a i)) := by
  constructor
  · rintro ⟨i,ne,eq⟩
    refine ⟨swap a i, ?_, fun j h => eq (swap a j) ?_⟩
    · simpa only [swapTwice] using ne
    · exact fun e => h ((swapTwice a j).symm.trans (congrArg (swap a) e))
  · rintro ⟨i,ne,eq⟩
    refine ⟨swap a i,ne,fun j h => ?_⟩
    have g := eq (swap a j) (fun e => h ((swapTwice a j).symm.trans (congrArg (swap a) e)))
    simpa only [swapTwice] using g

theorem adjAtZero (x y : Word 7) :
    wordAdj x y ↔ (x 0 = y 0 ∧ wordAdj (fun i : Fin 6 => x i.succ) (fun i => y i.succ)) ∨
    (x 0 ≠ y 0 ∧ (fun j : Fin 6 => x j.succ) = (fun j : Fin 6 => y j.succ)) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k

theorem goodAt {p : Fin 52 → Word 7}
    (ord : Function.Injective p ∧ ∀ i j, wordAdj (p i) (p j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val) (a : Fin 7) : Good (pathAt p a) := by
  constructor
  · intro i j e
    apply ord.1
    have t (b) : p i (swap a b) = p j (swap a b) := by
      refine Fin.cases ?_ (fun l => ?_) b
      · exact congrArg Prod.fst e
      · exact congrFun (congrArg Prod.snd e) l
    funext b
    simpa only [swapTwice] using t (swap a b)
  · intro i j
    exact ((swapAdj (p i) (p j) a).trans (adjAtZero _ _)).symm.trans (ord.2 i j)

theorem bitChangesAt {n : Nat} (p : Fin (n+1) → Word 7) (a : Fin 7) :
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

theorem countAt (p : Fin 52 → Word 7) (a : Fin 7) :
    changes (pathAt p a 0).1 (tailSides (pathAt p a) 0 51 rfl) =
      (List.ofFn (fun i : Fin 51 => (p i.castSucc,p i.succ))).countP (fun t => t.1 a != t.2 a) := by
  rw [← bitChangesAt]
  apply congrArg (changes (p 0 a))
  unfold tailSides
  apply congrArg List.ofFn
  funext i
  apply congrArg (fun j => p j a)
  exact Fin.ext (by simp)

end Wedge
