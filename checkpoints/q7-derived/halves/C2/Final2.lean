import Scene2
open Q6TwoAxis Q6TwoAxis.Pair26 Cert26.L2
private def target2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let ord := fun (n : Nat) (x : Fin (n+1) → Fin 6 → Bool) =>
    Function.Injective x ∧ ∀ i j, edge (x i) (x j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
  ∀ (a b c : Nat), a+b+c = 49 → b = 23 → a = 13 →
    ¬ ∃ (l : Fin (a+1) → Fin 6 → Bool) (m : Fin (b+1) → Fin 6 → Bool)
        (r : Fin (c+1) → Fin 6 → Bool),
      (∀ k, m 0 k = false) ∧
      (∀ i j : Fin (b+1), i.val+1 = j.val → i.val ≤ 2 →
        ∀ k : Fin 6, (m i k ≠ m j k ↔ k.val = i.val)) ∧
      ord a l ∧ ord b m ∧ ord c r ∧
      (∀ i j, l i = m j ↔ i.val = a ∧ j.val = 0) ∧
      (∀ j k, m j = r k ↔ j.val = b ∧ k.val = 0) ∧
      (∀ i k, l i ≠ r k ∧ ¬ edge (l i) (r k))

theorem public2 (cuts : ∀ p ∈ targets, Reject p.1 p.2) : target2 := by
  intro a b c sum hb ha
  subst a b
  have hc : c = 13 := by omega
  subst c
  rintro ⟨l,m,r,_,_,hl,hm,hr,lm,mr,sep⟩
  change segment 13 l at hl
  change segment 13 r at hr
  change segment 23 m at hm
  let z := fun i : Fin 28 => if h : i.val ≤ 13 then l ⟨i.val,by omega⟩ else r ⟨i.val-14,by omega⟩
  have hz : ordered 13 z := by
    have both (i j : Fin 28) : (z i = z j → i = j) ∧ (edge6 (z i) (z j) ↔ seq 13 i j) := by
      dsimp only [z,Pair26.seq]
      split_ifs
      · rw [hl.2]; refine ⟨fun e => Fin.ext (congrArg (@Fin.val 14) (hl.1 e)),?_⟩; dsimp; omega
      · have e := sep ⟨i.val,by omega⟩ ⟨j.val-14,by omega⟩
        exact ⟨fun t => False.elim (e.1 t),iff_of_false e.2 (by omega)⟩
      · have e := sep ⟨j.val,by omega⟩ ⟨i.val-14,by omega⟩
        refine ⟨fun t => False.elim (e.1 t.symm),iff_of_false ?_ (by omega)⟩
        rintro ⟨a,n,t⟩
        exact e.2 ⟨a,n.symm,fun j ne => (t j ne).symm⟩
      · rw [hr.2]
        exact ⟨fun e => by have := congrArg Fin.val (hr.1 e); dsimp at this; omega,by dsimp; omega⟩
    exact ⟨fun {i j} => (both i j).1,fun i j => (both i j).2⟩
  refine scene cuts 23 (by decide) rfl z hz m hm.1 ?_ ?_
  · intro i j; rw [hm.2]; unfold along; omega
  · intro i j
    unfold z touch
    split
    · rw [lm]; dsimp; omega
    · rw [eq_comm,mr]; dsimp; omega
#print axioms public2
