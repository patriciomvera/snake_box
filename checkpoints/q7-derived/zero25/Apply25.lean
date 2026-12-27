import Scene25
open Q6TwoAxis Q6TwoAxis.Pair26 Q6TwoAxis.Pair26.Solo Cert26.L3
private def target25 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  let blocked := fun (u v : Nat) (x : Fin (u+1) → Fin 6 → Bool)
      (y : Fin (v+1) → Fin 6 → Bool) =>
    ∀ (e : Fin (u+1)), e.val = 0 ∨ e.val = u → ∀ w : Fin 6 → Bool,
      (∀ i, w ≠ x i ∧ (edge w (x i) ↔ i = e)) →
      (∀ j, w ≠ y j ∧ ¬ edge w (y j)) → False
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    (∀ k, q 0 k = false) →
    ∀ a b c d : Nat, (total : a+b+c+d = 48) → 2 ≤ b → 2 ≤ c →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true →
    a+c = 25 →
    let l := fun i : Fin (a+1) => q ⟨0+i.val,by omega⟩
    let f := fun j : Fin (c+1) => q ⟨(a+1)+(b+1)+j.val,by omega⟩
    a = 0 → blocked a c l f → False
theorem apply25 (cl : Classifies) (cuts : ∀ p ∈ targets, Reject p.1 p.2) : target25 := by
  intro s q inj rel _ a b c d sum lo _ shape len _ _ ha _
  subst a
  have hc : c = 25 := by omega
  subst c
  change ∀ i j, ((s i = s j ∧ edge6 (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔ i.val+1=j.val ∨ j.val+1=i.val at rel
  have col (i : Fin 52) : s i = true ↔ (1 ≤ i.val ∧ i.val ≤ b+1) ∨ b+28 ≤ i.val := by
    have h := congrArg (fun l : List Bool => l[i.val]?) shape
    simp only [List.getElem?_ofFn,Fin.isLt,↓reduceDIte,List.getElem?_append,List.length_append,
      List.length_replicate,List.getElem?_replicate] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> first | omega | (rw [h]; simp <;> omega)
  let p (i : Fin 27) : Fin 52 := if i.val < 26 then ⟨i.val+b+2,by omega⟩ else 0
  let t (i : Fin 25) : Fin 52 := if i.val ≤ b then ⟨i.val+1,by omega⟩ else ⟨i.val+27,by omega⟩
  have a (i) : s (p i) = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,col]; unfold p; split <;> simp <;> omega
  have c (i) : s (t i) = true := by
    rw [col]; unfold t; split <;> simp <;> omega
  have heavy : ordered 25 (q ∘ p) := by
    constructor
    · intro i j h
      have e := inj (p i) (p j) (by rw [a,a]) h
      unfold p at e
      split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
    · intro i j
      have e := rel (p i) (p j)
      simp only [a,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
      simp only [Function.comp_apply,e,Pair26.seq]
      unfold p; split_ifs <;> simp <;> omega
  refine scene cl cuts b (by omega) _ heavy (q ∘ t) ?_ ?_ ?_
  · intro i j h
    have e := inj (t i) (t j) (by rw [c,c]) h
    unfold t at e; split_ifs at e <;> (have he := congrArg Fin.val e; dsimp at he <;> omega)
  · intro i j
    have e := rel (t i) (t j)
    simp only [c,ne_eq,not_true_eq_false,false_and,true_and,or_false] at e
    simp only [Function.comp_apply,e,along]
    unfold t; split_ifs <;> simp <;> omega
  · intro i j
    have e := rel (p i) (t j)
    simp [a,c] at e
    simp only [Function.comp_apply,e,touch]
    unfold p t; split_ifs <;> simp <;> omega
#print axioms apply25
