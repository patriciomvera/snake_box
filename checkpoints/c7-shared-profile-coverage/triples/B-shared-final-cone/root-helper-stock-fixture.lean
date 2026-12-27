import Lean
theorem q7_root_upper {f : Nat → Bool} {i a b c : Nat} {ns : List Nat}
    (cap : f i → ns.countP f ≤ 2)
    (nd : ([a,b,c] : List Nat).Nodup)
    (sub : [a,b,c] ⊆ ns) :
    ¬ f i ∨ ¬ f a ∨ ¬ f b ∨ ¬ f c := by
  by_cases hi : f i
  · right
    by_cases ha : f a
    · right
      by_cases hb : f b
      · right
        intro hc
        have hsub : [a,b,c] ⊆ ns.filter f := by
          intro y hy
          refine List.mem_filter.mpr ⟨sub hy,?_⟩
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with rfl|rfl|rfl
          · exact ha
          · exact hb
          · exact hc
        have hlen := nd.length_le_of_subset hsub
        rw [← List.countP_eq_length_filter] at hlen
        simp only [List.length_cons,List.length_nil] at hlen
        have hcap := cap hi
        omega
      · exact Or.inl hb
    · exact Or.inl ha
  · exact Or.inl hi

theorem q7_root_lower {f : Nat → Bool} {i omitted : Nat} {ns rest : List Nat}
    {flag : Prop}
    (deg : f i → 2 ≤ ns.countP f ∨ flag)
    (nd : ns.Nodup)
    (cover : ∀ y ∈ ns, y ≠ omitted → y ∈ rest) :
    ¬ f i ∨ (∃ y ∈ rest, f y) ∨ flag := by
  by_cases hi : f i
  · right
    rcases deg hi with hdeg|hflag
    · left
      apply Classical.byContradiction
      intro nohit
      have hsub : ns.filter f ⊆ [omitted] := by
        intro y h
        obtain ⟨hy,hf⟩ := List.mem_filter.mp h
        by_cases e : y = omitted
        · simpa [e]
        · exact False.elim (nohit ⟨y,cover y hy e,hf⟩)
      have nd' : (ns.filter f).Nodup := nd.sublist List.filter_sublist
      have hlen := nd'.length_le_of_subset hsub
      rw [← List.countP_eq_length_filter] at hlen
      simp only [List.length_cons,List.length_nil] at hlen
      omega
    · exact Or.inr hflag
  · exact Or.inl hi

theorem q7_literal_word {f : Nat → Bool} {w k : Nat} {b : Bool}
    (hf : f k = b)
    (hw : w.testBit (2*k+(if b then 0 else 1)) = true) :
    ∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  refine ⟨2*k+(if b then 0 else 1),hw,?_⟩
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]
    simpa using hf
  · rw [show (2*k+0)/2=k by omega,show (2*k+0)%2=0 by omega]
    simpa using hf

#print axioms q7_root_upper
#print axioms q7_root_lower
#print axioms q7_literal_word
