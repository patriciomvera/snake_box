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

theorem q7_B_upper (f : Nat → Bool) (i : Fin 128) (a b c : Nat) {w : Nat} :
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
S f → ([a,b,c] : List Nat).Nodup → [a,b,c] ⊆ N i.val →
(∀ x ∈ [i.val+1,a,b,c], w.testBit (2*x+1) = true) →
∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  dsimp only
  intro hs nd sub hb
  rcases q7_root_upper (fun h => (hs.2.1 i h).1) nd sub with h|h|h|h
  · exact q7_literal_word (Bool.eq_false_iff.mpr h) (hb _ (by simp))
  · exact q7_literal_word (Bool.eq_false_iff.mpr h) (hb _ (by simp))
  · exact q7_literal_word (Bool.eq_false_iff.mpr h) (hb _ (by simp))
  · exact q7_literal_word (Bool.eq_false_iff.mpr h) (hb _ (by simp))

theorem q7_B_lower (f : Nat → Bool) (i : Fin 128) (omitted : Nat) (rest : List Nat) {w : Nat} :
let p:List Nat:=[0,3,63]
let N:=fun i:Nat=>(List.range 7).map (fun j=>1+(i^^^(1<<<j)))
let E:=fun i:Nat=>((List.range 6).countP (i%64).testBit)%2=0
let D:=fun x:Nat=>281+x
let T:=fun x j:Nat=>344+7*x+j
let S:=fun f:Nat→Bool=>
 (∀ x∈p, f (x+1)∧f (x+65)∧∀ b∈[0,64],∃ j:Fin 6,f (1+((x+b)^^^(1<<<j.val))))∧
 (∀ i:Fin 128,f (i.val+1)→(N i.val).countP f≤2∧(2≤(N i.val).countP f∨(E i.val∧f (129+i.val))))∧
 (∀ i:Fin 128,E i.val→f (129+i.val)→∀ j:Fin 6,f (257+12*(i.val/64)+2*j.val+(i.val.testBit j.val).toNat))∧
 (∀ j:Fin 12,¬(f (257+2*j.val)∧f (258+2*j.val)))∧
 (∀ x:Fin 64,¬E x.val→let m:=p.countP (fun y=>[1,2,4,8,16,32].contains (x.val^^^y));
 ((m = 0) → f (x.val+1) ∨ f (x.val+65)) ∧ ((1 < m) → ¬ f (x.val+1) ∧ ¬ f (x.val+65))) ∧
 (∀ i:Fin 128,∀ j l:Fin 7,j<l→¬i.val.testBit j.val→¬i.val.testBit l.val→
 ¬(f (i.val+1)∧f (1+(i.val^^^(1<<<j.val)))∧f (1+(i.val^^^(1<<<l.val)))∧f (1+(i.val^^^(1<<<j.val)^^^(1<<<l.val)))))∧
 (∀ x:Fin 64,f (D x.val)→f (x.val+1)∧f (x.val+65))∧
 (∀ x:Fin 64,∀ j:Fin 7,f (T (x.val+1) (j.val+1))→(f (T x.val (j.val+1))∨f (D x.val))∧(0<j.val→f (T x.val (j.val+1))∨f (T x.val j.val)))∧
 (∀ j:Fin 7,¬f (T 0 (j.val+1)))∧f (T 64 7)
S f → (N i.val).Nodup → (∀ y ∈ N i.val, y ≠ omitted → y ∈ rest) →
w.testBit (2*(i.val+1)+1) = true →
(∀ y ∈ rest, w.testBit (2*y) = true) →
(E i.val → w.testBit (2*(129+i.val)) = true) →
∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  dsimp only
  intro hs nd cover hn hb he
  rcases q7_root_lower (fun h => (hs.2.1 i h).2) nd cover with h|⟨y,hy,h⟩|h
  · exact q7_literal_word (Bool.eq_false_iff.mpr h) hn
  · exact q7_literal_word (b:=true) h (hb y hy)
  · exact q7_literal_word (b:=true) h.2 (he h.1)

#print axioms q7_B_upper
#print axioms q7_B_lower
