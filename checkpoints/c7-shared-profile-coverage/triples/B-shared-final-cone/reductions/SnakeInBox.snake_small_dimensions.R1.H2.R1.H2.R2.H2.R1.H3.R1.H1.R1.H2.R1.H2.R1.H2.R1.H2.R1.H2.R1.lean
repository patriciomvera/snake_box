import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Theorem-only helpers for insertion inside the exact namespace of a NEW genuine reduction.
-- Proof terms/tactic bodies are extracted from the already accepted V36a33 replay.
-- Expanded predicate/operation definitions below are definitionally equal to Replay.Sat/merge/res.
-- This formatting candidate is NOT yet checked as a new OMA reduction.

theorem q7_clause_resolve {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (b : ∃ i, y.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (k : Nat) :
    ∃ i, ((x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))).testBit i = true ∧
      f (i/2) = (i%2 == 0) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [Nat.testBit_or,Nat.testBit_xor,u,h],e⟩

theorem q7_clause_or {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i/2) = (i%2 == 0)) :
    ∃ i, (x ||| y).testBit i = true ∧ f (i/2) = (i%2 == 0) := by
  obtain ⟨i,h,e⟩ := a
  exact ⟨i,by simp [Nat.testBit_or,h],e⟩

theorem q7_clause_empty {f : Nat → Bool}
    (h : ∃ i, (0:Nat).testBit i = true ∧ f (i/2) = (i%2 == 0)) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a

theorem q7_lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

theorem q7_mask_res_sound {f : Nat → Bool} {mask x y : Nat}
    (maskEven : ∀ k, mask.testBit k = true → k % 2 = 0)
    (a : ∃ i, x.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (b : ∃ i, y.testBit i = true ∧ f (i/2) = (i%2 == 0)) :
    let m := (x &&& (y >>> 1)) &&& mask
    let r := if m != 0 then
      let p := m ^^^ (m &&& (m - 1))
      (x ^^^ p) ||| (y ^^^ (p * 2))
    else
      let m2 := ((x >>> 1) &&& y) &&& mask
      if m2 != 0 then
        let p := m2 ^^^ (m2 &&& (m2 - 1))
        (y ^^^ p) ||| (x ^^^ (p * 2))
      else x ||| y
    ∃ i, r.testBit i = true ∧ f (i/2) = (i%2 == 0) := by
  dsimp only
  split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& mask) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j,hj_bit,hj_eq⟩ := q7_lsb_pow2 _ hm0
    have hmask : mask.testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := maskEven j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq,hj2,show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact q7_clause_resolve a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& mask) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j,hj_bit,hj_eq⟩ := q7_lsb_pow2 _ hm0
      have hmask : mask.testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := maskEven j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq,hj2,show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact q7_clause_resolve b a (j / 2)
    · exact q7_clause_or a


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

theorem q7_clause_resolve_shift {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (b : ∃ i, y.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (k : Nat) :
    ∃ i, ((x ^^^ (1 <<< (2*k))) ||| (y ^^^ (1 <<< (2*k+1)))).testBit i = true ∧
      f (i/2) = (i%2 == 0) := by
  simpa only [Nat.shiftLeft_eq, Nat.one_mul] using q7_clause_resolve a b k

theorem q7_signed_clause_word {f : Nat → Bool} {w : Nat} {c : List Int}
    (h : ∃ x ∈ c, f x.natAbs = decide (0 < x))
    (hm : ∀ x ∈ c, w.testBit (2*x.natAbs+(if decide (0 < x) then 0 else 1)) = true) :
    ∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  obtain ⟨x,hx,hf⟩ := h
  exact q7_literal_word hf (hm x hx)

theorem q7_array_getD_sound {f : Nat → Bool} {d : Nat} {st : Array Nat}
    (hd : ∃ j, d.testBit j = true ∧ f (j/2) = (j%2 == 0))
    (hs : ∀ x ∈ st, ∃ j, x.testBit j = true ∧ f (j/2) = (j%2 == 0))
    (i : Nat) :
    ∃ j, (st.getD i d).testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  by_cases h : i < st.size
  · simpa [Array.getD,h] using hs st[i] (Array.getElem_mem h)
  · simpa [Array.getD,h] using hd

theorem q7_array_replay_sound {f : Nat → Bool} {d : Nat}
    (hd : ∃ j, d.testBit j = true ∧ f (j/2) = (j%2 == 0))
    (ops : List (Nat × Nat × Nat)) (st : Array Nat)
    (hs : ∀ x ∈ st, ∃ j, x.testBit j = true ∧ f (j/2) = (j%2 == 0)) :
    ∀ x ∈ ops.foldl (fun acc op =>
      acc.push ((acc.getD op.1 d ^^^ (1 <<< (2*op.2.2))) |||
        (acc.getD op.2.1 d ^^^ (1 <<< (2*op.2.2+1))))) st,
      ∃ j, x.testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  induction ops generalizing st with
  | nil => exact hs
  | cons op ops ih =>
    simp only [List.foldl_cons]
    apply ih
    intro x hx
    rw [Array.mem_push] at hx
    rcases hx with h|rfl
    · exact hs x h
    · exact q7_clause_resolve_shift (q7_array_getD_sound hd hs op.1)
        (q7_array_getD_sound hd hs op.2.1) op.2.2

theorem q7_array_single_sound {f : Nat → Bool} {a : Nat}
    (ha : ∃ j, a.testBit j = true ∧ f (j/2) = (j%2 == 0)) :
    ∀ x ∈ (#[a] : Array Nat), ∃ j, x.testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  intro x hx
  simp at hx
  subst x
  exact ha

theorem q7_array_append_sound {f : Nat → Bool} {a b : Array Nat}
    (ha : ∀ x ∈ a, ∃ j, x.testBit j = true ∧ f (j/2) = (j%2 == 0))
    (hb : ∀ x ∈ b, ∃ j, x.testBit j = true ∧ f (j/2) = (j%2 == 0)) :
    ∀ x ∈ a ++ b, ∃ j, x.testBit j = true ∧ f (j/2) = (j%2 == 0) := by
  intro x hx
  rw [Array.mem_append] at hx
  exact hx.elim (ha x) (hb x)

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

def H1 : Prop :=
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
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈p, ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) → ∃ f, S f
def H2 : Prop :=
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
∀ f, S f → f 35 ∧ f 99
def H3 : Prop :=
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
∀ f, S f → ¬ (f 35 ∧ f 99)
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hm hyes hno z inj rel side l holes seen dbl
  obtain ⟨f,hf⟩ := hm z inj rel side l holes seen dbl
  exact hno f hf (hyes f hf)
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
