import Lean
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
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
∀ f, S f → ∀ c ∈ ([[-538, 306, 87, 296, 295, 294], [-87, -57], [-90, 14], [114], [14]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[-109, -57, -90, -14], [57, -90, 39], [-15, -57], [106], [102]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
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
∀ f, S f → ∀ c ∈ ([[57, -93, -115, 53], [53, -90, 39], [538, -57], [-39], [-53], [27]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
def H4 : Prop :=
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
∀ f, S f → ∀ c ∈ ([[-12, -93, 53], [61, -90, 39], [-45, -57], [-14, -57], [-87], [93]] : List (List Int)), ∃ x ∈ c, f x.natAbs = decide (0 < x)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 f hs
  let Sat := fun w : Nat => ∃ j, w.testBit j = true ∧ f (j/2) = (j%2 == 0)
  have hs0 := hs
  rcases hs with ⟨hp,hdeg,hbit,hcon,hfill,hcycle,hdelta,hcnt,hstart,hfinish⟩
  have v227037 : Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000 := q7_signed_clause_word (h1 f hs0 [-538, 306, 87, 296, 295, 294] (by decide)) (by decide)
  have v318295 : Sat 0x80000000000000080000000000000000000000000000 := q7_signed_clause_word (h1 f hs0 [-87, -57] (by decide)) (by decide)
  have v269123 : Sat 0x2000000000000000000000000000000000000010000000 := q7_signed_clause_word (h1 f hs0 [-90, 14] (by decide)) (by decide)
  have v338693 : Sat 0x1000000000000000000000000000000000000000000000000000000000 := q7_signed_clause_word (h1 f hs0 [114] (by decide)) (by decide)
  have v326476 : Sat 0x10000000 := q7_signed_clause_word (h1 f hs0 [14] (by decide)) (by decide)
  have v267418 : Sat 0x8000000002000000000000000080000000000000000000020000000 := q7_signed_clause_word (h2 f hs0 [-109, -57, -90, -14] (by decide)) (by decide)
  have v305572 : Sat 0x2000000000000000040000000040000000000000000000 := q7_signed_clause_word (h2 f hs0 [57, -90, 39] (by decide)) (by decide)
  have v319731 : Sat 0x80000000000000000000080000000 := q7_signed_clause_word (h2 f hs0 [-15, -57] (by decide)) (by decide)
  have v338261 : Sat 0x100000000000000000000000000000000000000000000000000000 := q7_signed_clause_word (h2 f hs0 [106] (by decide)) (by decide)
  have v349219 : Sat 0x1000000000000000000000000000000000000000000000000000 := q7_signed_clause_word (h2 f hs0 [102] (by decide)) (by decide)
  have v308800 : Sat 0x8000000000080000000000000000040400000000000000000000000000 := q7_signed_clause_word (h3 f hs0 [57, -93, -115, 53] (by decide)) (by decide)
  have v305492 : Sat 0x2000000000000000000400000040000000000000000000 := q7_signed_clause_word (h3 f hs0 [53, -90, 39] (by decide)) (by decide)
  have v319675 : Sat 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000 := q7_signed_clause_word (h3 f hs0 [538, -57] (by decide)) (by decide)
  have v337023 : Sat 0x80000000000000000000 := q7_signed_clause_word (h3 f hs0 [-39] (by decide)) (by decide)
  have v346706 : Sat 0x800000000000000000000000000 := q7_signed_clause_word (h3 f hs0 [-53] (by decide)) (by decide)
  have v333253 : Sat 0x40000000000000 := q7_signed_clause_word (h3 f hs0 [27] (by decide)) (by decide)
  have v309810 : Sat 0x80000000000000000000400000000000000000002000000 := q7_signed_clause_word (h4 f hs0 [-12, -93, 53] (by decide)) (by decide)
  have v305469 : Sat 0x2000000000000004000000000040000000000000000000 := q7_signed_clause_word (h4 f hs0 [61, -90, 39] (by decide)) (by decide)
  have v313833 : Sat 0x80000080000000000000000000000 := q7_signed_clause_word (h4 f hs0 [-45, -57] (by decide)) (by decide)
  have v319732 : Sat 0x80000000000000000000020000000 := q7_signed_clause_word (h4 f hs0 [-14, -57] (by decide)) (by decide)
  have v349207 : Sat 0x80000000000000000000000000000000000000000000 := q7_signed_clause_word (h4 f hs0 [-87] (by decide)) (by decide)
  have v337106 : Sat 0x40000000000000000000000000000000000000000000000 := q7_signed_clause_word (h4 f hs0 [93] (by decide)) (by decide)
  have v1 : Sat 0x4 := by
    exact q7_literal_word (f:=f) (k:=1) (b:=true) ((hp 0 (by decide)).1) (by decide)
  have v2 : Sat 0x400000000000000000000000000000000 := by
    exact q7_literal_word (f:=f) (k:=65) (b:=true) ((hp 0 (by decide)).2.1) (by decide)
  have v258 : Sat 0x200020022000 := by
    rcases q7_root_upper (f:=f) (i:=6) (a:=8) (b:=14) (c:=22) (ns:=[5, 8, 2, 14, 22, 38, 70]) (fun h => (hdeg ⟨5,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=6) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=8) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v828 : Sat 0x200000000000000000000000000020202000000000 := by
    rcases q7_root_upper (f:=f) (i:=18) (a:=22) (b:=26) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v831 : Sat 0x200000000000000020000000000000202000000000 := by
    rcases q7_root_upper (f:=f) (i:=18) (a:=22) (b:=50) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v834 : Sat 0x200000000000000020000000000020002000000000 := by
    rcases q7_root_upper (f:=f) (i:=18) (a:=26) (b:=50) (c:=82) (ns:=[17, 20, 22, 26, 2, 50, 82]) (fun h => (hdeg ⟨17,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v879 : Sat 0x80000000000080808000000000 := by
    rcases q7_root_upper (f:=f) (i:=19) (a:=23) (b:=27) (c:=51) (ns:=[20, 17, 23, 27, 3, 51, 83]) (fun h => (hdeg ⟨18,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=19) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v951 : Sat 0x8000000000000000000000000000000a80000000000 := by
    rcases q7_root_upper (f:=f) (i:=21) (a:=22) (b:=23) (c:=85) (ns:=[22, 23, 17, 29, 5, 53, 85]) (fun h => (hdeg ⟨20,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1036 : Sat 0x10000000000000001000000000001001240000001000 := by
    rcases q7_root_lower (f:=f) (i:=22) (omitted:=18) (ns:=[21, 24, 18, 30, 6, 54, 86]) (rest:=[21, 24, 30, 6, 54, 86]) (fun h => (hdeg ⟨21,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([21, 24, 30, 6, 54, 86] : List Nat), (0x10000000000000001000000000001001240000001000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (21%64).testBit)%2=0)) h.1)
  have v1039 : Sat 0x10000000000000000000000000001001241000001000 := by
    rcases q7_root_lower (f:=f) (i:=22) (omitted:=54) (ns:=[21, 24, 18, 30, 6, 54, 86]) (rest:=[21, 24, 18, 30, 6, 86]) (fun h => (hdeg ⟨21,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([21, 24, 18, 30, 6, 86] : List Nat), (0x10000000000000000000000000001001241000001000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (21%64).testBit)%2=0)) h.1)
  have v1085 : Sat 0x2a00000020000 := by
    rcases q7_root_upper (f:=f) (i:=24) (a:=23) (b:=22) (c:=8) (ns:=[23, 22, 20, 32, 8, 56, 88]) (fun h => (hdeg ⟨23,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=24) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=8) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v1386 : Sat 0x2020200020000000 := by
    rcases q7_root_upper (f:=f) (i:=30) (a:=26) (b:=22) (c:=14) (ns:=[29, 32, 26, 22, 14, 62, 94]) (fun h => (hdeg ⟨29,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=30) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=26) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=14) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2377 : Sat 0x4000000000000000000000000000404180000000400000004000000000 := by
    rcases q7_root_lower (f:=f) (i:=51) (omitted:=49) (ns:=[52, 49, 55, 59, 35, 19, 115]) (rest:=[52, 55, 59, 35, 19, 115]) (fun h => (hdeg ⟨50,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([52, 55, 59, 35, 19, 115] : List Nat), (0x4000000000000000000000000000404180000000400000004000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (50%64).testBit)%2=0)) h.1)
  have v2385 : Sat 0x2a0000002000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=50) (c:=36) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=36) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2386 : Sat 0x2a0000000000000020000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=50) (c:=20) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=20) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2396 : Sat 0x20000000000000000000000000000000280000002000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=36) (c:=116) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=36) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2397 : Sat 0x20000000000000000000000000000000280000000000000020000000000 := by
    rcases q7_root_upper (f:=f) (i:=52) (a:=51) (b:=20) (c:=116) (ns:=[51, 50, 56, 60, 36, 20, 116]) (fun h => (hdeg ⟨51,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=20) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2543 : Sat 0x800000000000000000000000000000008880000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=53) (b:=51) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2548 : Sat 0x800000000000000000000000000000008800000080000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=53) (b:=39) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2553 : Sat 0x8080000080000000800000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=39) (c:=23) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2554 : Sat 0x800000000000000000000000000000008080000080000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=39) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2555 : Sat 0x800000000000000000000000000000008080000000000000800000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=51) (b:=23) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2559 : Sat 0x800000000000000000000000000000008000000080000000800000000000 := by
    rcases q7_root_upper (f:=f) (i:=55) (a:=39) (b:=23) (c:=119) (ns:=[56, 53, 51, 63, 39, 23, 119]) (fun h => (hdeg ⟨54,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=39) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=23) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2729 : Sat 0x880080000000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=57) (b:=51) (c:=27) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2740 : Sat 0x800080008000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=51) (b:=43) (c:=27) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2742 : Sat 0x80000000000000000000000000000000800080000000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=51) (b:=27) (c:=123) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=51) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2743 : Sat 0x80000000000000000000000000000000800000008000000080000000000000 := by
    rcases q7_root_upper (f:=f) (i:=59) (a:=43) (b:=27) (c:=123) (ns:=[60, 57, 63, 51, 43, 27, 123]) (fun h => (hdeg ⟨58,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=59) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=43) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=27) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v2826 : Sat 0x8080800080000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=61) (a:=57) (b:=53) (c:=45) (ns:=[62, 63, 57, 53, 45, 29, 125]) (fun h => (hdeg ⟨60,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=61) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=57) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=53) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=45) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3689 : Sat 0x2a000000000000000000000000000000200000000 := by
    rcases q7_root_upper (f:=f) (i:=80) (a:=79) (b:=78) (c:=16) (ns:=[79, 78, 76, 72, 96, 112, 16]) (fun h => (hdeg ⟨79,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=80) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=16) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3804 : Sat 0x2020200000000000000000000000000000002000000000 := by
    rcases q7_root_upper (f:=f) (i:=82) (a:=86) (b:=90) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3807 : Sat 0x2000000000000020200000000000000000000000000000002000000000 := by
    rcases q7_root_upper (f:=f) (i:=82) (a:=86) (b:=114) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3810 : Sat 0x2000000000002000200000000000000000000000000000002000000000 := by
    rcases q7_root_upper (f:=f) (i:=82) (a:=90) (b:=114) (c:=18) (ns:=[81, 84, 86, 90, 66, 114, 18]) (fun h => (hdeg ⟨81,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=82) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3933 : Sat 0x80000000000080028000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=86) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3943 : Sat 0x80000000000080088000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=87) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3947 : Sat 0x80000000000000088000000000000000000000000000000080000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=87) (b:=117) (c:=21) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=21) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3949 : Sat 0x80000000000080008080000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=81) (b:=93) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=81) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v3954 : Sat 0x80000000000080008000000080000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=85) (a:=93) (b:=69) (c:=117) (ns:=[86, 87, 81, 93, 69, 117, 21]) (fun h => (hdeg ⟨84,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=85) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=69) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4135 : Sat 0x8000000000000080800080000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=89) (a:=93) (b:=81) (c:=121) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=81) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4137 : Sat 0x8000000000000080800000008000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=89) (a:=93) (b:=73) (c:=121) (ns:=[90, 91, 93, 81, 73, 121, 25]) (fun h => (hdeg ⟨88,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=89) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=73) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4519 : Sat 0x400040458000000000000000000000000000000040000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=97) (omitted:=65) (ns:=[98, 99, 101, 105, 113, 65, 33]) (rest:=[98, 99, 101, 105, 113, 33]) (fun h => (hdeg ⟨96,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([98, 99, 101, 105, 113, 33] : List Nat), (0x400040458000000000000000000000000000000040000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (96%64).testBit)%2=0)) h.1)
  have v4526 : Sat 0x202028000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=98) (a:=97) (b:=102) (c:=106) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4546 : Sat 0x2000202020000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=98) (a:=102) (b:=106) (c:=114) (ns:=[97, 100, 102, 106, 114, 66, 34]) (fun h => (hdeg ⟨97,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=98) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4669 : Sat 0x8000000a800000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=101) (a:=102) (b:=103) (c:=117) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4673 : Sat 0x80000002808000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=101) (a:=102) (b:=97) (c:=117) (ns:=[102, 103, 97, 109, 117, 69, 37]) (fun h => (hdeg ⟨100,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4855 : Sat 0x8000000a80000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=107) (c:=121) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4862 : Sat 0x8000000280008000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=97) (c:=121) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v4865 : Sat 0x8000000280000000000000008000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=105) (a:=106) (b:=121) (c:=73) (ns:=[106, 107, 109, 97, 121, 73, 41]) (fun h => (hdeg ⟨104,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=105) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=73) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5228 : Sat 0x8082800000000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=113) (a:=114) (b:=117) (c:=121) (ns:=[114, 115, 117, 121, 97, 81, 49]) (fun h => (hdeg ⟨112,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5248 : Sat 0x8080800000008000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=113) (a:=117) (b:=121) (c:=97) (ns:=[114, 115, 117, 121, 97, 81, 49]) (fun h => (hdeg ⟨112,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=113) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5311 : Sat 0x10102400000010000000100000000000000010000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=114) (omitted:=116) (ns:=[113, 116, 118, 122, 98, 82, 50]) (rest:=[113, 118, 122, 98, 82, 50]) (fun h => (hdeg ⟨113,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([113, 118, 122, 98, 82, 50] : List Nat), (0x10102400000010000000100000000000000010000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (113%64).testBit)%2=0)) h.1)
  have v5315 : Sat 0x10112400000010000000000000000000000010000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=114) (omitted:=82) (ns:=[113, 116, 118, 122, 98, 82, 50]) (rest:=[113, 116, 118, 122, 98, 50]) (fun h => (hdeg ⟨113,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([113, 116, 118, 122, 98, 50] : List Nat), (0x10112400000010000000000000000000000010000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (113%64).testBit)%2=0)) h.1)
  have v5363 : Sat 0x2a000000000000000000000000000000200000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=116) (a:=115) (b:=114) (c:=52) (ns:=[115, 114, 120, 124, 100, 84, 52]) (fun h => (hdeg ⟨115,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=116) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=52) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5444 : Sat 0x400480400000400000004000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=118) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[119, 113, 125, 101, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([119, 113, 125, 101, 85, 53] : List Nat), (0x400480400000400000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5445 : Sat 0x400180400000400000004000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=119) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 113, 125, 101, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 113, 125, 101, 85, 53] : List Nat), (0x400180400000400000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5448 : Sat 0x400580400000000000004000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=101) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 119, 113, 125, 85, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 119, 113, 125, 85, 53] : List Nat), (0x400580400000000000004000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5449 : Sat 0x400580400000400000000000000000000000400000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=117) (omitted:=85) (ns:=[118, 119, 113, 125, 101, 85, 53]) (rest:=[118, 119, 113, 125, 101, 53]) (fun h => (hdeg ⟨116,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([118, 119, 113, 125, 101, 53] : List Nat), (0x400580400000400000000000000000000000400000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (116%64).testBit)%2=0)) h.1)
  have v5457 : Sat 0x282000002000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=118) (a:=117) (b:=114) (c:=102) (ns:=[117, 120, 114, 126, 102, 86, 54]) (fun h => (hdeg ⟨117,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5458 : Sat 0x282000000000000020000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=118) (a:=117) (b:=114) (c:=86) (ns:=[117, 120, 114, 126, 102, 86, 54]) (fun h => (hdeg ⟨117,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5517 : Sat 0x888000008000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=117) (b:=115) (c:=103) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5518 : Sat 0x888000000000000080000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=117) (b:=115) (c:=87) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5530 : Sat 0x808000008000000000000000000000008000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=115) (b:=103) (c:=55) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5535 : Sat 0x800000008000000080000000000000008000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=119) (a:=103) (b:=87) (c:=55) (ns:=[120, 117, 115, 127, 103, 87, 55]) (fun h => (hdeg ⟨118,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=55) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5629 : Sat 0x418000400040000000400000000000000040000000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=121) (omitted:=123) (ns:=[122, 123, 125, 113, 105, 89, 57]) (rest:=[122, 125, 113, 105, 89, 57]) (fun h => (hdeg ⟨120,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([122, 125, 113, 105, 89, 57] : List Nat), (0x418000400040000000400000000000000040000000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (120%64).testBit)%2=0)) h.1)
  have v5633 : Sat 0x458000400040000000000000000000000040000000000000000000000000000 := by
    rcases q7_root_lower (f:=f) (i:=121) (omitted:=89) (ns:=[122, 123, 125, 113, 105, 89, 57]) (rest:=[122, 123, 125, 113, 105, 57]) (fun h => (hdeg ⟨120,by decide⟩ h).2) (by decide) (by decide) with h|⟨y,hy,h⟩|h
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · have hm : ∀ y ∈ ([122, 123, 125, 113, 105, 57] : List Nat), (0x458000400040000000000000000000000040000000000000000000000000000 : Nat).testBit (2*y) = true := by decide
      exact q7_literal_word (b:=true) h (hm y hy)
    · exact False.elim ((by decide : ¬ (((List.range 6).countP (120%64).testBit)%2=0)) h.1)
  have v5644 : Sat 0x28002000200000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=122) (a:=121) (b:=114) (c:=106) (ns:=[121, 124, 126, 114, 106, 90, 58]) (fun h => (hdeg ⟨121,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=122) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=106) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5704 : Sat 0x88008000800000000000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=123) (a:=121) (b:=115) (c:=107) (ns:=[124, 121, 127, 115, 107, 91, 59]) (fun h => (hdeg ⟨122,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=123) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5803 : Sat 0x808080000000000080000000000000000000000000000000000000000000000 := by
    rcases q7_root_upper (f:=f) (i:=125) (a:=121) (b:=117) (c:=93) (ns:=[126, 127, 121, 117, 109, 93, 61]) (fun h => (hdeg ⟨124,by decide⟩ h).1) (by decide) (by decide) with h|h|h|h
    · exact q7_literal_word (f:=f) (k:=125) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
    · exact q7_literal_word (f:=f) (k:=93) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v5959 : Sat 0x20 := by
    exact q7_literal_word (f:=f) (k:=2) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨1,by decide⟩ (by decide)).2 (by decide)).1) (by decide)
  have v5960 : Sat 0x2000000000000000000000000000000000 := by
    exact q7_literal_word (f:=f) (k:=66) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨1,by decide⟩ (by decide)).2 (by decide)).2) (by decide)
  have v5961 : Sat 0x80 := by
    exact q7_literal_word (f:=f) (k:=3) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨2,by decide⟩ (by decide)).2 (by decide)).1) (by decide)
  have v5962 : Sat 0x8000000000000000000000000000000000 := by
    exact q7_literal_word (f:=f) (k:=67) (b:=false) (Bool.eq_false_iff.mpr ((hfill ⟨2,by decide⟩ (by decide)).2 (by decide)).2) (by decide)
  have v5963 : Sat 0x1000000000000000000000000000000010000000 := by
    rcases (hfill ⟨13,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=14) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=78) (b:=true) h (by decide)
  have v5964 : Sat 0x4000000000000000000000000000000040000000 := by
    rcases (hfill ⟨14,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=15) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=79) (b:=true) h (by decide)
  have v5965 : Sat 0x10000000000000000000000000000000100000000000 := by
    rcases (hfill ⟨21,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=22) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=86) (b:=true) h (by decide)
  have v5966 : Sat 0x40000000000000000000000000000000400000000000 := by
    rcases (hfill ⟨22,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=23) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=87) (b:=true) h (by decide)
  have v5967 : Sat 0x1000000000000000000000000000000010000000000000 := by
    rcases (hfill ⟨25,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=26) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=90) (b:=true) h (by decide)
  have v5971 : Sat 0x4000000000000000000000000000000040000000000000000000 := by
    rcases (hfill ⟨38,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=39) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=103) (b:=true) h (by decide)
  have v5973 : Sat 0x400000000000000000000000000000004000000000000000000000 := by
    rcases (hfill ⟨42,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=43) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=107) (b:=true) h (by decide)
  have v5974 : Sat 0x4000000000000000000000000000000040000000000000000000000 := by
    rcases (hfill ⟨44,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=45) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=109) (b:=true) h (by decide)
  have v5975 : Sat 0x1000000000000000000000000000000010000000000000000000000000 := by
    rcases (hfill ⟨49,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=50) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=114) (b:=true) h (by decide)
  have v5976 : Sat 0x4000000000000000000000000000000040000000000000000000000000 := by
    rcases (hfill ⟨50,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=51) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=115) (b:=true) h (by decide)
  have v5977 : Sat 0x40000000000000000000000000000000400000000000000000000000000 := by
    rcases (hfill ⟨52,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=53) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=117) (b:=true) h (by decide)
  have v5978 : Sat 0x4000000000000000000000000000000040000000000000000000000000000 := by
    rcases (hfill ⟨56,by decide⟩ (by decide)).1 (by decide) with h|h
    · exact q7_literal_word (f:=f) (k:=57) (b:=true) h (by decide)
    · exact q7_literal_word (f:=f) (k:=121) (b:=true) h (by decide)
  have v5980 : Sat 0x4000000040004045000000000000000000000000000000000 := by
    obtain ⟨j,h⟩ := (hp 0 (by decide)).2.2 64 (by decide)
    have hm : ∀ j : Fin 6, (0x4000000040004045000000000000000000000000000000000 : Nat).testBit (2*(1+((0+64) ^^^ (1 <<< j.val)))) = true := by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v5981 : Sat 0x1000000010001010050 := by
    obtain ⟨j,h⟩ := (hp 3 (by decide)).2.2 0 (by decide)
    have hm : ∀ j : Fin 6, (0x1000000010001010050 : Nat).testBit (2*(1+((3+0) ^^^ (1 <<< j.val)))) = true := by decide
    exact q7_literal_word (b:=true) h (hm j)
  have v6005 : Sat 0x8000000000000000800000000000000080000000000000008 := by
    by_cases h0 : f 1
    · by_cases h1 : f 33
      · by_cases h2 : f 65
        · have h3 : ¬ f 97 := fun h3 => hcycle ⟨0,by decide⟩ ⟨5,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=97) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=65) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=33) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=1) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6173 : Sat 0x2020000000000000202000000000 := by
    by_cases h0 : f 18
    · by_cases h1 : f 22
      · by_cases h2 : f 50
        · have h3 : ¬ f 54 := fun h3 => hcycle ⟨17,by decide⟩ ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=54) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=50) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=22) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=18) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6604 : Sat 0x280000002800000000000000000000000000000000000000000000000000 := by
    by_cases h0 : f 101
    · by_cases h1 : f 102
      · by_cases h2 : f 117
        · have h3 : ¬ f 118 := fun h3 => hcycle ⟨100,by decide⟩ ⟨0,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=118) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=102) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6606 : Sat 0x880000008800000000000000000000000000000000000000000000000000 := by
    by_cases h0 : f 101
    · by_cases h1 : f 103
      · by_cases h2 : f 117
        · have h3 : ¬ f 119 := fun h3 => hcycle ⟨100,by decide⟩ ⟨1,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide) ⟨h0,h1,h2,h3⟩
          exact q7_literal_word (f:=f) (k:=119) (b:=false) (Bool.eq_false_iff.mpr h3) (by decide)
        · exact q7_literal_word (f:=f) (k:=117) (b:=false) (Bool.eq_false_iff.mpr h2) (by decide)
      · exact q7_literal_word (f:=f) (k:=103) (b:=false) (Bool.eq_false_iff.mpr h1) (by decide)
    · exact q7_literal_word (f:=f) (k:=101) (b:=false) (Bool.eq_false_iff.mpr h0) (by decide)
  have v6852 : Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000 := by
    by_cases h : f 294
    · exact q7_literal_word (f:=f) (k:=14) (b:=true) ((hdelta ⟨13,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=294) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6867 : Sat 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000 := by
    by_cases h : f 295
    · exact q7_literal_word (f:=f) (k:=15) (b:=true) ((hdelta ⟨14,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=295) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6882 : Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000 := by
    by_cases h : f 296
    · exact q7_literal_word (f:=f) (k:=16) (b:=true) ((hdelta ⟨15,by decide⟩ h).1) (by decide)
    · exact q7_literal_word (f:=f) (k:=296) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v6883 : Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000 := by
    by_cases h : f 296
    · exact q7_literal_word (f:=f) (k:=80) (b:=true) ((hdelta ⟨15,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=296) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have v7033 : Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000 := by
    by_cases h : f 306
    · exact q7_literal_word (f:=f) (k:=90) (b:=true) ((hdelta ⟨25,by decide⟩ h).2) (by decide)
    · exact q7_literal_word (f:=f) (k:=306) (b:=false) (Bool.eq_false_iff.mpr h) (by decide)
  have b1 : Sat 0x4000000040004041000000000000000000000000000000000 := q7_clause_resolve_shift v5980 v5962 67
  have b2 : Sat 0x4000000040004040000000000000000000000000000000000 := q7_clause_resolve_shift b1 v5960 66
  have v8362 : Sat 0x4000000040004040000000000000000000000000000000000 := b2
  have b3 : Sat 0x1000000010001010040 := q7_clause_resolve_shift v5981 v5959 2
  have b4 : Sat 0x1000000010001010000 := q7_clause_resolve_shift b3 v5961 3
  have v8363 : Sat 0x1000000010001010000 := b4
  have b5 : Sat 0x8000000000000000000000000000000080000000000000008 := q7_clause_resolve_shift v2 v6005 65
  have b6 : Sat 0x8000000000000000000000000000000080000000000000000 := q7_clause_resolve_shift v1 b5 1
  have v8374 : Sat 0x8000000000000000000000000000000080000000000000000 := b6
  have b7 : Sat 0x20200000000000000010000000000000002000000000 := q7_clause_resolve_shift v5975 v3807 114
  have b8 : Sat 0x20200000000000000000000000000020002000000000 := q7_clause_resolve_shift b7 v834 50
  have v9675 : Sat 0x20200000000000000000000000000020002000000000 := b8
  have b9 : Sat 0x8000000000004080800000004040000000000000000000000000000000000 := q7_clause_resolve_shift v8362 v4135 81
  have b10 : Sat 0x8000000000004080800000000040000000000000000000000000000000000 := q7_clause_resolve_shift b9 v4137 73
  have v10010 : Sat 0x8000000000004080800000000040000000000000000000000000000000000 := b10
  have b11 : Sat 0x804000000000000000000000000000008800000000000000000000000000 := q7_clause_resolve_shift v5976 v2543 51
  have b12 : Sat 0x800000008000000000000000000000008800000000000000000000000000 := q7_clause_resolve_shift b11 v5530 115
  have v12420 : Sat 0x800000008000000000000000000000008800000000000000000000000000 := b12
  have b13 : Sat 0x400980400008000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5445 v6606 101
  have b14 : Sat 0x400180400008000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5448 b13 119
  have b15 : Sat 0x400100400008000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 b14 117
  have v13165 : Sat 0x400100400008000000004000000000000000400000000000000000000000000 := b15
  have b16 : Sat 0x200000000000000000000000000020102000000000 := q7_clause_resolve_shift v5965 v9675 86
  have b17 : Sat 0x200000000000000000000000000020002000000000 := q7_clause_resolve_shift b16 v828 22
  have v13900 : Sat 0x200000000000000000000000000020002000000000 := b17
  have b18 : Sat 0x2a0000001000000000001010000 := q7_clause_resolve_shift v8363 v2386 20
  have b19 : Sat 0x2a0000000000000000001010000 := q7_clause_resolve_shift b18 v2385 36
  have v14289 : Sat 0x2a0000000000000000001010000 := b19
  have b20 : Sat 0x800000000000000000000000000000008800000040000000000000000000 := q7_clause_resolve_shift v5971 v12420 103
  have b21 : Sat 0x800000000000000000000000000000008800000000000000000000000000 := q7_clause_resolve_shift b20 v2548 39
  have v14474 : Sat 0x800000000000000000000000000000008800000000000000000000000000 := b21
  have b22 : Sat 0x410000400040000000400000000000000040000000000000000000000000000 := q7_clause_resolve_shift v5978 v5629 121
  have v15824 : Sat 0x410000400040000000400000000000000040000000000000000000000000000 := b22
  have b23 : Sat 0x450000400040000000000000000000000040000000000000000000000000000 := q7_clause_resolve_shift v5978 v5633 121
  have v15826 : Sat 0x450000400040000000000000000000000040000000000000000000000000000 := b23
  have b24 : Sat 0x10100400000010000000100000000000000010000000000000000000000000 := q7_clause_resolve_shift v5975 v5311 114
  have v15827 : Sat 0x10100400000010000000100000000000000010000000000000000000000000 := b24
  have b25 : Sat 0x400400400000400000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 v5444 117
  have v15833 : Sat 0x400400400000400000004000000000000000400000000000000000000000000 := b25
  have b26 : Sat 0x400100400000400000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 v5445 117
  have v15842 : Sat 0x400100400000400000004000000000000000400000000000000000000000000 := b26
  have b27 : Sat 0x400500400000000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 v5448 117
  have v15843 : Sat 0x400500400000000000004000000000000000400000000000000000000000000 := b27
  have b28 : Sat 0x10110400000010000000000000000000000010000000000000000000000000 := q7_clause_resolve_shift v5975 v5315 114
  have v15848 : Sat 0x10110400000010000000000000000000000010000000000000000000000000 := b28
  have b29 : Sat 0x400500400000400000000000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 v5449 117
  have v15849 : Sat 0x400500400000400000000000000000000000400000000000000000000000000 := b29
  have b30 : Sat 0x10000000000000001000000000001001040000001000 := q7_clause_resolve_shift v5965 v1036 22
  have v15889 : Sat 0x10000000000000001000000000001001040000001000 := b30
  have b31 : Sat 0x10000000000000000000000000001001041000001000 := q7_clause_resolve_shift v5965 v1039 22
  have v15890 : Sat 0x10000000000000000000000000001001041000001000 := b31
  have b32 : Sat 0x4000000000000000000000000000404100000000400000004000000000 := q7_clause_resolve_shift v5976 v2377 51
  have v15898 : Sat 0x4000000000000000000000000000404100000000400000004000000000 := b32
  have b33 : Sat 0x400040458000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v4519 v8374 33
  have v15993 : Sat 0x400040458000000000000000000000000000000000000000000000000 := b33
  have b34 : Sat 0x1000200000000000000000000000000000002000000000 := q7_clause_resolve_shift v5967 v13900 26
  have b35 : Sat 0x2000000000000000200000000000000000000000000000002000000000 := q7_clause_resolve_shift b34 v3810 90
  have v16465 : Sat 0x2000000000000000200000000000000000000000000000002000000000 := b35
  have b36 : Sat 0x418082000040000000400000000000000040000000000000000000000000000 := q7_clause_resolve_shift v15824 v5228 113
  have b37 : Sat 0x408082000240000000400000000000000040000000000000000000000000000 := q7_clause_resolve_shift b36 v5644 122
  have b38 : Sat 0x400082000240000000400000000000000040000000000000000000000000000 := q7_clause_resolve_shift v5978 b37 121
  have v17224 : Sat 0x400082000240000000400000000000000040000000000000000000000000000 := b38
  have b39 : Sat 0x400082400008000000024000000000000000400000000000000000000000000 := q7_clause_resolve_shift v13165 v5458 118
  have b40 : Sat 0x400082400008000080020000000000000000400000000000000000000000000 := q7_clause_resolve_shift b39 v3933 85
  have b41 : Sat 0x400002400008000080020000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 b40 117
  have v17244 : Sat 0x400002400008000080020000000000000000400000000000000000000000000 := b41
  have b42 : Sat 0x10000000000000002020000000001001240000001000 := q7_clause_resolve_shift v15890 v6173 18
  have b43 : Sat 0x10000000000000000020000000001001240000001000 := q7_clause_resolve_shift v15889 b42 54
  have b44 : Sat 0x10000000000000000020000000001001040000001000 := q7_clause_resolve_shift v5965 b43 22
  have v19372 : Sat 0x10000000000000000020000000001001040000001000 := b44
  have b45 : Sat 0x80004000000000000000000000000000800000000000000080000000000000 := q7_clause_resolve_shift v5976 v2742 51
  have b46 : Sat 0x88000000800000000000000000000000800000000000000080000000000000 := q7_clause_resolve_shift b45 v5704 115
  have v21107 : Sat 0x88000000800000000000000000000000800000000000000080000000000000 := b46
  have b47 : Sat 0x400242448000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v15993 v4526 98
  have b48 : Sat 0x8080000242448000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift b47 v5248 113
  have v21368 : Sat 0x8080000242448000000000000000000000000000000000000000000000000 := b48
  have b49 : Sat 0x400482400002400000000000000000000000400000000000000000000000000 := q7_clause_resolve_shift v15849 v5457 118
  have b50 : Sat 0x400402400002400000000000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 b49 117
  have v25215 : Sat 0x400402400002400000000000000000000000400000000000000000000000000 := b50
  have b51 : Sat 0x24000000000000000000000000000000200000000000000020000000000 := q7_clause_resolve_shift v5976 v2397 51
  have b52 : Sat 0x22000000000000000000000000000000200000000000000020000000000 := q7_clause_resolve_shift b51 v5363 115
  have v25267 : Sat 0x22000000000000000000000000000000200000000000000020000000000 := b52
  have b53 : Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000 := q7_clause_resolve_shift v6882 v3689 16
  have b54 : Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000 := q7_clause_resolve_shift v6883 b53 80
  have v25838 : Sat 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000 := b54
  have b55 : Sat 0x8000000280004000000040000040000000000000000000000000000000000 := q7_clause_resolve_shift v8362 v4865 73
  have b56 : Sat 0x8000000280000000000040000040000000000000000000000000000000000 := q7_clause_resolve_shift b55 v4862 97
  have v26129 : Sat 0x8000000280000000000040000040000000000000000000000000000000000 := b56
  have b57 : Sat 0x88000000000000000000000000000000800000004000000080000000000000 := q7_clause_resolve_shift v5973 v21107 107
  have b58 : Sat 0x88000000000000000000000000000000800000000000000080000000000000 := q7_clause_resolve_shift b57 v2743 43
  have v26482 : Sat 0x88000000000000000000000000000000800000000000000080000000000000 := b58
  have b59 : Sat 0x200000000000000010000000000000002000000000 := q7_clause_resolve_shift v5975 v16465 114
  have b60 : Sat 0x200000000000000000000000000000202000000000 := q7_clause_resolve_shift b59 v831 50
  have v27800 : Sat 0x200000000000000000000000000000202000000000 := b60
  have b61 : Sat 0x22000000000000000000000000000000240000000000000000000000000 := q7_clause_resolve_shift v5976 v5363 115
  have b62 : Sat 0x22000000000000000000000000000000200000002000000000000000000 := q7_clause_resolve_shift b61 v2396 51
  have v28897 : Sat 0x22000000000000000000000000000000200000002000000000000000000 := b62
  have b63 : Sat 0x2000200000000000000000000000000000102000000000 := q7_clause_resolve_shift v5965 v3804 86
  have b64 : Sat 0x2000200000000000000000000000000000002000000000 := q7_clause_resolve_shift b63 v27800 22
  have v29158 : Sat 0x2000200000000000000000000000000000002000000000 := b64
  have b65 : Sat 0x8080000242048000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v21368 v4673 101
  have v32548 : Sat 0x8080000242048000000000000000000000000000000000000000000000000 := b65
  have b66 : Sat 0x800000000000000040000000000000008080000000000000000000000000 := q7_clause_resolve_shift v5966 v2555 23
  have b67 : Sat 0x800000008000000000000000000000008080000000000000000000000000 := q7_clause_resolve_shift b66 v5535 87
  have b68 : Sat 0x800000000000000000000000000000008080000040000000000000000000 := q7_clause_resolve_shift v5971 b67 103
  have b69 : Sat 0x800000000000000000000000000000008080000000000000000000000000 := q7_clause_resolve_shift b68 v2554 39
  have v32767 : Sat 0x800000000000000000000000000000008080000000000000000000000000 := b69
  have b70 : Sat 0x800000000000000040000000000000008000000080000000000000000000 := q7_clause_resolve_shift v5966 v2559 23
  have b71 : Sat 0x888000000000000000000000000000008000000080000000000000000000 := q7_clause_resolve_shift b70 v5518 87
  have b72 : Sat 0x808000000000000000000000000000008400000080000000000000000000 := q7_clause_resolve_shift v5977 b71 117
  have b73 : Sat 0x808000000000000000000000000000008000000080000000000000000000 := q7_clause_resolve_shift b72 v14474 53
  have b74 : Sat 0x800000000000000000000000000000008040000080000000000000000000 := q7_clause_resolve_shift v5976 b73 115
  have b75 : Sat 0x800000000000000000000000000000008000000080000000000000000000 := q7_clause_resolve_shift b74 v32767 51
  have v32770 : Sat 0x800000000000000000000000000000008000000080000000000000000000 := b75
  have b76 : Sat 0x880000008000000000000000000000000040000000000000000000000000 := q7_clause_resolve_shift v5976 v5517 115
  have b77 : Sat 0x880000000000000000000000000000000040000040000000000000000000 := q7_clause_resolve_shift v5971 b76 103
  have b78 : Sat 0x880000000000000000000000000000008000000040000000000000000000 := q7_clause_resolve_shift b77 v32767 51
  have b79 : Sat 0x880000000000000000000000000000008000000000000000000000000000 := q7_clause_resolve_shift b78 v32770 39
  have v35189 : Sat 0x880000000000000000000000000000008000000000000000000000000000 := b79
  have b80 : Sat 0x1000200000000000000000000000000000002000000000 := q7_clause_resolve_shift v5967 v13900 26
  have b81 : Sat 0x200000000000000000000000000000002000000000 := q7_clause_resolve_shift b80 v29158 90
  have v36181 : Sat 0x200000000000000000000000000000002000000000 := b81
  have b82 : Sat 0x22000000000000000000000000000000200000001000000000001010000 := q7_clause_resolve_shift v8363 v25267 20
  have b83 : Sat 0x22000000000000000000000000000000200000000000000000001010000 := q7_clause_resolve_shift b82 v28897 36
  have v36829 : Sat 0x22000000000000000000000000000000200000000000000000001010000 := b83
  have b84 : Sat 0x10092400002010000000000000000000000010000000000000000000000000 := q7_clause_resolve_shift v15848 v5457 118
  have b85 : Sat 0x10090400002010000000000000000000000010000000000000000000000000 := q7_clause_resolve_shift v5975 b84 114
  have v39502 : Sat 0x10090400002010000000000000000000000010000000000000000000000000 := b85
  have b86 : Sat 0x48000000000000000000000000000000280000000000 := q7_clause_resolve_shift v5966 v951 23
  have b87 : Sat 0x80000000000000008000000000000000000000000000000280000000000 := q7_clause_resolve_shift b86 v3947 87
  have v40699 : Sat 0x80000000000000008000000000000000000000000000000280000000000 := b87
  have b88 : Sat 0x408182000000400000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v15842 v5228 113
  have b89 : Sat 0x408082000002400000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift b88 v5457 118
  have b90 : Sat 0x408002000002400000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 b89 117
  have v41312 : Sat 0x408002000002400000004000000000000000400000000000000000000000000 := b90
  have b91 : Sat 0x450000400040000000000000000000000800080000000000080000000000000 := q7_clause_resolve_shift v15826 v2729 57
  have b92 : Sat 0x418000400040000000000000000000000800080000000000080000000000000 := q7_clause_resolve_shift b91 v26482 123
  have v44159 : Sat 0x418000400040000000000000000000000800080000000000080000000000000 := b92
  have b93 : Sat 0x400680400002000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v15833 v6604 101
  have b94 : Sat 0x400480400002000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v15843 b93 118
  have b95 : Sat 0x400400400002000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 b94 117
  have v48502 : Sat 0x400400400002000000004000000000000000400000000000000000000000000 := b95
  have b96 : Sat 0x4000000000000000000000008080000000000000800000000000 := q7_clause_resolve_shift v5971 v2553 39
  have b97 : Sat 0x4000000040000000000000008080000000000000000000000000 := q7_clause_resolve_shift v5966 b96 23
  have b98 : Sat 0x80000002800000040000000000000008080000000000000000000000000 := q7_clause_resolve_shift b97 v4669 103
  have b99 : Sat 0x80000002800080008000000000000008080000000000000000000000000 := q7_clause_resolve_shift b98 v3943 87
  have b100 : Sat 0x400482400002000080008000000000000008480000000000000000000000000 := q7_clause_resolve_shift v25215 b99 101
  have b101 : Sat 0x400482400002000080000000000000000008480000000000000000000000000 := q7_clause_resolve_shift v48502 b100 85
  have b102 : Sat 0x408482000002000080000000000000000008480000000000000000000000000 := q7_clause_resolve_shift b101 v5228 113
  have b103 : Sat 0x408082000002000080000000000000000008480000000000000000000000000 := q7_clause_resolve_shift b102 v35189 119
  have b104 : Sat 0x8082000002000080000000000000000008480000000000000000000000000 := q7_clause_resolve_shift b103 v5803 125
  have b105 : Sat 0x8002000002000080000000000000000008480000000000000000000000000 := q7_clause_resolve_shift v5977 b104 117
  have v50013 : Sat 0x8002000002000080000000000000000008480000000000000000000000000 := b105
  have b106 : Sat 0x10100400000010000000000000000000000010000000000000002000000000 := q7_clause_resolve_shift v15827 v36181 82
  have b107 : Sat 0x10100400000010000010000000000000000010000000001001040000001000 := q7_clause_resolve_shift v15890 b106 18
  have b108 : Sat 0x10100400000010000010000000000000000000000000001001040000001000 := q7_clause_resolve_shift b107 v19372 50
  have v51182 : Sat 0x10100400000010000010000000000000000000000000001001040000001000 := b108
  have b109 : Sat 0x8080000202048000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v32548 v4862 105
  have v56222 : Sat 0x8080000202048000000000000000000000000000000000000000000000000 := b109
  have b110 : Sat 0x10100400000010000010000000000000000000000000001001240020020000 := q7_clause_resolve_shift v51182 v258 6
  have b111 : Sat 0x10100400000010000010000000000000000000000000001000a40020020000 := q7_clause_resolve_shift b110 v1085 24
  have b112 : Sat 0x10100400000010000010000000000000000000000000001000840020020000 := q7_clause_resolve_shift v5965 b111 22
  have v76390 : Sat 0x10100400000010000010000000000000000000000000001000840020020000 := b112
  have b113 : Sat 0x10082400002010000000000000000000000210000000000000000001010000 := q7_clause_resolve_shift v39502 v36829 116
  have b114 : Sat 0x10082400002010000000000000000000000280000000000000000001010000 := q7_clause_resolve_shift b113 v14289 50
  have v95477 : Sat 0x10082400002010000000000000000000000280000000000000000001010000 := b114
  have b115 : Sat 0x8000000280000000000000000000000000000004000000000000000000000 := q7_clause_resolve_shift v5973 v4855 107
  have b116 : Sat 0x418000400200000000000000000000000800080004000000080000000000000 := q7_clause_resolve_shift v44159 b115 105
  have b117 : Sat 0x418000400200000000000000000000000800080000000000080000000000000 := q7_clause_resolve_shift b116 v2740 43
  have v106428 : Sat 0x418000400200000000000000000000000800080000000000080000000000000 := b117
  have b118 : Sat 0x408082000008000080020000000000000000400000000000000000000000000 := q7_clause_resolve_shift v17244 v5228 113
  have b119 : Sat 0x8082000008000080020000000000000000400000000000000000000000000 := q7_clause_resolve_shift b118 v5803 125
  have b120 : Sat 0x8002000008000080020000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 b119 117
  have v123835 : Sat 0x8002000008000080020000000000000000400000000000000000000000000 := b120
  have b121 : Sat 0x8082000002400080004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v41312 v5803 125
  have b122 : Sat 0x808200000a000080004000000000000000400000000000000000000000000 := q7_clause_resolve_shift b121 v4669 101
  have b123 : Sat 0x800200000a000080004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v5977 b122 117
  have v145567 : Sat 0x800200000a000080004000000000000000400000000000000000000000000 := b123
  have b124 : Sat 0x408082000200000000400040000040000040000000000000000000000000000 := q7_clause_resolve_shift v17224 v26129 105
  have v271318 : Sat 0x408082000200000000400040000040000040000000000000000000000000000 := b124
  have v289216 : Sat 0x4000000000000000000000000000000040000000000000000000000000000 := v5978
  have b125 : Sat 0x800080000000000080000000000000000040000000000000000000000000000 := q7_clause_resolve_shift v289216 v5803 121
  have v289230 : Sat 0x800080000000000080000000000000000040000000000000000000000000000 := b125
  have b126 : Sat 0x20002000200000000000000000000000040000000000000000000000000000 := q7_clause_resolve_shift v289216 v5644 121
  have v289246 : Sat 0x20002000200000000000000000000000040000000000000000000000000000 := b126
  have b127 : Sat 0x82800000000000000000000000000040000000000000000000000000000 := q7_clause_resolve_shift v289216 v5228 121
  have v289250 : Sat 0x82800000000000000000000000000040000000000000000000000000000 := b127
  have b128 : Sat 0x4080800000000040000040000000000000000000000000000 := q7_clause_resolve_shift v289216 v10010 121
  have v289354 : Sat 0x4080800000000040000040000000000000000000000000000 := b128
  have b129 : Sat 0x80000202048000000000000000000040000000000000000000000000000 := q7_clause_resolve_shift v289216 v56222 121
  have v289515 : Sat 0x80000202048000000000000000000040000000000000000000000000000 := b129
  have b130 : Sat 0x2000002000080000000000000000048480000000000000000000000000 := q7_clause_resolve_shift v289216 v50013 121
  have v289797 : Sat 0x2000002000080000000000000000048480000000000000000000000000 := b130
  have b131 : Sat 0x410000400200000000000000000000000840080000000000080000000000000 := q7_clause_resolve_shift v289216 v106428 121
  have v290240 : Sat 0x410000400200000000000000000000000840080000000000080000000000000 := b131
  have b132 : Sat 0x2000008000080020000000000000040400000000000000000000000000 := q7_clause_resolve_shift v289216 v123835 121
  have v290371 : Sat 0x2000008000080020000000000000040400000000000000000000000000 := b132
  have b133 : Sat 0x200000a000080004000000000000040400000000000000000000000000 := q7_clause_resolve_shift v289216 v145567 121
  have v290515 : Sat 0x200000a000080004000000000000040400000000000000000000000000 := b133
  have b134 : Sat 0x400082000200000000400040000040000040000000000000000000000000000 := q7_clause_resolve_shift v289216 v271318 121
  have v291785 : Sat 0x400082000200000000400040000040000040000000000000000000000000000 := b134
  have b135 : Sat 0x8000000002000000000000000080000000000000000000000000000 := q7_clause_resolve_shift v269123 v267418 14
  have v296591 : Sat 0x8000000002000000000000000080000000000000000000000000000 := b135
  have b136 : Sat 0x410000400200000000000000000000000800080000000000080000000000000 := q7_clause_resolve_shift v290240 v2729 57
  have v297133 : Sat 0x410000400200000000000000000000000800080000000000080000000000000 := b136
  have b137 : Sat 0x4000000000000000000000008080800000000000000000000000000 := q7_clause_resolve_shift v5974 v2826 45
  have b138 : Sat 0x2000000000000008080800000000000000000000000000 := q7_clause_resolve_shift b137 v296591 109
  have b139 : Sat 0x2000000000000008000800000040000000000000000000 := q7_clause_resolve_shift v305572 b138 57
  have b140 : Sat 0x2000000000000008000000000040000000000000000000 := q7_clause_resolve_shift v305492 b139 53
  have b141 : Sat 0x2000000000000000000000000040000000000000000000 := q7_clause_resolve_shift v305469 b140 61
  have v305573 : Sat 0x2000000000000000000000000040000000000000000000 := b141
  have b142 : Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000a000000000000000000000000000000000000000 := q7_clause_resolve_shift v227037 v25838 296
  have b143 : Sat 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000a000000000000000000000000000000010000000 := q7_clause_resolve_shift b142 v6852 294
  have b144 : Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008000000000000000000000000000000010000000 := q7_clause_resolve_shift v5963 b143 78
  have b145 : Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008000000000080000000000000000000000000000 := q7_clause_resolve_shift b144 v319732 14
  have b146 : Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040008000000000080000000000000000000040000000 := q7_clause_resolve_shift b145 v6867 295
  have b147 : Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000000000000000040000000 := q7_clause_resolve_shift v5964 b146 79
  have b148 : Sat 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000000000000000000000000 := q7_clause_resolve_shift b147 v319731 15
  have b149 : Sat 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000080000000000000000000000000000 := q7_clause_resolve_shift v319675 b148 538
  have b150 : Sat 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000 := q7_clause_resolve_shift b149 v318295 87
  have b151 : Sat 0x1000000000000000080000000000000000000000000000 := q7_clause_resolve_shift b150 v7033 306
  have b152 : Sat 0x8000000000000000000000000080000000000000000000000000000 := q7_clause_resolve_shift b151 v296591 90
  have v319733 : Sat 0x8000000000000000000000000080000000000000000000000000000 := b152
  have b153 : Sat 0x80000040000000000000000000000 := q7_clause_resolve_shift v5974 v319733 109
  have b154 : Sat 0x80000000000000000000000000000 := q7_clause_resolve_shift b153 v313833 45
  have v319734 : Sat 0x80000000000000000000000000000 := b154
  have b155 : Sat 0x20002000200000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v289246 v319734 57
  have v320115 : Sat 0x20002000200000000000000000000000000000000000000000000000000000 := b155
  have b156 : Sat 0x82800000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v289250 v319734 57
  have v320120 : Sat 0x82800000000000000000000000000000000000000000000000000000000 := b156
  have b157 : Sat 0x4080800000000040000000000000000000000000000000000 := q7_clause_resolve_shift v289354 v319734 57
  have v320201 : Sat 0x4080800000000040000000000000000000000000000000000 := b157
  have b158 : Sat 0x80000202048000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v289515 v319734 57
  have v320351 : Sat 0x80000202048000000000000000000000000000000000000000000000000 := b158
  have b159 : Sat 0x2000002000080000000000000000008480000000000000000000000000 := q7_clause_resolve_shift v289797 v319734 57
  have v320573 : Sat 0x2000002000080000000000000000008480000000000000000000000000 := b159
  have b160 : Sat 0x2000008000080020000000000000000400000000000000000000000000 := q7_clause_resolve_shift v290371 v319734 57
  have v321018 : Sat 0x2000008000080020000000000000000400000000000000000000000000 := b160
  have b161 : Sat 0x400082000200000000400040000040000000000000000000000000000000000 := q7_clause_resolve_shift v291785 v319734 57
  have v321789 : Sat 0x400082000200000000400040000040000000000000000000000000000000000 := b161
  have b162 : Sat 0x200000a000080004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v290515 v319734 57
  have v323176 : Sat 0x200000a000080004000000000000000400000000000000000000000000 := b162
  have b163 : Sat 0x800080000000000080000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v289230 v319734 57
  have v324069 : Sat 0x800080000000000080000000000000000000000000000000000000000000000 := b163
  have b164 : Sat 0x8000000000080000000000000000000400000000000000000000000000 := q7_clause_resolve_shift v308800 v319734 57
  have v325236 : Sat 0x8000000000080000000000000000000400000000000000000000000000 := b164
  have b165 : Sat 0x4000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v5971 v337023 39
  have v337024 : Sat 0x4000000000000000000000000000000000000000000000000000 := b165
  have b166 : Sat 0x2000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v305573 v337023 39
  have v337026 : Sat 0x2000000000000000000000000000000000000000000000 := b166
  have b167 : Sat 0x10000000000000 := q7_clause_resolve_shift v5967 v337026 90
  have v337027 : Sat 0x10000000000000 := b167
  have b168 : Sat 0x20002000000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v338261 v320115 106
  have b169 : Sat 0x20000000000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v338693 b168 114
  have v338694 : Sat 0x20000000000000000000000000000000000000000000000000000000000000 := b169
  have b170 : Sat 0x400082000200004080000040000040000000000000000000000000000000000 := q7_clause_resolve_shift v321789 v320201 89
  have b171 : Sat 0x82000200004080000040000040000000000000000000000000000000000 := q7_clause_resolve_shift b170 v324069 125
  have b172 : Sat 0x80000200004080000040000040000000000000000000000000000000000 := q7_clause_resolve_shift v338693 b171 114
  have b173 : Sat 0x80000000004080000040000040000000000000000000000000000000000 := q7_clause_resolve_shift v338261 b172 106
  have b174 : Sat 0x80000000004000000040000040000000000000000000000000000000000 := q7_clause_resolve_shift v337106 b173 93
  have v338856 : Sat 0x80000000004000000040000040000000000000000000000000000000000 := b174
  have b175 : Sat 0x80000000000000008080000000000000000000000000000000000000000 := q7_clause_resolve_shift v337106 v3949 93
  have v339080 : Sat 0x80000000000000008080000000000000000000000000000000000000000 := b175
  have b176 : Sat 0x2020200000000000 := q7_clause_resolve_shift v326476 v1386 14
  have b177 : Sat 0x2000200000000000 := q7_clause_resolve_shift v337027 b176 26
  have v339092 : Sat 0x2000200000000000 := b177
  have b178 : Sat 0x80800000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v338693 v320120 114
  have v339187 : Sat 0x80800000000000000000000000000000000000000000000000000000000 := b178
  have b179 : Sat 0x280000002000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v338693 v5457 114
  have v339211 : Sat 0x280000002000000000000000000000000000000000000000000000000000 := b179
  have b180 : Sat 0x202020000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v338693 v4546 114
  have b181 : Sat 0x2020000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v338261 b180 106
  have v339213 : Sat 0x2020000000000000000000000000000000000000000000000000 := b181
  have b182 : Sat 0x80000000000000808000000000 := q7_clause_resolve_shift v333253 v879 27
  have v339310 : Sat 0x80000000000000808000000000 := b182
  have b183 : Sat 0x80000000000000008000000080000000000000000000000000000000000 := q7_clause_resolve_shift v337106 v3954 93
  have v339594 : Sat 0x80000000000000008000000080000000000000000000000000000000000 := b183
  have b184 : Sat 0x80000002048000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v338261 v320351 106
  have v340134 : Sat 0x80000002048000000000000000000000000000000000000000000000000 := b184
  have b185 : Sat 0x2000080000000000000000008480000000000000000000000000 := q7_clause_resolve_shift v338693 v320573 114
  have b186 : Sat 0x2000000000000000000000008480000000000000000000000000 := q7_clause_resolve_shift v337106 b185 93
  have v340769 : Sat 0x2000000000000000000000008480000000000000000000000000 := b186
  have b187 : Sat 0x10100400000010000010000000000000000000000000001000840000020000 := q7_clause_resolve_shift v326476 v76390 14
  have b188 : Sat 0x100400000010000010000000000000000000000000001000840000020000 := q7_clause_resolve_shift b187 v338694 122
  have v341216 : Sat 0x100400000010000010000000000000000000000000001000840000020000 := b188
  have b189 : Sat 0x82400002010000000000000000000000280000000000000000001010000 := q7_clause_resolve_shift v95477 v338694 122
  have b190 : Sat 0x80400002010000000000000000000000280000000000000000001010000 := q7_clause_resolve_shift v338693 b189 114
  have v341500 : Sat 0x80400002010000000000000000000000280000000000000000001010000 := b190
  have b191 : Sat 0x400000400200000000000000000000000800080000000000080000000000000 := q7_clause_resolve_shift v297133 v338694 122
  have b192 : Sat 0x400000400000000000000000000000000800080000000000080000000000000 := q7_clause_resolve_shift v338261 b191 106
  have b193 : Sat 0x400000400000000000000000000000000800080000000000000000000000000 := q7_clause_resolve_shift v333253 b192 27
  have v341763 : Sat 0x400000400000000000000000000000000800080000000000000000000000000 := b193
  have b194 : Sat 0x2000000000080020000000000000000400000000000000000000000000 := q7_clause_resolve_shift v337024 v321018 103
  have b195 : Sat 0x2000000000000020000000000000000400000000000000000000000000 := q7_clause_resolve_shift v337106 b194 93
  have b196 : Sat 0x20000000000000000400000000000000000000000000 := q7_clause_resolve_shift v338693 b195 114
  have v342067 : Sat 0x20000000000000000400000000000000000000000000 := b196
  have b197 : Sat 0x2000002000080004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v337024 v323176 103
  have b198 : Sat 0x2000002000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v337106 b197 93
  have b199 : Sat 0x2000000004000000000000000400000000000000000000000000 := q7_clause_resolve_shift v338693 b198 114
  have v343947 : Sat 0x2000000004000000000000000400000000000000000000000000 := b199
  have b200 : Sat 0x800080000000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v337106 v324069 93
  have v344255 : Sat 0x800080000000000000000000000000000000000000000000000000000000000 := b200
  have b201 : Sat 0x8000000000000000000000000000000400000000000000000000000000 := q7_clause_resolve_shift v337106 v325236 93
  have v344582 : Sat 0x8000000000000000000000000000000400000000000000000000000000 := b201
  have b202 : Sat 0x400000000000000000002000000 := q7_clause_resolve_shift v337106 v309810 93
  have v345272 : Sat 0x400000000000000000002000000 := b202
  have b203 : Sat 0x40000000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v5977 v346706 53
  have v346707 : Sat 0x40000000000000000000000000000000000000000000000000000000000 := b203
  have b204 : Sat 0x8000000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v344582 v346706 53
  have v346708 : Sat 0x8000000000000000000000000000000000000000000000000000000000 := b204
  have b205 : Sat 0x2000000 := q7_clause_resolve_shift v345272 v346706 53
  have v346709 : Sat 0x2000000 := b205
  have b206 : Sat 0x20000000000000000000000000000000000000000000 := q7_clause_resolve_shift v342067 v346706 53
  have v346710 : Sat 0x20000000000000000000000000000000000000000000 := b206
  have b207 : Sat 0x800000000000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v346707 v344255 117
  have v346712 : Sat 0x800000000000000000000000000000000000000000000000000000000000000 := b207
  have b208 : Sat 0x800000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v346707 v339187 117
  have v346713 : Sat 0x800000000000000000000000000000000000000000000000000000000 := b208
  have b209 : Sat 0x40000000000000000000000000 := q7_clause_resolve_shift v5976 v346708 115
  have v346714 : Sat 0x40000000000000000000000000 := b209
  have b210 : Sat 0x100000000000 := q7_clause_resolve_shift v5965 v346710 86
  have v346716 : Sat 0x100000000000 := b210
  have b211 : Sat 0x400000400000000000000000000000000800000000000000000000000000000 := q7_clause_resolve_shift v346714 v341763 51
  have b212 : Sat 0x400000000000000000000000000800000000000000000000000000000 := q7_clause_resolve_shift b211 v346712 125
  have b213 : Sat 0x800000000000000000000000000000 := q7_clause_resolve_shift b212 v346713 113
  have v346719 : Sat 0x800000000000000000000000000000 := b213
  have b214 : Sat 0x2000000000000000 := q7_clause_resolve_shift v346716 v339092 22
  have v346720 : Sat 0x2000000000000000 := b214
  have b215 : Sat 0x8080000000000000000000000000000000000000000 := q7_clause_resolve_shift v346707 v339080 117
  have v346730 : Sat 0x8080000000000000000000000000000000000000000 := b215
  have b216 : Sat 0x200000002000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v346707 v339211 117
  have v346765 : Sat 0x200000002000000000000000000000000000000000000000000000000000 := b216
  have b217 : Sat 0x808000000000 := q7_clause_resolve_shift v346714 v339310 51
  have v346786 : Sat 0x808000000000 := b217
  have b218 : Sat 0x4000000000000000000000000000004100000000400000004000000000 := q7_clause_resolve_shift v15898 v346719 59
  have b219 : Sat 0x4100000000400000004000000000 := q7_clause_resolve_shift b218 v346708 115
  have v346811 : Sat 0x4100000000400000004000000000 := b219
  have b220 : Sat 0x8000000080000000000000000000000000000000000 := q7_clause_resolve_shift v346707 v339594 117
  have v346862 : Sat 0x8000000080000000000000000000000000000000000 := b220
  have b221 : Sat 0x2048000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v346707 v340134 117
  have v347144 : Sat 0x2048000000000000000000000000000000000000000000000000 := b221
  have b222 : Sat 0x8000000000000000000000000000000280000000000 := q7_clause_resolve_shift v346707 v40699 117
  have b223 : Sat 0x8000000000000000000000000000000080000000000 := q7_clause_resolve_shift v346716 b222 22
  have v347380 : Sat 0x8000000000000000000000000000000080000000000 := b223
  have b224 : Sat 0x2000000000000000000000008400000000000000000000000000 := q7_clause_resolve_shift v346714 v340769 51
  have b225 : Sat 0x2000000000000000000000008000000000000000000000000000 := q7_clause_resolve_shift b224 v346706 53
  have v347477 : Sat 0x2000000000000000000000008000000000000000000000000000 := b225
  have b226 : Sat 0x100400000010000000000000000000000000000000001000840000020000 := q7_clause_resolve_shift v341216 v346710 86
  have b227 : Sat 0x100000000010000000000000000000000000000000001000840000020000 := q7_clause_resolve_shift b226 v346713 113
  have b228 : Sat 0x100000000010000000000000000000000000000000000000840000020000 := q7_clause_resolve_shift b227 v346720 30
  have v347651 : Sat 0x100000000010000000000000000000000000000000000000840000020000 := b228
  have b229 : Sat 0x80400002010000000000000000000000280000000000000000000010000 := q7_clause_resolve_shift v341500 v346709 12
  have b230 : Sat 0x80000002010000000000000000000000280000000000000000000010000 := q7_clause_resolve_shift b229 v346713 113
  have b231 : Sat 0x80000002010000000000000000000000200000000000000000000010000 := q7_clause_resolve_shift v346714 b230 51
  have b232 : Sat 0x2010000000000000000000000200000000000000000000010000 := q7_clause_resolve_shift v346707 b231 117
  have v347805 : Sat 0x2010000000000000000000000200000000000000000000010000 := b232
  have b233 : Sat 0x2000000004000000000000000000000000000000000000000000 := q7_clause_resolve_shift v343947 v346706 53
  have v348688 : Sat 0x2000000004000000000000000000000000000000000000000000 := b233
  have b234 : Sat 0x4000000040000040000000000000000000000000000000000 := q7_clause_resolve_shift v346707 v338856 117
  have v349069 : Sat 0x4000000040000040000000000000000000000000000000000 := b234
  have b235 : Sat 0x400000000000 := q7_clause_resolve_shift v5966 v349207 87
  have v349208 : Sat 0x400000000000 := b235
  have b236 : Sat 0x8000000000 := q7_clause_resolve_shift v349208 v346786 23
  have v349211 : Sat 0x8000000000 := b236
  have b237 : Sat 0x20000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v349219 v339213 102
  have v349221 : Sat 0x20000000000000000000000000000000000000000000000000 := b237
  have b238 : Sat 0x4000000000000000000000000000000000000000000 := q7_clause_resolve_shift v349219 v348688 102
  have v349223 : Sat 0x4000000000000000000000000000000000000000000 := b238
  have b239 : Sat 0x200000000000000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v349219 v346765 102
  have v349225 : Sat 0x200000000000000000000000000000000000000000000000000000000000 := b239
  have b240 : Sat 0x8000000000000000000000000000 := q7_clause_resolve_shift v349219 v347477 102
  have v349226 : Sat 0x8000000000000000000000000000 := b240
  have b241 : Sat 0x80000000000 := q7_clause_resolve_shift v349223 v347380 85
  have v349230 : Sat 0x80000000000 := b241
  have b242 : Sat 0x80000000000000000000000000000000000000000 := q7_clause_resolve_shift v349223 v346730 85
  have v349231 : Sat 0x80000000000000000000000000000000000000000 := b242
  have b243 : Sat 0x80000000000000000000000000000000000 := q7_clause_resolve_shift v349223 v346862 85
  have v349232 : Sat 0x80000000000000000000000000000000000 := b243
  have b244 : Sat 0x100000000000000000000000000000000000000000000000840000020000 := q7_clause_resolve_shift v347651 v349221 98
  have b245 : Sat 0x100000000000000000000000000000000000000000000000800000020000 := q7_clause_resolve_shift b244 v349230 21
  have b246 : Sat 0x100000000000000000000000000000000000000000000000000000020000 := q7_clause_resolve_shift v349208 b245 23
  have b247 : Sat 0x20000 := q7_clause_resolve_shift b246 v349225 118
  have v349234 : Sat 0x20000 := b247
  have b248 : Sat 0x4000000000000040000000000000000000000000000000000 := q7_clause_resolve_shift v349069 v349231 81
  have b249 : Sat 0x4000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift b248 v349232 69
  have v349240 : Sat 0x4000000000000000000000000000000000000000000000000 := b249
  have b250 : Sat 0x10000000000000000000000200000000000000000000010000 := q7_clause_resolve_shift v349219 v347805 102
  have b251 : Sat 0x200000000000000000000010000 := q7_clause_resolve_shift b250 v349221 98
  have b252 : Sat 0x200000000000000000000000000 := q7_clause_resolve_shift b251 v349234 8
  have v349243 : Sat 0x200000000000000000000000000 := b252
  have b253 : Sat 0x48000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v349219 v347144 102
  have b254 : Sat 0x40000000000000000000000000000000000000000000000000 := q7_clause_resolve_shift v349240 b253 97
  have v349258 : Sat 0x40000000000000000000000000000000000000000000000000 := b254
  have b255 : Sat 0x4100000000400000000000000000 := q7_clause_resolve_shift v346811 v349211 19
  have b256 : Sat 0x100000000400000000000000000 := q7_clause_resolve_shift b255 v349226 55
  have b257 : Sat 0x400000000000000000 := q7_clause_resolve_shift b256 v349243 52
  have v349261 : Sat 0x400000000000000000 := b257
  constructor
  · obtain ⟨j,hj,hf⟩ := v349261
    change (2^70:Nat).testBit j = true at hj
    have e : j = 70 := by simpa [Nat.testBit_two_pow,eq_comm] using hj
    subst j
    simpa using hf
  · obtain ⟨j,hj,hf⟩ := v349258
    change (2^198:Nat).testBit j = true at hj
    have e : j = 198 := by simpa [Nat.testBit_two_pow,eq_comm] using hj
    subst j
    simpa using hf
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.main
