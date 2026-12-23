import RootColor
import Reach
namespace CenterDegree
open SFS SPP SPL SnakePairCounts SnakePairParity SnakePairSecond SnakePairTail
  LeftToSolvePilot SnakeForestJointBudget Joint24
theorem flip_swap {x y : Nat} (h : singleFlip 6 x y = true) :
    singleFlip 6 y x = true := by
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨i,hi,?_⟩
  have e : x ^^^ 2 ^ i = y := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp he)
  have e' : y ^^^ 2 ^ i = x := by rw [←e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mpr e')
def lo (i : Nat) : Nat :=
  (#[6148914691236517205,3689348814741910323,1085102592571150095,
     71777214294589695,281470681808895,4294967295] : Array Nat)[i]?.getD 0
def shiftAxis (i av : Nat) : Nat :=
  ((av &&& lo i) <<< 2^i) ||| ((av &&& (18446744073709551615 ^^^ lo i)) >>> 2^i)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem axis_exact {i x av : Nat} (hi : i<6) (hx : x<64) :
    (shiftAxis i av).testBit x = av.testBit (x ^^^ 2^i) := by
  have side :
      ∀ (j : Fin 6) (z : Fin 64),
        if z.val.testBit j.val then
          2^j.val ≤ z.val ∧ (lo j.val).testBit (z.val-2^j.val)=true ∧
            z.val ^^^ 2^j.val=z.val-2^j.val ∧
            (18446744073709551615 ^^^ lo j.val).testBit (2^j.val+z.val)=false
        else
          (18446744073709551615 ^^^ lo j.val).testBit (2^j.val+z.val)=true ∧
            z.val ^^^ 2^j.val=2^j.val+z.val ∧
            (z.val < 2^j.val ∨ (lo j.val).testBit (z.val-2^j.val)=false) := by
    decide +kernel
  have h := side ⟨i,hi⟩ ⟨x,hx⟩
  simp only [shiftAxis,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.testBit_and]
  cases b : x.testBit i with
  | false =>
    simp only [b,Bool.false_eq_true,if_false] at h
    obtain ⟨hit,eq,miss⟩ := h
    rw [eq,hit]
    rcases miss with lt | z
    · simp [decide_eq_false (Nat.not_le.mpr lt)]
    · simp [z]
  | true =>
    simp only [b,if_true] at h
    obtain ⟨bound,hit,eq,miss⟩ := h
    simp [eq,hit,miss,bound]
def seen (av : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | i::xs =>
    let old := seen av xs
    let dir := shiftAxis i av
    (old.1 ||| dir, old.2 ||| (old.1 &&& dir))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seen_one {av x i : Nat} {xs : List Nat} (mem : i∈xs)
    (bit : (shiftAxis i av).testBit x=true) :
    (seen av xs).1.testBit x = true := by
  induction xs with
  | nil => cases mem
  | cons j js ih =>
    rcases List.mem_cons.mp mem with e | h
    · subst j
      simp [seen,Nat.testBit_or,bit]
    · simp [seen,Nat.testBit_or,ih h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seen_two {av x i j : Nat} {xs : List Nat}
    (mi : i∈xs) (mj : j∈xs) (neq : i≠j)
    (bi : (shiftAxis i av).testBit x=true) (bj : (shiftAxis j av).testBit x=true) :
    (seen av xs).2.testBit x = true := by
  induction xs with
  | nil => cases mi
  | cons k ks ih =>
    rcases List.mem_cons.mp mi with ei | hi <;>
      rcases List.mem_cons.mp mj with ej | hj
    · exact False.elim (neq (ei.trans ej.symm))
    · subst k
      simp [seen,Nat.testBit_or,Nat.testBit_and,seen_one hj bj,bi]
    · subst k
      simp [seen,Nat.testBit_or,Nat.testBit_and,seen_one hi bi,bj]
    · simp [seen,Nat.testBit_or,ih hi hj]
def innerMask (c : Config) (av : Nat) : Nat := av &&& (seen av (List.range c.dim)).2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem two_in_mask {av x a b : Nat} (hx : x<64)
    (distinct : a≠b) (ax : singleFlip 6 x a=true) (bx : singleFlip 6 x b=true)
    (af : av.testBit a=true) (bf : av.testBit b=true) (xf : av.testBit x=true) :
    (innerMask cfg av).testBit x = true := by
  obtain ⟨i,hi,ia⟩ := List.any_eq_true.mp ax
  obtain ⟨j,hj,jb⟩ := List.any_eq_true.mp bx
  have e1 : x ^^^ 2^i = a := by simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp ia
  have e2 : x ^^^ 2^j = b := by simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp jb
  have ne : i≠j := fun e => distinct (e1.symm.trans (e ▸ e2))
  have bi : (shiftAxis i av).testBit x=true := by rw [axis_exact (List.mem_range.mp hi) hx,e1,af]
  have bj : (shiftAxis j av).testBit x=true := by rw [axis_exact (List.mem_range.mp hj) hx,e2,bf]
  change (av &&& (seen av (List.range 6)).2).testBit x=true
  simp [Nat.testBit_and,xf,seen_two hi hj ne bi bj]
theorem interior_ok {av x : Nat} {xs : List Nat}
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup)
    (fit : ∀ v ∈ x::xs, v<64 ∧ av.testBit v=true) :
    ∀ v ∈ xs.dropLast, (innerMask cfg av).testBit v = true := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    cases ys with
    | nil => simp
    | cons z zs =>
      intro v hv
      change v ∈ y :: (z::zs).dropLast at hv
      have fitY := fit y (by simp)
      rcases List.mem_cons.mp hv with e | h
      · subst v
        have fitX := fit x (by simp)
        have fitZ := fit z (by simp)
        have nxz : x≠z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have d1 : singleFlip 6 y x=true := flip_swap ind.1
        have d2 : singleFlip 6 y z=true := ind.2.2.1
        exact two_in_mask fitY.1 nxz d1 d2 fitX.2 fitZ.2 fitY.2
      · exact ih ind.2.2 (List.nodup_cons.mp nd).2
          (fun u hu => fit u (List.mem_cons_of_mem x hu)) v h
def three (av : Nat) : List Nat → Nat
| [] => 0
| i::xs => three av xs ||| (shiftAxis i av &&& (seen av xs).2)

theorem detected (av x : Nat) (xs : List Nat) :
    let n := xs.countP fun i => (shiftAxis i av).testBit x
    ((seen av xs).1.testBit x = true → 1 ≤ n) ∧
    ((seen av xs).2.testBit x = true → 2 ≤ n) ∧
    ((three av xs).testBit x = true → 3 ≤ n) := by
  induction xs with
  | nil => simp [seen,three]
  | cons i xs ih =>
    dsimp only at *
    cases b : (shiftAxis i av).testBit x <;>
      simp only [seen,three,Nat.testBit_or,Nat.testBit_and,List.countP_cons,b,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,Bool.or_false,Bool.or_true,Bool.false_or,Bool.true_or,Bool.or_eq_true,Bool.false_eq_true,if_true,if_false] <;> grind

def Path (l : List Nat) := ∀ x xs, l=x::xs → InducedSuffix x xs

theorem deg {x : Nat} {xs : List Nat} (p : InducedSuffix x xs) (nd : (x::xs).Nodup) :
    ∀ u ∈ x::xs, ∃ a b : Nat, ∀ v ∈ x::xs, singleFlip 6 u v=true → v=a ∨ v=b := by
  induction xs generalizing x with
  | nil =>
    intro u hu
    exact ⟨x,x,fun v hv _ => .inl (by simpa using hv)⟩
  | cons y ys ih =>
    intro u hu
    rcases List.mem_cons.mp hu with e|hu
    · subst u
      refine ⟨x,y,?_⟩
      intro v hv b
      simp only [List.mem_cons] at hv
      rcases hv with e|e|h
      · exact .inl e
      · exact .inr e
      · simp [p.2.1 v h] at b
    rcases List.mem_cons.mp hu with e|hu
    · subst u
      refine ⟨x,ys.headD y,?_⟩
      intro v hv b
      rcases List.mem_cons.mp hv with e|h
      · exact .inl e
      rcases List.mem_cons.mp h with e|h
      · subst v
        obtain ⟨i,hi,g⟩ := List.any_eq_true.mp b
        have w : y ^^^ 2^i = y := by simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp g
        have eq := congrArg (fun z => y ^^^ z) w
        simp [← Nat.xor_assoc] at eq
      · cases ys with
        | nil => simp at h
        | cons z zs =>
          rcases List.mem_cons.mp h with e|t
          · exact .inr e
          · simp [p.2.2.2.1 v t] at b
    obtain ⟨a,b,h⟩ := ih p.2.2 (List.nodup_cons.mp nd).2 u (List.mem_cons_of_mem _ hu)
    refine ⟨a,b,?_⟩
    intro v hv f
    rcases List.mem_cons.mp hv with e|hv
    · subst v
      have q := flip_swap f
      simp [p.2.1 u hu] at q
    exact h v hv f

theorem few {x a b mask : Nat} (hx : x<64)
    (h : ∀ v < 64, mask.testBit v = true → singleFlip 6 x v = true → v=a ∨ v=b) :
    (three mask (List.range 6)).testBit x = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have many := (detected mask x (List.range 6)).2.2 bad
  rw [List.countP_eq_length_filter] at many
  let l := ((List.range 6).filter fun i => (shiftAxis i mask).testBit x).map fun i => x ^^^ 2^i
  have nd : l.Nodup := by
    apply List.Nodup.map _ ((List.nodup_range).filter _)
    intro i j eq
    have u := congrArg (fun k => x ^^^ k) eq
    simp [←Nat.xor_assoc] at u
    exact u
  have small : l.length ≤ [a,b].length := by
    apply nd.length_le_of_subset
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hb,g⟩ := List.mem_filter.mp hi
    have ib := List.mem_range.mp hb
    rw [axis_exact ib hx] at g
    have bound : x ^^^ 2^i < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) ib)
    have adj : singleFlip 6 x (x ^^^ 2^i) = true :=
      List.any_eq_true.mpr ⟨i,hb,by simp [Nat.shiftLeft_eq]⟩
    simpa using h _ bound g adj
  simp only [l,List.length_map,List.length_cons,List.length_nil] at small
  omega
end CenterDegree
#print axioms CenterDegree.few
