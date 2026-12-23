import OddPool
namespace CenterDegree
open SFS SPP SPL SnakePairCounts SnakePairParity SnakePairSecond SnakePairTail
  LeftToSolvePilot SnakeForestJointBudget Joint24
def pool (m y : Nat) :=
  let u := l6.all ^^^ m
  (after l6 0 (xS l6 y u) ||| after l6 y (xS l6 0 u)) &&& l6.odd
def pass (e : Entry) := allows (l6.all ^^^ e.1) (pool e.1 e.2)
def odds (l : List Nat) := l.filter fun v => color v == true

theorem middle {x : Nat} {l : List Nat} (t : InducedSuffix x l)
    (hx : x < 64) (lt : ∀ v ∈ l, v < 64) :
    l.tail.dropLast.length/2 ≤ (odds l.tail.dropLast).length := by
  unfold odds
  rw [← count_filtered]
  cases l with
  | nil => simp [countColor]
  | cons u us =>
    have h := induced_alternates t hx lt
    have a : Alternates (color u) (us.map color) := h.2
    change us.dropLast.length / 2 ≤ countColor true (us.dropLast.map color)
    apply color_at_least_half (start:=color u)
    cases e : us with
    | nil => trivial
    | cons z zs =>
      have ne : us ≠ [] := by simp [e]
      have b := List.dropLast_append_getLast ne
      have sub (v : Bool) (l r : List Bool) (m : Alternates v (l++r)) : Alternates v l := by
        induction l generalizing v with
        | nil => trivial
        | cons w ws ih => exact ⟨m.1,ih w m.2⟩
      have aa := sub (color u) (us.dropLast.map color) ([us.getLast ne].map color)
        (by rw [← List.map_append,b]; exact a)
      rw [e] at aa
      exact aa

theorem safe_path {x u o : Nat} {l r : List Nat}
    (t : InducedSuffix x l) (nd : l.Nodup)
    (fit : ∀ v ∈ l, v < 64 ∧ u.testBit v=true)
    (sub : ∀ v < 64, o.testBit v=true → v ∈ l ∨ v ∈ r)
    (sep : ∀ a ∈ l, ∀ b ∈ r, singleFlip 6 a b=false) :
    ∀ v ∈ l, v < 64 ∧ (safe u o).testBit v = true := by
  cases l with
  | nil => simp
  | cons a xs =>
    intro v hv
    obtain ⟨b,g⟩ := fit v hv
    obtain ⟨i,j,k⟩ := deg t.2.2 nd v hv
    have no : (three o (List.range 6)).testBit v = false := by
      apply few (a:=i) (b:=j) b
      intro w hw bit edge
      rcases sub w hw bit with y|y
      · exact k w y edge
      · simp [sep v hv w y] at edge
    have all : l6.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true b
    exact ⟨b,by simp [safe,Nat.testBit_and,Nat.testBit_xor,g,no,all]⟩

theorem inner {x f : Nat} {l : List Nat} (t : InducedSuffix x l) (nd : l.Nodup)
    (ft : ∀ v ∈ l, v < 64 ∧ f.testBit v = true) :
    ∀ v ∈ l.tail.dropLast, (innerMask l6 f).testBit v = true := by
  cases l with
  | nil => simp
  | cons a xs =>
    rw [← configure6_exact]
    exact interior_ok t.2.2 nd ft

theorem gate {m y : Nat} {l r : List Nat} (hy : y<64) (size : l.length+r.length=25)
    (lp : InducedSuffix 0 l) (rp : InducedSuffix y r) (nl : l.Nodup) (nr : r.Nodup)
    (fl : ∀ v ∈ l, v<64 ∧ (xS cfg y (cfg.all ^^^ m)).testBit v=true)
    (fr : ∀ v ∈ r, v<64 ∧ (xS cfg 0 (cfg.all ^^^ m)).testBit v=true)
    (sep : ∀ a ∈ l, ∀ b ∈ r, b ≠ a ∧ singleFlip 6 a b=false) : pass (m,y) = true := by
  let u := cfg.all ^^^ m
  have lpath := suffix_has_trace (by decide) lp nl fl
  have rpath := suffix_has_trace hy rp nr fr
  have nd : (l++r).Nodup := List.nodup_append.mpr ⟨nl,nr,fun a ha b hb e => (sep a ha b hb).1 e.symm⟩
  have tails : (l.tail++r.tail).Nodup := List.nodup_append.mpr
    ⟨nl.tail,nr.tail,fun a ha b hb e => (sep a (List.mem_of_mem_tail ha) b (List.mem_of_mem_tail hb)).1 e.symm⟩
  apply selectBits (l:=odds (l.tail++r.tail)) (tails.filter _)
  · unfold odds
    rw [←count_filtered,count_append_color]
    have a := lower lpath true
    have b := lower rpath true
    rw [List.length_tail] at a b
    omega
  · intro v hv
    obtain ⟨hv,c⟩ := List.mem_filter.mp hv
    have h : v < 64 ∧ (after cfg 0 (xS cfg y u) ||| after cfg y (xS cfg 0 u)).testBit v=true := by
      rw [Nat.testBit_or]
      rcases List.mem_append.mp hv with a|a
      · exact ⟨(afterFit lpath v a).1,Bool.or_eq_true_iff.mpr (.inl (afterFit lpath v a).2)⟩
      · exact ⟨(afterFit rpath v a).1,Bool.or_eq_true_iff.mpr (.inr (afterFit rpath v a).2)⟩
    refine ⟨h.1,?_⟩
    rw [pool,←configure6_exact,Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨h.2,beq_iff_eq.mp c⟩
  intro o bits
  have sub : ∀ v < 64, o.testBit v = true → v ∈ l ∨ v ∈ r := by
    intro v b e
    exact (List.mem_append.mp (List.mem_filter.mp ((bits v b).mp e)).1).imp
      List.mem_of_mem_tail List.mem_of_mem_tail
  have lf : ∀ v ∈ l, v<64 ∧ u.testBit v=true := fun v h => ⟨(fl v h).1,excludeSite_subset (fl v h).2⟩
  have rf : ∀ v ∈ r, v<64 ∧ u.testBit v=true := fun v h => ⟨(fr v h).1,excludeSite_subset (fr v h).2⟩
  have li := inner lp nl (safe_path lp nl lf sub (fun a ha b hb => (sep a ha b hb).2))
  have ri := inner rp nr (safe_path rp nr rf (fun v b h => (sub v b h).symm) (by
    intro a ha b hb
    apply Bool.eq_false_iff.mpr
    intro g
    have w := flip_swap g
    simp [(sep b hb a ha).2] at w))
  let t := l.tail.dropLast ++ r.tail.dropLast
  have n : t.Nodup := tails.sublist ((List.dropLast_sublist _).append (List.dropLast_sublist _))
  have ten : 10 ≤ (odds t).length := by
    have a := middle lp (by decide) (fun v h => (lf v h).1)
    have b := middle rp hy (fun v h => (rf v h).1)
    simp only [odds,t,List.filter_append,List.length_append]
    simp only [odds,List.length_dropLast,List.length_tail] at a b
    omega
  have fit : ∀ v ∈ odds t, v<64 ∧ (o &&& innerMask l6 (safe u o)).testBit v = true := by
    intro v hv
    obtain ⟨h,c⟩ := List.mem_filter.mp hv
    have sub' : t.Sublist (l.tail++r.tail) := (List.dropLast_sublist _).append (List.dropLast_sublist _)
    have lt : v < 64 := by
      rcases List.mem_append.mp (sub'.subset h) with a|a
      · exact (lf v (List.mem_of_mem_tail a)).1
      · exact (rf v (List.mem_of_mem_tail a)).1
    refine ⟨lt,?_⟩
    rw [Nat.testBit_and,(bits v lt).mpr (List.mem_filter.mpr ⟨sub'.subset h,c⟩),Bool.true_and]
    exact (List.mem_append.mp h).elim (li v) (ri v)
  unfold room10
  apply decide_eq_true
  rw [←configure6_exact]
  exact Nat.le_trans ten (Joint24.count (n.filter _) fit)
end CenterDegree
#print axioms CenterDegree.gate
