import CenterPrefix
namespace Joint24
open SPP SPL SFS SnakePairCounts SnakePairSecond SnakePairTail SnakeForestJointBudget LeftToSolvePilot
def after (c : Config) (x p : Nat) := p &&& (c.all ^^^ c.adj[x]!)
def lastArm (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => false
| k+1,x,p =>
  let f := after c x p
  decide (popBytes 8 f < k) || (List.range 6).all fun i =>
    let v := x ^^^ 2^i
    !p.testBit v || lastArm c k v f
def both (c : Config) (y : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
| 0,n,_,_,q => lastArm c n y q
| a+1,n,x,p,q =>
  let f := after c x p
  decide (popBytes 8 (f ||| after c y q) + 2 < n) ||
    (lastArm c n y q && (List.range 6).all fun i =>
      let v := x ^^^ 2^i
      !p.testBit v || both c y a (n-1) v f (xS c v q))

theorem count {f : Nat} {xs : List Nat} (nd : xs.Nodup)
    (fit : ∀ v ∈ xs, v < 64 ∧ f.testBit v = true) : xs.length ≤ popBytes 8 f := by
  rw [popBytes_exact,countBits,List.countP_eq_length_filter]
  exact nd.length_le_of_subset (fun v h =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (fit v h).1,(fit v h).2⟩)

theorem finish {x p : Nat} {l : List Nat} (path : Tail x p l) :
    lastArm cfg l.length x p = false := by
  induction path with
  | nil => rfl
  | @cons x p v t i hi hx step good rest ih =>
    have size := count (List.nodup_cons.mp good.1).2 (tail_fits rest)
    change t.length ≤ popBytes 8 (after cfg x p) at size
    simp only [List.length_cons,lastArm,decide_eq_false (Nat.not_lt.mpr size),Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro h
    have z := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [←step,(good.2.1 v (by simp)).2,Bool.not_true,Bool.false_or] at z
    exact Bool.false_ne_true (ih.symm.trans z)

theorem afterFit {x p : Nat} {l : List Nat} (t : Tail x p l) :
    ∀ v ∈ l.tail, v < 64 ∧ (after cfg x p).testBit v = true := by
  cases t with
  | nil => simp
  | cons i hi hx step good rest => exact tail_fits rest

theorem jointSize {x p y q : Nat} {l r : List Nat}
    (lp : Tail x p l) (rp : Tail y q r) (nd : l.Nodup) (nr : r.Nodup)
    (sep : ∀ u ∈ l, ∀ v ∈ r, v ≠ u ∧ singleFlip 6 u v = false) :
    l.length + r.length ≤ popBytes 8 (after cfg x p ||| after cfg y q) + 2 := by
  have unique : (l.tail ++ r.tail).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd.tail,nr.tail,?_⟩
    intro v a w b eq
    exact (sep v (List.mem_of_mem_tail a) w (List.mem_of_mem_tail b)).1 eq.symm
  have h := count (f:=after cfg x p ||| after cfg y q) unique (by
    intro v hv
    rw [Nat.testBit_or]
    rcases List.mem_append.mp hv with a|b
    · exact ⟨(afterFit lp v a).1, by simp [(afterFit lp v a).2]⟩
    · exact ⟨(afterFit rp v b).1, by simp [(afterFit rp v b).2]⟩)
  rw [List.length_append,List.length_tail,List.length_tail] at h
  omega

theorem sound {x p y q fuel : Nat} {l r : List Nat}
    (lp : Tail x p l) (hy : y < 64) (right : InducedSuffix y r) (nr : r.Nodup)
    (fit : ∀ v ∈ r, v<64 ∧ q.testBit v=true)
    (sep : ∀ u ∈ l, ∀ v ∈ r, v ≠ u ∧ singleFlip 6 u v = false)
    (le : l.length ≤ fuel) : both cfg y fuel (l.length+r.length) x p q = false := by
  induction lp generalizing q fuel with
  | @nil x p =>
    have endOK := finish (suffix_has_trace hy right nr fit)
    cases fuel with
    | zero => simpa [both] using endOK
    | succ a =>
      have bound := jointSize (Tail.nil x p) (suffix_has_trace hy right nr fit) (by simp) nr sep
      simp only [List.length_nil,Nat.zero_add] at bound ⊢
      simp [both, endOK, Nat.not_lt.mpr bound]
  | @cons x p v t i hi hx step good rest ih =>
    cases fuel with
    | zero => simp at le
    | succ a =>
      have bound := jointSize (Tail.cons i hi hx step good rest) (suffix_has_trace hy right nr fit) good.1 nr sep
      have kept : ∀ w ∈ r, w<64 ∧ (xS cfg v q).testBit w=true := by
        intro w hw
        obtain ⟨ne,no⟩ := sep v (by simp) w hw
        exact ⟨(fit w hw).1,excludeSite_preserves (good.2.1 v (by simp)).1 (fit w hw).1 (fit w hw).2 ne no⟩
      have child := ih kept (fun u hu => sep u (by simp [hu])) (by simpa using le)
      rw [both,decide_eq_false (Nat.not_lt.mpr bound),Bool.false_or]
      apply Bool.eq_false_iff.mpr
      intro h
      have z := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_range.mpr hi)
      simp only [←step,(good.2.1 v (by simp)).2,Bool.not_true,Bool.false_or,List.length_cons,Nat.succ_add] at z
      exact Bool.false_ne_true (child.symm.trans z)

def verify (mask tip : Nat) : Bool :=
  let unused := l6.all ^^^ mask
  both l6 tip 12 25 0 (xS l6 tip unused) (xS l6 0 unused)
end Joint24
#print axioms Joint24.sound
