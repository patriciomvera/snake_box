import Pool
open SPP SPL SnakePairTail SnakePairSecond SnakePairParity SnakePairCounts SnakeCross3PortColor
open C3Extra C3Sat C3Rows C24Far SnakePairPacking
namespace FastPool
def count (m p : Nat) := popBytes 8 (m &&& l6.adj[p]!)
theorem degree {m p : Nat} (hp : p < 64) : count m p = (nbr m p).length := by
  rw [count,popBytes_exact,countBits,List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro q hq
  rw [Nat.testBit_and,← configure6_exact,show configure 6 = cfg from rfl,neighbors_exact hp]
def tips (m : Nat) := (List.range 64).filter fun p => m.testBit p && decide (count m p ≤ 1)
theorem tip_eq (m : Nat) : tips m = ends m := by
  apply List.filter_congr
  intro p hp
  rw [degree (List.mem_range.mp hp)]
def links (m d : Nat) := (List.range 64).all fun p =>
  let a := m &&& l6.adj[p]!
  !m.testBit p || (a &&& d == if d.testBit p then a else 0)
theorem valid {m d : Nat} (h : links m d = true) : cutOK m d = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases b : m.testBit p = true
  · have e := List.all_eq_true.mp h p hp
    dsimp only at e
    simp only [b,Bool.not_true,Bool.false_or,beq_iff_eq] at e ⊢
    apply List.all_eq_true.mpr
    intro q hq
    have hb := (List.mem_filter.mp hq).2
    have a : (m &&& l6.adj[p]!).testBit q = true := by
      rw [Nat.testBit_and,← configure6_exact,show configure 6 = cfg from rfl,neighbors_exact (List.mem_range.mp hp)]
      exact hb
    have g := congrArg (fun k : Nat => k.testBit q) e
    rw [Nat.testBit_and,a,Bool.true_and] at g
    cases he : d.testBit p <;> simp [he,a] at g <;> simp [g]
  · simp [b]
def keys (m d : Nat) : List Key :=
  let es := tips m
  (es.flatMap fun x => es.flatMap fun y => es.filterMap fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then some (m,x,y,z) else none).filter fun (_,_,y,z) => d.testBit y == d.testBit z
theorem keys_eq (m d : Nat) : keys m d = live m d := by
  unfold keys; rw [tip_eq]; rfl
def accepted (lo m d : Nat) := links m d && (keys m d).all
  (fun (_,x,y,z) => !Pool.room lo m x y z || !possible lo m x y z)

theorem applyCheck {lo m d x y z s : Nat} (cert : accepted lo m d = true)
    (bound : lo ≤ s) (mark : Marked 24 s m x y z) : LightExcluded s 24 m x y z := by
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  rw [keys_eq] at checks
  have h : (!Pool.room lo m x y z || !possible lo m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark (valid ok))
  have small : LightExcluded lo 24 m x y z := by
    by_cases fit : FitsRoot lo 24 m x y z
    · rw [Pool.same mark,roomSound fit,Bool.not_true,Bool.false_or] at h
      exact exclude (by simpa using h : possible lo m x y z = false)
    · exact light_of_impossible fit
  intro k hk mk hr
  exact small k hk mk (Nat.le_trans bound hr)
end FastPool
#print axioms FastPool.applyCheck
