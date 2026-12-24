import Region
namespace FastBand
open SFE SPL SPP SFS SnakeForestCert SnakeForestJointBudget SnakeInteriorFast
  SnakePairPrunedFirst SnakePairUnfoldedRight C3Rank12 C3Rows SnakePairParity
theorem relax {a b v : Nat} (h : a ≤ b)
    (hb : extraBudget l6 b v = true) (hi : enoughFast l6 b v = true) :
    extraBudget l6 a v = true ∧ enoughFast l6 a v = true := by
  constructor
  · simp only [extraBudget,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hb ⊢
    omega
  · unfold enoughFast at *
    split
    · rfl
    · rw [if_neg (by omega)] at hi
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hi ⊢
      omega
open SnakePairTail SnakePairSecond LeftToSolvePilot
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

def freeAfter (x f : Nat) := f &&& (l6.all ^^^ l6.adj[x]!)
theorem visit_ok {p : Nat → Bool} {k m z : Nat}
    (h : visit p k m = true) (b : m.testBit z = true) : p z = true := by
  induction k generalizing m with
  | zero => simp [visit] at h; simp [h] at b
  | succ k ih =>
    have nz : m ≠ 0 := by intro e; simp [e] at b
    rw [visit,beq_eq_false_iff_ne.mpr nz,Bool.false_or,Bool.and_eq_true] at h
    by_cases e : m.log2 = z
    · exact e ▸ h.1
    · exact ih h.2 (by simp [Nat.testBit_xor,oneBitTest,e,b])


open SnakePairPrunedFirst SnakePairUnfoldedRight
def light (rows : List Nat) : Nat → Nat → Nat → Nat → Bool
| 0,x,_,v => rows.contains (v ||| oneBit x)
| k+1,x,f,v =>
  if permit l6 (k+1) x f then
    visit (fun y => light rows k y (freeAfter x f) (v ||| oneBit x)) 6 (f &&& l6.adj[x]!)
  else true

theorem light_ok {rows : List Nat} {x f k v m : Nat} (hx : x < 64)
    (h : m ∈ SFE.sideMasks l6 k x f) (ck : light rows k x f v = true) :
    v ||| m ∈ rows := by
  induction k generalizing x f v m with
  | zero =>
    simp [SFE.sideMasks] at h
    subst m
    exact List.contains_iff_mem.mp ck
  | succ k ih =>
    rw [SFE.sideMasks] at h
    split at h
    · rename_i g
      rw [light,if_pos g] at ck
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp ht
      dsimp only at eq
      split at eq
      · rename_i free
        simp only [Option.some.injEq] at eq
        subst t
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp u
        have dim : i < 6 := List.mem_range.mp hi
        let y := x ^^^ 2^i
        have hy : y < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) dim)
        have adj : l6.adj[x]!.testBit y = true := by
          rw [← configure6_exact]
          exact (neighbors_exact hx).trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr dim,by simp [y,Nat.shiftLeft_eq]⟩)
        have fy : (f &&& l6.adj[x]!).testBit y = true := by
          rw [Nat.testBit_and,adj,Bool.and_true]; exact free
        have child := visit_ok ck fy
        rw [← Nat.or_assoc]
        exact ih hy hb child
      · simp at eq
    · simp at h

def lights (rows : List Nat) (r a v : Nat) :=
  visit (fun z => light rows r z (a &&& (l6.all ^^^ oneBit z)) v) 64 a
theorem lights_ok {rows : List Nat} {r a v b : Nat} (h : b ∈ SFE.companions l6 r a)
    (ck : lights rows r a v = true) : v ||| b ∈ rows := by
  obtain ⟨z,hz,g⟩ := List.mem_flatMap.mp h
  split at g
  · rename_i bit
    exact light_ok (List.mem_range.mp hz) g (visit_ok (p:=fun z => light rows r z (a &&& (l6.all ^^^ oneBit z)) v) ck bit)
  · simp at g

def weight (x : Nat) := popByte (x >>> 0) + popByte (x >>> 8) + popByte (x >>> 16) + popByte (x >>> 24) + popByte (x >>> 32) + popByte (x >>> 40) + popByte (x >>> 48) + popByte (x >>> 56)
theorem weight_eq (x : Nat) : weight x = popBytes 8 x := by
  simp only [weight,popBytes,Nat.shiftRight_zero,Nat.shiftRight_add,Nat.add_zero,Nat.add_assoc]
  rfl
def fit (x : Nat) : Bool :=
  26 ≤ weight x && 12 ≤ weight (x &&& l6.even) && 12 ≤ weight (x &&& l6.odd)
theorem fit_eq (x : Nat) : fit x = jointBudget l6 24 x := by
  simp only [fit,weight_eq,Bool.and_assoc];rfl
def enough (r a : Nat) : Bool :=
  if r < 2 then true else
    let i := innerMask l6 a
    r-1 ≤ weight i && ((r-1)/2 ≤ weight (i &&& l6.even) && (r-1)/2 ≤ weight (i &&& l6.odd))
theorem en_eq (r a : Nat) : enough r a = enoughFast l6 r a := by
  simp only [enough,weight_eq];rfl
def band (lo hi : Nat) (rows : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
| 0,_,_,_,_ => true
| k+1,x,f,v,a =>
  if fit (v ||| f) && enough lo a then
    (if k+1 ≤ hi ∧ extraBudget l6 (k+1) a && enoughFast l6 (k+1) a then
       lights rows (k+1) a v
     else true) &&
    (if lo ≤ k then visit (fun y => band lo hi rows k y (freeAfter x f)
      (v ||| oneBit y) (xS l6 y a)) 6 (f &&& l6.adj[x]!) else true)
  else true
set_option maxHeartbeats 600000000 in
theorem sound {r n lo hi : Nat} {rows : List Nat} (hr : lo ≤ r ∧ r ≤ hi) (pos : 0 < r) (s : State) (a m : Nat)
    (hx : s.x < 64) (h : m ∈ eM l6 r 24 n s a)
    (ck : band lo hi rows (r+n) s.x s.free s.selected a = true) : m ∈ rows := by
  induction n generalizing s a with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      rw [eM] at h
      split at h
      · rename_i g
        simp only [Bool.and_eq_true] at g
        have ok := relax hr.1 g.1.2 g.2
        rw [Nat.add_zero,band,if_pos (by simp [fit_eq,en_eq,g.1.1,ok]),if_pos (by simp [hr.2,g.1.2,g.2])] at ck
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact lights_ok hb (Bool.and_eq_true_iff.mp ck).1
      · simp at h
  | succ n ih =>
    rw [eM] at h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true] at g
      have ok := relax hr.1 g.1.1.1 g.1.1.2
      rw [Nat.add_succ,band,if_pos (by simp [fit_eq,en_eq,g.2,ok]),if_pos (show lo ≤ r+n by omega)] at ck
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi0,eq⟩ := List.mem_filterMap.mp ht
      dsimp only at eq
      split at eq
      · rename_i free
        simp only [Option.some.injEq] at eq
        subst t
        have dim : i < 6 := Nat.lt_of_lt_of_le (List.mem_range.mp hi0) (Nat.min_le_left _ _)
        let y := s.x ^^^ 2^i
        have hy : y < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) dim)
        have adj : l6.adj[s.x]!.testBit y = true := by
          rw [← configure6_exact]
          exact (neighbors_exact hx).trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr dim,by simp [y,Nat.shiftLeft_eq]⟩)
        have fy : (s.free &&& l6.adj[s.x]!).testBit y = true := by
          rw [Nat.testBit_and,adj,Bool.and_true]; exact free

        have child := visit_ok (Bool.and_eq_true_iff.mp ck).2 fy
        exact ih _ _ hy u child
      · simp at eq
    · simp at h
end FastBand
#print axioms FastBand.sound
