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

def packedAdj (x : Nat) : Nat := (426330773284506488918634734865759041919956843959533319933690768247529558188799395712215446423075008058591366298704228052382156035290705594805355797326008656345430976382884644704793815838747426479646427610678507924554229761217219227470873068998288136471101733055146437055591054200049489396547818542127638584078729984152123059286362563567564461701218389382825275571923027468257894398406386537450007469620559809790444332966965101712836129760203217607202553686523550484118794498888998087405724741434040120926560135219397307574002437217860019320176154290286982859306143571386395302492049075037862488404582194490395200617034630435370849810881764417871098062828471680512013766342500009882083287831864769598280796427782079253352467753414067084099529009749310841716158019483591570426310985975244360481910644650705334099521468011318423160985507943967440420335063304346970852155833601505006094802527630580485975440894441077533686879443347828349415299434860114778542645481417844030011732317840312124857577317624806403294574388054782407793941193395139576232216820471248926353033028753066607315177945805410490322510890417889986155290813751020615454150372673790818813879164226820716569511273513116613734799963972530877463950648401174889762511716630 >>> (64*x)) % 18446744073709551616
set_option maxHeartbeats 800000000 in
theorem exactAdj (x : Nat) (hx : x < 64) : packedAdj x = l6.adj[x]! := by
  exact (show ∀ i : Fin 64, packedAdj i.val = l6.adj[i.val]! from by decide +kernel) ⟨x,hx⟩
def freeAfter (x f : Nat) := f &&& (l6.all ^^^ packedAdj x)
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
    visit (fun y => light rows k y (freeAfter x f) (v ||| oneBit x)) 6 (f &&& packedAdj x)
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
        have fy : (f &&& packedAdj x).testBit y = true := by
          rw [exactAdj _ hx,Nat.testBit_and,adj,Bool.and_true]; exact free
        have child := visit_ok ck fy
        rw [freeAfter,exactAdj _ hx] at child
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

def avail (y a : Nat) := a &&& (l6.all ^^^ (packedAdj y ||| oneBit y))
def band (lo hi : Nat) (rows : List Nat) : Nat → Nat → Nat → Nat → Nat → Bool
| 0,_,_,_,_ => true
| k+1,x,f,v,a =>
  if jointBudget l6 24 (v ||| f) && extraBudget l6 lo a && enoughFast l6 lo a then
    (if k+1 ≤ hi ∧ extraBudget l6 (k+1) a && enoughFast l6 (k+1) a then
       lights rows (k+1) a v
     else true) &&
    (if lo ≤ k then visit (fun y => band lo hi rows k y (freeAfter x f)
      (v ||| oneBit y) (avail y a)) 6 (f &&& packedAdj x) else true)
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
        rw [Nat.add_zero,band,if_pos (by simp [g.1.1,ok]),if_pos (by simp [hr.2,g.1.2,g.2])] at ck
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact lights_ok hb (Bool.and_eq_true_iff.mp ck).1
      · simp at h
  | succ n ih =>
    rw [eM] at h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true] at g
      have ok := relax hr.1 g.1.1.1 g.1.1.2
      rw [Nat.add_succ,band,if_pos (by simp [g.2,ok]),if_pos (show lo ≤ r+n by omega)] at ck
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
        have fy : (s.free &&& packedAdj s.x).testBit y = true := by
          rw [exactAdj _ hx,Nat.testBit_and,adj,Bool.and_true]; exact free

        have child := visit_ok (Bool.and_eq_true_iff.mp ck).2 fy
        rw [freeAfter,exactAdj _ hx] at child
        rw [avail,exactAdj _ hy] at child
        exact ih _ _ hy u child
      · simp at eq
    · simp at h
end FastBand
#print axioms FastBand.sound
