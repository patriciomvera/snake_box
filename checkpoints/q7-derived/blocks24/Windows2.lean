import Region
namespace RootPartition24
open SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12
  SnakeForestJointBudget SnakeInteriorFast SnakePairPrunedFirst SnakePairUnfoldedRight
  SnakePairParity SnakePairSecond SnakePairTail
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

abbrev Row := C3Rank12.Node × List Nat
def covers (r : List Nat) (i : Nat) : Nat → State → Nat → Bool
| 0,s,a =>
  if jointBudget l6 24 (s.selected ||| s.free) && extraBudget l6 12 a && enoughFast l6 12 a then
    (List.range 8).all fun j =>
      let z := j*8 + i
      if a.testBit z then
        light r 12 z (a &&& (l6.all ^^^ oneBit z)) s.selected
      else true
  else true
| k+1,s,a =>
  if (extraBudget l6 12 a && enoughFast l6 12 a && permit l6 (k+1) s.x s.free) &&
      jointBudget l6 24 (s.selected ||| s.free) then
    (next l6 s).all (fun t => covers r i k t (xS l6 t.x a))
  else true
theorem sound (r : List Nat) (n : Nat) (s : State) (a m : Nat)
    (ck : ∀ i < 8, covers r i n s a = true)
    (hm : m ∈ eM l6 12 24 n s a) : m ∈ r := by
  induction n generalizing s a with
  | zero =>
    rw [eM] at hm
    split at hm
    · rename_i g
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hb
      split at h
      · rename_i good
        have bound : z < 64 := List.mem_range.mp hz
        have one := ck (z%8) (by omega)
        rw [covers,if_pos g] at one
        have ok := List.all_eq_true.mp one (z/8) (List.mem_range.mpr (by omega))
        dsimp only at ok
        rw [show z/8*8 + z%8=z by omega,if_pos good] at ok
        exact light_ok bound h ok
      · simp at h
    · simp at hm
  | succ n ih =>
    rw [eM] at hm
    split at hm
    · rename_i g
      obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
      refine ih t _ (fun i hi => ?_) u
      have one := ck i hi
      rw [covers,if_pos g] at one
      exact List.all_eq_true.mp one t ht
    · simp at hm
def win (e : Row) (i : Nat) := covers e.2 i 3 e.1.1 e.1.2
theorem join (e : Row) (a : win e 0 = true) (b : win e 1 = true)
    (c : win e 2 = true) (d : win e 3 = true) (f : win e 4 = true)
    (g : win e 5 = true) (h : win e 6 = true) (j : win e 7 = true) :
    (eM l6 12 24 3 e.1.1 e.1.2).all e.2.contains = true := by
  refine List.all_eq_true.mpr fun m hm => List.contains_iff_mem.mpr (sound e.2 3 e.1.1 e.1.2 m ?_ hm)
  intro i hi
  change win e i = true
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact f
  · exact g
  · exact h
  · exact j
end RootPartition24
#print axioms RootPartition24.join
