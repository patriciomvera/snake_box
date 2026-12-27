import Region
section
open SFE SPL SPP SFS SnakeForestCert C3Rank12 SnakePairTail SnakePairSecond LeftToSolvePilot
namespace FastNine
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

def packedAdj (x : Nat) : Nat := (426330773284506488918634734865759041919956843959533319933690768247529558188799395712215446423075008058591366298704228052382156035290705594805355797326008656345430976382884644704793815838747426479646427610678507924554229761217219227470873068998288136471101733055146437055591054200049489396547818542127638584078729984152123059286362563567564461701218389382825275571923027468257894398406386537450007469620559809790444332966965101712836129760203217607202553686523550484118794498888998087405724741434040120926560135219397307574002437217860019320176154290286982859306143571386395302492049075037862488404582194490395200617034630435370849810881764417871098062828471680512013766342500009882083287831864769598280796427782079253352467753414067084099529009749310841716158019483591570426310985975244360481910644650705334099521468011318423160985507943967440420335063304346970852155833601505006094802527630580485975440894441077533686879443347828349415299434860114778542645481417844030011732317840312124857577317624806403294574388054782407793941193395139576232216820471248926353033028753066607315177945805410490322510890417889986155290813751020615454150372673790818813879164226820716569511273513116613734799963972530877463950648401174889762511716630 >>> (64*x)) % 18446744073709551616
set_option maxHeartbeats 800000000 in
theorem exactAdj (x : Nat) (hx : x < 64) : packedAdj x = l6.adj[x]! := by
  exact (show ∀ i : Fin 64, packedAdj i.val = l6.adj[i.val]! from by decide +kernel) ⟨x,hx⟩
def freeAfter (x f : Nat) := f &&& (l6.all ^^^ (packedAdj x))
def cert (rows : List Nat) : Nat → Nat → Nat → Nat → Bool
| 0,x,f,s => visit (fun z => rows.contains (s ||| oneBit z)) 64 (freeAfter x f)
| k+1,x,f,s =>
  let g := freeAfter x f
  visit (fun y => cert rows k y g (s ||| oneBit y)) 6 (f &&& (packedAdj x))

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

def Fits (x f av : Nat) := ∀ z < 64, av.testBit z = true → (freeAfter x f).testBit z = true

theorem sound (rows : List Nat) (k : Nat) (s : State) (av m : Nat)
    (hx : s.x < 64) (fit : Fits s.x s.free av)
    (h : cert rows k s.x s.free s.selected = true)
    (hm : m ∈ eM l6 0 24 k s av) : m ∈ rows := by
  induction k generalizing s av with
  | zero =>
    rw [eM] at hm
    split at hm
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      obtain ⟨z,hz,g⟩ := List.mem_flatMap.mp hu
      split at g
      · rename_i b
        simp [sideMasks] at g
        subst u
        rw [cert] at h
        simpa using (visit_ok h (fit z (List.mem_range.mp hz) b))
      · simp at g
    · simp at hm
  | succ k ih =>
    rw [eM] at hm
    split at hm
    · obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
      obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp ht
      dsimp only at eq
      split at eq
      · rename_i free
        simp only [Option.some.injEq] at eq
        subst t
        have dim : i < 6 := Nat.lt_of_lt_of_le (List.mem_range.mp hi) (Nat.min_le_left _ _)
        let y := s.x ^^^ 2^i
        have hy : y < 64 := Nat.xor_lt_two_pow (n:=6) hx (Nat.pow_lt_pow_right (by decide) dim)
        have adj : (packedAdj s.x).testBit y = true := by
          rw [exactAdj _ hx]
          rw [← configure6_exact]
          exact (neighbors_exact hx).trans (List.any_eq_true.mpr ⟨i,List.mem_range.mpr dim,by simp [y,Nat.shiftLeft_eq]⟩)
        have fy : (s.free &&& (packedAdj s.x)).testBit y = true := by
          rw [Nat.testBit_and,adj,Bool.and_true]; exact free
        have fit' : Fits y (freeAfter s.x s.free) (xS l6 y av) := by
          intro z hz b
          have all : l6.all.testBit z = true := by
            change (2^64-1).testBit z=true
            rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hz
          simp [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,all] at b
          conv => lhs; arg 1; unfold freeAfter
          rw [Nat.testBit_and,Nat.testBit_xor,all]
          have hf := fit z hz b.1
          unfold freeAfter at hf
          rw [hf,exactAdj y hy,b.2.1]; rfl
        rw [cert] at h
        have child := visit_ok h fy
        have same : freeAfter s.x s.free = s.free &&& (l6.all ^^^ l6.adj[s.x]!) := by rw [freeAfter,exactAdj s.x hx]
        rw [same] at fit' child
        exact ih _ _ hy fit' child u
      · simp at eq
    · simp at hm
end FastNine
end
section
namespace Dispatch3
open SnakeCross3PortColor SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12 C3Affine
abbrev Row := C3Rank12.Node × List Nat
def e147 : Row := ((⟨22,17289124854368568320,273723531,5⟩,17271110455858824192),[191692654446424203,191700351027818635,191763006010732683,191770702592127115,4803097197897101451,4803104894478495883,4875152592911773835,5270068582273036427,5307779632082497675,5451893720512509067,9412812891487514763,9412820588068909195,9412883243051823243,9412890939633217675,9486074433477324939,9918416699035792523,9918416699069345931,12188230911230522507,12188230911264075915,14024568986601304203,14024576683182698635,14097760177026805899,14422579276359709835,14422579276393263243,14494073920444216459,14494073920477769867])
open FastNine
def pass (e : Row) := cert e.2 15 e.1.1.x e.1.1.free e.1.1.selected
def restBits (x : Nat) := if x == 0 then 0 else x ^^^ oneBit x.log2
def slotBits (e : Row) : Nat → Nat
| 0 => e.1.1.free &&& (packedAdj e.1.1.x)
| i+1 => restBits (slotBits e i)
def down (e : Row) (y : Nat) := cert e.2 14 y (freeAfter e.1.1.x e.1.1.free) (e.1.1.selected ||| oneBit y)
def item (e : Row) (i : Nat) := slotBits e i == 0 || down e (slotBits e i).log2
theorem unroll {e : Row} {i k : Nat} (h : item e i = true)
    (t : visit (down e) k (slotBits e (i+1)) = true) :
    visit (down e) (k+1) (slotBits e i) = true := by
  rw [visit]
  by_cases z : (slotBits e i == 0) = true
  · rw [z]; rfl
  · rw [slotBits,restBits,if_neg z] at t
    simpa only [item,t,Bool.and_true] using h
theorem packet (e : Row)
    (a : item e 0 = true) (b : item e 1 = true) (c : item e 2 = true)
    (d : item e 3 = true) (j : item e 4 = true) (f : item e 5 = true)
    (g : (slotBits e 6 == 0) = true) : pass e = true := by
  have h : visit (down e) 0 (slotBits e 6) = true := g
  exact unroll a (unroll b (unroll c (unroll d (unroll j (unroll f h)))))
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_0 : item e147 0 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_1 : item e147 1 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_2 : item e147 2 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_3 : item e147 3 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_4 : item e147 4 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem z147_5 : item e147 5 = true := by decide +kernel
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem coverAt52 : pass (e147) = true := packet e147 z147_0 z147_1 z147_2 z147_3 z147_4 z147_5 (by decide +kernel)
#print axioms packet
#print axioms coverAt52
end Dispatch3
end
#print axioms FastNine.sound
