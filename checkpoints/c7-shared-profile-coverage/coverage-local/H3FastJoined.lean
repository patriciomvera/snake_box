import RowsJoined
namespace SevenCover
def groups : List (List Nat × List Nat) := [([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
def archiveList : List (List Nat) := [[6,40,48],[0,3,63]] ++
  groups.flatMap (fun (b,cs) => cs.map (fun k => b ++ [k/64,k%64]))
end SevenCover
namespace SevenCover
open Wedge
abbrev Z := Fin 52 → Bool × Fin 64
def ZRel (z : Z) : Prop :=
  ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
  ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val
def ZDouble (z : Z) (x : Nat) : Prop :=
  ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1
def ZSeen (z : Z) (x b : Nat) : Prop :=
  ∃ i, (z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
def ZOrient (z : Z) : Prop :=
  ∀ x ∈ [1,2,4,8,16,32], ZSeen z x 1 → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ZSeen z y 0
def ExactBan (ps : List Nat) : Prop :=
  ∀ z : Z, Function.Injective z → ZRel z → (z 0).1 ≠ (z 51).1 →
    ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
    (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
    (∀ x,x ∈ ps ↔ ZDouble z x) →
    ZOrient z → False
def TripleBan (ps : List Nat) : Prop :=
  ∀ z : Z, Function.Injective z → ZRel z → (z 0).1 ≠ (z 51).1 →
    ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
    (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
    (∀ x ∈ ps, ZDouble z x) → False

theorem packedPath {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {w d : List Nat}
    (h : Sheet (fun i => (s i,q i)) 7 w d) :
    let z : Z := fun i => (s i,⟨pack (q i),pack_lt _⟩)
    Function.Injective z ∧ ZRel z ∧
      ((List.range 64).filter fun x => !w.contains x).length=19 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ZDouble z x) := by
  intro z
  refine ⟨?_,?_,h.capacity.1,h.seen,h.ports⟩
  · intro i j e
    have es : s i = s j := congrArg (fun a : Bool × Fin 64 => a.1) e
    have ec : pack (q i) = pack (q j) := congrArg (fun a : Bool × Fin 64 => a.2.val) e
    exact h.good.1 (Prod.ext es (pack_injective ec))
  · intro i j
    change ((s i=s j ∧ adjacent (pack (q i)) (pack (q j))) ∨
      (s i≠s j ∧ (⟨pack (q i),pack_lt _⟩ : Fin 64) = ⟨pack (q j),pack_lt _⟩)) ↔ _
    rw [adj_pack,Fin.ext_iff]
    have e : pack (q i)=pack (q j) ↔ q i=q j := ⟨fun e => pack_injective e,congrArg pack⟩
    rw [e]
    exact h.good.2 i j

def back (i : Fin 52) : Fin 52 := ⟨51-i.val,by omega⟩
theorem bb (i : Fin 52) : back (back i) = i := by
  unfold back; apply Fin.ext; simp; omega
def reverseZ (z : Z) : Z := fun i => z (back i)
theorem revInj {z : Z} (h : Function.Injective z) : Function.Injective (reverseZ z) := by
  intro i j eq
  have a := h eq
  simpa [bb] using congrArg back a
theorem revRel {z : Z} (h : ZRel z) : ZRel (reverseZ z) := by
  intro i j
  change ((z (back i)).1=(z (back j)).1 ∧ [1,2,4,8,16,32].contains ((z (back i)).2.val ^^^ (z (back j)).2.val)) ∨
    ((z (back i)).1≠(z (back j)).1 ∧ (z (back i)).2=(z (back j)).2) ↔ _
  rw [h]
  unfold back
  simp only
  omega
theorem revD {z : Z} {x : Nat} (h : ZDouble z x) : ZDouble (reverseZ z) x := by
  obtain ⟨i,j,u,a,b,c⟩ := h
  exact ⟨back j,back i,by unfold back; simp only; omega,
    by unfold reverseZ; rw [bb]; exact b,
    by unfold reverseZ; rw [bb]; exact a,
    by unfold reverseZ; rw [bb,bb]; exact Ne.symm c⟩
theorem revD_iff (z : Z) (x : Nat) : ZDouble (reverseZ z) x ↔ ZDouble z x := by
  have e : reverseZ (reverseZ z)=z := by funext i; simp [reverseZ,bb]
  exact ⟨fun h => e ▸ revD h,revD⟩
theorem revSeen_iff (z : Z) (x : Nat) : (∃ i, (reverseZ z i).2.val=x) ↔ (∃ i, (z i).2.val=x) := by
  constructor
  · rintro ⟨i,e⟩; exact ⟨back i,e⟩
  · rintro ⟨i,e⟩; exact ⟨back i,by simpa [reverseZ,bb] using e⟩
theorem revSide {z : Z} (side : (z 0).1 ≠ (z 51).1) :
    (reverseZ z 0).1 ≠ (reverseZ z 51).1 := by
  change (z 51).1 ≠ (z 0).1
  exact side.symm
theorem swapLayer {z : Z} (side : (z 0).1 ≠ (z 51).1) (i : Fin 52) :
    (if (reverseZ z (back i)).1=(reverseZ z 0).1 then 0 else 1) +
    (if (z i).1=(z 0).1 then 0 else 1) = (1:Nat) := by
  unfold reverseZ
  rw [bb,show back 0 = 51 by rfl]
  cases e : (z 0).1 <;> cases f : (z 51).1 <;> cases g : (z i).1 <;> simp_all

theorem twoLayers {z : Z} (rel : ZRel z) {x : Nat} (a : ZSeen z x 0) (b : ZSeen z x 1) : ZDouble z x := by
  obtain ⟨i,ci,li⟩ := a
  obtain ⟨j,cj,lj⟩ := b
  have ne : (z i).1 ≠ (z j).1 := by intro eq; rw [eq] at li; omega
  have e : (z i).2=(z j).2 := Fin.ext (ci.trans cj.symm)
  rcases (rel i j).mp (Or.inr ⟨ne,e⟩) with k|k
  · exact ⟨i,j,k,ci,cj,ne⟩
  · exact ⟨j,i,k,cj,ci,ne.symm⟩

theorem orientExists {z : Z} (rel : ZRel z) (side : (z 0).1 ≠ (z 51).1)
    (noTwo : ∀ x ∈ [1,2,4,8,16,32], ¬ ZDouble z x) :
    ZOrient z ∨ ZOrient (reverseZ z) := by
  by_cases h : ZOrient z
  · exact Or.inl h
  right
  unfold ZOrient at h
  obtain ⟨x,h⟩ := Classical.not_forall.mp h
  obtain ⟨hx,h⟩ := Classical.not_imp.mp h
  obtain ⟨v,no⟩ := Classical.not_imp.mp h
  intro y hy py
  have yzero : ZSeen z y 0 := by
    obtain ⟨i,ci,li⟩ := py
    have t := swapLayer side (back i)
    rw [bb] at t
    exact ⟨back i,ci,by omega⟩
  have lt : x < y := by
    rcases Nat.lt_trichotomy x y with lt|eq|gt
    · exact lt
    · subst y; exact False.elim (noTwo _ hx (twoLayers rel yzero v))
    · exact False.elim (no ⟨y,hy,gt,yzero⟩)
  obtain ⟨i,ci,li⟩ := v
  have t := swapLayer side i
  exact ⟨x,hx,lt,back i,by simpa [reverseZ,bb] using ci,by omega⟩

theorem exactToBanned (ps : List Nat) (nd : ps.Nodup) (sz : ps.length=7)
    (has0 : 0 ∈ ps) (ban : ExactBan ps) : Banned ps := by
  intro s q w d sh side sub
  let z : Z := fun i => (s i,⟨pack (q i),pack_lt _⟩)
  obtain ⟨inj,rel,holes,seen,dbl⟩ := packedPath sh
  change Function.Injective z at inj
  change ZRel z at rel
  have eq : ps.Perm d := by
    apply List.perm_ext_iff_of_nodup nd sh.distinct |>.mpr
    intro x
    constructor
    · exact fun h => sub h
    · intro hx
      by_cases m : x ∈ ps
      · exact m
      have sub' : ps ⊆ d.erase x := by
        intro y hy
        exact (List.mem_erase_of_ne (a:=y) (b:=x) (fun e => m (e ▸ hy))).mpr (sub hy)
      have le := nd.length_le_of_subset sub'
      rw [List.length_erase_of_mem hx,sh.size,sz] at le
      omega
  have ports (x : Nat) : x ∈ ps ↔ ZDouble z x :=
    (eq.mem_iff).trans (dbl x)
  have no (x : Nat) (hx : x ∈ [1,2,4,8,16,32]) : ¬ ZDouble z x := by
    intro xport
    have test : adjacent 0 x = true := by
      simp [adjacent,Nat.zero_xor,List.contains_iff_mem,hx]
    have bad := noAdjacent sh (sub has0) ((dbl x).mpr xport)
    rw [test] at bad
    contradiction
  rcases orientExists rel side no with ori|ori
  · exact ban z inj rel side w holes seen ports ori
  · apply ban (reverseZ z) (revInj inj) (revRel rel) (revSide side) w holes
    · intro x; exact (seen x).trans (revSeen_iff z x).symm
    · intro x; exact (ports x).trans (revD_iff z x).symm
    · exact ori

theorem tripleToBanned (ps : List Nat) (ban : TripleBan ps) : Banned ps := by
  intro s q w d sh side sub
  let z : Z := fun i => (s i,⟨pack (q i),pack_lt _⟩)
  obtain ⟨inj,rel,holes,seen,dbl⟩ := packedPath sh
  exact ban z inj rel side w holes seen (fun x hx => (dbl x).mp (sub hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem archiveValid (i : Fin 166) (h : 2 ≤ i.val) :
    (archived i.val).Nodup ∧ (archived i.val).length=7 ∧ 0∈archived i.val := by
  have a : ∀ i : Fin 166, 2 ≤ i.val →
      (archived i.val).Nodup ∧ (archived i.val).length=7 ∧ 0∈archived i.val := by decide +kernel
  exact a i h

theorem archiveBan (trip : ∀ i, i < 2 → TripleBan (archived i))
    (seven : ∀ i, 2 ≤ i → i < 166 → ExactBan (archived i)) :
    ∀ i, i < 166 → Banned (archived i) := by
  intro i hi
  by_cases small : i<2
  · exact tripleToBanned _ (trip i small)
  · obtain ⟨nd,sz,has0⟩ := archiveValid ⟨i,hi⟩ (by change 2 ≤ i; omega)
    exact exactToBanned _ nd sz has0 (seven i (by omega) hi)

end SevenCover
namespace SevenCover
def fullSeven : List (List Nat) :=
  groups.flatMap (fun (b,cs) => cs.map (fun k => b ++ [k/64,k%64]))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem archiveListEq : archiveData.toList = [[6,40,48],[0,3,63]] ++ fullSeven := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem archiveGroup (i : Nat) (lo : 2 ≤ i) (hi : i < 166) :
    ∃ b cs, (b,cs) ∈ groups ∧ ∃ k ∈ cs, archived i = b ++ [k/64,k%64] := by
  let j := i-2
  have h : fullSeven.length = 164 := by decide
  have lt : j < fullSeven.length := by omega
  have eq : archived i = fullSeven[j] := by
    unfold archived
    rw [← Array.getElem?_toList,archiveListEq]
    have il : i < ([[6,40,48],[0,3,63]] ++ fullSeven).length := by
      simp only [List.length_append,List.length_cons,List.length_nil,h]; omega
    rw [List.getElem?_eq_getElem il,Option.getD_some,List.getElem_append_right (by change 2 ≤ i; exact lo)]
    rfl
  have mem : fullSeven[j] ∈ fullSeven := List.getElem_mem lt
  unfold fullSeven at mem
  obtain ⟨⟨b,cs⟩,hb,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk,e⟩ := List.mem_map.mp m
  exact ⟨b,cs,hb,k,hk,eq.trans e.symm⟩
end SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem coverage : let g:List (List Nat × List Nat):=[([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
let P:=fun z:Fin 52→Bool × Fin 64 =>
Function.Injective z∧(∀ i j, ((z i).1=(z j).1∧[1,2,4,8,16,32].contains ((z i).2.val^^^(z j).2.val)) ∨
((z i).1≠(z j).1∧(z i).2=(z j).2)↔i.val+1=j.val∨j.val+1=i.val)∧(z 0).1≠(z 51).1
let W:=fun (z:Fin 52→Bool × Fin 64) (l:List Nat) =>
((List.range 64).filter fun x=>!l.contains x).length=19∧(∀ x,x∈l↔∃ i,(z i).2.val=x)
let D:=fun (z:Fin 52→Bool × Fin 64) x =>
∃ i j:Fin 52,i.val+1=j.val∧(z i).2.val=x∧(z j).2.val=x∧(z i).1≠(z j).1
let O:=fun z:Fin 52→Bool × Fin 64 =>
let s:=fun x (b:Nat)=>∃ i,(z i).2.val=x∧(if (z i).1=(z 0).1 then 0 else 1)=b
∀ x∈[1,2,4,8,16,32],s x 1→∃ y∈[1,2,4,8,16,32],y<x∧s y 0
∀ p:Fin 52→Fin 7→Bool, Function.Injective p→
(∀ i j,(∃ a,p i a≠p j a∧∀ b,b≠a→p i b=p j b)↔i.val+1=j.val∨j.val+1=i.val) →
(List.ofFn fun i:Fin 51=>(p i.castSucc,p i.succ)).countP (fun t=>t.1 0!=t.2 0)=7 →
p 0 0≠p 51 0→∃ q w d,P q∧W q w ∧
((d∈[[6,40,48],[0,3,63]]∧∀ x∈d,D q x) ∨
(∃ b cs,(b,cs)∈g∧∃ k∈cs,d=b++[k/64,k%64]∧(∀ x,x∈d↔D q x)∧O q)) := by
  intro g P W D O p inj rel count side
  let s := fun i => p i 0
  let q := fun i (j : Fin 6) => p i (Wedge.swapA 0 j.succ)
  have good : Wedge.Good (fun i => (s i,q i)) := Wedge.walk7 p inj rel 0
  rw [Wedge.steps7] at count
  have ce : Wedge.jumps (List.ofFn s)=7 := by
    rw [List.ofFn_succ,Wedge.jumps]
    exact count
  apply Classical.byContradiction
  intro no
  have ban : ∀ i, i < 166 → SevenCover.Banned (SevenCover.archived i) := by
    intro i hi
    by_cases small : i<2
    · apply SevenCover.tripleToBanned
      intro z inj rel side w holes seen dbl
      apply no
      have m : SevenCover.archived i ∈ [[6,40,48],[0,3,63]] := by
        have e : i=0 ∨ i=1 := by omega
        rcases e with rfl|rfl <;> decide
      exact ⟨z,w,SevenCover.archived i,⟨inj,rel,side⟩,⟨holes,seen⟩,Or.inl ⟨m,dbl⟩⟩
    · obtain ⟨nd,sz,has0⟩ := SevenCover.archiveValid ⟨i,hi⟩ (by change 2≤i; omega)
      apply SevenCover.exactToBanned _ nd sz has0
      intro z inj rel side w holes seen dbl ori
      apply no
      obtain ⟨b,cs,hb,k,hk,eq⟩ := SevenCover.archiveGroup i (by omega) hi
      exact ⟨z,w,SevenCover.archived i,⟨inj,rel,side⟩,⟨holes,seen⟩,Or.inr ⟨b,cs,hb,k,hk,eq,dbl,ori⟩⟩
  exact SevenCover.allSeven SevenCover.allRows ban s q good ce side
#print axioms coverage


namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
let groups : List (List Nat × List Nat) := [([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
∀ (b : List Nat) (cs : List Nat), (b,cs) ∈ groups → ∀ k ∈ cs,
  ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ b ++ [k/64,k%64] ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False
def H2 : Prop :=
∀ ps : List Nat, ps ∈ [[6,40,48],[0,3,63]] →
 ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈ps, ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) → False
def H3 : Prop :=
let g:List (List Nat × List Nat):=[([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
let P:=fun z:Fin 52→Bool × Fin 64 =>
Function.Injective z∧(∀ i j, ((z i).1=(z j).1∧[1,2,4,8,16,32].contains ((z i).2.val^^^(z j).2.val)) ∨
((z i).1≠(z j).1∧(z i).2=(z j).2)↔i.val+1=j.val∨j.val+1=i.val)∧(z 0).1≠(z 51).1
let W:=fun (z:Fin 52→Bool × Fin 64) (l:List Nat) =>
((List.range 64).filter fun x=>!l.contains x).length=19∧(∀ x,x∈l↔∃ i,(z i).2.val=x)
let D:=fun (z:Fin 52→Bool × Fin 64) x =>
∃ i j:Fin 52,i.val+1=j.val∧(z i).2.val=x∧(z j).2.val=x∧(z i).1≠(z j).1
let O:=fun z:Fin 52→Bool × Fin 64 =>
let s:=fun x (b:Nat)=>∃ i,(z i).2.val=x∧(if (z i).1=(z 0).1 then 0 else 1)=b
∀ x∈[1,2,4,8,16,32],s x 1→∃ y∈[1,2,4,8,16,32],y<x∧s y 0
∀ p:Fin 52→Fin 7→Bool, Function.Injective p→
(∀ i j,(∃ a,p i a≠p j a∧∀ b,b≠a→p i b=p j b)↔i.val+1=j.val∨j.val+1=i.val) →
(List.ofFn fun i:Fin 51=>(p i.castSucc,p i.succ)).countP (fun t=>t.1 0!=t.2 0)=7 →
p 0 0≠p 51 0→∃ q w d,P q∧W q w ∧
((d∈[[6,40,48],[0,3,63]]∧∀ x∈d,D q x) ∨
(∃ b cs,(b,cs)∈g∧∃ k∈cs,d=b++[k/64,k%64]∧(∀ x,x∈d↔D q x)∧O q))


end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1.H3 := coverage
#print axioms OMA.solution
