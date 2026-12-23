import Quick
namespace C24Far.Light
open SnakePairTail SPP
def visit (p : Nat → Bool) : Nat → Nat → Bool
| 0,m => m == 0
| k+1,m => m == 0 || (p m.log2 && visit p k (m ^^^ oneBit m.log2))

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


def anyBit (m : Nat) (p : Nat → Bool) := !(visit (fun y => !p y) 6 m)
theorem hit {m : Nat} {p : Nat → Bool} {v : Nat} (b : m.testBit v = true) (h : p v = true) : anyBit m p = true := by
  unfold anyBit
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro ok
  have t := visit_ok ok b
  simp [h] at t
open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot
open C3Joint C3Sat C3Extra C3Rows
def finish (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => true
| n+1,x,f => decide (n+1 ≤ 1 + popBytes 8 (clip c x f)) && anyBit (f &&& c.adj[x]!) (fun v => finish c n v (clip c x f))

def joint (lo : Nat) (c : Config) (y z : Nat) : Nat → Nat → Nat → Bool
| 0,x,_ => x == y
| n+1,x,f =>
  if x == y then finish c (n+1) z (clip c x f)
  else decide (lo ≤ n) && f.testBit y && decide (n+1 ≤ 3 + popBytes 8 (clip c z (clip c y (clip c x f)))) && anyBit (f &&& c.adj[x]!) (fun v =>
    !c.adj[z]!.testBit v && joint lo c y z n v (clip c x f))

theorem tail_sound {x f : Nat} {xs : List Nat} (path : Tail x f xs) :
    finish cfg xs.length x f = true := by
  induction path with
  | nil => rfl
  | @cons x f v xs i hi hx step good rest ih =>
    have size : xs.length + 1 ≤ 1 + popBytes 8 (clip cfg x f) := by
      have a := enough (List.nodup_cons.mp good.1).2 (SnakeForestJointBudget.tail_fits rest)
      rw [Nat.add_comm]
      exact Nat.add_le_add_left a 1
    rw [List.length_cons,finish,decide_eq_true size,Bool.true_and]
    apply hit (v:=v) _ ih
    rw [Nat.testBit_and,(good.2.1 v (by simp)).2,Bool.true_and,neighbors_exact hx]
    exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [step,Nat.shiftLeft_eq]⟩

theorem joint_sound {lo x f z : Nat} {xs ys : List Nat}
    (hx : x<64) (hz : z<64) (pa : InducedSuffix x xs) (pb : InducedSuffix z ys)
    (nd : (x::(xs ++ ys)).Nodup) (fit : Fits f (xs ++ ys))
    (sep : ∀ u ∈ x::xs, ∀ v ∈ ys, singleFlip 6 u v=false)
    (away : ∀ u ∈ xs, singleFlip 6 z u=false) (lower : lo ≤ ys.length) :
    joint lo cfg (xs.getLastD x) z (xs.length+ys.length) x f = true := by
  induction xs generalizing x f with
  | nil =>
    simp only [List.nil_append] at nd fit
    have ft : Fits (trim x f) ys := by
      intro v hv
      obtain ⟨b,g⟩ := fit v hv
      exact ⟨b,remains_free hx b g (sep x (by simp) v hv)⟩
    have ok := tail_sound (suffix_has_trace hz pb (List.nodup_cons.mp nd).2 ft)
    simp only [List.length_nil,Nat.zero_add,List.getLastD_nil]
    cases e : ys.length with
    | zero => simp [joint]
    | succ n => rw [e] at ok; rw [joint,if_pos (by simp)]; exact ok
  | cons v vs ih =>
    have head := fit v (by simp)
    have rest : Fits (trim x f) (vs ++ ys) := by
      intro u hu
      obtain ⟨b,g⟩ := fit u (List.mem_cons_of_mem _ hu)
      apply And.intro b
      apply remains_free hx b g
      rcases List.mem_append.mp hu with h|h
      · exact pa.2.1 u h
      · exact sep x (by simp) u h
    have recOK := ih head.1 pa.2.2 (List.nodup_cons.mp nd).2 rest
      (fun u hu => sep u (List.mem_cons_of_mem _ hu)) (fun u hu => away u (List.mem_cons_of_mem _ hu))
    have last : (v::vs).getLastD x ∈ v::vs := by
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp),Option.getD_some]
      exact List.getLast_mem _
    have ne : x ≠ (v::vs).getLastD x := fun e =>
      (List.nodup_cons.mp nd).1 (e.symm ▸ List.mem_append_left ys last)
    have size := far_bound hx hz pa pb nd fit sep away
    rw [List.length_cons,Nat.succ_add] at size
    rw [List.length_cons,Nat.succ_add,joint,if_neg (by simpa using ne),
      decide_eq_true (show lo ≤ vs.length + ys.length by omega),Bool.true_and,(fit _ (List.mem_append_left ys last)).2,decide_eq_true (show vs.length + ys.length + 1 ≤ 3 + popBytes 8 (clip cfg z (clip cfg ((v::vs).getLastD x) (clip cfg x f))) from size),Bool.true_and,Bool.true_and]
    apply hit (v:=v)
    · rw [Nat.testBit_and,head.2,Bool.true_and,neighbors_exact hx]; exact pa.1
    · simp only [neighbors_exact hz,away v (by simp),Bool.not_false,Bool.true_and,List.getLastD_cons]
      exact recOK

def possible (lo m x y z : Nat) :=
  joint lo l6 y z 24 x ((l6.all ^^^ m) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem path {k : Nat} {a : Fin (k+1) → Word 6} (oa : Ordered (@wordAdj 6) a) :
    InducedSuffix (pack (a 0)) ((q7Segment a 0 k).map pack) := by
  apply packed_suffix
  simpa [getW] using ordered_segment oa k 0 (by omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exclude {lo m x y z : Nat} (cert : possible lo m x y z = false) :
    LightExcluded lo 24 m x y z := by
  intro k hk mk small a b oa ob hx hy hz ha hb apart
  subst x y z
  let f := (cfg.all ^^^ m) ||| oneBit (pack (a (Fin.last k)))
  let xs := (q7Segment a 0 k).map pack
  let ys := (q7Segment b 0 (24-k)).map pack
  have free (u : Nat) (hu : u < 64) (h : m.testBit u = false) : f.testBit u = true := by
    have all : cfg.all.testBit u = true := by
      change ((2^64)-1).testBit u = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hu
    simp [f,Nat.testBit_or,Nat.testBit_xor,all,h]
  have fit : Fits f (xs ++ ys) := by
    intro v hv
    rcases List.mem_append.mp hv with l|r
    · obtain ⟨i,hi,rfl⟩ := numeric_member a l
      refine ⟨pack_lt _,?_⟩
      by_cases last : i.val=k
      · rw [show i=Fin.last k from Fin.ext last]
        simp [f,Nat.testBit_or,oneBitTest]
      exact free _ (pack_lt _) (ha i (by omega) last)
    · obtain ⟨i,hi,rfl⟩ := numeric_member b r
      exact ⟨pack_lt _,free _ (pack_lt _) (hb i (by omega))⟩
  have getA : ∀ u ∈ pack (a 0)::xs, ∃ i, u=pack (a i) := fun _ h => occ_mem a h
  have nd : (pack (a 0)::(xs ++ ys)).Nodup := by
    change ((pack (a 0)::xs) ++ ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨?_,numeric_segment_nodup oa k 0 (by omega)⟩,
      numeric_segment_nodup ob _ 0 (by omega),?_⟩
    · intro h
      obtain ⟨i,hi,eq⟩ := numeric_member a h
      have := congrArg Fin.val (oa.1 (pack_injective eq))
      simp at this; omega
    · intro u hu v hv eq
      obtain ⟨i,rfl⟩ := getA _ hu
      obtain ⟨j,_,rfl⟩ := numeric_member b hv
      exact (apart i j).1 (pack_injective eq)
  have sep : ∀ u ∈ pack (a 0)::xs, ∀ v ∈ ys, singleFlip 6 u v=false := by
    intro u hu v hv
    obtain ⟨i,rfl⟩ := getA _ hu
    obtain ⟨j,_,rfl⟩ := numeric_member b hv
    exact Bool.eq_false_iff.mpr (fun e => (apart i j).2 ((packAdj _ _).mp e))
  have away : ∀ u ∈ xs, singleFlip 6 (pack (b 0)) u=false := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := numeric_member a hu
    exact Bool.eq_false_iff.mpr (fun e => (apart i 0).2 (wordAdj_sym 6 ((packAdj _ _).mp e)))
  have last : (q7Segment a 0 k).getLastD (a 0) = a (Fin.last k) := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem
      (by simp [q7Segment]; omega)]
    simp only [Option.getD_some,q7Segment,List.getElem_ofFn,getW]
    rw [dif_pos (by simp; omega)]
    congr 1
    apply Fin.ext
    simp; omega
  have ok := joint_sound (pack_lt _) (pack_lt _) (path oa) (path ob) nd fit sep away (show lo ≤ ys.length by simp [ys,q7Segment]; omega)
  rw [List.getLastD_map,last,show (q7Segment a 0 k |>.map pack).length +
      (q7Segment b 0 (24-k) |>.map pack).length = 24 by simp [q7Segment]; omega] at ok
  unfold f cfg at ok
  rw [configure6_exact] at ok
  exact Bool.false_ne_true (cert.symm.trans ok)
open SnakePairParity
def parityRoom (lo m x y z : Nat) : Bool :=
  (if lo = 12 then [12] else if lo = 0 then [2,3,24] else [2,3]).any fun k =>
    (color y == (if k%2=0 then color x else !color x)) && splitFits m x y z k (24-k)

theorem sameRoom {k j m x y z : Nat} (hk : k ≤ 24) (hj : j ≤ 24)
    (p : k%2 = j%2) (e : k = 24 ↔ j = 24) (f : splitFits m x y z k (24-k) = true) :
    splitFits m x y z j (24-j) = true := by
  apply List.all_eq_true.mpr
  intro u hu
  have g := of_decide_eq_true (List.all_eq_true.mp f u hu)
  apply decide_eq_true
  simp only [colorCapacity, colorNeed] at g ⊢
  split_ifs at * <;> omega

theorem roomSound {lo m x y z : Nat} (fit : FitsRoot lo 24 m x y z) :
    parityRoom lo m x y z = true := by
  obtain ⟨k,h,mk,loK,c,f⟩ := fit
  let j := if lo = 12 then 12 else if k=24 then 24 else if k%2=0 then 2 else 3
  have p : k%2 = j%2 := by unfold j; split_ifs <;> omega
  have e : k=24 ↔ j=24 := by unfold j; split_ifs <;> omega
  have hj : j ≤ 24 := by unfold j; split_ifs <;> omega
  refine List.any_eq_true.mpr ⟨j,?_,Bool.and_eq_true_iff.mpr ⟨?_,sameRoom h hj p e f⟩⟩
  · unfold j; split_ifs <;> simp <;> omega
  · rw [← p]; exact beq_iff_eq.mpr c
def accepted (lo m d : Nat) := cutOK m d && (live m d).all
  (fun (_,x,y,z) => !parityRoom lo m x y z || !possible lo m x y z)

theorem applyCheck {lo m d x y z s : Nat} (cert : accepted lo m d = true)
    (bound : lo ≤ s) (mark : Marked 24 s m x y z) : LightExcluded s 24 m x y z := by
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  have h : (!parityRoom lo m x y z || !possible lo m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark ok)
  have small : LightExcluded lo 24 m x y z := by
    by_cases fit : FitsRoot lo 24 m x y z
    · rw [roomSound fit,Bool.not_true,Bool.false_or] at h
      exact exclude (by simpa using h : possible lo m x y z = false)
    · exact light_of_impossible fit
  intro k hk mk hr
  exact small k hk mk (Nat.le_trans bound hr)
end C24Far.Light
#print axioms C24Far.Light.applyCheck
