import TwoForest
import PairUnfoldedRight

namespace SnakeForestSearch
open SnakePairProgram SnakePairCounts SnakePairParity SnakePairTail SnakePairSecond
  SnakePairPrunedFirst SnakePairFirst SnakeCut SnakeOneCrossing LeftToSolvePilot

def excludeSite (c : Config) (x available : Nat) : Nat :=
  available &&& (c.all ^^^ (c.adj[x]! ||| oneBit x))

theorem excludeSite_preserves {x v mask : Nat} (hx : x<64) (hv : v<64)
    (prev : mask.testBit v = true) (notSame : v≠x) (apart : singleFlip 6 x v = false) :
    (excludeSite cfg x mask).testBit v = true := by
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  have noBit : (oneBit x).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (Ne.symm notSame)
  simp only [excludeSite,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    prev,inside,noBit,neighbors_exact hx,apart]
  decide

def extraBudget (c : Config) (r available : Nat) : Bool :=
  (r+1)/2 ≤ popBytes c.bytes (available &&& c.even) &&
    (r+1)/2 ≤ popBytes c.bytes (available &&& c.odd) &&
      ((r+2)/2 ≤ popBytes c.bytes (available &&& c.even) ||
       (r+2)/2 ≤ popBytes c.bytes (available &&& c.odd))

theorem extraBudget_sound {r x available : Nat} {ys : List Nat}
    (hlen : ys.length=r) (alt : Alternates (color x) (ys.map color))
    (nd : (x::ys).Nodup) (good : ∀ v ∈ x::ys, v<64 ∧ available.testBit v=true) :
    extraBudget cfg r available = true := by
  have alt' : Alternates (!(color x)) ((x::ys).map color) := by
    change (color x = !(!(color x))) ∧ Alternates (color x) (ys.map color)
    exact ⟨by simp,alt⟩
  obtain ⟨hbig,hsmall⟩ := colorBudget (!(color x)) ((x::ys).map color) alt'
  simp only [List.length_map,List.length_cons,hlen,Bool.not_not] at hbig hsmall
  have lb := fits_color (x::ys) available (color x) nd good
  have ls := fits_color (x::ys) available (!(color x)) nd good
  rw [hbig] at lb
  rw [hsmall] at ls
  have bytes : cfg.bytes=8 := rfl
  have sub : (r+1)/2 ≤ (r+1+1)/2 := by omega
  simp only [extraBudget,bytes,popBytes_exact, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq]
  cases h : color x with
  | false =>
    rw [h] at lb ls
    change (r+1+1)/2 ≤ countBits (available &&& cfg.even) 64 at lb
    change (r+1)/2 ≤ countBits (available &&& cfg.odd) 64 at ls
    exact ⟨⟨Nat.le_trans sub lb,ls⟩,Or.inl lb⟩
  | true =>
    rw [h] at lb ls
    change (r+1+1)/2 ≤ countBits (available &&& cfg.odd) 64 at lb
    change (r+1)/2 ≤ countBits (available &&& cfg.even) 64 at ls
    exact ⟨⟨ls,Nat.le_trans sub lb⟩,Or.inr lb⟩

def forestFailed (c : Config) (rightLen : Nat) : Nat → State → Nat → Bool
  | 0,_,available =>
    !extraBudget c rightLen available ||
    !(List.range (2^c.dim)).any (fun root =>
      available.testBit root &&
      SnakePairFastSecond.safeSecondOn c rightLen root (available &&& (c.all ^^^ oneBit root)))
  | k+1,s,available =>
    if extraBudget c rightLen available && stay c (k+1) s then
      (next c s).all (fun t =>
        forestFailed c rightLen k t (excludeSite c t.x available))
    else true

structure OtherPath (r : Nat) where
  root : Nat
  suffix : List Nat
  length : suffix.length=r
  induced : InducedSuffix root suffix
  nodup : (root::suffix).Nodup

def Fits {r : Nat} (p : OtherPath r) (available : Nat) : Prop :=
  ∀ v ∈ p.root::p.suffix, v<64 ∧ available.testBit v=true

theorem available_can_host {r available : Nat} (p : OtherPath r) (fits : Fits p available) :
    extraBudget cfg r available=true ∧
    (List.range 64).any (fun root => available.testBit root &&
      SnakePairFastSecond.safeSecondOn cfg r root (available &&& (cfg.all ^^^ oneBit root))) = true := by
  have start := fits p.root (by simp)
  have alt := induced_alternates p.induced start.1 (fun v h => (fits v (by simp [h])).1)
  refine ⟨extraBudget_sound p.length alt p.nodup fits,List.any_eq_true.mpr ⟨p.root,List.mem_range.mpr start.1,?_⟩⟩
  simp only [start.2,Bool.true_and,SnakePairFastSecond.on_cfg,←p.length]
  apply safeSecond_accepts_induced start.1 p.induced (List.nodup_cons.mp p.nodup).2
  intro v h
  have original := fits v (by simp [h])
  have new : (oneBit p.root).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (fun e => (List.nodup_cons.mp p.nodup).1 (e ▸ h))
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true original.1
  exact ⟨original.1,by simp [Nat.testBit_and,Nat.testBit_xor,original.2,inside,new]⟩

theorem rejects_no_separated_trace {x free selected used r available : Nat} {xs : List Nat}
    (path : Tail x free xs) (normal : NormalTail used x xs)
    (other : OtherPath r) (fit : Fits other available)
    (future_separation : ∀ u ∈ xs, ∀ v ∈ other.root::other.suffix,
      v≠u ∧ singleFlip 6 u v=false) :
    forestFailed cfg r xs.length ⟨x,free,selected,used⟩ available=false := by
  induction normal generalizing free selected available with
  | nil =>
    obtain ⟨budget,otherOK⟩ := available_can_host other fit
    have n : 2^cfg.dim=64 := rfl
    simp [forestFailed,budget,otherOK,n]
  | @cons used x y ys i dim canonical flip nrm ih =>
    cases path with
    | @cons _ _ _ _ j jdim hb mv good rest =>
      have allowed := stays (Tail.cons j jdim hb mv good rest) good (sel := selected) (used := used)
      simp only [List.length_cons] at allowed
      have budget := (available_can_host other fit).1
      simp only [List.length_cons,forestFailed,allowed,budget,Bool.and_self,if_true]
      apply Bool.eq_false_iff.mpr
      intro checked
      let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
      have nextT : t ∈ next cfg ⟨x,free,selected,used⟩ := by
        apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        have freeY := (good.2.1 y (by simp)).2
        simp [flip.symm,freeY,trim,t]
      have ex := List.all_eq_true.mp checked t nextT
      have newFit : Fits other (excludeSite cfg y available) := by
        intro v hv
        have old := fit v hv
        have apart := future_separation y (by simp) v hv
        have bound := (good.2.1 y (by simp)).1
        exact ⟨old.1,excludeSite_preserves bound old.1 old.2 apart.1 apart.2⟩
      have kept := ih rest (selected:=selected ||| oneBit y) newFit
        (fun u hu v hv => future_separation u (by simp [hu]) v hv)
      change forestFailed cfg r ys.length t (excludeSite cfg y available) = true at ex
      rw [kept] at ex
      cases ex

#print axioms extraBudget_sound
#print axioms rejects_no_separated_trace
end SnakeForestSearch
