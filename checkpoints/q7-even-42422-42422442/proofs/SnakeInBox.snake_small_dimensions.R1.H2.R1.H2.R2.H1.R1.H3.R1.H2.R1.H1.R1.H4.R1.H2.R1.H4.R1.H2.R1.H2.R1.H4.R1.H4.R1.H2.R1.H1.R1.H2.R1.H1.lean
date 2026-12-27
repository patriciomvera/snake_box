import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit001247

def adjacent (p x : Nat) : Bool :=
  [1,2,4,8,16,32].contains (p ^^^ x)

def shared : List Nat := [4,8,16,44,52,56]

private def hit (b : Bool) : Nat := if b then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem column (x : Nat) (hx : x < 64) :
    hit (adjacent 0 x) + hit (adjacent 36 x) +
    hit (adjacent 40 x) + hit (adjacent 48 x) ≤
    1 + 3 * hit ([32].contains x) + hit (shared.contains x) := by
  exact (show ∀ y : Fin 64,
    hit (adjacent 0 y.val) + hit (adjacent 36 y.val) +
    hit (adjacent 40 y.val) + hit (adjacent 48 y.val) ≤
    1 + 3 * hit ([32].contains y.val) + hit (shared.contains y.val)
    from by decide) ⟨x,hx⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem incidence (h : List Nat) (range : ∀ x ∈ h, x < 64) :
    h.countP (adjacent 0) + h.countP (adjacent 36) +
    h.countP (adjacent 40) + h.countP (adjacent 48) ≤
    h.length + 3 * h.countP [32].contains + h.countP shared.contains := by
  induction h with
  | nil => simp
  | cons x xs ih =>
    have a := column x (range x (by simp))
    have b := ih (fun y hy => range y (by simp [hy]))
    unfold hit at a
    simp only [List.countP_cons, List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem cap (h s : List Nat) (nd : h.Nodup) :
    h.countP s.contains ≤ s.length := by
  rw [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (nd.sublist (List.filter_sublist))
  intro x hx
  simpa using (List.mem_filter.mp hx).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forced (h : List Nat) (nd : h.Nodup) (range : ∀ x ∈ h, x < 64)
    (eight : h.length = 8)
    (demand : ∀ p ∈ [0,36,40,48], 4 ≤ h.countP (adjacent p)) :
    32 ∈ h ∧ 5 ≤ h.countP shared.contains := by
  have a := incidence h range
  have b : h.countP [32].contains ≤ 1 := cap h [32] nd
  have c : h.countP shared.contains ≤ 6 := cap h shared nd
  have d := demand 0 (by decide)
  have e := demand 36 (by decide)
  have f := demand 40 (by decide)
  have g := demand 48 (by decide)
  refine ⟨?_, by omega⟩
  have pos : 0 < h.countP [32].contains := by omega
  rw [List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨hm, he⟩ := List.mem_filter.mp hx
  simp at he
  exact he ▸ hm

end Q7.Orbit001247
namespace Q7.Orbit001247

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

def odds := (List.range 64).filter odd6
def holes (w : List Nat) := odds.filter fun x => !w.contains x

-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (nd : w.Nodup) (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,36,40,48], w.countP (adjacent p) ≤ 2) :
    (holes w).length = 8 ∧
    (∀ p ∈ [0,36,40,48], 4 ≤ (holes w).countP (adjacent p)) ∧
    32 ∈ holes w ∧ 5 ≤ (holes w).countP shared.contains := by
  have no : odds.Nodup := List.nodup_range.sublist List.filter_sublist
  have eq : (odds.filter w.contains).length = w.countP odd6 := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [odds,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [odds,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have eight : (holes w).length = 8 := by
    have part := partition odds w (fun _ => true)
    have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by induction l <;> simp_all only [List.filter_cons, ↓reduceIte, List.filter_nil]
    simp only [List.countP_eq_length_filter, trivialFilter] at part
    have total : odds.length = 32 := by decide
    have bal := balance w bounds pairs
    unfold holes
    omega
  have demand : ∀ p ∈ [0,36,40,48], 4 ≤ (holes w).countP (adjacent p) := by
    intro p hp
    have six : odds.countP (adjacent p) = 6 := by
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    have sub := subsetCount odds w (adjacent p) no
    have d := degree p hp
    have part := partition odds w (adjacent p)
    unfold holes
    omega
  refine ⟨eight,demand,forced _ (no.sublist List.filter_sublist) ?_ eight demand⟩
  intro x hx
  exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1

end Q7.Orbit001247
namespace Q7.Orbit001247
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit001247
namespace Cert001247
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,Nat.testBit_two_pow,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,Nat.testBit_two_pow,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert001247
namespace Cert001247
open Q7.Orbit001247
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,36,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance
def outer (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x ∈ odds ∧ x ≠ 32 ∧ x ∉ shared
instance (xs) : Decidable (outer xs) := by unfold outer; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  missing : ∀ s, s < 2 → f (slot 32 s) ≠ true
  share : ∀ x y, x ∈ shared → y ∈ shared → x ≠ y → present f x → present f y → False
  triple : ∀ xs, outer xs → xs.length = 3 → ∃ x ∈ xs, present f x
  pair : ∀ xs, outer xs → xs.length = 2 → ∃ x ∈ xs ++ shared, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missC (s : Nat) (h : s<2) : Valid f (neg (slot 32 s)) := negOk (m.missing s h)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem shareC (x s y t : Nat) (h : x ∈ shared ∧ y ∈ shared ∧ x ≠ y ∧ s<2 ∧ t<2) :
    Valid f (neg (slot x s) ||| neg (slot y t)) := by
  by_cases a : f (slot x s)
  · apply right; apply negOk; intro b
    apply m.share x y h.1 h.2.1 h.2.2.1
    · rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> simp [present,a]
    · rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp [present,b]
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem outerC (xs : List Nat) (h : outer xs ∧ (xs.length=2 ∨ xs.length=3)) :
    Valid f (lits both (if xs.length=2 then xs ++ shared else xs)) := by
  suffices e : ∃ x ∈ (if xs.length=2 then xs ++ shared else xs), present f x by
    obtain ⟨x,hx,p⟩ := e
    apply anyOk hx
    exact p.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  split
  · exact m.pair xs h.1 (by omega)
  · exact m.triple xs h.1 (by omega)
end Model
end Cert001247
namespace Q7.Orbit001247
open Cert001247
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit001247
namespace Q7.Orbit001247
open Cert001247
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit001247
namespace Q7.Orbit001247
open Cert001247
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem oddBound {x : Nat} (hx : x ∈ odds) : x<64 :=
  List.mem_range.mp (List.mem_filter.mp hx).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem shOdd (x : Nat) (hx : x ∈ shared) : x ∈ odds :=
  (show shared ⊆ odds from by decide) hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem appendND {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup)
    (dif : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨nx,ny,?_⟩
  intro x hx y hy e
  exact dif x hx (e.symm ▸ hy)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (size : (holes (walk t p)).length = 8)
    (center : 32 ∈ holes (walk t p)) (many : 5 ≤ (holes (walk t p)).countP shared.contains) :
    Model (assign p) := by
  let H := holes (walk t p)
  let S := H.filter shared.contains
  have nd : H.Nodup :=
    (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  have ns : S.Nodup := nd.sublist List.filter_sublist
  have ms : ∀ x ∈ S, x ∈ H ∧ x ∈ shared := by
    intro x hx
    simpa [S] using hx
  have s5 : 5 ≤ S.length := by rw [List.countP_eq_length_filter] at many;exact many
  have no32 : 32 ∉ shared := by decide
  have sn : (32::S).Nodup := List.nodup_cons.mpr ⟨fun e => no32 (ms 32 e).2,ns⟩
  have hh : ∀ x ∈ odds, x ∈ H ↔ ¬present (assign p) x := by
    intro x hx
    rw [h.present_iff (oddBound hx)]
    simp [H,holes,hx]
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro s bs a
    apply (hh 32 (by decide)).mp center
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    · exact Or.inr a
  · intro x y hx hy ne px py
    have nx : x ∉ S := fun e => (hh x (shOdd x hx)).mp (ms x e).1 px
    have ny : y ∉ S := fun e => (hh y (shOdd y hy)).mp (ms y e).1 py
    have xy : (x::y::S).Nodup :=
      List.nodup_cons.mpr ⟨by simp [ne,nx],List.nodup_cons.mpr ⟨ny,ns⟩⟩
    have sub : (x::y::S) ⊆ shared := by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|u
      · exact hx
      · exact hy
      exact (ms _ u).2
    have b := xy.length_le_of_subset sub
    simp only [List.length_cons,show shared.length=6 by decide] at b
    omega
  · intro xs g len
    apply Classical.byContradiction
    intro no
    have d := appendND g.1 sn (by
      intro x hx
      have e := g.2 x hx
      intro bad
      exact (List.mem_cons.mp bad).elim e.2.1 (fun m => e.2.2 (ms _ m).2))
    have sub : xs ++ (32::S) ⊆ H := by
      intro z hz
      rcases List.mem_append.mp hz with u|u
      · exact (hh z (g.2 z u).1).mpr (fun pz => no ⟨z,u,pz⟩)
      rcases List.mem_cons.mp u with rfl|v
      · exact center
      exact (ms _ v).1
    have b := d.length_le_of_subset sub
    rw [List.length_append,List.length_cons] at b
    change H.length = 8 at size
    omega
  · intro xs g len
    apply Classical.byContradiction
    intro no
    have dis := appendND g.1 (show shared.Nodup by decide) (fun x hx => (g.2 x hx).2.2)
    have d : (32 :: (xs ++ shared)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,dis⟩
      intro m
      exact (List.mem_append.mp m).elim (fun u => (g.2 32 u).2.1 rfl) no32
    have sub : (32 :: (xs ++ shared)) ⊆ H := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact center
      have o : z ∈ odds := (List.mem_append.mp u).elim (fun q => (g.2 _ q).1) (shOdd z)
      exact (hh z o).mpr (fun pr => no ⟨z,u,pr⟩)
    have b := d.length_le_of_subset sub
    rw [List.length_cons,List.length_append,show shared.length=6 by decide] at b
    change H.length = 8 at size
    omega
end Q7.Orbit001247
namespace Q7.Orbit001247
open Cert001247
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,36,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧
    (holes w).length = 8 ∧
    (∀ x ∈ [0,36,40,48], 4 ≤ (holes w).countP (adjacent x)) ∧
    32 ∈ holes w ∧ 5 ≤ (holes w).countP shared.contains := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit001247
open Q7.Orbit001247 Cert001247



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s44297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (lf 123705863954589) (lf 103916399599773) (lf 1843297)) (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (lf 89464347826477860678565896) (lf 141300197695665) (lf 131957033337000)) (node (node (lf 7674638256168252850316) (lf 864785693166534700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 44535388905489) (lf 140204444672183)) (node (lf 7969822186296669536392) (lf 66524816023607) (lf 9076798002144061472918) (lf 70926889590881))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 35738356244527) (lf 9445746397716005126304)) (node (node (lf 7379454317793767399558) (lf 3408241) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 33538393350181) (lf 55530505150469) (lf 70926084202545)) (node (node (lf 117108525703317) (lf 12483084346) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 712789) (lf 136905775456441)) (node (lf 6936696433977169445004) (lf 101717107974297) (lf 66526963769369) (lf 141304358904033))) (node (node (node (lf 2617434119) (lf 3350935) (lf 2617434119) (lf 2617434119)) (lf 99517145063557) (lf 106115691372719) (lf 7047274567)) (node (node (lf 85771571798148) (lf 3416479) (lf 85771571798148) (lf 85771571798148)) (lf 1433647) (lf 14362927238) (lf 1153054011328954544)) (node (node (lf 47832447000599) (lf 14362116182) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286613) (lf 14564368581) (lf 68727329366077)) (node (lf 122606352326799) (lf 136902151184537) (lf 9150593986187708924056) (lf 3424517))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 13745036271623) (lf 13745036271623)) (lf 56628540137479) (lf 96716463925156082222497824) (lf 66528037642341)) (node (node (lf 95668115988614) (lf 131951059927056) (lf 95668115988614) (lf 95668115988614)) (lf 26941189365777) (lf 8560262142083443769480) (lf 138555110105300)) (node (lf 963870386419851398) (lf 101717107957911) (lf 7986733143) (lf 140754603131070)) (node (lf 35736342749201) (lf 35738221977629) (lf 123160135106716) (lf 3440913)))) (node (node (node (node (lf 872488965) (lf 3375401) (lf 872488965) (lf 872488965)) (lf 106113677910161) (lf 106115557138589) (lf 106390194929471084095471648)) (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (lf 128104984289445) (lf 9445602264933595480224) (lf 62129722662957)) (node (node (lf 15944596496389) (lf 131952938975276) (lf 15944596496389) (lf 15944596496389)) (lf 97318524526737) (lf 62128917192777) (lf 139654621749430)) (node (lf 32437673631771) (lf 35737953542185) (lf 53332287348761) (lf 70926889394241))) (node (node (node (lf 13221601413) (lf 3506479) (lf 13221601413) (lf 13221601413)) (lf 24741763391493) (lf 69823350956087) (lf 7315726437)) (node (node (lf 24740152582149) (lf 3506545) (lf 24740152582149) (lf 24740152582149)) (lf 59927477723173) (lf 14228717765) (lf 111225344864161882050265136)) (node (node (lf 99516339626117) (lf 12885737536) (lf 99516339626117) (lf 99516339626117)) (lf 132503030800529) (lf 6241853525) (lf 9445854497302812360920)) (node (lf 8117414157133615890572) (lf 136902151184567) (lf 123709622509721) (lf 141304224751841))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (lf 98967322140804) (lf 140200686117039) (lf 7449927719)) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (lf 91277957880799342247591950) (lf 99135754491495030974873608) (lf 68727597867061)) (node (node (lf 47832446984199) (lf 15033221216) (lf 47832446984199) (lf 47832446984199)) (lf 103915996881045) (lf 16443482325) (lf 114852675792889672121417788)) (node (lf 105014032031887) (lf 105015911276699) (lf 53332555767837) (lf 3490053))) (node (node (node (lf 40133852209159) (lf 3539277) (lf 40133852209159) (lf 40133852209159)) (lf 100617059360903) (lf 96718788228421268019740704) (lf 66527500738601)) (node (node (lf 82209907356971112272592904) (lf 100066027552796) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62125695688745) (lf 7315529805) (lf 2023543)) (node (lf 31338296188949) (lf 135801968418967) (lf 7986667543) (lf 2105473)) (node (lf 35736342732825) (lf 68723839311901) (lf 69825498701911) (lf 3375385)))) (node (node (node (node (lf 1409392645) (lf 3506473) (lf 1409392645) (lf 1409392645)) (lf 106113677893785) (lf 139101174472861) (lf 141302345474257)) (node (node (lf 110510650499205) (lf 3457381) (lf 110510650499205) (lf 110510650499205)) (lf 6789194545579406164104) (lf 46734412161093) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 131953073193006) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 132506252353737) (lf 70926621122617)) (node (lf 12483543195) (lf 66524279119913) (lf 53332287332425) (lf 70926084087873))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 34638576148511) (lf 7852630117)) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (lf 90673421238057828838834188) (lf 56630687899719) (lf 141303419314385)) (node (node (lf 810733705035423876) (lf 131954818023496) (lf 810733705035423876) (lf 810733705035423876)) (lf 1466419) (lf 6241820741) (lf 9445854497302006923448)) (node (lf 52228882915351) (lf 106115288703145) (lf 123709622493385) (lf 141304224555201))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (lf 25841275035655) (lf 140200551866527) (lf 108203214782563847118569510)) (node (node (lf 25840603750407) (lf 8859189252) (lf 25840603750407) (lf 25840603750407)) (lf 104465417232550) (lf 128107132035271) (lf 68727329300565)) (node (node (lf 100615582834823) (lf 16643981412) (lf 100615582834823) (lf 100615582834823)) (lf 9002839869819446395028) (lf 16443416725) (lf 140754468896988)) (node (lf 8191210140627843072142) (lf 104466155454618) (lf 51132995575837) (lf 3358983))) (node (node (node (lf 40133315338245) (lf 3490133) (lf 40133315338245) (lf 40133315338245)) (lf 1384489) (lf 106115691389105) (lf 62129453998121)) (node (node (lf 82209907429036952849055752) (lf 138548935098396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605737) (lf 5167947789) (lf 66528440279127)) (node (lf 84628054144109948558278664) (lf 9076653869361651826838) (lf 16577667287) (lf 70927023841345)) (node (lf 53330676293661) (lf 68723570745373) (lf 140202833862871) (lf 3490073)))) (node (node (node (node (lf 4630683653) (lf 3440941) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 139100905906333) (lf 141302345375905)) (node (node (lf 92919001391241) (lf 3457383) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 46734143692805) (lf 62129856897071)) (node (node (lf 46732801187861) (lf 102266795671606) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 131956429430984) (lf 113643491687329514818043960)) (node (lf 85837127663781805736230924) (lf 66524816023577) (lf 48933972287513) (lf 141304359002305))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (lf 55528894275589) (lf 69823216607263) (lf 6778560549)) (node (node (lf 86321394720901) (lf 3539321) (lf 86321394720901) (lf 86321394720901)) (lf 96768634421388) (lf 118210990497927) (lf 140753663492304)) (node (node (lf 30238650343447) (lf 6845923404) (lf 30238650343447) (lf 30238650343447)) (lf 12483723443) (lf 5704818709) (lf 2072701)) (node (lf 86441664369572614550765582) (lf 136901614280873) (lf 119311307448473) (lf 141303419248833))) (node (node (node (lf 13355901063) (lf 3424585) (lf 13355901063) (lf 13355901063)) (lf 56627600613383) (lf 140200551768223) (lf 62129454243881)) (node (node (lf 96217938911367) (lf 131950388838406) (lf 96217938911367) (lf 96217938911367)) (lf 104465350049934) (lf 8560262142083443769540) (lf 139104933028053)) (node (node (lf 118208171532423) (lf 16643981414) (lf 118208171532423) (lf 118208171532423)) (lf 93696104730989123407855654) (lf 5973401671) (lf 1153060609204125884)) (node (lf 53328528793629) (lf 35738222026781) (lf 123709890928797) (lf 3490055))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582308) (lf 106115557171377) (lf 132506789159081)) (node (node (lf 114909770817673) (lf 11275108392) (lf 114909770817673) (lf 114909770817673)) (lf 62126769446957) (lf 100344827939109294114897932) (lf 69826975162423)) (node (lf 84628054252200188107194376) (lf 31339772813337) (lf 14967038103) (lf 70927023743073)) (node (lf 53330676293649) (lf 139101174472891) (lf 139653010940118) (lf 3440925))))) (node (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (lf 88521357598865) (lf 139100906021037) (lf 106390194929471084095537232)) (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (lf 128104447402149) (lf 141300197630113) (lf 136355079848104)) (node (node (lf 7674638256168252850312) (lf 117659287601196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446929) (lf 62128917192781) (lf 136905775308983)) (node (lf 7969822190145161576584) (lf 31339772715033) (lf 1777753) (lf 70926889590849))) (node (node (node (lf 13221568645) (lf 3408175) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 35738356244511) (lf 9445746397715736690848)) (node (node (lf 7379454317793767399556) (lf 3441009) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 26941055082509) (lf 55531042021381) (lf 70926084153425)) (node (node (lf 99516071190661) (lf 131953878499386) (lf 99516071190661) (lf 99516071190661)) (lf 132503030833297) (lf 1761493) (lf 136905641238713)) (node (lf 8117288054694580748428) (lf 136901614297269) (lf 66526426767385) (lf 141304358904001))) (node (node (node (lf 4764917767) (lf 3375425) (lf 4764917767) (lf 4764917767)) (lf 99517413499013) (lf 106115691372703) (lf 7047274535)) (node (node (lf 94567664820356) (lf 3441021) (lf 94567664820356) (lf 94567664820356)) (lf 61027123585067) (lf 1646665) (lf 2007157)) (node (node (lf 30238650327047) (lf 14362132566) (lf 30238650327047) (lf 30238650327047)) (lf 93089501971846011145191444) (lf 16443449557) (lf 68727329235005)) (node (lf 87421577519247) (lf 136901614182553) (lf 1810525) (lf 3449251))) (node (node (node (lf 22541129293831) (lf 3440973) (lf 22541129293831) (lf 22541129293831)) (lf 100617059377319) (lf 96718788228421268288241712) (lf 62129454227529)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 62125695688749) (lf 8560262142083443753096) (lf 138555110105268)) (node (lf 1253401) (lf 105015777091735) (lf 6376054807) (lf 140754602934462)) (node (lf 53328528793617) (lf 68723839311925) (lf 138553499295900) (lf 3457297)))) (node (node (node (node (lf 1409359877) (lf 3408169) (lf 1409359877) (lf 1409359877)) (lf 123705863954577) (lf 139101174472885) (lf 106390194929471083827036192)) (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (lf 128105521160357) (lf 9445602264933327044768) (lf 68727060930637)) (node (node (lf 29139004497941) (lf 864786792678162478) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 53331750363153) (lf 136356019486902)) (node (lf 102815008792731) (lf 35737953542169) (lf 66526426882121) (lf 70926621089889))) (node (node (node (lf 11074183301) (lf 3522863) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 35738356146207) (lf 7852597349)) (node (node (lf 42332338626565) (lf 3539313) (lf 42332338626565) (lf 42332338626565)) (lf 90673421238059478307651620) (lf 13423386756) (lf 111225898279995991998988336)) (node (node (lf 117108525670533) (lf 117661166649416) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 5973385285) (lf 9445854497302812360888)) (node (lf 1302559) (lf 101717107875993) (lf 136903762043081) (lf 141304224751809))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (lf 98967590576260) (lf 140200686117023) (lf 7986798663)) (node (node (lf 17043571204103) (lf 3359103) (lf 17043571204103) (lf 17043571204103)) (lf 91277957943850287122137102) (lf 99135754527523827993837576) (lf 66528306045013)) (node (node (lf 87421443301511) (lf 131956428636256) (lf 87421443301511) (lf 87421443301511)) (lf 6936804533563976614036) (lf 14832803989) (lf 114852675792886373586534460)) (node (lf 105014031999119) (lf 104466222637234) (lf 68725987057741) (lf 3514795))) (node (node (node (lf 40134925950983) (lf 3391829) (lf 40134925950983) (lf 40134925950983)) (lf 95668787273862) (lf 96718788228420168508112928) (lf 57731139051561)) (node (node (lf 82209907429028706310520840) (lf 10469802012) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416622097) (lf 5436448781) (lf 69827109511271)) (node (lf 31338296188937) (lf 7010591510958326464662) (lf 103367511432038939215052822) (lf 70927023841401)) (node (lf 53328528777241) (lf 33538661785629) (lf 53332690001951) (lf 3408153)))) (node (node (node (node (lf 2483134469) (lf 3522857) (lf 2483134469) (lf 2483134469)) (lf 123705863938201) (lf 103915996946589) (lf 123709890896033)) (node (node (lf 92919001325701) (lf 3506533) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 55530505183301) (lf 59930162339885)) (node (node (lf 46732801155093) (lf 12080414772) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783057) (lf 123709085524113) (lf 113643749955258445950943320)) (node (lf 51131384569877) (lf 66524279119897) (lf 66526963769429) (lf 141304359002361))) (node (node (node (lf 1006706695) (lf 3506485) (lf 1006706695) (lf 1006706695)) (lf 29140078338053) (lf 69823216705591) (lf 7315693605)) (node (node (lf 42333143932933) (lf 3449251) (lf 42333143932933) (lf 42333143932933)) (lf 90673421238059478307602444) (lf 47833655336967) (lf 141303419314353)) (node (node (lf 954862087519248516) (lf 14362001484) (lf 954862087519248516) (lf 954862087519248516)) (lf 32439284441139) (lf 7852499029) (lf 9445854496202495295672)) (node (lf 52228882915343) (lf 106115288703129) (lf 136904298930389) (lf 141303956250849))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (lf 56628003282983) (lf 105015642808479) (lf 1908841)) (node (node (lf 87420906365063) (lf 8859205636) (lf 87420906365063) (lf 87420906365063)) (lf 96768768655502) (lf 128107132035269) (lf 68727329300533)) (node (node (lf 118207768879239) (lf 16912449636) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424645268) (lf 9003002018649834291348) (lf 140754468896956)) (node (lf 1318945) (lf 1548349) (lf 68725718556701) (lf 3383707))) (node (node (node (lf 22541666164741) (lf 3539285) (lf 22541666164741) (lf 22541666164741)) (lf 31339370061861) (lf 141300197744825) (lf 66527500509225)) (node (node (lf 114909770817679) (lf 10604019742) (lf 114909770817679) (lf 114909770817679)) (lf 26941055115281) (lf 7315628109) (lf 66528440279095)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 14564384919) (lf 70927023808625)) (node (lf 35736342700049) (lf 106115557187765) (lf 123710025162911) (lf 3522841)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3457325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677861009) (lf 9298010295745849426076) (lf 9445746397716005191888)) (node (node (lf 110511187435657) (lf 3506535) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 55530236715013) (lf 69826572574767)) (node (node (lf 46732801122309) (lf 12214632502) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 123159329702032) (lf 113643749955258445145505848)) (node (lf 121506840682645) (lf 66524279021593) (lf 66526426865689) (lf 141304358969585))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1543626759) (lf 1543626759)) (lf 10773348927599102173188) (lf 106115691405487) (lf 107598678076773038304034852)) (node (node (lf 95117487743109) (lf 3162491) (lf 95117487743109) (lf 95117487743109)) (lf 103365905588364) (lf 14362935495) (lf 140753663492272)) (node (node (lf 47830836387863) (lf 14227898452) (lf 47830836387863) (lf 47830836387863)) (lf 12483739827) (lf 7852433429) (lf 68727732084845)) (node (lf 88521357582479) (lf 136901614280857) (lf 136903762026649) (lf 9482770506747171569856))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (lf 30239724199943) (lf 1581121) (lf 66527500755017)) (node (node (lf 86871083442310) (lf 117657408552976) (lf 86871083442310) (lf 86871083442310)) (lf 1450033) (lf 7969930299079227113608) (lf 139104933028021)) (node (node (lf 118209782210711) (lf 16912449638) (lf 118209782210711) (lf 118209782210711)) (lf 93696104703966975552176150) (lf 7986683991) (lf 115457138711704186634747966)) (node (lf 18144022437905) (lf 33539064504349) (lf 139103322218653) (lf 3522823))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 40133852274697) (lf 40133852274697)) (lf 89464347790445215167578120) (lf 141300197728441) (lf 136904835670185)) (node (node (lf 114910844690577) (lf 11275124776) (lf 114910844690577) (lf 114910844690577)) (lf 62125695672337) (lf 1712209) (lf 69826975031351)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 16577650887) (lf 70927023743041)) (node (lf 88521357631641) (lf 103916399665325) (lf 123160269340830) (lf 3473693))))) (node (node (node (node (node (lf 1097860) (lf 3490079) (lf 1097860) (lf 1097860)) (lf 106113677910169) (lf 139100906021021) (lf 106389051217826615441096736)) (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (lf 128104984289447) (lf 7121298999747529801888) (lf 68727060930661)) (node (node (lf 7674638256168252833928) (lf 11543543852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 53331750395921) (lf 140204310192311)) (node (lf 7969822190145161560200) (lf 66524279136297) (lf 53332287348809) (lf 70926889525345))) (node (node (node (lf 10000375941) (lf 3440943) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 35738356211759) (lf 9445746396616225063072)) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (lf 33538393350157) (lf 11953940565910847266820) (lf 111225898279995991999184976)) (node (node (lf 117108257235077) (lf 138550948364346) (lf 117108257235077) (lf 117108257235077)) (lf 106114751733905) (lf 1753300) (lf 141303956185305)) (node (lf 8117414157133615939732) (lf 106115288719529) (lf 123709622509769) (lf 141304358772929))) (node (node (node (lf 4765048839) (lf 3408193) (lf 4765048839) (lf 4765048839)) (lf 98967590600869) (lf 140200686117047) (lf 7986864231)) (node (node (lf 94568470151309) (lf 3473789) (lf 94568470151309) (lf 94568470151309)) (lf 91276186993368266130636814) (lf 99135754527527676485877828) (lf 68727597867109)) (node (node (lf 47830836371463) (lf 131955757547606) (lf 47830836371463) (lf 47830836371463)) (lf 93091568025198314593222676) (lf 14564368533) (lf 114852675792889672658419804)) (node (lf 105014032031895) (lf 9150449853405433594024) (lf 53332555767885) (lf 3457285))) (node (node (node (lf 40133315338247) (lf 3457357) (lf 40133315338247) (lf 40133315338247)) (lf 96218610196615) (lf 96718788228421268288241696) (lf 62129454227497)) (node (node (lf 26940249612303) (lf 10201366552) (lf 26940249612303) (lf 26940249612303)) (lf 35737416622121) (lf 5436448837) (lf 136355885252788)) (node (lf 18143619768341) (lf 100617327796375) (lf 7986667591) (lf 1153061708849987774)) (node (lf 53330676293663) (lf 35738221912093) (lf 138553297895580) (lf 3490065)))) (node (node (node (node (lf 2483101701) (lf 3424553) (lf 2483101701) (lf 2483101701)) (lf 123708011454623) (lf 106115557073053) (lf 106390194929469984315408416)) (node (node (lf 84122371432581) (lf 3391845) (lf 84122371432581) (lf 84122371432581)) (lf 128105521225897) (lf 9445602263833815416992) (lf 62129722466349)) (node (node (lf 46731190542357) (lf 11677761582) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 62127843385361) (lf 139654554370230)) (node (lf 10604478619) (lf 66524816023605) (lf 48934106505241) (lf 70926621089857))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 69823350956079) (lf 7047258181)) (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (lf 90673421184014633310388236) (lf 14228693124) (lf 111225898279995991730552880)) (node (node (lf 117110136348821) (lf 13422592072) (lf 117110136348821) (lf 117110136348821)) (lf 8855234388183685070992) (lf 7852466261) (lf 9445854497302812229816)) (node (lf 52229017165847) (lf 136901614297257) (lf 119311441666201) (lf 141304224686305))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 105015911243935) (lf 7986798631)) (node (node (lf 25839664226311) (lf 3383707) (lf 25839664226311) (lf 25839664226311)) (lf 97318524477583) (lf 99135754527527676485877768) (lf 66528306044981)) (node (node (lf 100615985504407) (lf 835684) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759972) (lf 16443416773) (lf 141304224719069)) (node (lf 8191210140627843104918) (lf 104466222637210) (lf 53332555702301) (lf 3522821))) (node (node (node (lf 13745036271621) (lf 3424597) (lf 13745036271621) (lf 13745036271621)) (lf 100066833784966) (lf 106115691421881) (lf 66528037642313)) (node (node (lf 82209907429036952849072140) (lf 10469818396) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446959) (lf 6241755205) (lf 69827109511255)) (node (lf 48932092911641) (lf 9076653869361651925142) (lf 14967054551) (lf 70927023841393)) (node (lf 35736342732817) (lf 68723570810925) (lf 69825498701855) (lf 3424537)))) (node (node (node (node (lf 4630618117) (lf 3375405) (lf 4630618117) (lf 4630618117)) (lf 106113677893777) (lf 139100905971885) (lf 141302345474209)) (node (node (lf 110511187370117) (lf 3539301) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 42336097181701) (lf 68726792233005)) (node (node (lf 29139004465157) (lf 12080431156) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607919) (lf 132505178546321) (lf 113643749955258445950943288)) (node (lf 85837127537679366701088780) (lf 35737953443865) (lf 53332287332377) (lf 141304359002353))) (node (node (node (lf 1543577607) (lf 3522869) (lf 1543577607) (lf 1543577607)) (lf 55528894341157) (lf 69823216672815) (lf 7852564549)) (node (node (lf 42334217674757) (lf 3473785) (lf 42334217674757) (lf 42334217674757)) (lf 103915460010125) (lf 56629748359175) (lf 132506789224625)) (node (node (lf 1237015) (lf 819276) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 6241820693) (lf 69827377979451)) (node (lf 86441664234464075638292494) (lf 136902151184565) (lf 123709622493337) (lf 141303956250817))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (lf 30239321546759) (lf 140200551833775) (lf 66528037642343)) (node (node (lf 96216999387271) (lf 8993406982) (lf 96216999387271) (lf 96216999387271)) (lf 104465417232526) (lf 128107668971721) (lf 68727329169461)) (node (node (lf 118209782161559) (lf 17046683748) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 1761367) (lf 140754468700348)) (node (lf 18144022470673) (lf 35738222026805) (lf 68725718491165) (lf 3424519))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 40133852209157) (lf 40133852209157)) (lf 31339370061833) (lf 106115691323553) (lf 136905372803273)) (node (node (lf 114909770817677) (lf 10604036126) (lf 114909770817677) (lf 114909770817677)) (lf 62125695672361) (lf 6241755149) (lf 66528440148023)) (node (lf 84628054252196339615170568) (lf 35737953558581) (lf 14967038151) (lf 70927023808609)) (node (lf 53328528744465) (lf 106115557187757) (lf 140202833862815) (lf 3375389)))) (node (node (node (node (lf 9463472261) (lf 3506477) (lf 9463472261) (lf 9463472261)) (lf 123705863905425) (lf 1564735) (lf 8302034753247350751392)) (node (node (lf 110512261177481) (lf 3539303) (lf 110512261177481) (lf 110512261177481)) (lf 32438747504683) (lf 55531042086981) (lf 69826438291503)) (node (node (lf 86321931657349) (lf 12214648886) (lf 86321931657349) (lf 86321931657349)) (lf 132503030833321) (lf 131955422724240) (lf 113643749955257345633878072)) (node (lf 121506840682637) (lf 106115288719541) (lf 66526963769417) (lf 141304358969569))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (lf 99517413531813) (lf 106115691405471) (lf 7449944167)) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 103365704188044) (lf 117661167575174) (lf 132506722107568)) (node (node (lf 30238247673863) (lf 14227914836) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 102762974726248130400518164) (lf 70926889558125)) (node (lf 105014166282391) (lf 106115288604825) (lf 136904298930329) (lf 3391749))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 70922862567481) (lf 66527500754985)) (node (node (lf 95667176464518) (lf 9664495632) (lf 95667176464518) (lf 95667176464518)) (lf 26941189365801) (lf 8560226109437932765320) (lf 136905641074869)) (node (node (lf 118209782145159) (lf 17046683750) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730989123407757334) (lf 5973401623) (lf 115457138711701987074490430)) (node (lf 35736342749209) (lf 68723570860077) (lf 139103053717661) (lf 3375377))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 40134926016521) (lf 40134926016521)) (lf 89464347826474012186542088) (lf 106115557105825) (lf 136355549880520)) (node (node (lf 6493974569610265067656) (lf 783720899873718316) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 53331750395977) (lf 65427854778423)) (node (lf 7969714099905612644488) (lf 35737953558569) (lf 14430036119) (lf 70927023611969)) (node (lf 88521357631633) (lf 103916399665309) (lf 139653010940062) (lf 3490077))))) (node (node (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (lf 123705863954585) (lf 106115557138605) (lf 106390194929471084095537184)) (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (lf 128105521160359) (lf 9445602264933595545760) (lf 62129722662989)) (node (node (lf 1220629) (lf 11543560236) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 62127843418129) (lf 139654621749462)) (node (lf 1269787) (lf 66524279136281) (lf 66526963769431) (lf 70926889525313))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11074117765) (lf 11074117765)) (lf 29140078370853) (lf 35738356211743) (lf 843877)) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (lf 33538124849165) (lf 117111478853765) (lf 111225898279995991999184944)) (node (node (lf 117110136316053) (lf 12885721152) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 1744981) (lf 141303956185273)) (node (lf 8117414155484147122316) (lf 106115288719513) (lf 136904298930391) (lf 141304224751857))) (node (node (node (lf 79187223900077411688054791) (lf 3440961) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 94569275629700) (lf 106115691307167) (lf 7449927751)) (node (node (lf 94568470126724) (lf 3506557) (lf 94568470126724) (lf 94568470126724)) (lf 91277957943850287122169894) (lf 99135164195684672269221896) (lf 68727597867093)) (node (node (lf 47832447049751) (lf 15033204832) (lf 47832447049751) (lf 47832447049751)) (lf 99517816152213) (lf 14832804037) (lf 114852675792889672658288700)) (node (lf 122606218076311) (lf 67623924883483) (lf 68725987057749) (lf 3482023))) (node (node (node (lf 22541666164743) (lf 3490125) (lf 22541666164743) (lf 22541666164743)) (lf 100616656707719) (lf 96718788228421268288176160) (lf 66527500738633)) (node (node (lf 82208726765350394861289480) (lf 10201382936) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 26941189333009) (lf 6241787981) (lf 138554908508340)) (node (lf 31338296188951) (lf 135801968418983) (lf 5839052823) (lf 140204243140798)) (node (lf 18143888220177) (lf 68723839311917) (lf 1826911) (lf 3522833)))) (node (node (node (node (lf 4630585349) (lf 3457321) (lf 4630585349) (lf 4630585349)) (lf 88521223381137) (lf 139101174472877) (lf 123710025179345)) (node (node (lf 92918464454789) (lf 3424613) (lf 92918464454789) (lf 92918464454789)) (lf 128105521160329) (lf 1613893) (lf 68726792429645)) (node (node (lf 29138736029701) (lf 11677777966) (lf 29138736029701) (lf 29138736029701)) (lf 97318524493969) (lf 62128917192721) (lf 2039929)) (node (lf 12483526811) (lf 31339638497305) (lf 66526426882073) (lf 70926620958785))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 69823350956063) (lf 7047258149)) (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (lf 90673421238059478307651596) (lf 1630279) (lf 111225898279994892218925104)) (node (node (lf 117110136283269) (lf 13422608456) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827363070096) (lf 5973385237) (lf 9187586568371679461560)) (node (lf 52229017165839) (lf 136901614297241) (lf 136903762043033) (lf 141304224686273))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (lf 30239724216359) (lf 140200551866543) (lf 6912794663)) (node (node (lf 25840603766799) (lf 117656603246596) (lf 25840603766799) (lf 25840603766799)) (lf 105015105872015) (lf 99135754527527676485861384) (lf 66528305913909)) (node (node (lf 118208171548823) (lf 16107044964) (lf 118208171548823) (lf 118208171548823)) (lf 9002857885867424759956) (lf 14295802005) (lf 139104664395965)) (node (lf 8191210140627843104910) (lf 103366643826842) (lf 68725718556749) (lf 3547567))) (node (node (node (lf 22541129293829) (lf 3473749) (lf 22541129293829) (lf 22541129293829)) (lf 100067236438150) (lf 106115691421857) (lf 66528037642281)) (node (node (lf 82209907429036952849072136) (lf 131951865233436) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688721) (lf 7315497029) (lf 69827109511223)) (node (lf 84626873552489231146975240) (lf 9076626847213796245654) (lf 14564384967) (lf 70927023841377)) (node (lf 53328528777233) (lf 68723570810909) (lf 69825364418591) (lf 3473689)))) (node (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 139100905971869) (lf 123709622460577)) (node (node (lf 110512261111941) (lf 3359079) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 55531042054213) (lf 69826572574823)) (node (node (lf 46731190509573) (lf 131953475846196) (lf 46731190509573) (lf 46731190509573)) (lf 132503030849681) (lf 132506252353681) (lf 113643749955258445950812216)) (node (lf 85837127663781805736280076) (lf 66524816023593) (lf 66526426865737) (lf 141304359002337))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (lf 55528357404677) (lf 69823216672799) (lf 7852564517)) (node (node (lf 42334217805837) (lf 3506553) (lf 42334217805837) (lf 42334217805837)) (lf 103365905588388) (lf 56630687883271) (lf 141303419117745)) (node (node (lf 17044108140551) (lf 835660) (lf 17044108140551) (lf 17044108140551)) (lf 12215287987) (lf 7852433477) (lf 207816154374202)) (node (lf 86441664369572614550798358) (lf 101716973658265) (lf 136903762026697) (lf 141303956119745))) (node (node (node (lf 11208417415) (lf 3408201) (lf 11208417415) (lf 11208417415)) (lf 56628540153895) (lf 140200551833759) (lf 62129454243913)) (node (node (lf 96217938927759) (lf 8993423366) (lf 96217938927759) (lf 96217938927759)) (lf 855780697969049742) (lf 128107132035209) (lf 64328208916533)) (node (node (lf 100615985488007) (lf 16107044966) (lf 100615985488007) (lf 100615985488007)) (lf 93694038668630720082395158) (lf 6376071255) (lf 139104597278908)) (node (lf 35736342749213) (lf 35738222026797) (lf 139103322218709) (lf 3457287))) (node (node (node (lf 40134925950981) (lf 3408215) (lf 40134925950981) (lf 40134925950981)) (lf 89462576903014139050622984) (lf 141300197744817) (lf 136905372803241)) (node (node (lf 114910844559501) (lf 105564391079976) (lf 114910844559501) (lf 114910844559501)) (lf 35737416605713) (lf 7315496973) (lf 69826975162455)) (node (lf 84628054252200188107210760) (lf 31339772813353) (lf 16577716439) (lf 70927023808577)) (node (lf 53330676293657) (lf 106115557187741) (lf 140202699579551) (lf 3391773)))) (node (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 35738356244535) (lf 9445746397716005191840)) (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 46734412128261) (lf 1974385)) (node (node (lf 99516339658901) (lf 12483067962) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 131956429430928) (lf 141303956300009)) (node (lf 103914386137229) (lf 101717107974313) (lf 53332287234073) (lf 141304358969537))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (lf 95119098552453) (lf 140200686117051) (lf 7986815079)) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (lf 846773498580074636) (lf 13423403142) (lf 140753663295664)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 64324987412517) (lf 14832836821) (lf 70926889558109)) (node (lf 105014166282383) (lf 136902151184553) (lf 9150593986187843141784) (lf 3416479))) (node (node (node (lf 1122313) (lf 3539273) (lf 1122313) (lf 1122313)) (lf 56628003266567) (lf 70922862534689) (lf 57731273269289)) (node (node (lf 95668115996815) (lf 9664512016) (lf 95668115996815) (lf 95668115996815)) (lf 35737416622125) (lf 8560262138234951729288) (lf 139104664330421)) (node (lf 819742003801809030) (lf 93696104730988573316399126) (lf 6376054855) (lf 140754603131102)) (node (lf 53328528793625) (lf 35738221977645) (lf 138553499295956) (lf 3408145))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (lf 89464347826477860678582280) (lf 141300197728433) (lf 136355549880488)) (node (node (lf 7674566190327676371080) (lf 102266124582956) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 62127843418185) (lf 140204444672215)) (node (lf 7969822190145161576596) (lf 35737953558553) (lf 16577650839) (lf 70926889590897)) (node (lf 106113677910173) (lf 139100906021045) (lf 139652943757470) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p44297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22243f84b738d8a1c4a5b8c4cd0c5a131a080c101003a040a5b7c6c50e952db600d89b90fd52dae27c8b439686215a5b4c9c510b52d9e047800496cb26ac1404af1808e2bc442a4b638da62d025b0c0b901fd2d4e0338b53130d2d7e54f828096bb26f44054b5b954e0b2a5acc4c109b12d5e06c8b5584ca0b4a4cac469132a1fb24cec74b133a11aa5a9c90b02dd2d463c88b40967b0eec59e4b4f88321d5a5a6c095011200125a5c21f13ed20b6520882c969322cc461499d933a22fa5a3c4f9168b1f7c5a1c8c110c12d06357863b16122282501c22707be0d12406ca0310191fde3df87f703312cfe42587fd03312cf609183509677132459cca050d592cde0658984966b02f407e4b3385b60a42598c19914221192597c6f307021c52596c65d0de6095c38a8b2b938e09fa594c8a7101d2c9e3e1880d164b09fc006827896470ebc590c15103052c7e06882ca963b29943564b1b8fa6225c3284a0d8ca228343524b1989d21ab258bc6970d592c563dc862496271a5c5794b11884e285a587c6850da62c361408b0b8c76202c584c8c111192c1e0be805909b52c16076800901dd2c0e213838108d12c0608f834e95ff281c26447e58f52176c31247cb8fca0a043e5881095fb052c0fd817c95f7230445f47d18fa2011a57cc6af14ca182250bca1706b92bde01484da95eb0d74555871495e719443568a0d941a225a576caed04fd2bc646687d095df09fc3288809119a225a576c8110fb3011c3e587d895d71324574c98101e12b9e213835c95cb0d74571caa910112a7e4068a9f05652b860bd854503052b7e22382d695bb1c6c56dc5610c152b662a084dc95af0ee411e829a95ab082c0814ad38f3e1cca568c8b514c61ab2567c7690e352b36186826505312b2e54c871c941f0f0c5074ac98c9a1c6a563c99704f12b1611e829095870ca414c4ac18f861fb255fc9a70c152af6132829093eb13744fa84e0957725dc0764ab98786060255bc6ff0e612ad6015829a956705540c04801911a18ea3fac801119a1fd24dac7c313692ac64008aaf919a21fa40bc817155b23044504aab915a2aa64668836954f20844044aa58a621832551c9bf01d92a864178a9f91662062402c7cb10092a763df886b0a792a6e187826505292a663e788b894c3099c53049f38b5227ca54bc3c303052a5632286ac8adf1374271856f09812a4e53881728ffb1f2c3fe4a91861e098c14a49e593ca1192547c6cf0a622a3638e8a470c192a2e53a86ae9513098c1484a87882206a209cc1390de605cc542c71b15071fc444488b69503088453fc325020929f63f28889115129ee459883894f31f2c3f24a7794621ab253aca19114529ce41087dc94e327b43f44a6f8dea1c62536c78f0e3929ae3568a6994c62122533c60d0d5e29964428a63914e2292530c325074a0a4252fc975115d297606a826900b9209e3e38826904323344104a5b84360e9c0bd4a558436295252cc21b13e1295e10f8a55874e060a529c77f0d8e1c72528c21b02f52926524860a949f191c2624a4d8e3a14f4525c8af118221aa524c71b148f28644414a458e961c74521c8bf148323044574a3f8b4a16c42924a3d86120b5251dc6db06a528e63c586ae946f16b42dc8524946b0ecc0c24a338d5e28c63e788aa945f23344564a2d895a136a515c40706a528a626084da944f109c3c88468944b25d43f5499189722642511c6f30e3528862d485b50a49287e29d871c943b212c50dc889110d286645988b0942f11a44f1c9e3106d28561d98a13830a15cc0bd4a11933a1fda401c803116621e24f7c21d13dd283e10e81829417049c5054a0d919a227a505c3bb0309242e485880e9413125c2868663099e281e3578a0590b2280e45988a29403105c36d875893ff08044fec5f50c3d27ee193829893f3110c1b849f7877a060a4fac541095927ce3d285f10c3d27c62d783c1030527be2da817c93db233440049eb8b66169c29249e98b5616dc29249e7808e039c4edc9db0fa1279640089e3919a210a1fbc1a303520fdc0c849e1868a21144efc8c1105927761338370836b062405681b501ce20044edc8cd0fb9276636e87b70b661cb24ebc4950156133c4c080e893ab03a44c084cc93a708640d449d1810a024400249cf8482023c01849cd872e01bc14049cb820a012408049c983da0bf40378281132e11aa4e3c80f138b229c45a49c385ee03c44e0c2b3137f1f7c4dec8c1102d26ee078801b0fbe26e646087bc936f21d42b549b591621c6a4d9c38113631bd438d49af8e3615ac45688cd10e926b620587af0ea526ae40889a9911221724b8c9710eb9269e3e7888a934b229c3f149a38fee230444049a185be0aac233899f902e267646088449337102c3d78758933304240bc4997901a265645988469327022c26e49918b5a136a4c7c0ef0c1a26363f188a71109262e0f8839708d526263d68624930f09e401b8280930b03bc4c1c4c9130321644bfc8b30fc125f613d897b8fc225e6459880c92ef1f7c4bac8c10fed25ce4b5860c92e321fc465c8cd1195206e3e3881a92df206c45387fa92db181c4b5c7ed1166220a4b4c4cf12cf220c4b2c8b310b1258e0ba896190b6242e45387ee85570f5c14e82aa92030c3c16848fd92020be417688fc9203242c171890092bf0c6c11f80bb057d) (q (ReplayFast.packedGroup 6 0x32c0774c7198e203a24edc9db008d31ee2f9820d02b6316263cc4490ec531de13f803d18eb03bc27580e698e700f413f4c7189e2131a407c8851116229c427880f0fe609fc020817698df03bc636c03b02ed31ae56587f298d317cc10686229193213c4644c678dd21602632c5f30402187a360c7b50d81318e405828098c3084462fc11f02fd31762fb844b03a1316e2f889eb0b012c76284869b0ef22c743024c598886074262bc77318ab22943564c538bfa1602628c9eb0e61313e324827e989b102410c848498971f844598859098d31262858604988f19a45864c458b4a17c42c04c438116025c002482f916620ba620c5ad0972160261fc5bd0c3d278e1ae89e308c530f634d86ac987710a41ba8464987313f40f88c26986f1a3c2ea80af03da019461ac501092630ce5a380f098631e440fc8c2f8d5e13dc0784bf78cbe2fda4dbc8cd136d30b63cd86ba9857023408e817c98530f4c15e4c278c12155c3064a73960a29cc1654abd860a2af2612c4951847133c49ec559099124ee49e86271275308612c82f304fd307e28680f0983b1e3458149d793ae03c23e3c7c71091306e267803909892a961f281988fc7019407887e3114e22143f088b310b2148c2c185a902ba133c25a893d154a252260cc9430c4e25020aecae90999037e0ae862701bd305e5b484ce982b0a640108292982726ac13d4c0b8f122f72432c74b09f221944624c09899e2c2631d8b0910ad25de4bb8198958702645614b458b5a02540c04abb8a020194508c4f9168a03aa4c7c2eb019a07e4032898e93af2604267436f9182218427c436b8a020d1e03889d681bf149c29289290d761ae41b980df068e239c1b5836f06aa0df41ba891511f6000c1888241012609bc14b434786e60e541bf834686df001406f86bb0d720dcc1b5837d06ea24541b5815305b623ec469893712b20c4419480870b5e243c46f8c1303060604399842501561bfc0e98107023e1b6c4ae88ed12b60fa42e981990ee228421b5c91d181225621a3c8fb123a25641948c1681bf1aec35c837307320e041c68397122a239c55d800502a623ec48e83110652021c1338c1503060a5c0c0834706de0dac2bd805d037e037a55dc12311f62474194809302aa30620aec37312e2302c49386b90d760b6c1888329063a05740028abb182e25441cc838d11ca244c04981550246306660a8180982f1c0c6094abb92e20dcc137891b06fe0e0447289510b5e024c60982970afe00ac0c0415d981625c41b9815d12360e044a8837f11ca304c2d7857b0e66149c00184ad09f6054c04381830302074c08384df0a36081c10981330db6234449a890d11ba241447588f312a602ac1f385d30332033c55d415d8a4e000c256897106e6099c0ae8c170ae215ec381895107322394043818300ba137c06f82070a35305e4b8815d04ce000c1b9836f182625441cc88e5010e0a5c60a824b068e060260ac5a90b5a146a609c7310b4e16ac28d4c1184820a5a508ca1108cd303e38187309817302c4a88c0d91f20e5c4934c0b92e20dcc47c8927072a0df448d88e518131c0c603c5af0e6125c6293852490eb15ac43a860690fb21f42b548398bd225c4305482586ba0b2c41c88b3104930160fb817685af099406c82d6931b26340784c039152158444488870c152abe2b5860b10eb2abc43a4be986ba19445f4883a9803133400784c4900715ac40181b897ff139c3054bfd82962fee22380d903a128be12e8387112f194438d8a2f112d2aae1ae8aab0e352fe645988830c192fde25884cc97eb08545cf4bf392c2132a5f8c27f135613325f7c78f0e35217613f8811111221745f6c4cb17d713942664be9914e22625f3c41d06b9271634e875c914b22944e2871a94cf1a2c2e58a6694cb29943064b138dee2c4a5f2cb3909992f8e0a6817a97c310742344bdf85e20f9c2354bdd8b961a3c5d8cbb10c192f6e18d8ad697b3047c0bd4bd7816a0aca3e3c7c7114a1aba4d0c24b052120de187883687af0f5c4d04bd58c1628742344bd38c521aaa41bc0d701f91f4e1ea833308c6210c3e9883706ae15a41ac499f933e0aca5e8cb2904fd2f3e140890b02f12d9e0418b66979b17343064bcb943a11aa5e4c6f5178f1c6c3158716978b19a436683910e392f0e043809300092e565ca81748fdb033407747c38f861fb40bb4bc180ce05da5dfc2cf04de110c0704aa383de0fac0568aa305652ef638985610c05067e0438211064a1234148805700a6067c0bd4bbb8f162d020cfc19f01f92236520888c8f9f1f3c42f4bb9914e22425dbc179176b03c44bfc97f0fd92ece2b18172976322145d7c4f910cb1f1c43249b993722202558c01b1372215a3facab1037110c621887f4975b220430647f58bd607640c48147032e1fd40db4bab84820a6a538ca7103712ea60bb8ba7806606e25d2c0b902092e8e205848c974312cc265482d905a0d125cfc0bd02092e761108b9b864a040a5ccc719138e09f25cbc31301ae04025cac34513be1faa5c9c1d707c211aa5c8c8a30d511efe3df87bd00352e3e028804b02052e36453885a970319a45c04b8b932a05e25c4c8b902ee2e1e3e787f2970b032c0744b838f8622c43894b818d9a1c625bfc15713f12df60f9817696f702c45bcc0cd01d52dde17e828096eb19e404b84e28fe3) (ReplayFast.packedGroup 6 0x171442b88c110d6233c29e8915021a10244764ab587a6164449a84910b8a133c42c885711662304461886b119e244c203840b19e2254c36387810d2a1d2a467c6cf022614f245fc93b19ee240c00188d7015a0c9c1de85250272284c3298677023a00ac09180250dca178414882b919e2233c28d86bf0ed21ebc48488bf12a124262c88627092e237c49b88ed12b602c40f78bdc917f164449a88dd122623ac4a984910b8a019436783f10d2a1d2c26788bf1182215a467c003020a03f4358848d09161d4420d82cf087a038209cc3bd156a284a056c93b015a04e467c8909119e240c67b8ce7926624444718b4380ea12642c884cf1686216431388b311be24dc43180ab0b8a1a1c27c49098a320c940818105014a00144818cf700a6242448185911266244424c811100ea133c42f884f0f9a006c112829505220efc33e4bf997f2133a484c65319ea198c48483bf12a125ce4b98178827333e449d800311ae02b44818cf70272149449988e30006235c03485911686189c24b893711be133c2e2868710b222cc43184f9014a02c4678831919cb08fc15c4b438b22237449a81f50922171426788591166220c30686050f161de42f3895112aa2ce637f8cfc920724b4313892e827304e4471c6570cc6253209cc51911c624cc0348325020a02ec6788591004e02e4001890306e60e941d883bf0cfa0a541378b970272252e4a8862712b104e63c581390c4e1b2c47688f5123a2454086814307d608d45ca4139923623ac4a688f3021a07ac09c490392660c9428c8105017633c400184bf0b22009c05c80a502063394148867d12060384137815b08861c0c24587690f561e7c39285810bce252c3138497126e23b44ad8b1d83d62f724a5c591126a23ac4aa890d0b8a07ac1718b1c9267239c31388e492070c940018b9704c60b3c0af848b0f3e1c7c3928c5291c7164429088e31266250403484910b8a198c2678b43064a041405280bb09f21a34481494580ca1644367837b0e3a22d4453885b099e133454784b503ea239a49fc23507da2e52495c885114e216c60d48db870e04e2467c521128a233c49f892b11b624cc4a084990b2201c405585c50d0e198c4a54aad89f21abc4bbcaad10c1252e5b584ce91df22cc43140ad99f20ef4056800511de24ec292815313e2060c33e8583159a244449889770c4e252c67a895092ef24dc4a68949125e256446f868700e21e2c504494b8c4e251c46e892d12a2243424c80710f161a6459c84ce9263245c313890f05de237a48bc8dd05de2432488c8d30c4e2342477c3bd015a23bc484c51919ce0012477c525015a00140a989f10cf923863658b4091b308f43f1c407057d02b61de893b0a42000c6778cf30fc623644a2894b126223845098065020e0474015812311de0a6c48b81ef0b920b6c18683191222242406683eb015a25dc07747e3877a1f8c50985248fc7000c1de893b023a00ac14d829705b60c3418c826f19e214940aa8c8913e2235c3f18cf691af235c31388d48fc733ec313892f11da256446f866d0f161f8a67ac66d0cc224b2679c3bd0a323392677c003077a24ec2908cef19e60b6c18c8cf511b225144a5893111c224245098065020e047409188ef122e07bc2e483eb015a33fe4bb80f099eb33cc18c830d05b633bc3298003077a24ec33e8cf10a4a27c4509857f0af204740918cfd19ee33d467d88d499fb1e7c3af4cfb91ba24b44758935121a02c42e48491019a1a3455d4cf399e633e64ab8627129d33ce677865300060ef449d8525142604740158123004a0ae433e82910b5e27c46448135029e09bc06d82d5089210ec6788cf319ef2524313894699e733d467988d499eb189c3448915126e24bc46f895d0dae08d424882fb0ef22d02679c8dd125a23ac4798955123e019417d81ef019606d62f681b499e3241c31389048fc707bc05687e299df0ef42928a13004a33b628c8a7e99d701642704ce9977218ea0cfc325077a12340cf829100a6015c07e817b018e101c0994ce7864a2e6c029829899cb0c9453f802705352fe65fc885894470dec5114ce38f461d8a670c5eb0c09337e022827e99bb09541bb827e99b709541c2827e99b308b413e49b1870a26c266bc15114b9335624084710ec9334e08a819899a31a2c3574ccf85320a6c029822501fa029400d4ccd8812332e09481a88c43145c3104cc9950a05da5d5c3b117552a261868a88998f29f40784cc58b9a330e0b885630c0933060ed80cb02ee25fc0744bb5976a05da65fc505019617ac0748cbd89ea181265dc439037132e605780f0802b004c00a8cb7850226ac2674cb5803200444eb4cb3976a324a658c81705652cd618d8b34995f260407547d7914e1f5c02349e593ca06e24b6c5890bd625b40bb4cad96da324a655c4550ecd2236446863a9953162c37884b10e362da46004ca78bd2182a3e2c7c50035329634982b2994713bc3574ca1882a1d5a64fc79b0e193276109851e9937015c0c04c99819a279a64bc03301d932565b4871a992705e42ae816e992301640c04c8f8cae12d428484cc991b035c0e84c8b861e0412644c1550756060a5c3c3a102460602445c88b170e05e2607c3ad181d321e133805c97d712cc5f54c85826e05da5f5cbeb1741320e2b68620990309fc02284cc98ff053c1028c5c98fb))) (q (ReplayFast.packedGroup 6 0xa6c14b857d0af615d416d830d063233f4398872f04de037467887690f5611dc23f85df0dce07441b681a9066a221c46e890d11e6255447581b5123d221e313893711be256c0fa80b117b9217e42d893b0a4a000c46b84d1126615bc0178745110d216e42d8525064a0a6c0178bab19de252c24589e90f56137c373857b0e5d216e192829b047e0a6449d8525064a000c46b8139126633c442d874599f20b2632a86611299057e00180ad1276194c33d867911ae252c67b85250b26057c28f84d11266221c1128289047e0a0c678874511220b2442f489188820b42443c59309aa33c43a28a890592255c49b894d11be1a1c498878b0b8a12740588aac90d725dc27c42c98c4e0b223a2c86b0c4e255c49b891d0e8a237a435c94f126a246c46e8745870e04f403080b105f607d45da44d58b260c6415b82b905220f4c203840f014a1d1431384d5129e24d446e895304c624c43c581f514cd1d162c98957126e253446f895b0f161274384c1f517b913562c98627129e24d448d891312a61e2c2e286cf14461a2c521874a89a3284c2d68573005a15f426d415f99ee19ec4a585930006235c33c8653064a1d14499885919e2216c14882250482009c53f84d509a2057c42f86270e120b26486825f0591217e4ab8937129a243c34382e30f16127447047098c4e253c49a891b121a244c171878b0d1a2a2c511415f8006240422088370892057c3848c5290b70c942c98003049a216c13782c912ae24dc4a6890f0d0e0b8c3c585c5093a1b2c35788a911462224459888710e222c4306853d02d21c72164c5930c4e253c49a890d05c61e2c2e2868d0d321a9c45488ab1112213c443882b0c0618342f381df03d623cc475815b088607340c581d1123e032414e82c890b709342c9826310b6255c49b894d123a1a1c3c585c5093a1b2c1c3871d116222d445988a710c6228c44884f90d5e0a8c31d485b8b26189c4a7893512361e2c2e286f3070e04f438d88b1117222cc4278883107e18341ae81df083a23cc06b82d490b308fc3dec0bb05711d1619285930006284c08e8123033e15cc083802b004a15fc2bc814f05720a4407e8cf104de0b3c24587670ed21d144ab8937129a247448a88ed12ba1a1c2e2849d0d960dec05b86ef09f21c6452088608e8b164c3138a7311d6244c48d88f303b20dec54745c196da05e22b9c5ad030511ee4c6860c836b07d403080cd026e06d2239c5730afa137a0cfc5ad191102b6056819f06932fe44a5419f927622fc056870f033e0ec43728903077a0ec41d283730b2e0c9c67b8337069224cc48886bd0d76126408880750a3611cc23d83cb0b8233c415d80bd056e0294112801b0f7a23043f5885702f2133c0f5865b11d917063d787a30b2e28bc31386cb126e24744ae895b12421a4c39a874486930ec41de83730b2e0c9c329828b1266244424c811100ea2ad426782b710ae216c67888c1114e21ac45a83490ea6216451743498b2e1da43d187af0e3a29cc4ad86d1145d067e0568327127622fc48185970e1e001467b89110a4a12640cf829b05321af435d826700a6016c02b851b0ed21e8c38480fd069217044998581022201d42f38ccf0f821ef445988c11106215c30184cf0b8a196c33389388693284c1a4823d023e031a1a4c24b017a04ca0cfc93b117e240c0568327000a244424c8cf70b2e194c0cf8933022201d455a84cf091a217c42b87690d62213c46087cd10d60d2467988598c4e1b2c49b85c50a790d2653f8103014a014c00d82250521067e42c893b117e02b419380050a4a33dc4818a13020e047c484848d0d7e0d240cf851a9213194c19380051222165c3b487a30f5e1ac44d080c111b233c44848935129a25544a988dd11d6171405a86eb0d8e07bc1f8819914be1c4a4d0ca7f0206031c0298ac490b3194c49d88bf120602b419380051222126467b8597169224cc0888075156a133c24688590ed21e8c3d789a1116629cc47687f9126e24544ad81eb016617241f78198969324ec45f8903015a0c9c00289110932149467b85971426041c09989a1091a1afc206851b0496067a4d0c653064e24443b487a30f5e1ac44d08a73126e25344ad88df0b8a1b2c3478b1d815623be29e84f911de21b2539c627126a244c4aa85c50d9e1bac29e8a4b0e2526860818bf500a626824afcc170e311d163b487a30f5e25744ad86ef0b8e1d145218716928b033c53948bf815a240c5fc894b117e24fe32d8667129922fe05688bf17f2252c49d89030006235c499806919ee16441938ab5177e0dcc1d283b10dca251435e86bb0a361ebc4af893f19e125165df83b1074a0dcc00188d700d21644193828b056e33c44a28753127f28bc31386cb12b6247448a813d022624fa517c591126a254c48984910b8a1b1c3c08695119e0fb43a58b4910d9251614383b1074a164400188d7064e1da43d187af08e61ac41688a2f0c4e125c49b895b123a245458e894511bd2c763138a7f014a02e458e88ec945f25344aa891b121a12d4375869d145d2fe619387b50cee1aea5dfc00311ae01a42c88327091a1da45df8cf30c4e125c46f8bf9126d33ce2c8893511ba12445fcc5c503ea2fe25dfc327090a12340018cef0d6229fc0818027177e0a42677c00305360a640138bbf01f92ad62c88ab50c4e125c3658937099e) (q (ReplayFast.packedGroup 6 0x221c62e81d1121a255420e843d08860b9c129869d058e247c19d827b04fe0a7400b822d06e6241454e891308261b0c580489592ca220c42b893b0c4e24dc4ab88fb11be171411880ab0c1a21f41b781d303f2046c3478693125224544ad8cf10766102c19081b38f5e1232053c0a703661492444c395050106ce49d89030b22225434f851911ae24443408499036624cc0888075099e215c44487690f161de44a588ab0c4e24d44aa85c50dfe1d7c44c8a9c9157253449b88fb12ba1a1c11886ff0ebe200444cc56d0d861ca2444c4990b22225403a84cf12ca228c44188890c4e23e449a8cf30b8a183430181d303d607dc0ef85e711d6249c47988ab01a6056462e8bfb120a255448682f5187906ce44a81b30ed21e443c58779129616bc45e8627124e22644aa48bd8b5e24a44ae889987822ada44ac6710cc623e20d9c93b0932054c2c881b3129616bc444862711f224d403b85c5099e25944d48883102218340e989f11646060c493891b06e60bfc449c25704fd222624c8591129a24dc47d86870b8a01dc267885712ca0dbc44188a3014a02ac30686af11be074c16d8104836724ec24c85910366189c47c893500ee133c42b8965171a22d42e288830c4e054c49d860d0c06074c2f3889511261b0c36786c71226254c1d9840b14261d5c08f85e0836712644a6893711f61b2c343807704623022053c93b1206149448888d7093233dc2c888890c4e23e449a894f00ee197c2e284cf10ae25945c688830fde029c4728111153a1b0c44c88a71166249c0d9860502f2179c1c1838f1236244c38189ad19fa22ee4a9876f12a906ce0e981f503d6077c46e81b311d5226608884990b2201dc26789651106215c49a85c50c1a33cc0e981eb03ee077c4758927036723cc19580d301fa029405e87bf04522412053c49919ee164431388f90cbe01dc26789a910222e3445a89651106215c4ba89350b8a054c44c88a70b5e22cc49383c113e206040e9821b04220814083860511ba23ac4798347014e06cc0ca48b38ed21df44aa86ff0ebe179c2fb860503ca23ca453c76912a21a0c3c786bb0d72249c44ec32b0a3522660a98627126a171447c860d0c06074c2f3889912a216bc44dcb230306246c1b983bb04ae3364489489983a6054c3138893112a1b0c36786c7122626b44a94895953a1c7408383731425224e0e98627124e30340fc81e517de237447986f30dd6034c0e8891b08ae2552444c93b19ee164424c8525129a24dc4ab88fb0cd6171403b8231099e215c4b28b8d110622d443e81070222045c008811b0a7624cc476836f122a1a3c349895b19e2106444487690ea6223c36d8682911f1aec35c83230a35222630681d314260dcc1dd871d12b121f64a6893b0f7e2a7405280ab016602d436b86d111be23b4678891512b60c8c20b82ba908315c42bd84de8ecb11142f887050ec9201e420880690f322f445d484f909e21e231dc84f0c7521a642788688fab213c3ea487b911221f229ec8890a7913e644484f88f9322243e44651914e19423e2c8a70f8921c6459887090db22cc43648639166218a3e6c8b30f991f0645987c09003230440047d1919a1f42328c8990ca121e644e865090ef226c328463b912a18ea439c8930c7521c6447863a8ad721dc2b5486f90f615aa436c8790ad514f6438853c90d321cc29e486790de14f2431c86d0a7913e643384f88fb7218c27c47d590d213e2023c7db008d1f363ea804680371f3400d47c98f92006a3e0c7c1003526e60f18cbe92db04dc660480f827625b23e9c067101d107e20f87d2931f142c4c749a18a06299a4c8c65b195126362e68c389317018c61049778dfe316a4b9c1e5144d24e63c7898a92130bf44e649018712280a470c099141d0aae16f82aa833f027c0cf48d986322362467c08119ad22fe0a98c409173083c61548b187663182455c31f17e9221e1028bfc90c308245cb485f8b76282a384c089132113560418a9a836b0ed44ec40dd8a4a135449d80dd015a12b42398573000a33dc25c893309ba137c488859513d2252c0da83270d76145414d87690f5e08943a28627094624dc46f895b01561c223a2c1110b2a24d446e849f0b8a02ac0fa806d003626e430641b58a3e1d140da44d5927603740568cf70a4a19ec4a589110cf2194c002815f126605ac0da84d519e2217c31384a30d9608dc49b895711be1a1c3c582fb1681217e4a7893511ba127c2e2868d016a01b417d885b83ea30ca0dac16b064a06d4148416b8222164c112816b0c4e128c365893712ae1714343853d0c762ee4437416b844a04442c9894f126a25343c5849f0b8a216c489823d19e21a3405a84f910c221a4460884f1102228445787cd0c1a1a9400d864502d61c6a42dc6cf0726233c525871c836b04442c9826700a603f405281b50c4e128c365893712ae171434388ee836b164c4a78935129a246c3c5849f0b8a1bcc1c3871b116222cc431888309f2183434681eb19e22cd4475415f82a615ca06ec0ad1276057c67b80dd064e0a6c11f802f0a4a0c9c5d5800311ae04e449983490b2a15bc67886bb0a2a1da43d781b50c4e221c24e8936836b165449a88dd1226171403081f502260e4c4b940dd8a4a02b40af893b19ee216c28f885f0006235c26889330b2a252c2b789e9091e00b4017802909c2) (ReplayFast.packedGroup 6 0x133c42b8965171a25d444187ef141e249c0568b430412074c10a88f30c0a05c447581b101660652453c93b1206253432b8cf7126a171434f8519122212642c88153114e14ec46784cf10ae25943e787e11106228c46688dd015622ac00d836f124e0894345868d12a624142078319056d233649d85c5119a249c3c8860d03a607940f888f311d6034c59a80ff120a0294346836e919f24ec67b8903122224d42e2894d0cae054c45386c3093201c400488dd119a249c4e6836f0d161a344a989050636233c4a583c30b5e06040c1820f0bc2328409948a7927612642c888a7099e215c4b28a9d110623ba453c93b093201c400588dd114e233449348c19276126467b85910a4a189c33189370b8a1a1c45986c30d961b5c368894b122a256c460893300ea133c42b836f014a02ac05980b511be23b4678841906360aea460c93b126e17140a983c30b5e06040c1811f03a61784476875101661da45d848b389321d6c2678857111f2a7400b88008eb70024006873b89f221ca388c93b093233dc2c88525111e24d44a7894d0b8a1c4432986410cb618f431f894b0692249c39d893300ea283c4b384c68e77171424c859102a60f0c2d781810306041c0e98741110a220c440887f171a218c46584c70d8601c4004873311ba0dbc3b487a70f36080c4a9895511e61cec217875a8e8322cc3064711927633dc49a85c5093216443a084cf10ae25945c687e111061fbc50588c11266044454e8a0f124e02b41a481d30c1a1c440bc4a0f83ee18343c788b31295230649d84990b22054c46088ef1539282e49d8cf7126a171428d88dd0156280c0e981f9015a249a501c60d01e227663b482db0d7d23060a9894d1276164419488cd124e233c46048ef820e045c08d88eb12260edc0c08a130b5e074c108894b0c1a1e3c4934741927617144a6849900e201d4004800b11ba23941948153119a249c45386c3139a25d41b788cf129619dc1e185af0e66060c3d381d3041e254c47587410331233e0a985910d9e1e3c48983b711de18344428883104e28644678b8d1801233e1db84af0c9e191c3258bef0702246c64388cf04ce0324069890d052223cc21582cb047a0b7c48249cd929a164442b8881115e131432588c10d9e1e3c5f789130c1a0dcc477c1d303e2284c08f88ea914f25342c88a9d10ae220445784c50c96229c460c94b11660f0c2d7860d117b074c0c148a78f1e1c4a447c93b093233dc2c885250c4e24dc4ab85c5114e22f403880750012002c46f8933119a24a444786c30d961b444a5895b0cee0f0c2d787a70e65223e49d8cf70c4e24dc2e28a9d10ce22044578baf11821a3c349894b12b633c433b87a7111d233610d80ac918314943c78a6d0c1a0dcc1c681d303e2284c48a811f11d922f6313893b0932133c42b887d022e004408d88ed06de2454347869312b633c420b831d117708f415b487d8c4e24ec54e863710f9229e31389370b8a12642c886530cce18a4315862f12960d244538009001623ba453c929126e1714453893302a60f0c2d781830302041c434801b015602cc46f820f11d9229e08881f7153a1fac44081790c1a1da406f4359814e24ec292805f120633dc46b891116ce021c24c851b12660d6467388e30b22133c4b287e11146229c313893711be24a4455c3031861229e6798791124d0d6608884990b220d6445386270c5218ac49b88df0b8a2c72453c653126a253c4a688dd0d7a19040fa80ab05b62ba42634359822212642c884cf10ae0d64313893711be17140558a9d0c620dba1acc5910932133c4b287e1126a253c67988dd0ed207d405586bf058f0b6c07840a7927633dc053805f1206164429288d71222012402584991132133c42b885512ca2e344d48aa911961f8444188a3116a2044163869f0d020d6447c8935129a0cfc472808111ba02ac18080f11862074c0f1892711e631744aa8779162d0cfe088833e86b324ec313893711f61a1c2e2823110020dbc36186d70da2029405980b5122a256c4768cf1082e0aec3a982db069b1da4357433f91f224d42e28a9d0d860cfc3b487910f161de43c28927129625544a986ff0ea61d84236872a858f24ec481805f19ee164448884991132133c4d48811171a22d43f78965110621544658aa910ae012c0248525058e24cc0518111115623e449a894f0b8a2a74361833f0ed2229c459892706561afc07c834d02f20dcc1c1838f091a122c48d8913088a102c45d434d8ed207ac0ef88eb11e631744aa876f12a610443a9433f8d862534306860303a607ac0fb81df0bce23ac49388f303a231745fd841d087a110c4aa890d123e0cec48d869d0df2094c1c183590eb61c6c13e833f0e6a252c112891312a6105c1da834c915724ec313893712ae23ec2e2823110f90b1e44c804b0092017c04082c69133221c47c88958cbe2532443c6270cd623ea163c51b1276126467b85910a4a133c42b896513521f844418811058e1da444388f9126a253c45388dd0b8a1afc2d780ab11660b6c49380f106420f040e9890502fe08a408387be910f24ec2928627126e255c47d88df0b8a1afc35c823101560b6c341887d050203c42d7810706e6074c0bf42c7935220444b2888310aa208442b893b0a4a225447c8935129a23742e2860d0c06074c0fc81e303de179c49388f311d6)))) (q (q (ReplayFast.packedGroup 6 0x4488445581621a4c1b7433f87ce1d2a07bc06f0156029a06ec1f905fa03c2056c7c10fb5029e25180ac8023029c49d852519ee12b448888d701ba004402f89d10112012402589330b2a044407b88f9126a253446e849f0b8a07d405585fd124e09cc3618455129e196418080f10fba1f7c3f087e71552232c1b789791432269c345833f12a6233433f44558d8624ec67b89350b8a14943a2894b0cea27a446687b512a61ccc36a83b5122509ce0888a9d01e61f7c3f580f104e605e207bc627094624dc47d88df0b8a08c405587c101e618c43ed4011895a244406e893b0a4a12e467b801111f224d424f85c501ee1b0c296853b08aa253c4478741126601cc45f89e9145a147c2fe8927148223344a986d50d16244c3ed87c1044a08a44828407063e0ada466c7ab0ea61d4420885e08bfb0e542fe48bf80e6253c29d852d0d8633dc49a85c5093e25344a5867f07361e2c36786c709ba244c4a9851f0bfa249c520840b0ea61e644aa86970dd61c6c45a8a630f8a1ab4112822905b60adc4824741929e24ec67b89350b8a253425c87090b5a054c28f84df0cfe2964493879105fe1d044428a630d5a1abc34b868b0d1a25544a989050f261d4c3a884190bc11d063a0860303a6179c0af8721117d115649d8cf7126a171429284b908aa24cc03988cd0e8b14ec29686c307361b3c363891312a626b449385fd941e07dc44544558d8612e449d87090b5a137c33a86b112961b3c363891312a61d4c1acc751082e178207bc93b19ee004449a85c51222127c4a684ad01ba23e429284b906b2160c2c985950a5e1d1426f8a2d129623944a786530a3e054c52c89270f220bfc07b8455144e004c11685fd06dd289e3df84f701661abc47588a3041e25e40af8373050111560a98a59124e0bfc67b87910ca624d445084550d5e08b42fec68b122617f44a940f7927633dc0a98a59124e1e4432989350b8a127c47c8009001a11544ef836f0d161a344a989050bfa09244898389068a0f4c15b80f7057917f636d85fc88ab0bfc40588a10d5e1ab434586490d2e1a644a9827912aa24341be87930dfe1d8422a891a86b324ec67b8011126a1714488849f129a12b406e88f90a4a12e41ac894f111e289c499811100e62a7443387eb110222bc507892711fa252c4f48a2d0a3e29040798baf044a08a4345890512a60c7c20782b69483029405980b511d62414517c31f081a0aea513c94f19ee24d42e2849f129a12e438485ad02a6147c26f867f14b2249c5138a9d020e046c0c083bb1225289e17f8791101622044508741144e1ab40e9800d0c92057c1b9827e944f2284440880b0f220bfc3a086ad03a619240af837304f10d6649a85c5093e253425c8359126604440398a9d0fd622044578a0f124e233447ec65d073605e40ba871d03a607d40ef81350eea2374479895501a631721acc9350b8a127c4a684b90e1216b40a9851509be237432986750d6a01bc055894b06b2041c08d818112260dcc1d083b31236249c17e878f16590d6654e80f306b20894114822d0f022414489895302d7105415b4011895a244406e893b0a4a12e467b8627126e23ec118816b12ae199400886c30a5a1b2c29d86d70da2252c48a895b13d2137c516851f0bfa24cc03988fd1252282e3d589cd88161d4a47ec39505fe07dc5e745fd82a60eec2b9820f040617843a887930e3e17f445f40118d0e199411885c50946189c67488730c761d6c27c8813002202ac059886711be23b42c98595129624cc0a9820f13e2057c494837305fe0a020b5c4b90e8a05ac36588cd929619d44f484de8e8b160c2c984df036319d44a5416b922208c431389370b8a128c25c816b1266044403980f309ee02ac45388df0ca614544fa416b8b8a12e438485ad02a6145426f88df0ca619d403780ab129603cc0838117030205f44768373042224a448489c714d903ce3e2886681bb24ec29284b919ee310c460894b0b2606c449a894d093e1714466894f111e1e2c4e686c30a761b3c363891312a603cc499816b11fa22144418a63158228643a2892708160ec43ab835301ba066c2f047458f16164c0fb839902f205cc5f7800d026a1bcc322874512361ab452e82ed121923f6507860d124e074c1d880dc81e724ec67b894f0f1624d42e2859309721c240a983b70a3e15cc0e9820f0406086c079860d0bc223cc4938c8700ba286c3ab891b04ca212c20a838111fa25ca4e6c93b0b2627344998111153a22044578a0f0c1a1c7449381d306e603724e6c5930b5a054c1ac8a9d020e046c0c088ef876e244a466c5c5093e164c25c86791326137c28a85ad11ba24cc0fa80ab00da044446686c30d9e1b1c4898953135a249c50783991115233e5608178919b04440368a9d10ce1f7c3f587c501e205e411282db0e230dcc14d41b1897223044a585930c4e1b2c49b85c50362255c343888f0e22229c0888932918327a433d84de914f128c4338baf002633a2447c6530592137c4f4894a8e23128c25c85ad02a6137c329867b1296164c3c586cb111e0d6644088af0c1a1c740e983730ae506c62518627097219e44c984df0a2a160c4f485ad11be252c49980ab0d96044403680ad90ce1f143198bae814f24ec2928cf71206164405383591222235c24c8711118224d44a685c50cae229c499811100ea) (q (ReplayFast.packedGroup 6 0x256c34788bf046208e447d8915010e0f0c5ec44d58f52176c20c8754893f189c0a9821d01022964470818302fa24a444c88fb06e60eec09980770462127c4ab87b30a2e1afc3f282db0646256c5868691120d127e343827385fe2c32053c0a71221067e0ed80ee822f0b6c08b411b8f0e1d2a08bc1d301e1029e26a80a7000217f449d8525095a235c08b8903023624d446e894d129e127c055819f00be0224621893311f2044432c82730b86173c2e884f312a623ac50488a70f5208b4500891284e70444055849f10ce03cc1398baf0452079c0f9868b120a23ac49389530832176c251c7b10ea9067e49d84ad0a4a17f405384d5022e240c08d893511ba02ac24f894f0002235c25c888f144e128c2e185cf0ba213cc4a988eb033e229c50488c10f52280447c822d122528264a6894b141e1da43cb8a0912aa228c3758b82914f1efc3e088a1103228243aa83d308221064493890506060aca0cfc93b0a4a289c25c888f129a1694037800d00da23e447288c102a6084c0cf817d12960a144fb815f1236047c482892706e6244c1ef878d105a2cba251c93b0a4a17f425680a709aa045c481811b0002235c513894f0972223c2d28a2d126a2374055849f129a2a744338869114222bc5d787ff0d1a1a2c4828953094603cc1128a5f0bb6106445387550f52252a52fc8dd11d6030415e83d3081e0664459c1ed124d229e2ed84190eaa0adc3b482db152a1c4a251c93b0a4a289c25c85a500de01b447c88e51182054c14288eb0932074c30c861303320f4c3aa44998ae605f41db8132850b176c20c82130eae15cc1db86e48237000446b86270946237c49b895701561a1c08d805f0112310c49988fb022208c433288be82371a1c05584a30c4e000446b84b90b4a223c26f84990b8614d42e785d112b623b408d88bf044a08dc67884190eaa0adc3b487b105b624a435788a914f203c411880eb03e623ec0648933050a054c02e411b8002235c25c888f0c4e1694037800d00da23ec4008933118222bc0a982130235126625188a70fb6005c43841178002235c24c88b311ba25344a780711496195c42b89651352228c4088a5f022e289a52fc93501562a743df85c30b9e1744279895311d6297c504c7690f621abc18189269167126431388df126e255c03886870cc6133c45988570b86173c2e8880112b623b4112823719e210643aa82b70ed20b6c5044a5d8c76207c15944d5800217f429284ad11ae1354466c5a50e83144c4e884b909b5135600088d7014e17f449d89030932135402f8b670102226449984cf0222215c54e88cd126a23e42e785d109ea254c52e88ea89ab24ec24c85250e8224d446a894f14ce2a742e785d109ea254c47584d511f201dc52ec7bf044a08a448280bd08320af226ac9351276126446a894f14ce2a742e888eb042e173c4a984f309ea170c4ef894d0cae000446b8a73099e1efc4b282251146014c33e87a90eaa280452e405389aa243434c86a905b60b8c14a890500a62cd2539c2171276235400088d700ea003447285a902a605f44708183023e0dcc48986e5068a0f4c3ab4a67929a195c00088d710ae22bc267807700ea23e4472821d0b52054c64488e113ee246c4a5892714871e345974741927612642928627126e255c3318687116614d42e884f5119a23b410b8741099e215c3df8225046e08e4678891506360afe05e8413057d1d0633186270002235c03a800d126620042d48153115e238408dc9f70306252c494837301ef1e3438e40a7800217f429284ad0e82029c2d285110e8a017c28885a5000224ec46b8c430e1212e449984d90222194c33a894b01ee24d446e88f9093e02ac08d85c30b9e17444a988eb0f5a283e3aa8751082e1b9208dc39b02222a7413988af03e6076c38e892711e61da463440f78c4e128c46f893711f6283c07b40a78e8217f44818a4300be24ec24c8525014e24d446e894d0156292c42b89a91022299c08bc00111ae012c02f81070222045c00b811b11ca23ac48985a9010e084c458817f11f22264493837316ed029e00088d70096017c49d84990a4a189c46f89370156283c05381070222045c00b811b126623b448a85a9010e084c458817f113223ec4948373099e0bf45b24a4392761d042fe85250932000446b8a43126a23744a680710156292c42b8a2714cf1efc54e85c30b9e17444a988eb0f5a297e3aa841714bb106448982331209289e0838111022e239451388ea9497133c32084c69487000446b84990c4e237c49b80710156283c05381070222045c49988ed144f16a40a9821302f9283e05586270b8614d42e785d109e6256c47687ad0eaa0f4c20b841108322454494890704720bdc3e0881905651d0600085fd1276149428b87410b4a27443a2ca2d0972235a3a0c517120612643a089350e8a23e444c8077099e215c46a8a9d0b86173c2e8895311d61eb410b8c830c49235600088d5020e0444472821d0b52054c040817c8e8b253424c851706521af435f86530cee1da43d687a11296254c4aa85cf0dd61c4c45a88b7171a14f400584ce8e83240c3a284990e8214d4466c627113224dc47d84f509e601dc11888bf8f9221ca3a0c7450c4e145c3a08899126e0c8c4598693120d1d1628b83290e83189c49b86bd0d7e194c3d6895b0d1e173c45945fd8022) (ReplayFast.packedGroup 6 0x18dc46f88fb015601bc056428b8002004449d852500360a1448185a50f9e001429b853b0a661b0c256851115361c243a2894b1266017c62186cb0d9e1b1c47c88dd1226254c05584990ff6269416387c4850b1f3c29b853b0a6614b4361828b09ee18c44a688dd00e2292c42b89750f7e0894142894b0d9e1b1c48989530932253c346890514be10542ed8756893326b43d689270ea60f4c20b88eb03da0662142c53b0a6e14b429987cf051618c446e807109ee253452588570f7e08944ba800513d60a144a7868b0d1a254c48284d514bd0a1629685370a6614ec3e7828b0c62253446e807114962e343f789650fc213dc42b87bf0f660a1449982c711f219dc5fc80df124e07cc0bc42c7844a23741168229122624145478413056e0b6c19080f103e6249a142c7b30f9e0a2c3618153050a19dc1e1873285170a2c4a688dd015601c41b7885714950a2e313863711be02ac03880ac850b1f3c27b8631129a237447c80711496215c3df8229152a241200dc01b1221045e57d874a814f00fc264401b8002004405385830a4a12b400287cf022e240c25c8ab70eb6253400d865309b2137c2888c43129e196447c401b8f9e24ec25680a70b06000400881171206149400284b9156e1d6c46e80ab129a14a4295801b00be01bc0368a2d09be23e449985111182054c4a7894b050a0dbc27c87d51142231c3ff828b120a0bec35486af0d2e1a643b4878d12aa243449385f118f10a2e2c188bd047a0a2c2b98181042604ca142c511129e1a2c3468953120a0a1424c86190c261d443aa84150dc9006e3e7893b095a029c2c180010022045c4818525000a12e455b875b11ba02ac4a685290a56006c11282c706de1f7c40588a112ee24cc2cd894b1536253c5628ab511f12b1618086a901e219240b6827e92ef1f3c49d80a70a5214ac29282c70faa1ffc27c88c706de22843ef88dd0972160c256870902a6022428884df129e22cc4a5867f117a241417d86af01e21e340e989f7124d22f649d8529117a254c3bf86af0e960b6c1e982b6917b24ec294852f050a297a459c94d12ee23044aa88f90d2e0c0435442c791ba1f3c49d85290a5e0b1c499859b12962a6c4a7868b0d1a254c48284d511d6030452f81e705721fec16d89a501e10b1e46e84b90f9e160c256870902a6022445e851109be1fec4a789a50d161a344a98905116619fc14284990182074c16382b880371f3c46e80ab1276149425c8001002214a4295852f095a1f1400d87fb0faa22f4499859b12962a6c4a7868b0d1a254c48287a909aa229c52f8ab5049122f625c87cf127614a42978583095a1c240a980890a22137c4a7868b0d1a254c48288bd0cfe0a1452f823d051604cc0c04ab78a26274426d475b8c4e24ec29284b90a5214ac297858311be02ac3ad86530c5218bc26f87db00be1f023adc62711be02ac49d8525097214a4295852f0eb624cc2cd806d12962a6c4ab8687117e08c447d8ab58116230254dc5110f66299e33a86b88eb7189c46f80ab0a4a1c240a980890a22255c343875b117e0dbc4338225046208e43ef8cf111f624541db8573157a074c4a2c93101e11f3e49b85fd8c4e24d208bc93b000a149405385991266054c2cb894b000200442c185fd129a045c32986571132190c31e894f010e0f0c4708bf90f661aec0c188dd124e303c16d831103a6081c48d890d11e610944a24117929a24ec2cc893302a6165c4a5852b0a5e160c08b821d010223840c18b2311f20dcc1dd891b00ee244c1248257045a09f4408880b0f92277c05280b5068a30a44824117929a24ec2cc893302a6165c4a585290a5614bc2c188dd015601c453389530f9e2a6c4a787b3152a241434a823304520dbc48988f90fbe0edc04386770306045c35d4a9b8d160dbc42b88a1099212bc32389770d4a1db44aa4a95844a1ecc44788f9045a244c1dd8a8f0426317a547c8dd11d6030415c82bd05b60c841e9892703da33fa3e7c071015625340a9801b0f7e1f3c3ea880b09921a2c34a864f129e24143d9888f11f209ec16d82fd05ce249c486821f13e22a26024804d05a5299e46e8071015624ec2cb894b0b3224cc294852b0a5e160c3d48a670fb61f543e087ff117a24141198229122623e41db86db010e060c3a981d304260f4c539c19911d5299e49d859712961ea446e807101561664499858314ce089453989051167135406088b294e708cc34682291226253c47c83b70db619dc39948b391ba135445e82b9057a23ac3fd82db081e269445980f094cf24ec2cb894b0f52237403880ab129a1664499852b0a5e160c00d87c50f7e1f3c3fd880b0992193c45e89050d1a253c50488f9010e0f0c33b818303021ccc10986db02652826179827a917b1ea449d85290a5e160c26a88a714be04cc1248087157117f6053893b0b2e252c2cc8933000a000400885290a5614bc2c185250c4e127c46f80ab00e217f4314862f015917f63138525000a127c46f80710156054c2fe886719e228244ad868f117e089411882b911f60b6c04383c3117a30d2504c86719e2189c3d488a7122a2824513c239117d282631389150d0e18cc4ab87bf1016223c47d824905720b6c1908281071224a2453c4150db61d4a447c677063a1aea433c2370d2622fa2fec62711be02ac002852502a60304061821309aa))) (q (ReplayFast.packedGroup 6 0x2ff65608a1911112ba62898ae897f7032c3e84bf5819602bc0744bd98f6e1cca5e7c08713ed2efe2cc8a4a97731b3c3a04bb18d5e18f43554ba385661f5440f4b9f841e2e7a384c5910e112e5e50282809707202c13d4b77863e0ae25b6c8c50e952d261f48198952f1e44181847a946716bc54b4a059466204a149c4cf140a1aa2026c29b009a0a4a5a1c21b07661ebc5d14b2f921609fa1ebc42107ad2c76040821b02052c5e129827a91ef0e641cd88f695d3026c07f4a8d82860d723e9c39505fe1f4a516c03502e524ae495860c91fb044c0bc48d581621a3461948cf934a298c45548cd992e03c2449c4730301222650f8178910f124452545318b2614c243ec2ff04fd1c26306896714951b061c188928a6314c429b8a8c895b0cac360449f8cb622144418b8d14321314325871a89331e3c2c985350a7618345238a6c82d725ec13f41118e5615c439940f39302292a008c93b002213ec25689110f9e001429284e709d6139424c8b0102d633dc466890309fe03cc4a6894f11aa04444a585970cb612e44a986c70a7a22dc24f893302a616a410e808103060dcc58e871d0de61e0c48d83a7124d127e03a849e89731eb416386830d71127e32d85970a7a2a7445b88570996192c58e871307361da424f88f8822325343d9828b02be1afc67888f911320b6c18b822900ee24343e48253102209ea079c7cf002224ec256852509322c04002816b19ee233448184ff09ca13ac27484e7122213ec313895701e624cc0a985a9043a02040be8183020e0dcc088894b0cce165c365853d116e21cc38e82310ed223ec24fc3290d7d044600884fb12221f3c27384e909d6139449d84ad0a4a1264580816b19ee0014466890309fe189c4ab80f3126608740a980810b52060c24f83bb0dae2452079c62712761664088807510fa202c25c894b0cce1b2c29e80f310ce231c112823119e223ec19182c7056e1afc4ad83d30ed21d2a25cc0750c4e1ecc145815f0d7e241c44388fb05b60cac11b8889125105ae49d8011095a149424c8b010f9e139427584e909ce001448884fb0a0613f448184b913a21c2451684dd1266160c4f486530222252c467894d129e19e447c8073073623f436186c70d9e254c48989ad124e07dc0bc87ef0fd61f141428225120a0c8c0b548fd8a7a2a7445b87eb0c2223f449348cf8ca6189c36589570a7a19e4439823111f512663e784e509d613a42738005122213ec28285010a0e33dc48184b90b4a1c2426c84db1266194c02f804b18860444574894d129e23e454d894b0736166c58b8b1d0d861b1c3678953122626b424c89270ff207cc4674b1d8a7a22dc38c4b178dd21bac622895495d3189c4ab88fb153608c4574894a9603237c31388dc95d31b2c45f4adf94ea1c52562c7bf18c52a56344823710e52a3e11087b70c49297e38e8a41938e0a0250ac69110e5272654e87ea8e8b27ac3a2497780e605e245ec8af04562002459c2810c661aba44dc0d915bd21ae08681788eb71ebc4a94745877e1edc3984741953a2eb2318c44912a918461cb8a6c82b3084450a40ad876e284a029c7df01d5006e3c1871c80230044488401585fe1aba008c0ad0002004449d801b0a6e14ec299852d0d86149425680050f9e00544a586cb0d9e1b1c4a6891312a62334481865b02b2020c163894f0cfa014c03a89330b521842029c083099e215c4b288a30c6213dc05980b511d6241410b823d00a518c61b787bf0d1a0894482831b02d518460a9821d076e060a163c51706521eb435f4159929a23e432e8077099e215c5c68285116a241420a87530ed21e5c3d88955181a04ce375871a802b001405680010022006c29284ad13d600543a08902802b24ec4f587cf0a6e14ec299852d0d8614940ac894d002a057c4a78657026624cc03a84cf10ae0b1c05280b3016a23ac48284d50636254c15c86d5047a244a163c97506de1a2c3468953120a1ea43a984d507a6103c475892703d206620afc5170f6619dc35c4015929a1f3c44c88f900ee133c42b89a91022057c4998285120a0a2c4a782c71482249c1ca82ff00290b1e142890506de1efc345822d12a6244c3d488a68517145c3d983230d7d0a1605a82290f7d057e0a9821d0102226a0acc93b13d614dc29d85330a4a189c31886d70da218dc48a895b0f52229c48380b50fb61f0403b807511f624cc099c15311c102b600080111276006c29b85330d86149425680050f9e0a1448185a509720a2c056894b0d961b3c36388dd129e244c4a980ab026624cc036815f011628b40ac8417082a23ac48281e70d1a0bec619415f929a252c4a786550cfe23e426c839b02b20f4c20b8415081623ac482892704521e344e441598ea618443ab413389721694384808909be19fc1db815f0c32184c3a840ad851624ec2928005003600040088285120612e43e785370a7614cc256813312662ad4056894d11ba253c47c80ab00da196418082c706de30cc3ef88a103a607cc0ed80eb0d52249c47980c90d2e17cc0ac81d108962552163c7cf11ba02ac47c868b0d1a254c48287a9114e13544898249045a297c3e087f8826724ec29284b90b4a14dc29d85330d861c240a9808909be230432980ad11ba253c055813310d622ca099c68b0d1a254c48287a9114e13543a881330c2605f2056c6270c62) (q (ReplayFast.packedGroup 6 0x33dc49983bd043e31745e781850182015c083812708de0a44112824b05760f4c2078a73001e30a2539cb010a0e02ac69689bb0fbe13b4250897514e534d665f8911002200143e78b010156185c6218d2b19f22f644a582c90a0e34d467b8d3b001e01b449983bd043e31745e781850182015c093846f0522092c15d840f185334f431388eb1852254a69ec8ed12b630a62ea8c289a770b245808507122202ac65f80111a5a1f743ef87e10fce29e44f68a19146234dc4988d39129a243437886990e361c6435487690efe1b0c27789531a4a1d4269cc2c90a0e02ac31384a10d0e1abc61987690efe170c4ad87550ea2103c3618a95952a33c269bc26516aa224416880c901b210742248d390c4e246c4798d3712a934e648e88f512ba34de0a385ef037134d665f8911002200143e78b010156185c6218d2b19f22f644a582c90a0e1e2c66787e71a5a003c0368933077a3174060846f01da03245aa8d2f129a243437886991a671c6c698ca75163134be313868711da1734556446f960224c417d826516aa33c41688051057611bc5e74d2d960203c4074893101922d525ecc3bf0cf60a6402d8ab509c215345ec851e9a571f3c19383490cf21aec35e87690f721ebc3d184fb19ee161c694894d12a6255437885cb0bd2309c441887f1432232c38b86c912260ec44fd8acd04ce243448d8435138934a631384a11a4f2f744ad4617800a1f3c4888cbf1206185c28e8c4519f22514677c58b1a4e252a4a2c4951602140403880ab19de2514683c96505b6341a693c3bf0022001465f858d0b0a24cc67b821f010e1edc3128c498a9606124a2c4951602140403880ab19de0d1c4b280c90fc22d544a24c458e7a253432b894e8e7b189c62446178f9e244448184951602140403880ab197e004419383490b16347c32984cf10ae2e3445a86170f7231144a686f113221c643618d250ea2254c39f873d06dd34962e185d706de1cf44a94c459222189c6228225046e08e467889151a43101c15b4c458c4e32fc2c587cf122212540388501099e2e3445a87ef10ae02ac00287bf020e34846788c4512660ef410f8087030931166228177122a15a45158d238d861c62690c6270f9e1a4c22a88010b861b0c3a88d008c2f162c28d86169a3f1aec35e87b90a353476180806f046219943e54d1b8b0e1e042e5871b148e309a68cc44905a9345e20782ba98ef018c3f3881318ed345653c88cc9a271d1428f4d118fc225e4687c27f0c5e09da686c44705a9342e36688009a130f043db821f0e6615243124d078fc203c2524ca7d0d51266e199891e8f8701ec07489d50fc2159c3e1460f8c1e1d6e49386271251183e3e78911160202ac00885430a7e15142c18cbf0c1e16c42dc89e91266252c0368cf70a0a1d6c4cd8627129e0b243c58ccf19821fcc18082fb188a23e46788a2b1225266e488806d197e25344ab86610f16333c66087f306020bec62288fb19e228ac48a475b9602244403687cf015632fc4cd87ef0fe626944d38a9901e20b6c5248627128e1d6c3b487811a051d6e4d38ccf184e194c2e5875b0d7529264a6894915b61da43c0875112b5266e580891100da1f3c0558cbf02ee05e4622813b02820064084899b0c4e244c479891b11d60e74221840903fe06a424283210185266e4a68949122a266c4ad878117b9183e3e78911160202ac00880050a8614fc2c18cbf1206140424a80710c1e33bc4b28b8d0fc21fbc07480c9149203c44a582db1a0a255c180893116aa23ea682c6271322253c3b4877f1a071d444a942d785b62c044ab88f5123a0c04498844305ae23ea524c91100e2125400885430a7e160c65f89eb0b7624cc0bb8a4919ed33be52584cf129a31263318956949314042b38563098e25944418c490c16172c3b4875112b6189c4a9460f92222c0448180710f9e125428080ab0b0632fc008860f126616d42dd851b1296185c16d8327064203c4079889919e21f7c47d8cb50509185e35e86bf0ca61da44c88a491291183e3e78911120612545808501015600442a1853f0b0632fc291816300da33bc16d8cff129616fc3dc87510d761afc32986170c1e133c1a38b8d01921fbc45a8177026a04ec0a085690e32340431388f318b2246a680c94d0d8a256a67fc9eb0f6a146c35f4adb95b62f1a67dc13f02ed33d64d3860694932b74600855f0aca2922679c40906a533be03680f1176a1f842b38ac112ca05e400c84c699cf0bcc1404add92ca2e3444188b515b9335e2f48954999f269c54c8adc94570ec411e8a2a998303c45da87e70ac62afa65fc0111953148c60c4ca182a206023acc6d90eb1325e20b875899072324409468584621a145cb47cb8f9603c2634c12115f9318e2dc808909bd013e271804f09b131864b3860298bf0f042dd8c5d82420844025c17f0096061262dc4190eb129ae535846a98a716d410981210309313e22585f50ec53116087839302f125a64b486049883099c1cf829696430eac5904c3d989e1ab24b7c2b312de066261cc9eb0f661cca61ac64f04f530c632c82530d3209fc4068b1996321a9a615c5f10f42188a614c68b0efe2ab260bc3e9182d03ce07980f098431c0c2c04c178ba606625c8c69716752a9e3e68b90858b2a9c1624c0d820e0662604c491096a197c265488789fe221a553caa704fd) (ReplayFast.packedGroup 6 0x24cc62e80c108de20e4622837b11b20c3418c8d4319e21a341198d2d001e34bc4a688eb0d320fac65886a891b33114008800518ba0b2448887cf015632fc46c800f1a5e246c1338b210522087c1258cf705761e2c2c3840f1342254a46cc7cf015603c43ee87e714f227b45188d391a6e246c4758d2d04ce04542778291044a26ea41cccf908de317416487cf024e23640c2818119e2087c02c868d19ee147c3c584db091e2ab4697883888df0b6c23749458f9e02ac0368393188a251407887dd13da2b34186831914552b364a287cf117634dc515ccf10d1a34b24a2c2db05f622ec6784483997e2444008800516021f3c0558c43068e33e4291867b17b20b6c18c8cf10186069c346872f0e661da43cf87ab0f6e120c23f870d19ee147c590804f1266123c2a7854700da162461981a91a5220e62e688ea86931f3c05585450a8616c42dc89e919ee24cc4a5878b00da0e4c1648c45145633c434682fb198d0d1e3e783270692350433c86bb19ee2b344fd87690f5e1e8c2c38d4304ce34a44aa891b129a1bdc34e843510710a0e4888b010f9e02ac65f890300e212541418d1b11320d1c67c830101e232d43f0823112ca253425884c8868f240c14188990f9e244424a8b0100e202ac65f834712961a0c2c58d1f1a0e133a1a3c01112222c043e780ab120601c424a8283128a226468d84ab000a0dcc65f8347126631740608cef049231141168cb505b60bcc15c8cf099df317436e8127135a154c2f18a03843e012a1a3c7b50f9e244424a8071015600440028373197e148c2c6838f099e0d1c622896501921b743f0872d01e20b6c1738d431a320b4c134870c928b240c44c8d1b1602160c26789650fc203c416d830119f233fc474c6831a3d0a0e4818005122232fc50182830a3a33bc4a2428394061f3c4888903092a2c0403880110a4612ec055800506e632fc1938d1f0692194c2c584cf068e215c4b280c90fc22d540788d4305c233c445d8c4507260dec499808718ba030415c822505061efc02e811502a223a245dc4071175280e3e789111206125458080710156004400285830a8a150c4a283271a3e0d2432984cf068e259406487e111062d540788d4305c233c469d8a2b188a0e4c49985b519ee146c50186bf0b961da469489529a872434313890e988b24543138912928b1f3c67c8c4512892d660278b589a7b05340bf4d1d8baa1f6a4ebc9d70d5d34560938180996b01c407889bb0fc232d44b2893c998f331c35749d79a2a22a230bc66b099d183e038866713ad0ab620689d28327183c3ad87cf12222c0405582ad1a3601bc30b82db032633e42838d1d01e225343f0865912f21f2c13f822904a633c4183890c83270ab430b82db12222c0468d806f0f9e02ac0088321062a33c40618229032613ec27484e50a0214144818cf70f722a6c35c894b0ca60a04562880b020e26f415983d31a4234ac4a983f111d617644e94d2b8c4e34045864d218bae1d520c9c911045201bc3e780ab01e21f2c3f0897904ee190c4a6890f0cd218a40c9824f12960ea448e461792222c0468d806f0f9e02ac30b8cf90a0e0c0468e894d0cb21f2c1128229045a33c469089129a3723e431388fa8c2f1f3c4888b01015632fc00886171a6a252c6a08cf70a0a34ac69e8d45129a23e4378806f0f96346c1148d429a8b189c47d806f04621f2a69ec6171a8233dc69a894b0f9e244458080ab197e00446958d3d129a23e437882f31a36350e6788d3b12a534f64888b010c4e34f403788fa9a83144469fc7b90d7d34f665f89110f9e2c040558d2b0c2e34d44a580110c4e128447d82f305ce08c4678890f1a7634044ad868f10021f7c40580e904fa032412682d29a771ebc68b840f018217743aa4d358f6a19d435d4d2b8f9e194c35d87690f721ebc3da8cf71296161c694894d0cba23e230bc7cf12222c040558cbf120601c428084951132185c539c0f10fc2259461146179a3e1a0c3da86bf0a36240c44c87cf12221254580850100e202ac65f8617129a23e425882e70992243442a896515521f8407480c905aa0b4c68c841d088e1104126895511e6246c37b87c3828e0d7230bc8990f9e244424a8b010a0201c40558011000a32fc31388fb05e60b9c1188cf1121e2a2430b893318be087c060885f04920ae230bc58d0f86133c06484a393520b4c408824d04f90ab63e78911160202ac0088005197e185c6218d2b19f2141c53982db061a0c6467880c30d1a0ab44a582c91a5a003c006806d12660ef462e8d2f129a243447586990d5222a445084f9137a170c2e685d5056633dc4a983d3094534be16487cf0c4e34f46978cf7043e1ec42eb81850aa21d42697c78b1a5d34b61648507015603c43f38a79146234e4354894d18531a6448642ad863233c418682db197e244400880050f9e02ac6218d2b19f2148c1df867b034e1ccc39787690f3e120c3868b21055a01b449942ad8f9e1a342838911015603c43f38a310d561abc31e81931299069e33d854d0dba137c125805b052d064e3e78911015603c43f08ac10fbe26f40088005197e189c250862f08aa243c3df82b3055a170c08383d303260a74476892118ba274c0d3893319ee062c2c48177027623d2539cb010f9e32fc4888011000a02ac30b8c431a5633e42838bd912960b2469a85870b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x317c4a5865d197e33dc2c381210f9e2c042828627122201bc481851b0d06125452589a91022069c62e88b106e60e9c62289451235069e4888b0100de1f3c2828495197e161c52589651146197431380110a7e150c0d38cf91a0a0c043c583910d5e311434584090eae254a0e2c9111602017468d806f0f9e02ac008800503a632fc4a684a10462071414789330b6a219c044889b11da075447a814b15c205f452b837307820ecc083854b123a252c62287bf0e7e122437a86690d9a22bc4ae8cf90ee61c5244dc5b50f9e317c2ec8c5d129612241b983b30cd233e462283010d0e1b345864867802216d4488894d04621f3c250806f015600140e98cbf120612ac280828310ae1efc083868511da075408a88f5188a052c1d9817e8d0b16d462f85d918ba154c1d986e306931ec416bc4110ea90a3e68d8911129a08c43e784a100de02ac008800503a632fc0ed81e711ea23b42ec828f120616c41a4894b0cd20e6c16b848919f20c043438d2b0f623482244c51116290d260e981db11ea079c47685d90b621cfc4ae894d04621f3c250806f01561edc54d862519f213ec18086870cca0b5c3ac895b0eda1abc34288a902d21f2216bc7cf129a1284208840d0812256c6788c450da6219a147cd1b04621f3c250806f0156140444c828310ae26a43df881102d20a0413e82db05ce093444d8d42838b253402e8011000a2c040e98cf703ea078c0f7893311ea23b40a58121038a072604485b915f90716008800518be252c09087cf160233dc28289110942346c0378cbf1206146c341828312ca228c0e28cf90d721af40d384810a7e05fa0e2c6690a0a0c043438a38834f1ae435e832108fe030c0d4405d8022001458081d305ae189c1a48cf700ba24cc1de80870b6a060c629814b11d60754479405d80222c0400282d70c4e0d2467b87cf03a632fc29181db03ce23cc47585d900ba16c439e8a2b034e1cfc67c894b12aa1c1c28386970ee6163c37881c512360e1c38d88b514c61ab416d8b57126101760088b01000a0b5c313834919ee079c47585d903b623cc488806d0f9e074c65f85231206140424a858d0962292c5c689fd12961bc402e873f0e0e071448d83870282264443787690bce187a0e2c3a504ce2dfa02ec01103a62c0400282d70c4e0d2467b81e711d617644fe894b122201b43e789030a02125465f858d1496215c4ef85230976076c47980ab0a8a150c02e8d0506e605a41c987bf188a0894679405d864e1ee468f875112a6289c24681a509120a1c14781c9038a0172513c3d3081a10246788c450466043c1c986c9068927f64f58acc8693074c0fa81e312660d2447942d78022001458081d313fa33dc16b8933077a021c2da818318a6052c47681d511e90b5e0088b01000a27f467b89110f9e253425080ab03a6076c0f3806d11da176416b873d19f21a1c51581a712962a5451389d301860c6445d82b7188a089408788bf8d9a22fa513c7cf129a12840838551025a1d5c6228d01144d2a563e7894d0942104420684091a0233c46228867821e219a0d3c67b034d28ae39e8cf90022001432982c9034e252a39ec3271a81069e2d8808b17f20efc3db8bd90e660c640d342d78022176447a8b01122201b43e7894d0942001465f89030a02163454a873f12ba1cf4267885712ca2e3445188b5159a252c3768a2b19f21a1c3b98bc70d5e0e1c16b4a2b864e1ee451586c30e321c4c1b9876b091a10444ad4acd97f21edc28e86248e7b240c329873d064e347a54acb010f9e140400885d91222253425085450a8627ac4a58667099e215c4d48a2b19f21a1c54a89d30eae030c6808319056e2a861128800952b1f3c4a684a1082210346808a9494571f3c4a684a1064e1ee43a88d0112b61a3c4008237047233c445d8c4493fb074c0fa81e312660d2447a494584ae336249ec77316251cfe3d289fc89072a7c13b446f963621545f54349877a021c0a58ae0868f018c45488a314f225e463980ea868323ac63488f2850719ac49e861683270acc55083448183064c3ad8011000a2c043e780c10a021414283890319ee33e46a08a9b064e252c2418d1a8183244458087cf01560044002837305060d1c68d806f0692120c4a5846f19f20c0407887df0fc225e439f89330112317406083410dba049c42f8a2b030208142038151031a0aec1a7833b08ea0f321a0c011000a0dcc62e8d1b12221f3c1248c4506ee08b41a08cf105720af4183847d1a862c8c46c891c868308b44de868d05660d041f58285094223aa39fc9110f9e02ac68d806f060203c43f38a310fbe00440028373071e0e0c62286dd1456101c56683071a86251425082310e7d2b363e780ab00de0c0407887e714620adc1128acd09421cfa566c91b128a350c1348890945726f4488801119e2091c114868d05660f4c1a981070a9604b414287570942254c1f888ea928b1f3c4a686590d321aa4356868b0ed21d4c4a948d98cb22c5a39fc30101e21f9c51887e10c4e1a1c3328c3310e21abc2e1873f10731d5c4ad448386920dcc1cd8385072224cc6228089024e06040a8891b0c4e2472237c34906e619d43da87330a9a154436e8c45071e24cc0448c9118c50d262dc89e912660e6c4a543478506244458087cf015600440028373197e310c1a38cf90692120c4a582c9128a) (q (ReplayFast.packedGroup 6 0x2da438c487d8cb221f26e3c6f70bd226da237c4b308dd37164d58bea932b10944ca817298e326945c68c70833f032c0cf4dc3877e1e7c2454dc1873207a40bb4cdf8072337a6dfc5eb10f536f63d086be808f213c02344dd813a137243ac87509ce2aba2adc7150ab61c726ddc8491652343a6dccbc5045e29026dbc9a501dd36d632c83010d812b7e56f86ae9b671ec42ed861e82ff0f0410f85bd02fd36c63eb886e88af17dc22b8daf8e0a1d9a6d6c42504ba0b2a6d5c3d508c12cae595871a9b5307e455f4da78cce133a6d2c65b00f5368e32f827e985f26945318c2e9b430bfc1be897297a32f4441d4d9f896a133246dc5a10f16236a6cec7730265366e12882e904fd31be3d28c7880f701ec2d184cc90fb096443e4c218fe229e46374bd38b4e3082401cbd30d59051e0f181471005366628680650999365e5b38c8697171ddc1cc842d171503060ef80c09b2b02ec04680fc9b27171424e836e9b2328dc04a84de81ef0e6407b4ba98c0e220c43f8ac113da2ea200fc02d003e136a6c7c78b0a7614d438e8a4711612be60f8879115f1363631f87168147141405580dc8143028c00180a09b17000c46b4d898b0e2fba603c6770f361bfc1e18c069b0f05dc297816e93cf04dc03089e6974f00d45d34d85885a1a741654d83896e04fc3e847d38f221f4c5ec4d818a7205e24d0c7851341352e2048d4a89b3136401184e09aff14dc38e4d7d8a5a1c526abc1f91aad35ee04a81849af3101c12183529aef0c043574d758bb208643124a878bba2a1a6b9c1d30c3935c62ad8714855b02fc1564d6f824a16d42a94d6d92f609da6b5c161030135a639787ab0dcd359e25384de9acb140405880f09ac7048c5094d61877a357e10f8a389a0f141468341ff8216079c0b941cf83fe073a6aec2071471356e36f83529ab307ec5774d578f1e11a26aac59d0c15354e4d28b8d14ae03c2534ca6908d53546367838d14d92ee608c8bb89a9b35340c14d4f93e2353600f817e9a9707fc0d44bcf816230ca0a9c21f02a616a45e74ad3877e2b4a6a4c5b91a29351e0fa807901dd35161b984629a77286c6134c9183f21e3c6484d398b8e183269bc7b707821cca16bc7b10bb60b5a697c157190d34b620b83529a4b02bc2e88d249a5704ac4594d2987f60cea0e7c18b039d34961f081989a47175c2a94d218ba212443ed4d1f8efe1aba683c5cb0c1934161df87329a03220c3f081f5157e03c267fc5d90aa517262e481ef116133ce3bf86c90e3933be1a9835107e60cea670c203106d3366104883699971b742a94cc7820603fc18f80c6996b16a40be4cb18646031a62bc50318ad32462e2860c95ab034c56a4c5d8a82138262bc8111026286c518860d09e61aba5eac42b0bd62f5250eca1d0c1530d60a78a3298631da435c4be38f120e540fb8bde97b307dc3064a7794ee204a5bfc1df19c12816502827a962f1e9c35c4b1584362bf60468104956716bc5594aef87562f8a566c129139d29560aa85af14a92afe27584f50c192a5655f87f294af13ac27884ce947316d4092818494571abc40682789217242c13e4a278f1a0e6423449fd87d211aa4a2c0d3041603fa49ec9eb0f521892498c417199524463c6871a916708fc05f80309163164c3c5860c91370ba461842858b12077c14248678d1e1b14400468594821c6a244c6c510e50a3e5948a6311650a1609d817683931a641298aee838b1edc1e0848c834f199417a81678456261a0b2c5cb0f02309a061c05115c1030609d817280bb03043ad8011000a2c043e781d3197e017468d81c50c4e069c0b285b102ce24cc04480c311d60754479814b02fa2b8452b854b0a9e0f0448d84890e7e252c12b8cf90cfe255432e85070602137c257893c818717640908c5d15fa0e9c1d983f7066e0924061840d034a0adc0c884710795059e00885b10c4e244403787cf0156074c65f81db03ce23cc47585d909121cfc67c89550a0e0c0432c86970dee059c4a5858f0736315a0b3c6970cb200442ec862712221f3c0e987b70c3e179c0b38551025a1d446228953071e08b43458281101a1aa20b3c6970cb224443e78cbf002207240b3848f09de154c35486dd114631144bc838f050107261168285076a31120b3c6f70d2e196431381c902d205b40b387bf0f8a21bc4058c3483930a040e4880a850b0894114822d19e2311420686dd06a507263df8281021e204c6228a3114021ab43b6895282cb069c0e2862712222c0402e8d1b00de1f3c0558011000a074c65f89030956140424a88990962132442b8b8d116a059449985b5039223ac0ea88f302960a140bf83730782252c2c5828f0de226446928718851f189c65f80110e7e255437b8d230aa50a1608381270f7e08b462241c982421a120b2c9111602017468d806f0f9e240c24a88990a02071465f84b109922e3445a885510ae069c31381d30022076c0f3858d11e623ac2ec81c90e7e255437b816512960e6c4c887190ed21dac3618d0282cb1f3c0e987b70c3e179c4db816502820a1448d8cf10752110c2068486839324445808d1b00de1f3c48184951132140465f84b1099226a440880110a8627ac4a586830736341468f82db06420a041148cf0834f0714313805d0022001458081d319ee07d40f181ef126623cc475814b0242072468d8011000a) (ReplayFast.packedGroup 6 0x14ac5f24eaf829e081c2b94ead8cf2027c14b4eab84420c7c2464ea986a20d2c20586e097e72fcc73c4e97843a3a5a730c6d91cc138ae10e8e2a9d4f107416846898d1208dc5a04ea5829e080c6a64d4f840a053c6a74ea38dba33ba750c1150f7d3a7e1208cee9d3b049c1a84e9b8dba0d4274cc21b1d2f02340c245ab8b5619ec3984e958b5619d43984e938f6a0cac2464e91864a2ff610a848c83670cac0d94acb8b4205e45fe87f30a662b2a54ac589152a324a6adc12f1ab53a3e1f682b29ab7102c6ad4dfd84520bc46fe4bc984420c942464a7794ee09fa009c909002603c25cec30505712e262c78141070e2e245e4409d813a144c5ce4e8d86120b4a745c099061e0a62734c5171cd139663c88e588e571c043cd872a9d131e2c2c9871c99cf089c6734e879582324a742c6690c213a0e0478e189d03053c45c4e7f843a041273ec09d0a2615ba2e9c5d3153939ee1408017192521a620981a8906b0d1443488349cf307a44cc4e77842e1f9273ac2f703c21182342c0730b1e1a12739ca3f16e9137633c84dc9cd708a41788be300e639ac42449c7938e2c9264bc6df192d39c636f87509cdf01cc0848ac49cdb07a4039810919261fbc735cb291bf939a610e8a210c49399e3c88c269ccb2edc00b87ca9cc708b46ff4e618f521cca72fc68f0da6200272ec36f1102309a72dc5890fe2286c72c4b918ef62e4272cc1f70c16158c0bb4e5785fe2c943248b189cab1e3c729c4fd132137be27f8dee9ca3298c5d84cd396522c924d1c9a319a5393e2ba861c9b4f165c24b8da69c9b01fc30b4e4b8af23532724c21b030928d60918a348a6314c45264e478d8a156a6c6ca191b1939160bc8a831b19390e1948e41811e041271fc6d30e9538f64f58ccb825e332a71dc125012600c271cc3e70b8e1d2a715c08d147124f62eb893c9a0b1eac6824a298b6228a2711c3b3081206142a183529c2f19ac5b28b70975304dc5d446918d8a1a426f3c5871c4537863338de697ab19c46f041478bd6051a3e9c1f70fa5183e0f28bd48937126c30744b98a2e12e2444c59b111136e61c88db89797164c5e548938126224a623c22f188d31c62808c709bd71e446f54cb380da32ca617c507185d363e2c98d8e9843018461049e783b6279a6a9c5011aa534062828d00839319640e4428f8cca0a3a54bc1f9152d333e2c38cce91ab0bec46a48ab8a0622aa706c5771c55374e03a8e0c8907089c2414db38a0a374a6a7c5af1a9d233e28788ce981301ac604496d80c225b209cc0930271203e0ef880e883f0dd420f4b2d870a2cb26cec5031c71358633b8e16833f01840cf4b8187222e02060c589018134de32a8d9c814701bc0514d098b7634225bfc58916fd236617488d889a3025426849898b6226224f9c21f13e510f610c8db2839f10f40e745bd8b7a34da68cc0931ac1338604c8ce095670ebc5594d178642345a39fc20d0e7d2d0e18a8d18838b087c0e24b21810e2c82574c32b16851d9610e8ae882b31e943b2411f823e0562470c5bd11c122ee18c88ba948b148c00846918cce1a445224e398d16172c1b7429584ca0a5271bc6eb0ca138d611a83df14b938ce2cb871d16d2306a718ca37169a05f2717c0691b3d38b62dd8127157138ae291856d0e621ca41da86e69c5310d41ae4e27872a0b9468747e384861f8a712cb670521388e3c784691096211c4268a1b1432333c38d84e71c4315843034d8d9b1a1c724e4c9c902f1387e2a486e4941308ac3168a08995b02ac6564e1d81260f0c509433b866e0ffc19d4bfd8c1a2ff44414e1b8f02341a636c061110a220c4d28ac118da03a270cc12b017200c24c4c5d70a22262270bc3c30f4e1b643994e1588ce212442289a515f62334273874a9c271dd437787169923164c6484bcb8f1e07e45e58c918a0a3242449c29b005e00ac4494e118cf214546fa4295860a0a52707c62711f1307e0388c1e9bc71f9c51887e112ca195c6f14e0d821e167c0bc482990520b2a705c08704ce0eac14c4e0987c21182623c6cd188d381e1c781789c0b02ac53c87c909ca03c2701c97b01d526fe15989bf01d50f6e1ed84309967043c1c581f3196538061c581f3192537fe1c48dfd84ee190c1404dfb84ba278a6fcc3ab04de0a526f9c2331be533062c48cc09bef161c3c78cce995b043c1c5806d03e632b26fac3290d7937ce1ef82b29be310741654def8f1a26426f6c8b5171a132a485c073071e08b412b890b06f11f160b887ef0fe61f144d384e509da18124cfc99f08d537ae346850305f20acc40f8de994622ec2241c38907be0bc42414de787221b3440085658b16215c45784cb0aca1c62584cb09050537961c48b0c86f3043c1bc814102e92db66748b6c996b087465a449f893e18326f0c2ff09fe37841404de38992191c3564de1935613226b8c6730e3130062c28c00978b1b3433483911ae22f126efc84d08c5377618d824a9bb7291c3054dd987c61e2423248db8caa236a5ffc2850fe6269c0ef85eb0b122ffc4074dd785ba089c13b4dd580c207d42c48cfa9ba716240fa813f00c205dc4b687f309ea269c5bf4dd187c61e1c2354a51810229426e7c9a511992b7656e84cc9b7736ec2304dcd884a0bac50b4b1d86562c7212dc25b0fa1372e12a837d06b92aae37a8aaa858b0b7414e82c49b93))) (q (ReplayFast.packedGroup 6 0x25846e94ac985fe2b243248f7e808f04f413086f3008d2b2617f86550f1a2b4432a878d072e2b247bf4f2f85da3cba62ac6490c9a3152699c4ff1a653dfe3c683971e393df634682e315592d6e035825905ca10ac5ad8da29ebb01947ae4dc38412112c6e14f7b81aa0c5c0814e6380de0bf47314f3d8b8e3cf27bcc37704f937e66fc829a9e770bdc79d4f77888209a416c40f38a0201c405580f2893f13f424f41338eee04ca7bac50101e53dce18e804c9ccb14147324f718dd61dd43894f6f915e1c4a7b6c5970a02292a7b5c25305ca2caa1adc13d06b53d6e0fc82fd072e19cc7ad4f69883a1d9a445c88b17b13d7632d8d9e9bdb0e543c78dec991b08246464f17870e3c5a5e9c09102092a0e32c8a8282b717cc0ad8bd29b333d746cc4edf83e62fc26d1c2591b4501ee2d1807a86b709541ad418f8be60e740c74a8384b23b7a435c59b10d62a0c00d49fd8f0e27f2516c86b03d228b24fec1e913f93d9e01d80ee80f7372403d4f658412122a7b1c6f10b1621dc4d48bf69ec30e5c5954b3b80ca2cea29cc3990a713d7e1d582631c4937b632e8dec95fb087457e4b4b97862d2a7aec52b09912b2e1cc8aca9e5726940754d81811a3caa263c883158216640348d81098d3d6e2858bf09bdb3d0c13f4c21984222a2640c3951d76351a5f8c06b19021f84077803f007a2fc2640c06b12ca25e46404d7f8d32225a444c097118114e62cd85390fde1fcc5c68d7e8a73166c0bc88890a7237b2565c78f03ee2b2a7acc13703b6361a78ec65d1e3935fe54c8d7f099533263ba8cc8949f293c3524c3d85fe30f2406c6af101a261a6c6c03d01d50fce2cc849100ca14046c687ef07e6361a7abc7d710760d7268fc68b1a3d3d5610c848c9e2f04f437981750a761c6251dc417147534b64b287e1171a1fbc08680af03ce3c5c0b84c4b825234b21f9c03b0086312c63a41cd8df22c6a0c7c44302b6083424281cd07e610240c74f538f021c7200dc6c70035131e2cc8069098d3d4605c82171c8521ae0f4886a9e9f1a641748b189e9b124427e8f4c898f22144418b8d1582131c0218d869e9b17140fb87089e3f1fc478f4f1580ce3c5413f416b80ce0334173816b1a8d3d2e554835c9e931a9453a871298cf166c40888130fe22a640bc81770a7604d463387189e8f02bc4b64f4584b20bf413f4f439022204c3f88a99111134c632a86971a6234da79fc06b04b2120a6c6c065134a363479f4f41829e07ec6a64f3f934a2e3463a803f098d217632f885c9e7b1e243844f3b816223326c6c4f1119914c66c6888289331e3c2c984990a613ce612882e504fd3cde1d381551a993cd632287129e07089c05b8f029ac7086c04683b31ac534ce17f84910cae1e342cb83970c9613145c68965116a228c38d86451631192e323864b1a653cce1bd87189e63048c1dd8a129e5f1a6458c40ad824602b2796c5c51161299627784ed14ca2ec265cc1ed1971029e05380ea98fb078463e4bcd83e22f32795c12315653ca60be802501fd3c9e4668f2589ee2ec2786cc771e1a21f2703c1131c0d3c8e03287089e43018409b8bfa9693173c0f9810d015e2d2278fc53b02f129f63548a7d033d3c76595864514ed3c6e1ca887c82df042c0b74c6198c2367a78cc0a50061304e0358c129e2f00ec0744c8583be3212664c39b0b4219743758cc89e2b30844084f13984222da788c3e71339217612c84b510b93a3e05882271d1d3b3e364874a99bf04ac10a8ece95ff167c3c881f700d213fc1ca82ff0ce21f4c62b84f309da337c57f4a6994d21aba787c3970e293c364088a3114f222aa785c6490d513b662c281f91db13c262f58db09df7140477d4dc58ce6371264acc9517d93b0627882b293af02bc0f689d69bc71e1c0f68ec099471f9c6f18a3119453c1e1d581609dcb07b47724de990261a2c6f44bf180d62fc2782c5eb136d3c0e1f58ef09e031a647794eff824a0f042dd8e989dfb16142624efb83de02bc0ae4cd18a061e146684edd80d63b7277cc1f11d892bce12f869905c62bca77bc0eb09ee1aa277ac6990cb20ba47794dc580d6162c6e2827e9de72c6c44f8b189de32a7c13c4eef84be1a6423742ad825617641564eed864a3892775c69d16353ba60628030944b05cc51281989dcf04ac67f4ee5815e2332488c6f112213b8e0f98bb49dc31fbc5be4edf860209fa76ec5851da13b6e3bc8ca681cb018409f8855171a26a43e887ef102233ec072827e97d716345f541c985d2072263cc79f18f13b66258850b13a92a165428cfa9daf1a6412f868d14193b563c28d06997b221465e4c1384b2197c6098ed09da717345bf4ed18cbe367a597cb2f19f53b3e05c8a86919f14140fc8659119e22147334ecd8f220bfc5d84e598962162432b84cd171a1fbc4428e589743197c5d04ecb8cae367a72dc1eb179903b6287830301d9181e50d87f103ee396c0bb84e70ac6181a764c0b9139d3b1e0fa8e1a9d8b140c2e68e669d871bc425b858f027e33ec3f787f30fae2a64321871a9d8303c453e8bb09d7f0bf45978b7c9d7b25d40cb4ebb8b2a07dc3f087e71582269c0bc853517b13ae637b877d1d6f17a45574e519ca2221275ac06919f53ace17c8bb09d6307dc378858700ce19746b8ccfb150636225b4cb691ae12b2e24c8aca93f3056c4fc4b3b9676) (q (ReplayFast.packedGroup 6 0x2c0c16d8b5490eb189c49a864f87021bc4313894711e61e3c2c385eb084e21d4327864115551f0e31383b71f76148c60c8127010e24b43e18a210302054448d8381132324d4313852318323e34580850113211f0e313892d0a4612ec49a865b010e189c72a8b01128e0e04055807112363b640a880c9190d054e3138951124e07240a98627117623946aa87c3064a29941108a510106189c00387cf002232fc5228cf1121a163c4a786550d1a0b8c34c8a4f125a28fc04e851300aa034c5408ab7018e151c6ba8d3f8c3a1e942ff4a4f80ea1254527829294cb145c69f4a4f89f613fc69f894e8f8722ec3138fbb0a4630644a387c31c22163c1928a510c4e1f3c678894f016a19543c585030d1a293c48682e314ca268472e89531a63170c36f840b0ead294606a8b54949f1e2c19283b10c4e074c0f581df11d623cc20480d3090a2d54221844b121a246c4aa82e3070e34c23e1c627125a12c403a865b0a4612ec2c787cf19e2125427e8bed016a2e3444287c302ca254c36f840b135a1d5c3a9894f0b861da43468a4e8f87020c1d8862703d6077c47588f30812034c6978e9112361da41c38e5282a71f0c0a98a030a491f0e45d80870762001c3e185550a4a049c6aa83251c92086c5288e579f2e014402b851901fa2b0c06386b108123a426aac00700b9334e2c38c0110aa2e344db8885026a35540e98ae08f87001c65f41c98002235c7df86271c1e1f0c7dd81c9126a189c4a883970a463064378865d19a62394039858f1f1a1c6c7b588b5116e24345948a630fe237f472b8e79120a253c475830b082621a415b88dd044a24227c6c7690f0639c44a94cd38c4e25441cb852318321bc432e81270112343448d870b04ae3e647c688dd043a144c4f78135171e0d7416d8cd310753e3612b83970de2197403782fd164a20244098aa915320d742ae8f8c9f331074214842712aa23cc2fa87669f1b0e5c32e86271f923e32686c08902a20e846a441c98c4e3eec4a8852318321bc470787c31f7e16c44938a0311ca0e6c0398627124e383c003805d13a2144c1108d0d129e19fc27084af00aa07240818313121934361958d408f873efc3138fbb12a21f0c49a4bef8dbe26b23e1c5230c4e3064378865d128e161c68683970f1e2fbc45a88b7115a26945948a631552028c72b88dd129e274428a8fcb121a1f0c7cc88e48f87035418b8f7b05aa0b4c101841d049a09a447987c31235343629186271832161c003892700ba274472488e5073601cc7e7894f0f16140c44d8c5517fe243416d8d0d11e53f3e28a832b0d7e1da45ff88f31f37034c7cd4e49824e16e41d98e489a1b03546864fcb85ca094c5924fbf8002235c7dd85230d06189c003895111f2306432e86f1125a01dc2588fbf1f9624d2738c5d71ce13f2e2918c190b162fb45c688b51f960e5c7e6c71b1f931c643b487830d863f227e5c92700ba280c472839b0e361c643b486c31f8a253c3bf8fc992a63f1e2eb87509f8b145c35c4fbf8a46189c60c89511f7e0e5c7e1c9351cab189c72a89469f7f148c3138c1912a2249c7df88e5073624d47e0c627128e394c3c58775129e22744aa4fbf8c4e249c2918c19096201dc4a8858b0de21974003893507662fb44a3805d171a3e5409a814b10de17ac4794fbd8f721aea7ddc007002122763d18fb9113a1ae27dcc7a30d7533fe0968cfe967f29a423584f3167d3e9e7d384ce9f6f1e247dac5cb1e231a547884869825a176410b80bd10d139ee03b8c23171a26a43f788111cf502a6054850b092a1a542e58c329f670fc41594fb18e0217fa736c3951cd9365e0698d96802f0bfc0398395002d03ce2c680f29f5f16cc10e8e869f5b1c043964fab8bb227fa539c50114e53ea6041831b06a2099c1484017815607cc28380169f4f2e343f78e789f4b17541b74e87824e0eec0254ca389fe1a64346829281e712540f980f2942f0dfc0a08425142d328632b879109fa07e405580711945315e09685bb0776083c025401781e21f2c3f080171d0d0e8e1d181270b7602046504c3d8a060bfc3c886590b1207dc039839518ae30f430388a8919f140c051806f0fce233c51884f31d9937f61ca80731bf939962c483951cca324c321801704ed3e8e09380810b760eec0c0872f0e66054464f4fa1876a049c2dd821b00953e7e09385bb00952cce04381270b6a06140c081d300ae2ccc078401380de141c05583030f1a19540094f9d824e16d41db821d00952e2e5c5869507ce005c4cf4f6b872e19747b54c558cba3152755c4071d55280e09385b50766280a7c5c1f91f153e6e10481029e1708a417a868d1e1609ea7ccc0730c0d399603980ab1cc93e5e10d8b8f1f2b049c5284f93881204b41a94f9187361a125d9c65d070a3e321a6ca310699002e0058bb28027004c0788649164e1f827c7c8b51652298c72b495f841617cc31145a38736168c4af4f8d84ae1bcc595401380de0c0435688a9114629e44bc80129f1712540794539896a01a429c4f858a0e17142ca8f849e3b1824294860a81ef166c07b488b8b8a07dc2ca888a98ab315478e4f8980d616447684f8789222efa7c2c1f50c1a30bc4424f8385a60b54220826c9f0325e43604f7f8b9e1a2c5564ca39946307a694c06d08f5293e32b84f906de22a442b8a4e86a30d44694835295a3) (ReplayFast.packedGroup 6 0x29d44a7869905da2c9449689e90cf61cbc39986e90ed22f6c67880b50d1a2d5c27d850316b213844a3854700b639843ce829712a6255411283e7085a0acc40a881b119621244e284670bce35ca5abc68d07721b7439987690e5e148c3138bb11152228450d89bd16ae251c730879d12a61c341f38c41044a0aca5abc1f70b12399c76d85cb12aa1e4c4a94b258c4e12c403a858d0cae13fc1498be50d1a1a2c3b48905114e254a53ac0830c4e19dc1948e1102be37d414c86bb125a251c27d82670f3612c42c681f7123625540a08eb893eb189c05e80f30aae24340418fbb06be23942918c1900161b741dc8bf911760c944a78cf10d321a341718293125a27964f4867b0e5e2b4c14c82670e190a4e24a80750b1a195c27f829281e7189c7dd835f11ca148c60c800b0dba02f41dc800700ba2c04055806d03e603cc4a783030a0e2364078892d0fce27a433d8a31134e1ccc3b48bb109e61a2c73389531cc2251a079c6271f760d7c472800700ba2c040f980ab0a46306400586dd017a0ee433b81c919e20bdc079892d13d22a6c39989470ed21e9c2c485051a52172c4a9435f8a46189c60c800b0dba02f41dc85bb1d0e021c09381d31c5a04d402c81510296246c47986fd119e253c4f28fa11f3a315c2ab8927128e23ac48684270f223b14176825d1106269c53d884d06be119c19883d3069d2796313894f03a6001c02e8b0106062364496867b13ea260e39986190a3d236628380ab0962125432b80711306307a467c67714e920f636d8110817b000405e88d6845301cc32f84b1092a163455884ca817b21d400586271c1e149460c80bd13d2236449a86271832002c46788dd107a2394039839513ca251c54d8513129e196417f8b5711d6042473681e9192608a43f7890516522c947e5824d121a03547464b578016189c43482170fca33c44a982291bfa02d434a83e7153d27961ca8627187a253c33a85150d7a1ae419187a719e239ac4a9483d8c4e315c7d789e5151e23ac4a3883d129e2bae50d8ef8919f189c60c800b015601bc17e88cf128e2a6c4a786590a0e005c47283bb1d0e022468681d3040e352448d80f111e604d412b837d0dfa109c7a587dc919f0bf403786271832002c46780a303f2253c3f08ac112f22a3c73288e4951f19d436e83bb1a1a29d63998c9f0e5d23663138c19124e236449a494580aa2ada46cc3b50dba189c003805d1f4227444c888e511d612b44a788d9128e1edc28981b504423aac5478623048e031c2a58ea3128a3ec246cc659021207ac2e688d8895b19d428a84ac91b3140c039862713322ca45318f0b120a101c18f82b7044a236448680d505a63ddc126891b070609f2527c6750a2a2d624ccc5890fde221466140bd80161b747078627000e12ac4968999017a16cc67f89350962197c03b800b0c4e125447580b3149e23942c6839517e5293e2d98e871f5e074c58082fd0a022baa05ec627126a197c03b8627092a251c27e858517ee21545c6896513522aa43f787e11022028c46e89e511ca0e540fb8e791bfa39ec475890505b6104c05e49e58c4e16ec1dd8e87024e02041d182030302246c479813504ae0df437e8ae69333189c707800700161b7449383b5133216cc3db87330d0201744eec32b14c926663138927125a197c03b8935076a1b74003849500ba251c7d084fd11ca308c5c687ef110a248c475899188123e4c123831f017b02f415d49238b0a04240454875800e29123e1c40917f91d762048f548c9f19d43da83210d7517f633a851e839308f47b941539a7e1892005c0010016235a067c3b71d39022e0f584fd1989002e0a9862712a2072404580cf11ca3eec2918c190aae24d42c783990c4e002c4868f8d036e24b4708894f0caa3cbc53a89108aaf0c3c52841b78b1e1bc432d807509623252005c58f0de20e643138e55128e24b43c781f71c22253c32a85031b12333c45b87f31436181c005860a819f189c49a86271f76148c60c8f9d024e0edc0418947019e343451b8d491236061409a814b03a6193a067c78f0de2148c0418627125a12ec32d84b109fa394c66983810bd6246c47981511b2d022e0a9862712a2072406788e51f76148c60c81b7125a155c51f808b0bf91c1e28886790d71022e31389510a4630642c786f1073207247c68b01015607cc036808b0e36194c32a894f0a221af435c82db063a0c443d687a119e224344a98b8b12a9022e03681f3015625447c6808b0a4630642c78399116a22dc50c89a50fe2211c5be8999026a04ec0a088eb11e6246c2ec820104ce0e7c3ae84fb0a0e18744a785f50cf21c1c14c89dd05b62f823aec0f101d20b6c17580c905a624322abc627126a0e645808947015607cc036878f0a0a2ffc66088f305b60bac5ab890c836f189c2918c19073226443138fc2819f054c313895103920edc0438fbb0a46049c60c87c31a1a28dc6a4891b0e16061409a814b03a621d449a8087076e314c1c08d4900ae052c02881350c4e148c60c86f11f1a2c0447588f31f32321c52785571aaa33c41f282f708d6279458888491096210c067864914c62014465890d0eba06dc16c8b5512aa062422783111632248a6aac087076e189c11e8ead157a253c48b890d04ba2c42643c6530c860a6416d8b10949f0e0431389b31556286412e8847121a)))) (q (q (ReplayFast.packedGroup 6 0x3449b426985b60ae2006c00111ae005c1db81270096074c5e18d4900ae052c02c8d0d0016253400384a10156250c02e894b123a23d437a8381084e1d641348607120e003417b87c10ca618ac3308c6309c20a644ab854d0a8e1adc28887511292256c3c78fb48f831a4c4e28de712b6252436f85d70eae1d441e98769133d1d6627d850709c21bee33c89568c0f02ac00088d7002e0edc5e18d4900ae3434093800b129a09a448382370d260bdc4e180f107ce1f7c4ad89bd0dbe280a134c91d07020edc11e835105220a5c75686c305b6194c4ab86870f1a2b7a123c00b126e005c5e1800b129a001c25080ab12860174481894b0b1601c43338501099e215c4b289bd0fc2091c48382370d260bdc22a88010566170c36186c507a620e2123c0710002235c00b83b70016253411e8abd1666243c4a482eb03f2126a118c5231275005e00588fb164a091c7dd800b129a09a437d8929002e237c3e088e700e60e5411886530cca19ac4ab8903153614544a486b90d7a07dc30387690f4e0c8c425846b12b60f9c48342318016253400b88df0f82239c1ca8073094208c41408811101626f44b489e90c0e25242898a9b12ae1a1c3ac88ed016639ba3acc00b042e1f94434895b120e0f9c5eb46078fe2002c29189430b12181c73c87690f1223b44ad85dd082e1d624b4c9a90fe20e54039800b0a46250c4a684a10dba001c25589030b1a0a0c73c84fd11da25242d98cfe8f83002c29189430dba000446b894d0776315c7d78f9f11da252410188f50bd61f0432986651f46255a3e0c5cd0002235c1dd8f9f03a616ec00585231286253425087c112062a3c4ab86870a062be23e0c07709fa16144b440178016148c4a1894d094208c400088d7015601bc3e088e703e60e5400b86290cca19ac4ab8903153625242828cc1137630cc3b487890212170c4ad8a0111d9005e1ca81f300de02ac53980170f96240c3f4c9570a0a2a6c4a447c18a4616ec3e086650cd6255c54789028f830eec7cf81d30b76148c4a18a7312062a3c6868957123a141c1be87ca8df709a4005894d09423eec12386dd0462000446b800708b60ed4505805d1322256c7d088ed0d1e239c05981090baa01cc3e487c10fb620745938903095a255c28189490f6e3aac7d9890684d3002c7dd85231286091c4a682310002235c16d8b5712520bf417f82e505e2237c4ab890f120e035454484a305aa0a2c169841d12920934134891d06fa2e2c473807303ee16240a081770fde1fa45948aa904fa0d7432986fb185a25725c5c5bb077634525abc00b129a12847dd82470dba08c400088d7000e116c1da8a0b00ba26444ad8fa111da1a3c47380b30212175403987c10fb62c9c48184ad12ae0bd4281890712921edc7554b2789fa13fc4a489dd12ad2c96005893694cb035416949098dbe1d5a123c00b048e24da251c05100ae0b4a123cfbb0a46002c4a682310002235c2508943129619a448484a3048e017c039807711ce240c09385b91a1a392448e8929070a1bd44e2895b0dbe2994592867f12ae1a1c53a89490a2633ac4f74b2584620c8c18b8907121e280c1278b271031299629189430dea29944ab868714ea2524574c513043a2a2e5c789ee94eb1e346c485031515299628a86bf0f5a1e544a4895d0852379c0e98b8f1c61091e251800b129a252c3348fbb0a46250c2508231048e24a41cb89c50502256c408880b10261b7c50d89bd1532280c48384150ea61d5c3b485c30bae17744a488ed0b0e36240f88e20940702d434982b307a60f943ab85dd11d9091e2518fbb12962424005894d0cd2148c4a184a10462000446b8007048e239c1cd8a03161a1a3c343895b17de255a501c00b129a19a411886c30d8a256c20587530ed21e647c886ed12b9091e0938a030766086c18f8f950096091c0a8854319dd128e7dd894b1212002c4a686690a46250c25082310002235c16d84a300be01cc03b827511ce240c2dc8e491252271417f82e505e2256c4ab890f120e1b7c28a80d505a610543ab805b0a8e136a251c2db1f76252c484800b129a19a42918943094208c400088d714ea239c1cd858f094624a44e282e505e2256c48789070dbe035416a82d304d210543a9841d049a24743b481411555128e4a5858f07360b6c4a686690946240c4e885a312ae0ba448780d505aa0b4c134841d0892093448e895d02821dcc55545a394ca14544a486bf0ed22ffc7cd88f48947252c1cd82db129a19a426186830b46255c17484ff121e308c06a84a28b47130c3348a65113a1af435d895d09f61ebc376895b0d8a168a53ac2db129a252c33485231286049c0408a0312520e5c172890f01aa0b4c134824d00ae247413e89ef0dea204c4a48a991b11280e040894b0a46250c4a683b3140639247cb8f9512921a0c48184fb0a3205442c38c230d762ba448e8b8d0ed2256c37a88b516e52426005894d0cd2148c4a184a10462001c46f805d01560e5c17e8909138a2044405895b14f226f436f80a31292175c3ab83d3082a329448349f5863e0aea4e2c68f0d8a2234465c7831c8d159e3f5885702ea159c5f648158cd6140439d400b8c4e002c49a435f8dfe17c43af40f3877219dc0e440bd8db6282a005c00111ae002c7dd86dd0a4602f41dc862718320d7c47280f30106155c48689f5124e) (q (ReplayFast.packedGroup 6 0x35451e47c1929a256c11c83e30f0e1b4c5b647978016311237dc0b505f21a3437d86ae867f1254116807707120cfa3acc0b307c22cfa3a1c2971bba0a62255c0010956235a37dc8171be51a2634384ce895712ac481894b0eb6181e005849b129a181c489455980ea043c4b18c22899f08e426744ab8956252c3ad800b0a4224ec2ab878d09362534489890d0caa1bc41c68f2f0d32228c44f8a19122215642c78b1b1266097448d86891b12251a344c5b1043a2c8224dc78d0016189c25086870cc2245411c86cd071a126a2b4cc5d132512ae00088d7095615a447c8927120625444a683971bdd181e1c68dee8ad312ac34f800b0a4224ec2aa88f9124e25444a689130cfe19bc17f878d072e1bc41168f91126615944a38f8f1b11159651b80850a262d64270854f00b227ba267c6cd093512ae34384a10c4e002c48a894b125223ec1c8822d0d9a1e34330849b911a156a1ffc0b30b9a0dba1ebc07307360a021d1c07709fe162c65b42bf8d0e0afa19fcbd50ab20bfc27f8cb6846f1a4c17883e516bd072636288670ac9030e28280c2824f0bf41cb87ca8187173472e40498092030a079ccb712ee0b6c07941098b32185a079c1d31395005e3658e88801b0ed43da8e948017002c006893680231094231400d802e04241dc800d0016253400080070942235c52289430022155c5b386dd121e049c47381c9125203cc49789e90cf638443998bdb12ae1da4483868705da02d411b881f146223241d1862b07ae139c28189491cc20cfc4ad43d785da1a1c3b486ab0d3625743ce87931292256c2c481f717b90e8e3b486af1632140c34d89490f3a257211bc0b5046e001c00882b3140615a2079c00b039224a409388e7002e000446b800d0aae243c084800700221b745228943129a128403a858d01e6255c34382ed09fe08f415fc663140e308a11ec7690f221e1c4a48fc712b503ce00581c91252049c473800111ae25342508109001a005c33b815f01e60ca46fa86bb1292241c27d87690f4e07dc05a8d268393002c09388e7002e000446b800d0aae243c084800700221b745b38a45077225345fc88bb064a282c4ab890712b60b8c0e489e5125d072605a82370d0e001c522894309422c9c33180751846215c4de836f10021d0c15941278016005c00088d7001a155c4878109000e004436e8b67148a250c1dc894d024e3e742dd8fa118ae0e8c4838949125223b44678237016a1a4c16f83e50566255c575881c8213002c49b800d002e002c4a68001000e128443a81c91832235c008894b0aae2d9c48783d711ce163c1cc8109125e38444ab86610d0e1e34176823d120e08dc4e2895b0dbe280c40c881f143228c438d86af0dda140c4ae89490f2e3f1a11ec399047a0c6c15f82b711da0f4c20a81e912b61b142ea899c8213002c00088d7002e2d9c2ab890f07ae239c1cc858f000e00444a684a10cce01d40848907046e0b7c4e2895b0dbe280c40e87f11cf223b420b85dd0ead042603a800b129a128400b823d06360ae415f82b7014a23b41e981091f4e07a42b384e70fed0f5e0038011001625342508017076e3e744a4878f0b0e049c4838237016a1a4c14a83d712420ffc27e8503125e38444ab43ff9cba2f742e1895b07fe242214ac1d303ca2b840a588f4824f049c1db823d06363ea414885431935072643a800b129a12840068001002e001c60c88d70022252c494855716ce22ec4878907016a1a4c0e488e70b1e126c4978e1112ae198417182950956252428184ce8957088425544cf93421e2c4ad8d311cb90a560058007002e003400881c911ce241c0e984ab1292140c14a44ab864a0ec404e85130b622b54540805509b6031c2a685470a9e10240d2834f090a0f240c8429585c6002c4a68661016a12843c581eb0d123df447686c30d8a170c14a449b8016253400b88bb120e1a4c05a82370942199c5938075099e215c1b787bf1002170c08486c30d8a23b414ac95b08121d5a0e4c3250762086c7ce8f951c92395a006c00b126e005c000887500160034473852503920ee436e88df00da235c4a68007094202ac4a1805d03e6126c49789e90cf6310c39787330dd21da414a8907046e1a4c25585070fd10a561dc823d15ae0a5414b8c4105b6243c1268a171239126e055800b129a128400088d7002e140424d895701e6241c11b869309570bdc4e18c3307a60f9c2e188388937198c1818a728393002c46f893700da005c005894d000e250c02e894b03e6163c24d892f188607241cf891d17121da43c78783129239c44ad41c983e60e64055800111ae005c005894d095613ec283850509d2255c4a4867903921ae435e89070ed21eb416d8237133e15a61f3895a895707cc055800b129a1284036800111ae005c2558907046e1a4c17b89c318660f4c1f385c31212256a255c58f03e60e6411e8abd121e0bac0788bb50fc215a40a08a19123a2f1c620878d0df5126e055800111ae199c280849b06d60b6c17580c916aa243a123c2db14e5003643a8001002e0edc46b85251786003436e85bb1f3e38b402c8151119e091c33d898309c1091e00b83b70dba16ec00088d7178638b40a888cf1f3e074c00588df024e253400384ab0aa6170c49b8007094202ac02e890312ae01c42808687060630ca006c00b11be21d42928247146e) (ReplayFast.packedGroup 6 0xe4c344894d0de21c6c45b87f11436030472d88f311d6034c1048b3489631e5c087813b0a06001c002845b00ba002c12b84a3044a0ffc48144a3877e020c290893b0aaa16dc33d874300b6099c55a854d15a61c3439743ff80ea2ac46124257827600141df800708b60174192804d096219ec48140b3814a02cc15d840d049f23ac31388ec8277140c3cb8007000a116c02e800b0a4224ec1248d1b045a04ec499821b0102004c0ab824f001e125427784a11206246c51b8377172e1da43c5878512a2254c1e086d918921d42127c00b000e148449d800508b601741248d1b027624cc0ab80130f2e093c4a5878b0b0e0e44344894d1236095c4e38a22849f002c00385211276001422d805d0492346c09d893302ae004c040821b0aae1e5c116850318be0f040248ae1029610c418f831319e2350c346824f0c4e1a6447586a907fe2282127c8ed123a0fac1bb824f1de110c622d805d01fa031c15b83d307ea103c251862711e6246c48f895311d6172c21844a391da247447a89210b9a10c20abc08105b60ba417a8cf1056e350c25180d505da11b416a413b800a001c00582490aae1e5c68d822d0a06180422d805d0aaa043c2c48073071e04ec25d84ef09422534479890b01a6082448d815718b2110c2fc8607172e1da43c587610e022542303c2db05d20b5448644bb871e01cc087822d09762b122abc00708b6017405280b516ee33c225dc2db021e08b4039838f05ea33c415b82b907a6103c20680a50f92170441981eb068a23ac36988f089631e5c0878503000a01d46128857171a0eb43f7888519e2248c15b82b9081e10340528d9d11e1030e0f780c289571a1c11c88be893702cc75043ad846602d43df43418d9a3dbc34382391a150bb610d8ae08277162409d85eb03be03043e287f309ea269c5bf40138102086c0a883a715c100461c88c46800b001c0028011000e004c02e429380e2308a009c01300221a7c290893b05262c043cb80ab0a0e0c0c65989330b76021c176851f19ee0d04481867b009e0cfc2a7805915710d063c883030a0e12540388ca1057e253219fc67b09c10bb6181850701561e5c6598933010e0f0c290893b0b76205c19f89030cf60bb402c8ab90306153c2a8804f0c321cca19fc3030f2e148449d833f129a09e446c433f8c4e198c3e042ed810e0f0c2dd867b156a13842a6854f0e66186402542938a4224ec3ac8b010f2e02ac2838303196624cc2dd82ed1c1e0a4c19f808912050bb641c87f7102e33da149c6271c1e09e412ec22d071201bc3e540138022148449d825d0c4e25443c686070caa1bc446e8797120602ac2838303071a32cc37d893319e2022451b8279002623e41498849116a3744235855b1b12254c1e986c319ee175c3ab42938606141c31389a514c62c14797890d01920c145aa427983c207b41a0425d929a126c4a54011800e0014255875b0f2e1554005800704ba24cc087838b04f2020c2ab80110c4e2434176829319ee140c3c8858903ee183c3f488f31236034c13383ad1a5e1d0c33d84ba8527004413c85570c4e243434c82ed01061e5c12e89330716002c0038521127616cc40b895307c61e1c3458293120619ec28984e100b61d0c1d6891b02821bf42128dfa802309e42ab80830f2e0974499838b021e002c003852112762534487823905da12c432986630c56240c0088cf70f2216240fb87e9123a099c1d687428fd305044ca40118b6e155c48782ed0106205c289895b09c20f8c3c3805b068a1d0c41783ad108e004448e44b18a4224ec3e0881719ee07dc25847c1929a08e434384a10f82256c27387e8902f1b643d48fc684f3097449987970a4224ec3ac82790c4e383c61e894705fe08b419f80730b6639b44818dff11d6144c40985d9042e28c431287690f3a2c6414ac69712a909e61c5810f129a23ec250868704720bfc0398b0d158a1b0c275823d172d09763cb800b000e148449d85bb010209e41e1825d19ee0a5431387e511d602cc77c81f10b9a0f844d147e58242083c0c24295800e002c3cb827904ba33dc1e185570102148449d85bb129a243c14a82ed0962194c33187431206015c02d8ab50a9e2ae2258c94d04721a1c25087910a061bec3578b4119e222a445086c30da6286c1ff895b102e399a12ec3c30aae0204290893b0b76238410e8c53026a015c0a8814b00961d0c2a886530cf6240c27f87e50c4e12c448d890d06ea1bf434c825d084a2fa23f2c94d123a243c47688f5047a1a1c1ba82ed07c2075c53442798f2e1d6413c8cf70fca240c19f8d1a8eb3113432c8e0e889b253433288fa84f31e4428180810a4224ec2dd87970df633c441c86271c1e0bfc116838904f2246c0a88b23075e06040e9820f020e1d64475427987120bfc313879104ae09e420f88131652247c51888491e5e25cc48688f301aa113451e48398a061e4437d8cf1129a23ec3fb84a10d0e08e417f83890db21abc5cb88a91142002427c83ff102f170c5a788ec8fcb0204290893b0b761e5c2aa8513043a159449e8b230ca61f943fb86271c1e254c48d82ff045a0e243c3868b04ae28aa3fbc94d11f6256c250868704720bfc3f4c78716c51f963cb84e709d213ac27287c10c4e383c4a9891b05fe08b41c483e30f0e095c13c8ef110262ca46788a3110923cbc231890d083a))) (q (ReplayFast.packedGroup 6 0x1ac412582b50919003e24a8797000a33e4004807500960e2c007801319ee2c040af8517058e0ca44a586bf0ed206dc4a6895b04722712025c797021e12540028cf90012001c02e875b01060ca40598bf913ba252c67b839309fa0ffc02582250472298448d401987c63b3a009c10f01822584700400f871613f40fb8dd312c23092004c0050a4224ec0078cf90f2e346c116875b00260e240048b01015601bc17e80f30502240c408881314f22a640518cf70a222a6c4a5805100ee074c1098e0504ba006408a84e9188e23aa03bca37011218942a58547160d01463b487ad178a156c36489528013004c68d800519f2003c00580070a4224ec042807712061454090800919ee08740a88cb100a1002600580070a4224ec007800519f2004c68d808500ee240c090851500121e5c3ad8389045a092406a82db064633c406383df00a2074c04087690f1e06c435c408188d6267c42584e909e634ea028ca37010203fc02a80510281035628a808107121afc35e813b0ed219d450c894b108e035409881d30406379c235818d083a0f4c1ea83df079a0adc47f4131946e02040a5810281ab1afc3b482f105ca33c46a182b701aa0b547bd83d3083a074c2324085802602040028cf9001e002c0038521127615540428cf70a2e04c448185650242054419186b3018e39a43b2854b00a227ba0a8c21d0b6a020457481030a9e2512098cd1b0f2e08b4007875b0712001467c8007001609240098081010a33dc28b81310502202c4de881113520874290893b092a309427484eb1be61f24678810706462a2a042c0130102346c3cb800f0eb60e241168007001609240028cf90a4224ec04289030a2a04c4140880b102626f454c812102760c8c67880b51be613bc349849b11d504ee1c486bf0d7a1da433a894b1b122f140ab41218a2a28dc0408121041e1f94718805902a2138433a83c482630b6c17882e50d7e33c46a18769056e035416a8f7b07a60b4c20e81d3049a11944cb827c810b346c3cb800f0eb60e24116849509fa16146128cb713520b6c17288110275004e007875b1a361e5c116893300262c0405582fd195a139465940139266054c67b8d1b0f2e0e3c039810f001e1d6c1168007001609240028cf90a4224ec00989030b622a6c042894b0b1e08a4098825707ae20443f88e79049d095e28b807300160b6c17882e50d7e33c46a187ad05723dec37180a503a618542a9848f0b8108a62c78517071e01cc11685d9042e3dec3128d430ed20b943428db902af1bc44a6401382a633dc0028cf90a2e346c3cb838f00e6043c11684950025054e68d8797071e01cc087800f0eb608b40fb8c930fde269459480a304fa0a04580824d05b60b945328d4281e70bf45b280c081a71a4c6f940c1892a140414940138b1a03043df80a509d6295c4b080f2801f001400580070a4224ec22d800f19f201743cb8d1b04922774195821b0102155c67b801301a6240c51b8515163a052e5c78055028338c42a784da81a7001c22d805d000a33e44ee8cf71296161c1c884c300ee13f43418c25113a3f045c6895d129a22d43768b808027116c02e80130102086c62f83c105da01240a58430809b1b247a9400f88b60014003804d001e1254250893319f2240c47c805d0f2e2774042838f1f9e33da060c58d0acd013622d80050016001c12489330aae01743cb8d1b021e08b4039838f0f7e2b143f5880b05b6324c13e81d3009a240c0428cf90a2a168c7bd82531a850136003845b00ba08a459383fe809716240a08558800b000446b800508b61a7c00580070a4224ec2aa805d01a6030467b804b02a6240c0ab8495009a24ca0abc325010608842da83bd13ee314c024805701fa1d0c14880c70cfa0ad40e24153864a020c11085b10a26027456a805509b6151c0a9404d8f2e055c4a583930b1e043c002800708b6017402583250166034c34f89030cfa13fc03a855907fe12ac0a0822512360e9402640b3816a02cc67841578f2e043c002800708b6017402583250106034c00583bf0946240c27f80750b1a309442b8b8d075a1fbc678837901660ffc11282390522099c48d404b81a6030467b8797000e001422d805d0d3e002c290893b0aaa092468d8557045a0d0412b893302ae012c4a5867f072215941d18902809708842d983c10096153c2a882c90d0216f212bc22d021e01cc1c782568683034c0608cf7000e001422d805d0d3e148449d8555091e12544818513059216c433f8b588593144c0428221000e1edc2d98ab71aea015466342578f7e2b1440582db05d204ee13e8d43049a2992069c007000a116c02e800b0eb2238c48184a30592252a060c6010f2e001c002845b00ba1a7c0058521127604ec0418325018224cc10d8013077a012407e8b9b066e2b84052851900ae052c51b84a31c4a1f944a5824b056a06343c58587079e095c31384a101a5095e48d88f311d6247c2e683da81a71e5c4a6891d0dea0d02060c005000e116c02e813b064a29446a185030f2e002c2c480d3018233c4125868d05c6095c4a5878b07261a24357894d11461bc44da40d38b120014003845b00ba04ec1928a511a86140c3cb800b092a13bc2508903129a128c34c894b0f160e4c37888a50d490306002800708b6017409d8325016616243cb810f0106140c258894b0f16) (q (ReplayFast.packedGroup 6 0x102462681a5088e10ec0c84257814a0ae2129c5171be9093e36786d712a1092e1958f6484931ec43a8424787d6297211cc79f046711143b0422d8bba1d42000c0010f9d08a636c8750836f162c61186f51b9106c652480ea82f3195c5c8416b83be2ea20abc4ff057d054e32d853880f301e475f415180c234b20a5c25102d5051e2848e58828319543254109845e378203fc07f021104ee1cc886a8263043451641218caa244208ac06b1741043e0318f448207094c77a40f380d62172076c2f31d1d03a61cc8eb081b3148c51440d5825a388a069c5ad1125031e2878a968183141c46a40198f06006205ac5a11d8d005e3308016815b16747ad40ab80d6368a054c38306b5028e28785c8813701847ac408980d63b42043c5931aa102162818f2c810701a45f5408180ce3c6a03ac6591e9d01ce0fc80ec80e31444739406f8f4a313a036c09b1c9101762238c8c80b3145c7a84057812602b202ac51509b901462ee8c96809f0e343c6855a8097143461140078cca2c3a000c007000232fa024c5950b8a07dc4e4400590ce215a000c001000a235a009c5bb1ac1003e3d685d71cd1002e1d78fac80130ebc69e4005800e148449d80090ca600143cb80491206012c02a8d1b1886384458080ab0016252c1c68013126628dc0078cf70a2215a435c86bd009e01643b487ad05b60c742a78cf11c6208cc1ef81d3133e18a434a8952801f001c0048653000a0124481804b0f2e002c4a5838d00aa346c7088b0101561e3c0fc800f05b60c7467882330101003e00280491206015468d8e1116021414005894b0b0e004c49980070012194c0258797071a382c00786270c7e1904321891b010a350c1328b5505a2032406c841d028e23ca007c0050092240c02a8d1b1c222c0400380090ca6012c0fc800b12961e3c290893b002624cc51b8797071a02ac621894d123a128431486f50186003c4768c6911e9004e00380090ca60014024890300961e5c005894b071a015468d8e11160202ac290893b021e01b470087ef0fd626940098cf70a2216c435e8051009d002e00280491206015468d8e11160202ac005800718860024329804b0f2e2a6c02b8cf71266043c1c5806d1c0225fc0094055800e002432980050092240c02587970a4224ec116805b12962a6c67b8055160202ac03780a305fa14143ef87e1137a25e4731894d094218a424d8df306de23b467885c30b96256c36c87a718b5015602489030012016c4a58055126602240028a9b19ee001c290893b0b6e1e5c329804b071208b42aa8515149e1ae435e84e10a9e1da416d832300b205f467881d3016a020202dc65d0cd2253202ac0730f2e043c00380090ca60014024890300960e2411685211276155454d85b719ee16240fb81790fde1fcc4d289a701462c0428a8a4f0d72123c3b48abf0b81012e02e875b0a2a0cac35e4049800a0024329800b000e148449d85550166346c49f894b17f21d6c02a8933010e16ec6b0804b010601245808cf705b60c74038858503f23e2c67880a912b5015600280090166346c49f894b17f21d6c24a87970ca6163403a810f0716015458080ab0a0207cc7008bb70fde0b6c4d2805a80ab2fe43ad838b021e01d42c683291bea057c35d84fb19ee1da43cd81f7152a01542f4895c816719ac44a408187be0202042c78f03f2161c1758dcd084a355c2b18a1c801f161c3c785050bd6003a02ac07500a901de3b78bdc80ab0e2c5688a4a800b001467c400f9bb62f1a004c0050016001c290893b0aaa002467c8797001e240c6218e110cf2017458080ab00ee24cc51b805712960e3402a8cf70a2215a435e86b916b2016416d831d0ed21eb42a78cf11c6208cc1ef81d3133e1a54349895280ab252c1c68e11160214140fc878f199e213402a82db063a11ac1ef8cf080ab252c1c68e11160207e4282878f199e213433c86bb1c160cdc02a8d4305d6379c235841d084a10841e983cb12310156300845b04ca0b4c1688055083a318c2328dd90a9a151c1e983d50eae249422787ba80b703c406380e880af148449d8a370cf215541e18049063a092c756805700b62ae42a78c6280930f0c7058049053101de0028cf90012003c4818e11160202ac003805d0cf21e5c290893b0aaa043c1c5806d1c021fbc3f589a5002633dc28885b10d7a2d64028c31d091e0eb4678401383e616242828bb701d20b6c063400f8f2e001467c80090016001c290893b0aaa125400789330026014467b85b500ee2c0405580c100e22e3445a80831296162c04280b314e60dac063c2eb01922d546a140b3871a021c0e982791642189c3668a6f123902162aa800b000e148449d8009000a33e4007893300a233dc03b8b010182215c4de8071015616d40098087092a1e5c16d831d14e633c40698278810716d404383c30cee1ecc44787330496154414b8057157101de2da80870652145c10e8ad50d7e2e3c3d089ef0bfe152c30e4051800e002c290893b0012001467c800f1266004c24a84c30f2e15543008051129619dc0258b010a3602ac03881f9048e1af2028c58509fa180424a838d1caa1e3c4a686cd099e156c27988b5116e2e3450d8c010abe180a025c329010e0f0c33b85bb1586382c024c8cf00ae154455c4013810e01743ad832904360ef402482ed01fa040c02b89fb0522) (ReplayFast.packedGroup 6 0x29405b80b111da2c042ec82190abe0fda19ac3d307ba0d3c19a892086cf194c00185211276207440f89a91462020c48184a70cea036467c84fb0c490cf617982f51602277467c42ad8002148449d81b50e02257446989eb03fe239c09786dd1af233c44a6881712b61a3c3db87330006235c01180211c7a33fc74d83530b8623b41b3833507a602dc4908735055a0acc16d82dd1122350a156c653103a207c4d488c901061d24481876d0cea33e20ffc1b5025e087c0bf818500423a6c1b48ea2800f0004469812d1a36000c46b894d0a4224ec11781ff12b227ac40b895b0d1e1b4c0038373071e239c092821f030a017c04a89030166124c3df8b08800f00044a685211276234c00188d7025a07fc4ac881712b61a3c68d822f055a33c41f6833d1602277477f8cf911ce0bd40b7806709e2001a19ec3ed0d1e08bc03180b1067a05bc0598cf91536240a156c001129a148449d88d30006235c09681ff12b2205c4ad86d31a3608bc2d08b010f2e0ab447647978002234c00188d700c6253440b895b0d1e175405786e31206193c67c86650a0e1f2418087cb0f8a079c0ea801d0f2d1f2603182db060e350c6cd80cd1c051f1600088d30006235c03189eb057200bc0108d411ace036467c865309f60c043e581e703aa1e5e47388f507823572371c49310291686000894d0a4224ec40b895b0da608bc4698221063e3bfc05d88e7057227d4033813f00420f4c206810511da144c08589030b1a2e520ffc001129a234c68d822f0a4224ec387866907221b340ff895b0d1e168467c877f178a22d44578b2919d22bec4c381a709da1d2c180890707a62c0405d89f48b43253434789dd0f722c04031833d120e0c842d086ba867b03b45ae8ce683ff0e444a68669045e175c3d883490eaa103c47683d319e202dc349816f19f22774580806305e62a7c673416f834e0bd454f412d8002234c00188d7129a148449d8d1911ce04fc3cb89590b1e0cf448184a700e2025c06c85b119f213ec2898b0100c204b448a86cd072605bc31c81ff0bae1ec41a4875511da0f4c0858b9483ff00044ac8393129a1984469895b0dc633cc77388b711da1fc40ff412d8002234c68c88e7160201844a68661025e22ec120826719e200c44ad80b105f6031468f85d9025a22a46a18a7916f105be000894d0cc21a1c4698d1911ce1b341c987650fd622bc0b78cf311da256c3e0c5d906911d964a68801044a08d44838319056e103c15c840d12b602947d288ec867b000446985211276346447389590b1e04fc4a684c30cce124c0418857171a25943f787bf0f822c0419e8455120e22ec11f8319056e103c48a876512b50cf600087bf0fc2253424989590cce234c68c88e700d2170c19e8915025e09041d88d5b12b617544768f930a9a1eea19ec765067a09244ad47c180022564469894d011e0c944ee885919f219f4678868717562454366823510011efe593850116011eee45d8cf104823a0c20489d3025a2c040528d430a020b845bc433d92b20cf41c986e302ea0d2408588ec8f2f0004469852112763464473800311ae25344f588170f6e2fe44ad8cf90f2e153436e89151112240c331894d09fe124c041885712ca1d923cbc001129a1a3c5fc8cf9077e234c290893b0e66194c33d890309fe124c041885712ca1d9448a88bb048233c47c988ed0baa02dc1b74765929a1a3c72f8235044a241c18c82b7057210340528d1d11d91d662e8811907c220d23a1c501183508de05b8236808b01ac40588570089006e1c686670035174e08c85d28e1b26ac2ce46fb82320d12377c22b19d11ace1158a148d5719a445e8e848d130e6c6cd46858cae2cea325c5ed1e3905be0f3816e8c4b1db435741718a1e16540fa86ab11521fc450d8a7902e214d430640e79a22039a0b8c0611ece05c230cca37012a047410881848c2b0e6c642460f8cf2181e1de80d282f70ef4049817a8bff28dc04a817c8bf30f046a745c993d20cfc2be81808b830b6c35d45bd85fa11aa2dbc1f90716165403088fc8b6b189c05588f88b5714445ba45a38a2202542d286230aea15e400f817c8b431a0c6a0867e8b3b09547bc4569880e090c15b450d844214322b3c21d1e6115963ce835e8ac727ac29180bd0f6e158c2f286251c1a144c3404563817a08843db85e50c3d157e05c81291a9515661dd83a28aaf1b6c20b87528a9f0f0c1d1454b805e2104267453997f20c9404780030b5e086c6448e99027200ac012867b1dda29fc07e826f0a320b3c286c7b7091513760468a54899f19ec4f485231ad216aa265c51514cd12ee28a83230cea1af2258c3c301a512ae2ca8bd889471b4471c44a18a2e1ecc35f449b82322452229c0d705a60b54229826c808b011413e4497877a19fa24ac7051955119628b8dbc88b711243d1844f8ec615dc3b0443183560382022c045006e132a1ffc45905a90f6e333849718350f5e12182bc87ab0e6409843cf842a02e407e43ad8b3622d43f78a1f02e90e8e046811d041e284a1bcc59706d71b3c799435b811a083c5b04341811a3ca2176c13718d6361a164c7790d96164c33086ef0e250afe34d8802856b30ec1ba89e08533176c50742938cee303a13ccad909c1099e36f8d2284cb1eb4028425d8f061b143348a410ab506960f58170825b0ec4186812d0432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c695436780022534036895b0da6148449d856b0d0e140c469800311ae0d3c3b2885703161224481434f891e124c444890280db148449d834f00da1e2c4ac86d9077e10ea1a7c5211276161c1d986d912b101b61a78521127615ac4a686870a060d9c36186d912b201b41ce456b8002234c4a688e30cc2240c4ac8489894e222221dc00107660d3c4a686870a06234c00188d70a4224ec3b4878b0ef21d443a9895912ba170c2a3853f0bba103c396888911da33c43748701120602dc48e84b3092605241b7856a8767160c2c3858512b2240c33d8d0486cf0d3c4a686870a060d9c3cc87ab12ba256437686cd073b1c4c45b88af14361d94276860286cf00041a7894d0d0e140c469852112761d443a985c30a8e1774207860311da33c44428883016e28645d784930c6a240c444895900da1c4a1a7c5e70bd617a447a895d016b112c3cc876280db1ba437a86ed123a2574011c7990465001e000800519ee234c4a685211276001c4ad86df081602f44d687570ea6256467c85c30ed21e642c386610a061a1c4ae86ed0bd2180c442888314c628643578bc7016a0dcc68d82411ab5001e00085211276234c097800519ee000c46b894d0d1e172c003802319f2140c3c2806d014a13c41a783671a3602d46688b411152228c36186c5143625e44ac8987076a35e467880b116023bfc473858916fe0e0c30188f5123a179c2f4844312ba0da63cf876286cf000405288d3025e22ec12083b119e202dc05888ed16023e4c2a689ce869f04bc471844d1206090404b84a7006101b60008cf719f21e1428185cb129a1a3c469800311ae148449d806d06de215c0c58903094e0cd444489590d8a198415643359a36113405a8aac831712cc3318efc80db000467b8cf90f0a140c2e5894d0d1e148449d88d3025e000c46b848f092618b431a890300da346c45d82410762222404b8cf112b20ab457d874b07a60fc41a988ed0a863a0c06a406d8002253424989030c6a18b42478cf719f21e1428180070b961a3c290893b11a604bc05a8cd11152228c4508a1b14f225e457d8c27130e1d2c0e9837307a60cd467883f107ba23b4490834f160201b405c88e703422dfc0c588f4869f018c6c68a08866b04bc2b48243057a35e418f801d0a86035628f84da816b000446982db05ea15a448340238002001467b80070b96234c00188d7129a148449d81c919e2008c15380b51602035424784930c5a18d4481806d00aa12b4048851509b6239c68d89590b06019c1cd8781101e297c47a82dd10c2350a06ac00111a607246788023000e172c4a6868f066a0dbc06a8d1b04820ec45fc808f12b20a6c36287810ca60ab219ac00111a62534290893b09f613f435f86bd12061da43d187b50ca6129c04884db12ba25642c186ed10ce22bc5b940d58002172c4a6868f11a6148449d836f09f2215c06a89591dfe12b447389030b12393206ac669091102d6000894d11a6000c46b81c919e2008c15380070b96141419a84550fbe02d468d806305e603ac06480cd01873e0c6a140b58002141446981c919e2172c4a680070046000c46b82a7066a1154440868f0a4224ec1208bf912b2161c3c08e1b016a030c0e988e711da024c06a43358002234c0e48cf1129a124c481833504820ec404b867905350cd600080e3129a1a3c469800311ae346c03182f3066a350c7c180c901b603ac4e083d307e20f7447689210876062c1e6433585e6018c12880cd1c062822153c5cb0d1e0b6c193832b062a346c5808d4300c6141412880cd01d61f7c3f0836f12f228220e4c3210ad1008e00084f109d6029400385cb0a4224ec469812f129a02dc05888ed1602102410a81a90a8e273c68d802312b21b143c0866910ce0ab2011c3b51d25001e00085cb129a1a3c46982250c5e18dc31c800719e208ac68d802319f22fe44ac878103920ab457d836f054e1d2a156c587110222bc5de41c9864e13ec27e812d8d7a045e33c89028047172c281878500460a8c150886480471e1428185cb19a22ab445082a7022d001e2e584070ad20af416d831f064202945808cf90a0a1e1455640058002234c00188d7129a148449d812d1a36001c48a806f12b61a3c0028225045618e448384070ad20af416d8307063e0c8405280bf1a862c0467c88ed019a018c28385d514210016000894d0a4224ec003891500de256c34788d3025e04b468d800311ae001401189eb076a1edc36e81ff0e6635e4473865319e20cf44c388111352020c48184a7153633fc67c88ed07e202dc0b740238002148449d806f12b6234c0968d1b0006235c4a689590cd21b1401183b3073a239c48e80670b1e1bd412a8b9880df1b7c2eb824880470004469812d1a3625344ac86690a4224ec097800311ae072447380670b1e008c481806f094e0364288867f0b62359a037c00100ce253434786c50cd2234c00e809116020ab45868a5f09e213943b5896d12ba01bc47a42ad8002234c16d82f30fc6241a0e4ca21043e061402f80951206008e24981c8800b0004290893b11a604bc4a68373055a2564334839b11ce288410f818500be008c04a82671206256c24987bf000a0a0a156c00106e6148449d88d3025e000c46b894d13d6205c3db81b50dba256c3998d790d1e33c40ff88e707062474380895d055a0cf41b383350566) (q (ReplayFast.packedGroup 6 0x1420b7c00112b2161c469800311ae013c48a894d0d26194c290893b02de346c341822b05e20e5c25385150122261c26d8811146e1fc447381f7027e2f020b7c0010f1e161c290893b11a604bc329894d048219e4481849309fa306c42b8b8d15f6221445a898d136623b448e8e83073e15341a98c4b07a6256c2e58b6e80db0004290893b11a604bc4a686930ca6000c46b869f05f205bc11286390456346c11b89590cfa1e342538097006202940368b011c3223b411e8cf70b9a140c556423d8a26036211bc0010ca6234c00188d7129a148449d811b0cf60ee448184ff047a055a0b7c00105f21a7c4a686930ca6234c00188d70a4224ec11b811b02de240c340849309fe055c1dc823d8d5e01a403288a911ce2c044d48e2b031633da0b7c0010a4224ec11b811b05f22534349865311a6000c46b84a713d219ec6658d1b0b8605bc67b85030d5e22a44518a1b12f23be473381a711da07e40fb83731602239c04887e482df000417c894d0d26234c2ec88ed07ca02dc159816f103e0dcc1ca8a3111ce1abc7158507160108de00082f90d3e148449d88d3025e253434986530006235c4ac867f0cfa1e341208097094e00c4052806d160202e447683e50566207440f8a1b14623be4357894909f60362036c00111a6141c35788a914f223340e981f903e6252447383b71471013e329894d07be08d403688ed046e2564366829d19f20be4027823d11690a760008959071a253436682350d26194c469829d05e20bdc68d8b010cf201644818cf70926162c67488b514d90a764ac838d129a1b3411a83df0a4224ec11e8849116a232c2ad895b0ed21e3c3bb85dd076625244ae8751080a150c49089ff11ea108c6d58e7503a62c044c484b8846f253411a83df0d26194c11b8cf90cee19d468d890305e20e24249806b130e0a16408880b135226f414184eb056508de00085211276234c095894d046a0f7c349865305f2046c11b86c30c6a1b4c4ad88170bba33dc3a885030e4a1abc2a988a9094e26a40c58902846f0004469812b129a1a4c329823712b608f4462874b09da139c5a0423d8d26206c7608ce8846f194c40b86d90bba33dc3a885030e4a2d04247855282371e1c11e86d912b501b64a6823507be1a4c3298521127602dc0368cf905f20acc40e8819103e286c50c88c91df225240278959102e256c36985d50235013e366804e80db000405b894d046a1a4c32988d30a4224ec1428959071a01b44a4829d091e124c48180710b62144468d84db00be08da14ec38d129a1b3411a83df0d2629744e282f105ee256c68d82c7160101b61c686cd0b0e29b403688b509ca33a2142c2350ca619dc33a8d1b12060e24035823680db161c3c786cd071a29b45238bcc800f0004469800311ae2534290893b000a33dc003891500da0a144ac829d06ce0ab44ad83b3082223b42078cf10d2608d4244843b0d75122616d832b062a2c046a180cd154510ee32985cd0d9a1afc1ce8cf10d2608d405b873b0926240c28a86791602346c179806303de0e443e543ef8a9a154401843b38ea615243aa439d881e345c01382b6855b00044a686cd11a61a3c2e58781054e1aec32982ad15f61d2c1e983ef07da23b448380bf05750a9e190832b054e33c21b3c001000a33dc003891500da0a144ac829d129a1b342c388d30a4224ec3b487a30f5e25744ad86ed0bd2172c301888314322dcc38b8653127e0e4c48188e7094e364214ec00111a62534290893b09f613f428284e512062c04253832b00aa1afc35e8d1b0ed21ebc329822f178a256c72f88ae850b33dc3da828509f6141435f832b16010a1600085211276234c00188d719ee0a144a68367053a1a4c67842858f6a253424982851206256c4f486750db21aec39984790ea50a760008521127633dc3da8229129a234c5fc8d1b045e000c46b836719e20e744ad86d90ea21d4c2ee83d307f223b449080b706de13e4440881d05620acc14e82db05e6350c58084531dfe23d45bf88e6873b2fe468d822f0f6a0e7435d832b054f0a9c0588b00873b194c33a8e5f1206215c1b4c58518350d9e000894d11a62fe468d822f0f6a33dc190864f0d761afc48186530a36161460d80bb10ae345c72f895a850b1ed424984f11206193c33a8cf1054e1aea114c5c30b9608a44ad406d800e24540028cf7129a148449d8cf90a061a1c0368d1b045e0d9c4ac83b308760a142e185cb12b61eac1144285850a0da41ce86030b0a240a21dc94d0d0e140c3b4878512b61b643a887530b8617741e9840f11da33c405b82f517450ece000836712b225344698d1b045e1a1c281800311ae148449d849309e213b448189e9073a1da43c2877912b6257436c875307a6103c678816f06e60ddc396870112390e7600089e906d2234c290893b050a180c304858903a6239c1e081251af50a16000844d11a6000c46b8521127622144418a6315821abc16d830105d22c046a18eff08a6239c47a838f00ce0a121b4c5e70bd617a447a895d08960da21b3c001129a234c68d822f089a1a1c281800311ae161c1c886cd0f162f1445a88b7165233a450d898709da180c16d830105d217ac5808d4308a623d2036c001129a1a1c28188d30a4224ec2b5806d12b6172c369878506ce25641568afb0eca1d2c247849307de0fb448188ed120e) (ReplayFast.packedGroup 6 0x14600088d30006235c032894d092612cc290893b027e07cc2c68b71171a1fbc442817706e60e2c1cc837f122a256448e86dd0e5625740288c39129101463be805080830004469800311ae2534290893b094e222403880551b22256467b8b0111ce163c1cc81f71baa1e3c28287f3134e2a6456d400b8002001c49488d30082241c005812f002a2c042838501022e33e2097c00109ce13ec469800311ae148449d8d1b01aa03ec473812f19f2140c283894904ba2c02097c001072a019c09f85211276234c2538653000619d44ac858f025e036467b81f70f1e33ec54287f30ac233d2097c3950042007404882b916020c2c03c82511a85035606a868081f7129c51b816481ab240c34184fd0a0225241458b008017000402089070ca6001c49488d30006235c4a685211276002c4a480d51a3603ec4738125144204bc0b989030d06124c0358c23051625944d48b010fc2204417e8c7d197223d44768201017e176400481a9123a104c66e891482e7129c2888165812a136a097c0010ca6234c001894d19f219fc340868705fe046c25380950d5e08f44548b0114f2018c63e8cb911ea23b46ae87231dcd03ee00088d301aa346c329800311ae2534290893b00ce0e5407d8cf90cfe1a0434382ff13d6205c08d84a7172e256c147822f109224544fe86dd19fe23b207dc00111a6035468d83950006235c033813f0ca6148449d80fb153614444ac825d046e2c0417e81f316fa01e43f7803d1b6d03ee09f865312061a0c041858d05162e347708b0081ab000432988d30006235c00a8b0101aa239c0f9806101f619dc33c8959120608dc1cc808312c233ea07dc1f30ca6253467c80fb0d0e0c0c33d89590f1a163c1cc8c210d5d035600088d3002a2c04329800311ae2534290893b024a024c06a8cf90d0e0c0c07d84a70cf622cc4ac88ed0f1a275a07dccf906062534290893b120619f424980650236055a06ac00111a6024c00a8b01047e194c00188d70a4224ec33b831d0cf2256415c8903046e029405f84b300ca23b40f689d50192032c06688f51a86357414382d28017000402089070ca6001c49488d30006235c4a685211276180400589590b0e1e3c07d88e7025e08fc00a80d5120619f42598493063a131415c8b8d017e22144c688ec825f1e3c329800311ae148449d8d1b0cfe1a0c1cb84a7146e025426d8515160207e417e8ccf18ed035604984a7146e19e406a40fb8f1e161c0fb813f0732333c3f981771baa019c580806d9a36005618d88588017010448380071252002c47380150ed21e2407d895a802b00042c481f711a6000c46b801509da01b207dc0010a4224ec36c858911a6000c46b813f03ee253411483b3114e08b403683d3122a23b43c8838b021633e451281730cee19d427887ef1a36240c5c68e4c80db00042c481f70ca6234c00188d7129a01b400a8903069e19d468d87d319f1002e0008041120e194c003892911a6000c46b894d0a4224ec09285bb009e245400581f903ca07c41328b0111ea23b448e808d0fca0dd41e187230e4e346c114822f045a256c3c4868f07c61b4c3a588c51652261c07ac2db05ca114c6a1400b8ca6013c48a894d001624741ba80f50f2233e433b86751a36240c117806b092616143868c1a81eb194c4a6806d120619d433d8cf91a361a1c11782ff101901b607a894c80170004329804f122a1804469894d0a4224ec1d7800b00da240c07ac4930b0a0052036c5bb024a194c25386750cf6025426d8cf91a36061428f80f50d0e0bfc1c480fb05760f4c53440158ca625340288885171a298c60d89030cea19ec67c8d1b0d0e0052005c5bb0ed21e243be895b12ba1b640054051929a148449d8abf184e329c605822912ba1e4c4ad404f8002148449d85bb11a6049430082430dba0eec1a8835304ca1054209895b0bc61e242e58ccb184e123c253888512062e341b440418002194c003892911a6000c46b894d0a4224ec0278915025e01b467c80510cee19d468d890304560bc403584b30926059467b84fd0b0a308c70b885512ca26a41be839513da1f84408891d11ce09ec2dd824d008200f41288d4304ca3594580831708a60b4447a841d0bd606e2132c1d303ca002447a41658002234c00188d700d60bc44a6822b0d26148449d881712b60f9c0b2898704f60dcc1ca803d11ce38ac58080b10a0226fa0b2c49304561a4c14240518002001c49488d30006235c027891500da33e44a68521127625640288949046e0594580851704ba240c34184b900b2256c47683e70baa1e0c3488373073238ac473425d8006129c04880d8846f000446980030a4224ec2c7858b11ce240c2538511012a03620b2c00100da33e412e80b105ee2534349865311a6000c46b852112760a740f688ed04ca05944ad88b507ce206c5c6823684bb000417b85211276234c0978003129a13ec2808903094e19e42d880d91a36099c02f822b072e09744ad429d800202c417b806d19f22534349865311a6000c46b88cd0fbe1f844de89651432059447683e5046f0acc31c822b183605be08b8d1a82cb0004469894d0a4224ec132895b11960dcc1cc839711ce346c049821314710146000895911a6000c46b804f122a148449d85870f1e05bc58082f7016207e428288cd0fce269c6538165179a25744ad88ed0f2a))) (q (ReplayFast.packedGroup 6 0x5146df427980d619cc79c4267819a0bac07742658406062212eceff0b76148c00184c1012a03ec6b380110bf9096e10281888477129c33c8d9082ef01a42cf8176846f033403082ef0a1e03ba116c25517a202a2114c50f060207d42cf838f17e108062fc8188837f1c5445a8b290602018c63981be8003000446941cb800223420e3c0010475070e00084a4837f141c38a8adf116a13dc79541b7843e0f047258c3e8317035c0c44165944205920c4c8f50c4e23ca0b9c3af02c1059610f8f3682af0c0c1cc81f30b363c4c07b412f811a000c107835b020a0c5c070411b87c208bc36b86fa822f024c092800302fa3c1c51c4109825602e41fb40f18cd60e241178cb681bb041c54e40838b1e0e64090407187523eb2028c50503f20c0c35788a9143629e455f88cc809f1094555404b871e069a022c2fd072a163476f4041800e24da005c1250006129c04b80d9047a16c433c8041008a002c14382d305a2036c0df81cb02f9002e0928003001635aa022c289051a0c1471d8c530189010600184a7012e036411e86790756098c0058c531472036c30982d31ade0a2418280c507dd004e1868263112100461e08d5e8017135c6ae851e800f00044a68c190a4224ec469800311ae130400389290016004c68d80111206129c6c888e7027e019c1ca80411602024411e80451ace09e467b87f313d213ec28a81f712b233e43308df6808300044698d1b072a019c09f894d0a4224ec17e81f3009620444548d0f007a31d43f08ac11baa2df44a4858309b213ec2888cf90d0e0102025c00103e6234c68d82fd072a019c09f894d0a4224ec3f88a791baa2df463a89490b0600f426c8d0f09f6144440980f119f228c427b8041808211343574045894e000c048823d1ace33dc2c18c04802300044698c19000613040098d1b0016001c49488d7129a124c059806b00a20114473801119ee13f414189a91022012c6a1825105ca343c13d8389072e08ac48a8959009e241a025c00111a6346c4a6849309fa0a0c5c688850b0a000c025845311ea07942f5860b0ed21e4435d8cf8808b00044698d1b0006235c03580b3129a04fc1ca858d01062e344d487ef102205dc0ee88f5008a350c229804b85b60c5c0258cf8808b094471340118002306446980030982001c494800b0026346c02888d70a4224ec092808d1c5627bc1b98011008a053448e825500e20eec4ac80f51b8901c648e806b016625342498915078a08bc40b859d12b6397c4054045800223b41b988d31832000c26080131a36235c03580b3129a124c003892911ea06340b081d7075e0e841b1836112b224541e8858b045e0f840848921008a13cc27b81891d7900460008c1911a6000c26080071252002c0098d1b00a2148449d8125011a27bc10e8e2b1442235c035894d092602e42ec81a9034601c40c88161080a10041fe83af12b633c448a89590d1e0bc400840718926071c0e1861d0c3e03f428b876905b6055c67c40518002234c00188d700d602cc4a684930986148449d8b010a020bf4141896513521f844088ee518fa23b447a804b19f2014447381fb00e21da435c851b1442176408b89ff05022574112822f0eee1dc448a895912b61b741dd8c4a80e30004469800311ae01ac28082fd129a124c14189650fc231f447a8ee511da07ec290893b025626a44088b8d110a215c57d80b300e2252451085d9022e0a046878633007a037407541178002234c1b9837d1a9a053448e40dd929a029427a80b10352241c1e984190826256c71f891480e3140406e85851b51012e4a684930a4224ec02081568027000400580071252234c00188d7129a148449d801319f21a1c2b5804100e22c0428383030d5e22a44d481171206124c032804a822f025c6b38279147e147a038c0010a4224ec0038929002633e4020856b129a1a1c00588d3000600540478cf105f201c448184a7111239f46b382791b22256467b858309f6239c1cc8a750d5e07dc60140718002253434388d30006235c290893b092613fc3578157115201a44d488e71836062c2c5894912b20f0c71540418f1a046c4ac40138016001c49480411206004c27d85011bea2c02009c001129a240c24988d30006235c25980711602094c1948cf70d76161400988e700d207dc5b88967022d004e00083290d761da44a688d3002a33c4349825319ee161404784930a4224ec0978037006a059408b888511022e3457d8c1b0c5624fc4ac83c30b76004c3f2895b11da172c1f4874a82cb000446985211276049419486bb0ed20054678825319ee023c00181d303ca07c447a88ed1ab202e448e88371a8637e413782df084a0904561891506e60f0c1ef89e30dea2562097c00111a6148449d81250ed21614194808f129a124c2598b7110aa2e344428bcd11da02e410780fd0192045c0f288f51ab220dc48e8d430292096a08bc769129a2afc6538c0b12ba1e544ad40718002234c00188d7120612cc4a680e300ca0144473807119ee146c2c281f90d7a2dc416d831d12ca33c43f08d6480e3000446980930006235c032894d0926148449d8a2100e2256449f812f1846260408b412f927e25341b983ab076e247448a86cd036d045e00088d3024a06146298d5d03a623b45fa88f480e3000446980930786004c3d98c5312b61aec47682db186d) (q (ReplayFast.packedGroup 6 0xc9c47286bb1f7204fc0fa87691d6e255207dc05511ba03a43ad802312a232a429180410de2362c25b80030982161c253806304b2016c0958933024a02542dc80fb1b221ac435a81c302960dcc0c282050312032c78441c3826a05240c083a71235052e6c5806304e2000c0cb8d431f06052c06489550bd236c20cbc06305ce0334576414b88923e0c3b180c90bce36c2095c05b04b2018c3e78505096e04fc0fa839b199237540a589550fde350c5a180c90fad0156074875b00462544654852300821bc46c584b7000613042c384a70122145402a832b01f615bc47c86bf11ca194c1cd87690f4604fc66b89ae81d3148c00184c10082008c4a884a71952362c0958b010a2a015407d88f901d22392095c02312a21e3c654852300821bc46c584b7000613043e785870a0a07e409588f90476239409f806107322df475c8ec31b662b044aa80c9019a06246808d4305b60ffa095c06304b2016c17e8f608047129c65485230006362c4f4867500461f3c02084c1149e2c0428284b7111236446b388f911ca017c010801d04b204fc2c481f50256249c17e839516fa3b8c3f780b1134a33c414682b90616350a095c7cf0cea1ed432786bb120a0b6c18a806f816232646a140238cea27a42538523128e14445ac400b9276129c65485231b16000c4a78023128e1f3c02084c1096e05845808507001601bc12e8889102e239447c8953027e019c12c865906021a2c095876d12aa065c6a18699019a2a9a0cbc7b7089231e43b085f50e02036c13682d8825704fc3e78507096e2c4c5d889551152227c3ec8f21019a06246a185f518f101be005894f0f9e058458085071b1632a42918041096e000c26085b1094e25443788655032e359c33f8d1911ca163c037812b07260e1c489891b1176004c4828ed71a8504ae6548d1911ca163c6c58061027e141c38d89af150a22d42f381e714c623ac095843d1166254c48282fb1a3d01be3e785070ee61dfc4aa895300de175c48983490e7e0e4c4758f470311065e29180410caa32a437881611602362c02f8095012e239447c858f04b20e6c1808b2b165e1dfc0f389530f8223aa005c94f02c22c0429180411952362c493819712a21bc43c6800b0caa017c04a809711ca23dc0f9858f1509002e4a7819712a21e340b08b0106061f3c28385230006130402085b1094e32a46c58d670ca619fc0e1868d19e234ac4758ee50fc21f9c50c8a3101063cbc499800b1a85070e3c68ca90de20c0c3e785071b162ec445488a314f22864772808311d624cc7738c530d860dcc56f419782c22c042918003098201043e785b1094e32a46c58889102e23e44a9868b016b1e1c05a4161894e000c048823c816b0bfc32c8259096e141c0318b1317622554454879d14f232e463e88eb1f560622011c93b004616e404a8601129e129c65485230006362c3e780410982140c25b80fb1b22147c32980b5124e1e440cb88f90cfe096417f8b1312aa058439383bb075e1c843b0891312361d7c20f85fb08a2247a0b0c1250c0232a429180030fca06140c088eb0406058477c85fb0e0222143af8a630f2633444a941978f22129c29180030982364432987cf0a0601042dc809519520054460890512a21a3417c86f1176229d4454837314361f9477c88ea816b129c2918003098236442dc812504ba125c74c4023929e24ec2538ca90a46000c6c588e50b121f3c02084c10a06008c58081f5032e1d6c05a8021012e23e412c865906023c544d08373071e254c6ad8912816b253c3e78b01032e1d6c0fa8d8b00c2180428f84b70a06162409f80030ade136c32989e912a219fc378878b155e2a1405a838712a6246c4d08013122d065e6c580610b121e441818d0112f22864040808311f222244a840239b1624ec65485230006010425b84c10f9e239409f894f094e130c04882ad032e02ec05c890511d6008c49381c31df1065e04887cf0a0624ec2918003098201046548589094e362c0cb89270f22070c3058c27157e396c2f585c30b9623ac0c48953025638640fe822503520f4c20c8deb1209070e442888316522864040808311f223044a841978122362c49d8ca90a46010425b87cf0a06000c2608589027e180425384c3058e2414346802311d6337c10a89530f0a172c306888510fe298c6e38bb112aa0bd417188f91a862304009883708921c2c2fd876680471f3c28185890b9a065c4a980b50c0a220c43f886d1b8e1ba437e89550046246a05ac5e70bd617a40c480b512a9065e05b85cd0d1a140c2c4878507e2396c72e8885110221fc0e1881b14c625d457d8dc710a2214c5d88199032e1d2443c880705ea042c39b81c7078e0ac2163c7cf0a06362c00a831f05760ae43f188f9081e1034112891304b21964033895311d60e3c2e5810b04fa2ca44cc42ad8122253c0018ca90f9e140c29184c1008223942c484a703a607ac0fb81df11d61d6c0c4812b01722a1c70c8953044a1a2c3c282ad0a7e359c1638a2f19e10b1e32980911b160b1c4a8888911f2096403382f514090b1e32984b70e1e1bc433f8cd915e6350a156c0b90122362c25b855f0352244c2068245118233644a88d430de219541c9825f1afd0a7633780670d110a3e03287ec851b07e41334289874238aa143c58b15b90a160a285eb10dd0a0e10381888503) (ReplayFast.packedGroup 6 0x253449f8093008a350c18886f10b16148c5108fcd116a2e347ae88dd0a2e087408080d7022d011637887cf0b1612cc12f8045128e3f3445a8b8d0ca23d7434e88dd12aa0ca4232404584be1bc42c584b30f1e362445a88b7171a286c1408d9f131a062401a88eb1ab2013c48d4023925a32a44a8858b024a362c259869f0f1a19b4011894714421f3c4a6867d008a3cbc6a18055024222d45c680891eba131447c88dd09de005435782f9120901561b9839707020e3447c891b1226024c1318c10808b162c6c588a9114626a450c8f5d024223741b98e96804724b46548d8b008a00dc032806b11ba23e44a8892d0cda1e3434f8d8b09661f3c00a894d0cfa2414378868d05f2283453a869906e60e046a18023123501164a8892d0cda1e3434f858b1b1612cc2668b8d12ca22d43f088a31366246c3e7894d0cfa22ac7978ac9024223746a188f906e6008e1318e8a800b362c49d8ca9001624b42598069000a249c011894703ee01144a787910a1201544a883990cda0a1a02ac92d128e01144a78005124e14240fb8d8b00d232a42c6894d0f9e323c0a38aff171a0dcc1c588f9110a244c77c8e670dba090447585cb1896254a022cca9000a249c4a381f7125a16346c5813f096625343e784fd1d72255402289510f3601545c687ef02ee0dcc1ca838b06fe23e4489891b0cee1b743954055928e24b42c68edd1c5e23e432986bb0d720ca428d404583ee01a42c686f1127e0e646b840239276002c0028927125a32a46c5894d008a25443788022808b25343e78d8b00d232a42c6881712a601144a788e309fe3b2c345878712ca26a445188110d5e020418182f911f2237400a8cf0808b25343e78d8b00d204fc25987b3008a194c321865f0d763f1447c82db063a2374188890503e601ba022c7cf1b1601a42c6813f09662fb45c6896513521fbc3f0881100aa237428081f316fa099c022837306fe350c47c891b04c60c4433b8c1480ab2534250815f05b623e41ca85b4804725343e780690b1a04fc259893f07322fb442a8b8d136e1fbc45a85e71b822df475a80830e3623ac46e81d319f21da42ec8620800b24b46c580691952163409f84b30a46000c25e8023129e01544a387cf11c600145f6885501b226dc038808b0bce350c28e80e512a203a4637895481d313fc034858d09661a5c3b9846f17ca0b6c03d40e58bce16cc3db8c790c46255410685ef0311036637486f70dfa1bc44aa891b12a21e74119408b91c601a42c684b30f9e2fb442a813f00e2350c189807b0fa211bc06486970c620b5203dc24d04c2224448d407180d2163477740559b1601a42848ca90b1a12cc02a88f90ce213344b288a3171a22143f78855027e148c00187cf008209646e387d112aa032403888dd00f6254c3c28cd100ea0b6c061407b9b1601a4654858d19be1e641d988eb0816022c085891280e31f3c03485090b1a12cc33884cd171a22143f781f51baa08a476a839b1226254c05e895080ab14246c580691952163409f84b30f9e238c4a68bed10aa2e344b28dc70fde22143f088a312aa015446e81f51baa26e411b8ed506e606246a1895308960c3416a8799091607043b14055995225346c5813f1b8e25543e78325011e0054482868d00aa1e2c3c2895112a6370c66f81891da623aa02acd8b0d4a396c32488eb0fa203241e74023925a32a46c5802311ba27744a3805511f201a42c6813f09661f3c5fc894d09fa254432d8d9f0de221545c6886f050a371c2f3818912aa112c6714055925a008c46e89dd128e0cac6c580691952163409f84b30a46000c13887cf008202cc5f6825910aa371c3e88955019222743d18f830d06350c06881890412112c24587210ec1008e4968d8b00d232a42c684b30a46000c25e80550a7e15142a0854300e227ac4a8802311f203643e78005049224fc2808bed0de2254c03d8b8d12ca1b243f787e112263ad43dd81e711d5008e02a807113d62544071892d1b1632a42c68523000612f41cd802280e30154071892d1b1601a4654858d02c6148c4a380e90b7e07d428588f90f6a010428d8bf70d7e259416d83150fc20a3c6a14055925a362c0348ca90b1a04fc2598523000612f402a89470a1603a447c8041016609640958bf701ca254442a8383071e1ed46e3891b1226255436e807081d332a44968d8b027e12cc193892d128e142c071858d17f2253428d89511b4a1afc42a87a31b8e255202acd8b00d232a42c6813f09661ee402a88f9064e03643e7800517f23ef428089510ca613343788855171a26dc3f785e71d6a074c0f3861f0bb223aa06ccd8b06e60c9c3dc80690f9e2fe47de850112a2194c2668393070e2594489891b0fc222ec3ae8013120a23ac6a181e705c20a3a02ac7b91b1601a4654858d0966000c138805507360e0c1c789511236244c36e81b5129a02cc03886e90f9e09645f6895508de215434e8d831a86032403cc3151f0501566c58069195216342598935000a14040598bf704b20392011c2710f9e001447482db01e5002e49d8ca90a46362c00184a70016008c4a88055128e16c42d581610a2223e446e80d9012a239409f858f0736010402d84b704b2065c03c8d430eb60c546a040558046254465485870a46362c00187cf0082130425b86f101d21d6c02a88dd0a0a03ec47c86790476)))) (q (q (ReplayFast.packedGroup 6 0x350c2b28507057e2572038c6270082155465f8029005e0af41e982b905b6148c25487cf1276173c347800311ae2a6c18e830b06460c844a588fb00df350c580875b072e1e0c03182510e96320c68740458c4e01042aa8cbf005200bc15e83d30f9e148c49d85cf0d1e127402a874b118a298c0228ce880ab01043bf8054808b189c0208555197e00a401782b905b61f3c34780451602141c68f86af00ab25643b6804f8aca2572022c6270082155465f8029005e0af41e982b905b61f3c291893b0b9e1a3c00a8309063e23ec6a1875b045e1e1c48a874b16320fec464869b124221344ae84210aca118c1cb894a8047189c020852312761f3c24e84ad0a2a384433a84bb15361d6c47d86b919e225243b487a70d2608ac4ad88711186128a008c6270082148c49d86cb0da225644ad8675162d00063138001011a148460c8155170e22e448a88ed0712046a007c00f0312149c29280030c4e0bf428288d7126631f40aa87e1123a25e412a837d1a1d003e29385250c4e053c473400b8b22185a004c067072a07dc255896b1b0d001e28080b105e60acc40e89a914f2029a002c93b00160014472800f0b7604946c58ca9125a12cc2918003126a001c00889470b0a13f400488dd011a3bfc4938023031217ec0a285eb03ca3ae44aa8045041e23ac2e68605110a220c43f8b8d10da27b4374863f0ece367c20e8ba6808b05f40b98184804702346c58003040606141b983c311f203d407940098b0a24d46c58065001223e404983c31572061401180c9019a032c6a18189037a08140fd82d5124e23ac18885cd015e031c4a7402383a604d46c580650b0a24d42598c71008a06240a68023123631d413089da808b22144dc82850fba19343e8402385b606ec0de820505aa249c1758d428013362c03284fd0b0a02245c68965110a1f844dc8189004600ec0a4891b0012074c10280ef05fa249a011cd8b00ca13f42c28089171a22144b287e11372062442a80b304b209c425980031b8e1f444aa80c9019a350c22c82d905aa09b416d80091df607ec47540118a4624d4003800f0b7604944968ca91b16000c40b8953004623740328501008a1ecc02788f904b202cc02a8927078205fc0ff8011026a244c010801d00de032406680791a8501be059850100ca12cc3e687d10fc2206442a8c2309de13c407680eb04d233c202ac259126a140403285bb09660bf402a88eb00de06240a280cb13b631f2037c2130b763eac004895512361bdc214814906fa372c571810e80ab02bc17e82590a02019425981ed1dca05743ee87e10aba1f444bc80cb021e06241be82070012246a027c7b311ba205c4a989350b76049404983c317f219dc4478a3918a6249c3998905018a074c2a6869507ce02c40188225138501164968935001e008c46e85011b16019440b89530a46001c4a7868b008a024c1e18d1918a6249c4758303015e378a022c00f102e254c49a894f0d1624b4011851d11ba148c00385bb1952362c47c86811a1202d44934023902e254c2918935000e16ec0928d8b1dfe3a5c4938373078623e40358023129e21f417f878709fe37a2011c1250b763a5c1e188f9043a023442f89131dfe249c40b89530a4624d40038d8b0f660a2c7348905048a151c34a8f191e7d003e092892d1952148c6c589510b16008c49a800709fa13fc28084e709ca13a449f86f1128e253c46e8a2113ba3a5c007892706e6254c7e688b5115e2e3457d8115003223bc47c40238046249c4968ca912a2162c0928d8b0966148c49a8007127e1bc4027808d008a23e4341806b04b22fdc7b18855171a26a445a881100aa246c1d38a5b029a38ac09a81891e0a251a02accdb13620b6c3b486a10d76253a022c21b011a25446548523126a001c378893f0b1604946c584b31a320ef4022817b128e3a646cf84c5026a14fc2a1803709da0154577891b0e163a7c489837b00de22dc456887b1552371c2f3835d1ed22552037c37b144601343b48d0280ab32a40c481090bd623ac4db81d910fe1812027c523126a001c0118927125a32a44a8858b1b1612cc46e8f5d009e024c022404f9b1624b465489510b16148c49a800711ba3d744d4881112ca228c3f08065127e008c49388f900aa246c1d3804f0b6a304c1c882251226356c4a98d1f129e23a40e48315120a2dec6a1404f91f2237416d8301009d015647c892d11ba01944a8893f070a336c54182db009f23a44a74045971a21544a88ca90a4624d400386f1024a362c68c8947050a0624102817b15de04d43858dc7136e25542f3844b0ecd008e4968ca912a2162c09285231b16008c4a7804506e60e5c1c0838d126a23e448d8913000e024c120804f11ba01947ae89650fc2015416d82eb0522098c6a14055997231f44758d590311013e6548523000e1bc449f82410126162c0928329002a0a247af8291120a251c6a1824d0f1e013c4e783ef0a82033c1b28b86809f0b7c6c584b3014a02e447581f1131a0f9444289a710362e34328884d098a119c27782c3055d0116011894f125a32a44a8858b1b16253449f87cf0de2011447c868300d62fdc0798b8d05b622d456786ba808b32a44a686f10f9e24fc2c581251b1612cc04980451a86013c4a3878f1b1222d445b8b8d14360a047ae898d0312237447580b919c1013e6c58ca9024a) (q (ReplayFast.packedGroup 6 0x155465f801d014a148c49d87cf093a0f9c1f883ed07ba24a44768915124202e408f8b0111ce01544a485050b2a07d45ee80770ed21e044ae89590dfe10fc3b040558c4e01043e783f111da155465f801d07ce24a41f68915023e239c00188d701722c0403080a5008a148c49d85cf0d1e12743dc821900aa0dbc27c885700f21444481807f1b4e346c5fc895880f3011431380410a4624ec36887cf093a1afc35c832700e3194c35988fa80ab155465f801d00521f3c27d8501120628fc26d85750c45011631380410f9e148c49d85cf0da21a3c2aa8cbf19f2011403c80550e9601c42838b01010202ec05c80a68103189c02087cf19f201c42838b01008a1a3c291893b0b9e1b4403c80550e960f4c045892913ea0204053ccf107e223b2045c3d30c4e01042aa8cbf07ce0f8c67883d71229020631380410f9e33e403884ff1206155465f85071602024427d8079042e041416d80ff147e011434785231276173c36880550e960f4c00188d7093a27d4540831319e223ec2268d4301c208ac40082511d02202c13d806711cd01c6022862700821f3c34785231276173c3688cf900f201543a583d30e7212742aa8cbf010201c467883e707e20fb41ee892911da245449082190252068404588fb089a0bd41158b40811709041d8835306961b841e487b7090d0206022862700821f3c34785231276173c3688cf900f201543a583d30e72155465f800311ae12740528027004a00741b787df010233c41f383f107da0f7449488ed122a248405c8335023e2c041d888e705f60d4c030819f1efe1b8407581890ca61edc70680c9039d020631380410f9e1a3c291893b0b9e1274052836f0fbe155465f8027008a1b4467c807900aa1d2c1e9800311ae0adc05d80bf05b62c044768f7f1dca113418c892880f3011431380410f9e33e4291893b0b9e1b443478555197e000c46b89490a061e143a583d300f2364c3ef8081004e022c67882b7017602fc16d8b0111da07bc466408b8c4e01042aa8cbf0102007403c80450f9e1a3c291893b0b9e1b4467c89490f0a1d2c281800311ae127425183f107da24a447689150172047c58088e705f6018442d40818c4e01043e7868f19f225242818523127601e46c98881008a173c36887850e960f4c39c85df0aaa32fc0388cf109460fc41f6892911da245466681d3042218342ca88e680f3011431380410f9e1a3c291893b0b9e1b4467c89490f0a1d2c1e985030e72177c2aa8cbf014a01c467884a307e20fb4058892911da24545808215199901c631380410a4624ec36887cf0d1e12742aa8cbf057a0aec112823f05b611345a040458c4e01043e78cf90a4624ec2e786d10d1e1ce42aa8cbf000612744628a6300e233c403c80451292177c2818cd10f0a2ebc32988e3089a19840528903002a256406780970a3e27a419f89330ade15f40168ab880e3230c46388c50c4e01043e785231276173c368868f0e7212742aa8cbf00e203145808081011e0be41718929121e029c11080d709f213ec27f8a81120600a405c8a3f0115035e31380410f9e0be44948555197e023c291893b0da21a3c24e80a505462a04438851311c6240a053c0410aaa32fc04788c50f9e148c49d85cf0e7225242ef85030f0a2ebc05280b7019e33644768933041e04741fb40818c4e01043e785231276127434785cf118a031458080710da21ce42aa8cbf0102194c47186610c5e240c4ac80a71292177c2818785175e029406780b71266153c47640cf918e286c46180410f9e155465f85231276165472d84ab10c6183447689290226074c6668914814f189c02087cf0a4624ec24e868f0b9e03145808565014e2572062c507016b02c45d740a78c4e01540208555197e01c404b8a6310361f3c34780030a2639f40148a810eb60f9c15984eb016e200c476869b042e322c4874081918a01c446387fd14c6189c020852312761b443e7868f0e7212742aa8cbf19d2334411a8cf7122a01543578b1909f613fc275850712062c040488a3f0102257434d890f061e020c4738089020a00a405c808b89b6179472740898082148c49d81d30442085c3ad88ed021a305a041c21d00ad020631380410f9e23145318cd119ee1a3c02a86af09fe240c51f84fb0a4624ec24e86d119d208d448a8555197e01c404788c3143215944a580810dd215fc2bd87050e2a007c48e8387196a24ca040c7cf118a298c6688cf70be2232442688c31432155465f852312761d9c3af841d0f4a1d6c1f380f708ce24cc0e9805680e3189c020852312761b443e7868f093a23ec22686ee808b298c31380410f9e33e402a8555197e000c022807900e225742b2894b0cc2347c27d84ff0a0e240c58080910ade005433f40798c4e01043e785231276173c347849d0aaa32fc16d807916020c042838d1b175e08fc12b40798c4e0104291893b0f9e12742aa8cbf0176005415c844d044a33a2038ca630c4e01043e7868f0aaa32fc00185231276127403884fb09fe141c4818b01012215bc05d865319d22c64112869b05720c24487407194c6189c02087cf0a4624ec2e7868f093a155465f86af10062ebc226869b014a08fc5ce890e808b189c02087cf0a4624ec2e7868f0aaa32fc014802f05720af416d83d300e233e402a80450e96113433088c5002a0c144ac8a631602) (ReplayFast.packedGroup 6 0x231c3fe88c500821f3c291893b0b9e155465f8baf09f613f47208cf7043a022447340c580fe189c02087cf00ee346c0378cf1008a148c49d85cf0da21a3c24e80b1018a1da43a588c5175e13ec280812c818b189c02087cf00de33c4058807f0aaa32fc03b8d1b008a148c49d85cf0d1e000c46b849d0d761afc33b867909f6252c48187db00ca25946d3407f8c4e01043e78555197e01dc68d806f19e20114291893b0b9e1b44347800311ae127416d8329064e0c44580875b1a8602c40668abb120619e403f82b3046a245405a80c50ed21e243838cf6818b01043e78555197e000c46b8e15084a10ac216891d0312115c4ae40b58aaa32fc0e981f3014f015c499407f903a207c27c88c909f630c43a540778c4e01043e7806f19e2006c02285231276173c368868f0aaa32fc00188d7045601dc16d807f0cd619a4481895913d22a6c4a482a70eb61e243a588c51192206c42682b317c602c405b8933160223b4040ce810a2a04ba03fc07705b6189c02087cf00de33c411580450a4624ec368868f0aaa32fc00188d7093a200452e880b016202dc0b38b0111da0dcc19583a30eb60e5447340778c4e01043e7806f19e208ac02285231276173c368868f0aaa32fc00188d7093a01dc35988711352230c3a587690d7e13ec39d80b100fe2c0203bc62700821f3c0378cf1008a148c49d85cf0da21a3c24e86530cd61af435d890309f61da428a874b160202d4462406f8036011431380410f9e148c49d85cf0da21a3c39c8555197e01e447d806f014e00bc01082430dce020435e86bb09f61da403b874b0cd619a4464890312b2213428a89e9108214443278b010e5e25243ad837303f216f2040c7390c4e01042918555197e029c12186e7004200bc0378045003601e447d8003010201dc3358669120625644f4856f10821adc39440a78c4e01043e78555197e011400d807911f6148c49d85cf0d1e000c46b849d057a0ae416d830b06460c846a18b010eb60944031808100ee0154335866911da240c4ac840108262a6c4908915129210841c481f91b75020631380410f9e0114190875b06462c041858d4305b601bc2aa8cbf003601e447d85231276173c368868f09f6141435c8cf70ed21e843d9874b12ba252c464842d072e377a037c62700821f3c2aa8cbf008a006c03c88fb0a4624ec2e786d10d1e000c46b865300ee035433a894b01020ae416d830b06460c8403740818c4e01043e780450aaa32fc00d80790ca601dc06a8675129613ec47d85231276173c368868f0006235c24e8225048621c440089151186202c1c8874b13b2261a03bc62700821f3c2aa8cbf008a006c03c88fb0a4624ec2e786d10d1e000c46b849d00ee2c0419182b9044a21cc43889a911861d2c3b486bf00ff145c28a8949120601ac0054079863a339203bc62700821f3c03c875b0036148c49d85cf0da21a3c2aa8cbf0006235c24e806305fa01dc02a802111da0af40388413161a0e2448a40798036011431380410f9e148c49d85cf0da21a3c24e832105720aec112840d0e7602bc47640778c4e01042aa8cbf0006235c031801b0f9e148c49d85cf0da21a3c24e82fd00aa23b40388b0d072e0e241be839512b2245448e893302522aca038c627044a08bc15e84131229015605781ed1865006e022862700821f3c291893b0b9e1b443478555197e000c46b849d014a00a4013801d003633c405d80bf160223b402a88fb00c601c403b865300f20dbc39d87df045e24540e4875b05fa3b9203cc6270082148c49d87cf093a1a3c3688045014a155465f8029003a006c67880bb160202fc476800311ae009c02a88fb00c601c403b87390bca173c27d850501aa33dc51f8a9b09b6252c2ba861b0c3a1da43dc81d30eb60bf41cb899c80ef1f3c291893b0b9e155465f800300ee13ec280856f120501de1b784f90fbe231c3a587690d760b6c1908cb90eb501c61e983e9056e0c8449440558b9e0c7415b83d300aa1af435d84fb0ed2219202ac6530cee19e44a589030b2e140469089651835006e05280450c4e01043e785231276173c368868f0aaa32fc00188d7093a01540388cf700360dbc27c8857118e1d2c3b480771a361c1c48180790ca619dc60d8597129501e638389031f8a1aec58082db06222aec0668d4280ef189c02087cf0d1e148c49d85cf0da2231c3a58769103a011424e822b0d660acc32985c08037189c02087cf00e233dc02a80a5008a148c49d86d10d1e127427d801b12b21ecc35f86b905b6194c33b8076803713ec02a80a5008a189c020852312761b443e7868f093a006c3b487830d7e1ae449482db0ca60c9c03bca5d045623ea00dc4fb0c4e01043e7807119ee01542aa8cbf003a00a402285231276173c368868f000612743a588c3143201dc68d807f12061efc2cb80790eb6006c48a407f8cf215ba03cc62700821f3c2aa8cbf0a4624ec24e868f0da2173c3a588c300ee346c28087bf0b2e2c043ad869101060e644734077845619a4438407180aa189c0208555197e007401480a5008a1f3c291893b0b9e1b443478003093a01c427c84fb09fa14144818b010ade3844329867511f6252c115878116d901c6022862700821f3c291893b0b9e1b443478739093a231c3a587690f021dbc3c4895912ba24a459c8bf900e2383202ac6270082))) (q (ReplayFast.packedGroup 6 0x2c417b874310ae259422a8d210b8614cc4768e350532280448a40018112189c02087cf0d26001c022875b0036256c2aa8cbf0006235c291893b093a25242e280010d7e1e9c4a586cb00621aac5808d1b1c22390c48180a516d60f6a000c6530c4e01042aa8cbf0006235c291893b0f9e127404586750cee240c28d88fb00d6306c11582f1196e215c1be839513be247449985af0001022e358862700821f3c4a486930036256c291893b093a155465f894b0d9600c43558b011a36145404584a90ea61d5437285e102523b22044c62700821f3c34980450eb6006c4ad8555197e000c46b85231276127435e86bb09f61da43d387ad1296252436586ab1a3600c45808515011e240c1ed866710ae200471982250e2100c631380410f9e148c49d85c5093a11544408c90800f189c02087cf008a1d6c00d895b0aaa32fc00188d70a4624ec24e81d3006202246788693000e1da43d387ad00fe252c4a486cb0b8a1aac68d808b0d7a13ec306888511022e3422a83db16021454481408b8f9e19e406a84fd1205001e31380410f9e0224678869300620f4c0e980450eb6006c4ad8555197e000c46b85231276127435d86bf0ca613ec04580d511f608ac17880d70cea240c60d806b10ae001c078880116022454361851706b1035e31380410f9e23ec3298555197e000c46b8523127612744a586830d960e5c28a863b18ee2c0206ac6530c4e01043e786930036256c2aa8cbf0006235c291893b093a19dc33c894b12061b2c60d885712ca200411a8915082e23b4067c0b71a41022e32986270082148c49d808b1a3619dc33c80c59296165c481408b8c4e0104291893b0a5a14bc29487cf0d26006c4ad849d045633a439d8831016e240447684171229022601883d303a6189c02087cf008a1d6c00d895b0a4624ec24e8555197e105420c891511da1b5c2e88119011201e415c88fb044a0e243ac811b00fe20c441986bb0ffa194c0cc84f719d1022631380410a4624ec01887cf0036256c20a8915083223b408c85d10dae0f4c0e980450eb6155465f800311ae127405280bb03322c043fd87f90ffe2694417886300fe1aec35f84fb0faa3b9431982fd068a346c1c6867712b101fe31380410036256c291893b0f4e1eb44a58593129100c631380410aaa32fc0188cf1004f0adc01382ba8063074c31380410f9e01143ad801b12b6155465f800311ae148c49d849d0d2600c435e86bf0ca61da43d387ad1296252436585930d56171468d8679120613f449540318c4e01043e7869303a601143ad801b12b6155465f800311ae148c49d849d09f601fc05280b1016e2c0447685170a2a03e410789490952240c473859101121aec3a987550ca61b0c0cd8c1b00622a8442b40898b221da43d38abf12960e64263407f89f6189c02087cf0d26074c00d895b0a4624ec03f87690f4e1eb44a589490b2617146c98bac80ff13ec31380410f9e1a4c00d895b0a4624ec24e8555197e1aec3a987550ca61b0c2e186130e76178411582350336067468d89150cf212a44e7851a808b189c02087cf0036256c291893b093a155465f87af073a1aec35f8cf10ca613ec3498045160202c403b87530eaa01bc36185c30c261cec28d822b0cf2346a03bc62700821f3c349801b12b6148c49d849d0822102c47689150ba21b5c11a873a80df189c02087cf0d26194c00d895b0a4624ec24e87530eaa123436185c30e461cec372822b0762346a022c62700821f3c34984fb0ca6006c4ad87af0aaa32fc00188d70a4624ec24e89dd0a2a252425489030b22306c42b8d93014a02dc4768411042a1d4c0d987550e46387c56686828037189c0208555197e148c39c8045003601bc1e9808b125201fc15d8cf107e20fb4476891500ee2c0410a89dd0bbe333203bc62700de01043e783d3003601fc15d8cf107da24540458929008a148c49d85cf0da21a3c2aa8cbf0006235c24e80b100ee1aec35f865309f6115427c873b0fbe1acc15088cd1a36074c1d8848c80ef189c02087cf00de0f4c00d807f057633c40588555197e0fc447683ed122a04a403b808b1252011434787390a4624ec3dc87b51292177c4a585051b2606a42c9888103a6341a03fc0770c4e01043e7801b00de022c49480450a4624ec2e786d10d1e155465f800311ae0b6c1908327054e0cac67888fb19ee2c041f8822b0f7202c403188ed0dc6086448185a30a222a6c47386b91296166c329839b14bd01de31380410f9e006c037808b12520114291893b0b9e1b443478555197e000c46b807711f601fc19082a7065633c467b8b0107e208ac05888ed0dc608644818511153628fc4a58c2b0ed6257203fc62700821f3c03b88fb0ed2006c037808b12520f4c02285231276173c368868f0aaa32fc00188d7093a0aec35d86bf19e2194c27d83f107da08ac476891510021cec40580b1054a059c58083730f8501de3b486270082006c037808b125201142aa8cbf00f20c9c5fc8cf112960fc41f6878111da245467b83b10eb901be022862700ee346c03f80c5160201bc3b486bb0d7e19dc28b894b0f022522037c62700821f3c0228555197e01dc68d80c516023844481807f00de33c400d85231276173c368868f0e72000c46b849d0e9623145c6808909d602dc47680591292177c2c880cf07b624cc2a789588113) (q (ReplayFast.packedGroup 6 0x1b5c117873a80df189c02087cf000233e43438523127612743ed80071602006c4ad8555197e0054678803d125201dc022894b0d961cec1128235122a0ec46b188e70b36218c083810d06a623b410a80b91d221d340d440458f560efc3aa8bc91d22178201ec0410f9e0be4556878d0ef61e444ac895d0aca33da003c62700821f3c0008cf90d0e155465f800311ae148c49d849d0a0e022c01e807f0faa1f9c06280070eb60c0c55688cd0ed21e343c8804512b2169c67b40078c4e01042aa8cbf007a1f3c045800119f2141c34385231276127403f836f10ae000c46b8007018a1d0c48180970faa1f9c3ed801b12b6035c4a586cb0e76218c04489151176102c5d58cf105f62ab4466876903a601ba044c6270082006c4ad8555197e148c49d82350232022206bc0970cf60efc05e84cf053600bc42040c58c4e01043e78523127612740008cf90d0e022c283807f0faa1f9c3ed803d000e006c4ad8555197e194c47186610c56240c4ac8863020e03144948607017a239c0898914818b1f3c2838555197e000c46b8303119a074c0f98e1d126501fe01e808b0c4e01043e7800119f2006c4ad8555197e148c49d85c30ba2171429a853311da33dc007834919e21d6c03f865311c61984317890312b228fc3d4856518ca1d542ab8c0f12ba06241e98915123a1dec0f082b480ff0bec31380410f9e141c343801b12b6155465f800311ae148c49d849d1c6a245405a8417119a1d541a687e6807b022c31380410f9e000467c85070d0e006c4ad8555197e000c46b85231276127447d844d0602018c01e85c30ba2171429988ed19ee003c1a48cf10eb608ac5a08a5d08ba2c3201ec6270082155465f800311ae1f3c47d8063000233e4180844d0116141c3438523127612743ea8aad18661f9c40980eb019200f40668d0f121e117c7c18928800f022c31380410f9e000467c85070d0e148c49d849d0a52001c3b4836f00fe228447d844d1aed022e31380410f9e006c4ad8555197e02c4057808999e2003c476407f800e1da431380410a4624ec29487cf000233e428386870036256c2aa8cbf0006235c24e87d50fce1ffc03f8cf105f62334556866112b21eac3d4875b03f2252203fc0410a4624ec29785290aaa32fc007823f011223b2003c6270082148c49d852f0a521f3c0008cf90a0e1a1c00d895b093a155465f807f19e2003c47680af0faa1ffc0038d1b047e022615b83d3081e06640f6875a800f189c02087cf0aaa32fc00d895b00fe33c400788ed015e148c49d852d0a52000467c85070d0e1274332873b000e08bc4948569122901fe31380410a4624ec29685290b061f3c0008cf90a0e1a1c24e80b108aa1f543ef881f00fe23ec226822b0e7501fe31380410f9e000467c82fb0aaa32fc00188d70162141c46681d30d0e006c4ad8523008a24a402a83d300ee18bc1594055891a1d4c1df83b10dc9011631380410f9e006c4ad8555197e000c46b85231dca07e40f981e111da33dc499818905320f0c7a040018c4e01042aa8cbf0006235c291893b0f9e1274022875b000214a4296807f0d761afc32984fb00aa2c040448cf10d2602c417b84550e7638d43ef822b122a233405a8d1a8113189c020800100fe1afc02a8b0109f61aec3298523127614a4022875b0036256c2aa8cbf001e23b40038d1b0cf2223c06240558082148c49d85170a2a25242c88902801f02fc20c82ba800f189c0208555197e000c46b806305fa1f3c00d895b0a4624ec24e81ed015e015431987cb024e0e244ac88a71229000631380410f9e01143ad801b12b6155465f800311ae148c49d849d000233c404480d51602001c3d686bb0d7e194c28889030e86215c4b289750fc2003c47d868305fa135477288ec801f01043e78555197e148c49d8079047e029405f82b711da0f4c20a85d103da126c0cc40078c4e000467880d9008a1d6c06a8b010112001c4a4800f0116346c06b851a81b3189c020801b12b6148c49d86cb0dae256448a87a7114d035e0fc80410aaa32fc00188d70f9e01e411f8679012e02940148025017e1aec239829b11da1da42ff8373179a31b4473400f8c4e01043e7800119e2252404580450eb6035428d8b010112001c2aa8cbf0006235c291893b00c6035c1b983951266003c04a857281af189c02087cf01aa2c042aa8cbf0006235c03182fd03f2148c49d85c50036256c24e80d7014a30cc31486330f95035e02087cf0a4624ec15d82b9082a106411289150eb223b206ac62700821f3c00d895b0a4624ec24e8555197e02ec00a82bb057223ec20a8419044a245447686d707121d62045c089000e189c02087cf008a1d6c00d895b0aaa32fc00188d70a4624ec24e86bd0d7e194c3b487a712961b2c04589030d0638cc03c83730732009400e8a131265022e31380410a4624ec3e7801b12b61afc3d3894b0d961af432985c5011201143ad8555197e19e447d8397093207e40fb81f1160224cc4768091173d0226003862700821f3c00d895b0aaa32fc27d86bf0f5a252428284fd1602240c05d8bd28003189c02087cf008a1d6c00d895b0a4624ec24e86930112000427d86bf0f4e1eb44a589490d961aac27e816e80030224329862700821f3c34980450eb6006c4ad8555197e000c46b85231276127400087ad0d7e145c2888b011206) (ReplayFast.packedGroup 6 0x2bc291893b0ba20b6c2aa8cbf0006235c00b87d512521f9c18383191a8623ec066806301d5015611286270082006c4ad8555197e02ec00a82bd11f610541178914802f02bc5a38ee4800f189c02087cf0d0e000416d8555197e000c46b85231276127443887e1000e346c00b8cf106360c64580875b009f141c77240178c4e01043e780071a361a1c291893b0ba2000416d849d016e1cec52e850707ca003e58083251251001e31380410a4624ec3e7849d0d0e200440585d100020b6c00d895b0aaa32fc00188d7000e33c405b873b14ba141c1f283eb160224a448a8313017a358c6a1894b053a239a003c6270082148c49d87cf093a1a1c400880b00020b6c2aa8cbf0006235c4c3800719ee003c27f850712062c04048831f0eb60e541cb8389126625642b38914801f189c02087cf000e33dc291893b093a1a1c400880b00020b6c2aa8cbf0006235c4c388710ba21f6c5a080af16020c7c3ad83950f1a0e244998959122a02342b340078c4e01043e786870a4624ec24e88710ba2000416d85030fb62d04057879116020c7c49440018c4e01043e7801b12b6148c49d849d0aaa32fc0008cf90d0e01bc05284eb009e252400b88fb089a022400388ed016e33c415c82bb0486103c48a875b0dae0bfc5a840078c4e01043e7801711f602240008cf9089a013c4a4806f09d61a1c00d895b0a4624ec24e8555197e003c67882f5000e252c3658bba800f189c02087cf0aaa32fc00d895b001e33c400b88fb0112000467c844d000e2c04343800311ae148c49d849d00aa24cc04683a3041e3cc41b98915034e1b5c58540558c4e01043e7800119f2005c47d8555197e006c4ad800f19e20bd4044844d009e252403784f509d61a1c00188d70a4624ec24e859500ce1f4c4948411017a1eac3a989150d860e3c58640178c4e01043e7804f129201bc27a84eb000e2c040008cf90036256c291893b093a155465f801519e202dc476801711c61984315890312b2035c3ad87910a9e239c0fb85950e82041c0898915008b09041dc8a3a802f189c02087cf00de001c5808555197e005467880b711da013c4a4800119f21a1c00d895b0a4624ec24e8017125208542088055008a1e644a5895d0d9601dc17182a3121e200400988af0592247203bc62700821f3c02789490a4624ec00d895b000e2c0400b892900de155465f801519e202dc4768411008a252c2c986cb042a01543b48001011e029453f851909ea13ac67c8687093a1abc5a088a9046a14f448a81071756134c4e740178c4e01043e7806f000e2c042aa8cbf002a33c405b88ed009e252427a84eb000233e4343852312760be43c886af1152228c50d8a19095624cc1d183730786005c4a5404f8c4e01043e7806f09d602940038b01000233e4343801b12b6148c49d849d0aaa32fc03b89030cc6035468d801519e202dc47682170bb60d24498875b122a0be436b823516821da43bd804f0531035631380410f9e000467c80771206198c03780a5000e2c04343801b12b6155465f800311ae148c49d849d011201ac06a8cf1016e0bd447682170bb60d24498875b122a1b5c6f240d5811201bc052862700821f3c0008cf90d0e006c4ad8523127612742aa8cbf05720aec121840f122a1d6c36b838904e501de03780a50c4e01043e780071602000467c8555197e000c46b8523127602442898afd0116041447388ed03a60884105810d016e1d6c0c48cf1026e005415c88fb089a08941ca82ff16a501be31380410f9e001c580800119f21a1c00d895b0a4624ec24e8555197e01bc2e185d10b8a14cc4768cf7042e02e40078349126233c43ad891505f238d4471844d1206144c720406f8c4e01043e780071602000467c86870036256c2aa8cbf0a4624ec037865311c61134330862b0c5e240c00a895919e2035c3ad80771292140c6c98791110212ac258893280ef27a40208555197e023c00185231276144c73e808b0f52159406c802911da303c4ae8915020a0f9448e877b0232074c15a406f8c4e01043e780071602000467c801b12b6148c49d849d0aaa32fc03784fb09fe140c4818cf7012201dc04588ed01aa022468d801519e208d448a808311ce043406c894b0b3614f445b80f71252102c1d887b1179103663d4867b077220f206ac62700821f3c2aa8cbf000e2c0403784fb000233e42818cf709fe240c048808b11da01dc343852312761274400887310161ff406a8cf101760ae408282bb15fa090c0e983d311ce2454089819881ab1ff431380410f9e155465f8007160213ec0008cf90a0633dc27f89030122022c4768077147e006c4ad800311ae148c49d849d01aa00a4012856f09b615d42be8cb511ce043429e859b12b21ea433d862311f608840d383950eb503560208555197e022c47685231276041457e81d30442239c3ad80c5821a2a92045c217174901de31380410f9e001c5808555197e000467c84ff120602442818cf70d0e006c4ad852312761b0c36586d70a7618dc4ac8915017a1ea42b3875b0ea6229c2ab88e707a633c447681e905f225ba037c62700821f3c0038b01000233e4343801b12b6148c49d849d00de23ec03b891501121cec365852d12b202f43ad803d01aa33c2044c6270082001c5808555197e0894115807f8f7a33c203bc6270082148c49d87cf093a))))) (q (q (q (ReplayFast.packedGroup 6 0x235c36586d70a5a256448a80bd0eb60cbc3e985591265008e31380410f9e23ec0058cf90d0e005c00388ed0002006c4ad8555197e000c46b8523127612742ed83490eb60044678832f045602e410b8931122a1b5c1c488011016069a008c5db017e106426a82bd0eae090c372400b802e189c02087cf000e23b400082db0036256c2aa8cbf0006235c291893b093a002c67b87ad0bb60d2414c8a010ea21d6c54d84d5122a1b0c4818cf1045e0e2403586931619002e00b80010c4e0104291893b0f9e127400584fb09d2141427e8b0112060c8c195801119e21d6c011894b0b261aaa005c6270082001c4768555197e000c46b803d160202e4005806700d624cc4818a370101002e31380410aaa32fc00188d70f9e000401e8b01062e350c128832319e208ac349801705b6148c49d849d04f6204440589a91002002c4818515002100f631380410f9e148c49d85c5002e001c476800105b6155465f800311ae018c01e875b03f2012467880bf061601c46a1825112fa0a32024c00105b6189c020852312761f3c24e8693179d00f600b862700821f3c00388ed0002006c4ad85231276127420883210f5e1d4c67886c30d2608ac058873a802f189c02087cf000e23b400082db0036256c2aa8cbf0006235c291893b093a18a4317801711f6113401e866b0cd233e427d86b7120625642ab8a9b0a2a24544a48b010b8a018c024892906420c546788d430162115406680528093018c16d838903f230cc0588cf10616350c1288d6d0519005e31786290c56194c31380410f9e001c476800105b6006c4ad85231276127400b8329063a0c9c5808cf10eb602c4024894b0cce240c03789490a0a00c2037c7ad0e0d012602087cf0eb6155465f852312761e9c02286b901be245427d83df0566207440c84f9105e14d41a240178c4e1f3c00388ed0036256c67c88e30cc2240c4ac89e90092005c27d85070a062c0473b8cf68093189c0208555197e1f3c00d895b000e23b43308959008a2454471890313d218bc314862b0ca6000416d85231276170c2e2853509ea33dc3d484d50692303c3aa8cf10eb624741e983750325005e31380410aaa32fc3e7801b12b6001c4768cf90cc22564022891511c6240c4f4862f0c560004291893b093a005c5808089064a153c678875b11ce0e2c08983df068a20cc29e859519ee144c73b40458252011200bc62700821f3c67c866112b2238c48189e90c5218ac329800711da000416d801b12b6155465f800311ae148c49d849d01c6005c3ad805511ce01840f98049018230cc48a8cf1014a105c12082bc80ab155465f8097023a0f0c70e8c9d0b91012603081f30716044c060804919e2135467b40178aaa32fc20880bd077e1eac3aa84cf0bb615ec28f84d8800f000416d862700821f3c00d895b0aaa32fc00188d70a4624ec24e85d1000e194c314862f00aa2c04057807701aa33e4330850712b201bc27c801719e2207449482b3017a0fac48a40d585b60c9c3ad801709f6141435c87ad19ed01de31380410f9e015458080af000e18a4291893b0ba2000416d8555197e000c46b849d11f6113401e866b00c633e427d8903186614440f7894880ab001c0008627011233c402a8929064a0cac03b40898082155465f8323002a01de2268cf880ab001c31786290ca6189c02087cf0a4624ec2e8800105b6006c4ad849d0aaa32fc05b83e50566207440d84f9109213ec01e8329011e33e447186610a061a8c481895919ee27a427080d90f5215942ba8915181e2574311891d03a630ea01ec6530c4e006c4ad88fb089a19a467c8b1712b1001e00082db0c4e01042aa8cbf0006235c291893b0f9e12740038cf9007a2c041918329062e0cac67888fb1a861d6c34980b704560f941288a5d1de21b2c36b839506fa256448a89331b02247201ec62700821f3c0038cf900020b6c291893b093a02bc03b803d00aa24a448a8321064e1b5c67888fb0456091a03bc62700821f3c0038cf900020b6c2aa8cbf0006235c319869309d233c4190831d06161d6c47d8d431dca018c128897c80ab189c02087cf000e33e400082db0036256c2aa8cbf0006235c291893b093a00f449481c9064e0c544d68cf111f6350c361822b00c609444008b82807b189c02087cf015e001c67c85231276174400082db0036256c2aa8cbf0006235c24e801703da13ec282850119ee240c3d68a9b0e0e00444a588fb072e018c586822b19e20c2c6a18251019a039a003c62700821f3c291893b0ba2000416d801b12b6155465f800311ae127434380070d961b5c4ac8915017a1d6c01e8b010a0e005a01ec62700821f3c291893b000e1b5c48a801b12b61b2c4ac80bd0eb618dc29d868700020b6c24e8555197e00f46788243082a02ec15e403d80821f3c291893b0ba2155465f80b707ca00f415984ff0a0620744818cf70ffa02442b3819903d2239a003c62700821f3c343852312761744000801b12b612742aa8cbf000e015467880b7045608d468d891500ee2c04192875b007a13fc281890319ee0364041894b11ce0e643c6810d0b36293203bc62700821f3c02a8cf1046a24542aa8cbf0456346c05b85231276174400082db0006235c24e850708aa1f7c46681d303ce029a02ac62700821f3c34380010a4624ec24e80551602141c037c0410f9e) (q (ReplayFast.packedGroup 6 0x204440987f11462051435481d309f60412025c003000a1f3c047890300021bfc4aa8703123615fc2bd85770ae201ec47c894d02c2057442084db0cea1c8438f8cf9019e24cc03383830096144c67b85950ef2226c6a18f8300ba032421b81df0bda042a025c001000a1f3c381891b02c204f403d88f90706019c67c86e9129a09640ae88dd0a3e0c046da81011012012c5548be70915033e00289f114b2087c28f408f8006000400287cf0dfe255403d870304da246c2bf86e911f225340b0815d096a197c248808f1266059c4f88a590082074c46e82d301ee0b9c6a1408f80d600044a6865f096a09642cc8383027a2fb40a7885501922aa41698e291a8501ee0608005077e01ec481867b012e023c14d8bab0a95023e0608003000a1f3c03d8903012e19ec4f48bf919f20efc000894d02c2057416d8325061a0c6446e8d4319e21a64346808f005e00b414b826f0e06303c55987450ed224cc0b88cf6811f0304002807b1206025c33d89e917f2210468984e280f71f3c5fc8cf90002058427f808f019e25943f0807b064a0c3418c88dd1a8633c40328b7a80f7033c4b288a310aa023c3e78bf919f213fc4718001129a01ec6a186990d521a2c346895319e2103c01340cf818200143e78bf919f213fc471815d09220584000894d096a0efc60d84c90b320194499853911b901ee0008013123605844a6807b17f233e447184b5019e24cc034813d0fa2032416a844912aa1a5c0e640cf81820584000894d096a0efc00285af02ce024c29c812511ba01945fd408f818200143e78bf919f213fc47181610002253425a83bf02ba0b6c04789330b5e059c049853911ba245c0328d990196004c03d88550fa2049448d408f81821f3c5fc8cf909fe238c0ae8491098600044a681610b3201a452589651146054446e8015011e33c434680cf11d602e40b4821519d905a600287b706be255434b86a50eda0b5c4a9415185b600040b0815d0f9e0bec0a88cf111d6103401341678182080400241618006235a0aec2310009009e01380c082b717b465d41578b8a01ac32f84fd0922318438481af035a053e12c84b515e230220a6c39b0b36019c176414b8caa1bac3b986971e910016060800112e200120a4c06107263912001c0030181051e32a877f05c63c020a2c13d0706361a04fc09f0ae504fe21a8824825f096432e8e36825b077c46d40c18002072a03ec1f90cbe01f417e815d1aa632f204dc1db14e2026a04cc26501320302074c0230f4603a2095c7731c6e1bac44b88b51af9049e2968f0e824b04d40a1825b0305048637983788237140424884c8822f0e5413f4115826e10ac3ec8828821704dc0b581b90a6a2a4a084c01d005211ca080c507013625fc0cf40fb8196192c21785ed0fe903e60ea8b8481ef14040328b3681eb01ac17e81e1019614044c240f1835604ba077c453031103b60ad818881d3092c0c440e792be062202ec05d031103960c7818881c33d040c440db9d5e062206bc9f9031103567528188818330d40c440a799c20622044cc7f0311020663d818880ef06ac0c6407183560642029c1ab044501362238188809708340c4404988860622022c5f7031101060d580da807b07440c4402388960622007c0af001e008a018ce810311008e3ef88cc803717cc0c440178f220bfc28187c71b41003e2e880af06dd002e0a78188800f164c02640018c4e01042918555127632fc00d895b000e23b400580010d961b5c4ac80451229000631380410f9e155465f801b12b6001c476800b004633c4349801700020b6c291893b093a003c67c8329064e2c043ad80b11c6a2454022894b007a00c467b87ad053100f6282850119ee01bc481400f8c4e01043e78555197e006c4ad800711da002c0118cf1002e000416d852312761274343800f09d6141c2818b0119ee02e419282170bb61d6c4988e351229003e31380410f9e1a1c2aa8cbf0036256c00388ed0016008c678801700020b6c291893b093a00f448a823510e2003c40c83d30822101452e875b124202c41558b01061e243a01ec62700821f3c343800b002e001c476800105b6006c4ad8523127612742aa8cbf008a252c01e8cf70bb60d2414c875b0ed21abc45180491432015c07b88e68093189c02087cf0036256c00388ed0a4624ec24e800105b6005c00586870aaa32fc022894b007a33dc2ed83490eb6000c46b8213042e239c0ab8b00807b1f3c2aa8cbf0a4624ec2e2878b0b261abc45488a3143614f450c88b10e3a074c0b480a6801f189c02087cf0d0e155465f801b12b6001c476800b004633c400b800105b6148c49d849d16821da43aa85c30bb61cec4a480b10f22003a011c0bf083208fc15e400b802e189c02087cf000e23b400082db0036256c2aa8cbf0006235c291893b093a23ec0058cf90d0e008c4a48503007a33c405f841900e20af412189150dae20045a0880b0ed21e443c58779130e24a44ac895d06ee1bfc3b08445123900f631380410f9e23ec0058cf9004625242818523127617143438017000e23b400082db0036256c2aa8cbf0006235c24e829f045600f44008b410e76202c3c8878b0162059c494895916020dcc05e83a3122a012c473403d8c4e01043e788fb001633e401189490a06148c49d85c5002e001c47680010036256c2aa8cbf0006) (ReplayFast.packedGroup 6 0x48c025837712250246000894d1d2a1cc44818653096a2bc408d404d818200142d783c10e063cdc0aa847506e1007600180050f9e0004024832b11ba0c8467880b102c20c546a180cd00f609ac3da82db129a23e412c815d003a013448d83a91d2a035c48184b513cd01360668259070604f402589550ebe1d842f38045083a026a025c69d086a1be4412401d84b21ba438186ff123625541c1813d0d3a04fa006c0c100920b6c000807b11f205840ae80050096240c04a80911266237400e87b5062a19d454d8d430d7233dc06684fb0b2a351c0fa87e11582381c0a2891312361c0c006401d818200143e7801d0042012c48180951266000404888dd014233c402482db00f623e44a6816102ba33e419686590d1a141c0618913076a02f44a9804d0706246c381823912aa1a5c3b68a7d1f0a035c67b82cd0101013602482db000201ec47c894d02c2057400287cf0202042c02689550dfe1e7c3b040c38182000400287cf0096240c04888dd19f2141c00e8021012a24cc0508cf10d1a01ec47c894d0cb2012419682db02c205741c782270202042c5cb804d12aa1da437f87608143012416d800100f623e44a681610f9e193c15e840d060e33e4207840711d6350c32c86990a0e254c48980af0d160e3c07b404b8182008400e804900f6001429184c3009633c419082bd0d0211e423f840f080e1b9c088404b82ba1f3c2488001129a01ec47c865f0986012416d804b126602842cc832b062633e46518d4280970304000894d00f623e432f8161096a012416d815d0f9e059c04688dd0a02030c08d40498182000403d88f9129a05840ae87cf0092017c00e8021057233c4025893302ce0254046890311ba12d432f850102360bcc061c0b1019632ba025c0c1000600143e780490042007415c8cf100be000403d88f9129a05840ae804b1a8609ac16e80dd120612d432f859917da03cc42a83730706030c48d870301ad03760608021003a0ae467882dd00be00044a68d35012233e446e86590d1a1a6428380cd016206c2025c0c1000600143e780490042007415c8cf100be000403d88f9129a05840ae8f830192012c4818d35012233e446e80410cb21a3417a85070162013407582d10fce09b4518870304720a54354404b8006058c02f84c30b3202840a7813701dd0126001800100f623e44a6816102ba00143e780490f6a34d435f86bb120612fc27d8653096a124403584c910aa037449980c30096013407782d10a3603b4136404b800600143e7816100f600044a680491a6a240c25a88f900d61ed435f84fb0d76194c0ae84910992215406e8933018616640258d4304d603940a7813d12360ea406b40e5818205743e780491a6a240c06e89330b321ed435f84fb0d76194c0b0800100f623e40358491129a12d42648b8d0fde032401d80cd11ba27741e78cf711d604340d240c3800600044a688f904b204dc3e880c901a2030a06ec0c100921ed435f84fb000a1f3c69a89030d76194c0b0800100f623e4035815d0922253425a84c910ae012c1e085af0e5a1b0c0728cf70a3617142c880dd1d31039606080050b5e148c10f81b7038a3cc43a786e68093012c000807b11f225340b0815d000a1f3c67c804912660f040b380e50b5e240c34087310ed21edc67b80f98b22055a072c0c102ce0f04000807b11f2253432c816104b200143e789e90c3223ac07284dd1d32358c48d802b004a244c15c837719e21a3417a8f0281cb000c00088f9129a196412c88dd0082018c2838301019602bc7c180f91a861f743f38699104228c416586ad083a10e4047c7690ec22552024c0c1000201ec47c894d000a1f3c67c8659009605840ae8151123608e44aa8697011e0e3c48980bd0ad2254c678868b0eda0bd402488dd0a0e29f40b880e519ed012606087cf02c2000403d88f919f2012c0a8891b129a08e44aa8697011e0e3c48980bd12a61a2c2b48cf105ea19643b686a7113e208402488a914361ff41d4815d02d604140b6850d19ed05b62ca89a0820b00040e9816d0916121408287b7081213ec67b8e5b11d505ae06080050f9e057400080bd12a6173c03d80a5017223ac08683f10332074c0f5856319ed023e060800100f623e40b08067129a196412c816b04fe2a0c047416b800600044a680050f9e054448d823912aa1a5c1d4807b11f2058403386591022202440987f114f22084518804902d6035c1358f8301de032446e850706023bda0b5c00100f623e40b0806702ba04dc6c381d303be122c3db8cf6809300044a68259083a01242208d4305d22c7a0a8c003000201ec47c816100ce253412c815d000a0d541c1813d04da054440888090fe22aa40a2805d12aa1e7c1af876102d3008c0ef8cf682a303041c1894d0cb236d413f808f84fa237417a822500fd0176000894d0df238a41ae8ea71a85012e060800100f623e44a68161000a1f3c2b8857b0afe1c0c37f891b12aa023c481804b005200bc01682b919e234d467c86970d1a0bd40a884d90e422d14499838300ba042c46e4151800201ec47c894d19f219640b084fb019e1aa449988a300ce3e02085c2f30162196434b868d0a0e03de1a386a880bb0304000807b11f2058403380050f9e012c014802f057233c404789030dfe2554381891b129a05742568cf90cb21a5c34682f50d82))) (q (ReplayFast.packedGroup 6 0x195400a8cf1006e00e434b804b02560b8c1c38d430026246a012c0c1000600143e788d7003a24cc03489030002018446e80671a36384467c801519e200dc01c894d001a25440128023008a062c22787671a861e64374814712a500960018001001a25444a680050f9e235c00e893300d2240c03088dd02ba019c68d8e1119f2195421884490026246c1c3844f0f4a33dc281812d03be363a00ec00300be00040068005003a255402088dd004a33e419587a308b63ee435f85150d060ef4040843101d100960018001000a1f3c02088dd043600744aa88d70072017c4a6869f004a01dc0058023008a062c3b187671a861da43748571020627dc68d4077800603040028d63043610c4189844905a202441368337077a00541d18485091601dc3cc83d10835024606080051e6e15b424a40258006030400080050082237410d801d12aa017c46b800d010223e433f806b120616b4047802502fa15fc2bc810919aa03f2012c0c1000a009401680fd1082137c2ba8cd4811f03045098573005a11ca040c0c1043600141de83251426009407e40418182000c00080050f9e00744aa88d7001a25440ae80e300ca018c4818d1b0b5a0ef430c88eb015e017467c850700f633dc28f81ef01461344442825b0082373c000891708920b6c16a407b800a2d2c2f887a50afe1d7a02ec3270cf23ee2026c0c10002253400286530caa181c1938cf8809303041de800d000a148c02b824102463a7c10f8ea90dc2178419d87990ea9007600180c111ae00dc01c8001129a00344a8815d000a1f3c00e80491a86013468d80131236017446e80651206181c329867919f21a5c025812b05f60dec67888bb1225017600180c1000200143e780491a86013468d801312360ef40068951003a253437588d7006e00d401c805f0436358c09c8a131226194c015802506f60a4407e8b15014e0b3c21b848b17d21ac434b8cf8809b030400180050f9e01246a18001001a254400e894d0dd6235c01b803500720574138805b00d6018c7c1890311ba062c2d6821b1ac63cdc489891b04da0e4421b805d17d220fc34b8a9919f20dac4ee859319ed012600180c10002253400689510dd6235c01b80350072001434e8049009a23e40358063025e09d448188dd107638a42d6821b1e6e246a026c0c1009200044a6869d0f9e00344a8801d0dd601ec46e8015009a33c41718cf880f7000c06088d7000a019417789030c1e33e2024c003018200044a6869d000a1f3c0068951003a1bac46b80370072012c67c80491a36013446e80650c1e240a026c00301820ef446b80370072017c000894d001a25440ae80050f9e384410d8d6313ba240c509891319ee165c248865b020e093c2e2853d10ed012600180c10002253434e86eb11ae00dc0198039000a016c0358063109e240c46e882b0b5a086c1658f37086a246a00ec00311ae00dc01c8001129a0b6c0248d430d3a012c67c832b064e0072025c6eb0caa1dcc77940498006235c0008313061a007646e806311f10036060800502c200044a6807b11f2096402482db001a017c01a803300ce018c49988dd09ba29646b18313123615fc2bc89131a8633f41bb804b12a900360248001000a00340268081126600744aa879f0ebe1d842bc847513e100760608161000a1f3c04089330b5e003404d800100920134047891b024a059c03d88f9129a007467c865905b609640ae84370df202444898d63017a28d446e895303a6087c283876d185e33dc442864a812333741bb8ae4811f03040b380050b5e2acc79b8155023a048c23a847d06da01dc1e683388103026c026800100f623e44a687cf003a33e432c804905b6058412c808f123608e44aa869701021db44a980bd12260e3c13f8809104202446a18313060e23740858cf0810300044a680050f9e007467c804d011e246c11c89550d2e026c03d88f90cb2012416d816104b2057458c88a9113e29e441080911a860c4c18388dd19e2141c7c280b1033e33dc07580c9010102460018005058209ac06b8439163d023e04d804d000201ec47c894d000a1f3c00e8cf90cb2012416d816104b205743608383027a204440487f1155205140e9808f083a11dc1ae86f912aa0d7c0b4408f8cb20b6c36088131462024432286f9011e2c62048c65905b61b044098a3110122aa409e838304b208b41ae8331014211fc3b089550d2e10cc58c891f0eda0242050c48707961e7c48f843312a9026e026800100f623e44a6801d19f2196402482db02c209641b983c1076a0ea42388479090209fc4998913066e246c3b083cb1012255448f8aa90df20ccc054404d800201ec47c894d000a007467c865900920b6c0b086e90e06246c026837307820ed423884791266244c19b83cb133608b2026c001129a00143e7801d19f21bfc4aa86970e06246c374807b11f2196402482db02c209640ae804d12661b041c1813d1022202440987f1155228c40a2835d1632074c20e84330ed21db4243891f01230fe44a9404d8182000400287cf0dfe25542bf857b0ae2007467c800d00f623e44a6816102ba059c4f880cf0302087c00f8cf712061de407c401d80060304006804905b600044a6816100f623e412c815d000a1f3c3da83150656350c13588dd019a007449983c10b5e013448d8125012215fc37f818112aa) (q (ReplayFast.packedGroup 6 0x1a5c3468049029622d427d85030a0e38dc67b88dd095e169457b8a80807f030404b80408073000c0608001000a004c48d8023000e255400e88d7001a25440ae824f06f600e445b87f1007e33e419386790c0e24cc09e805e807f000c000800d12a200143e7800712aa00fc67b877502ba171401180131236093c1bd8039116e286c3f8894d11ae098400e86550d2e04ac28180850086180c0e9805f0bda24cc00583bd013d00fe0608003000a00040068951000e2554011801312360574127837b007222b455488b70fe2253446b8261012e1bac00e873d19f2195434b812b0086017c1ae8933086e0ef406d4039800225347098d3719ee1cf467c40138006008c00087cf000e25544a688d7001a25440ae8013074a350c025805d0072194c3208655009a011c67c893312260c9c39e8e1102261aec67b88dd0ed207d40a44039800603041d2805d009600044a680050f9e001c4aa80131a861a7446b825f00460074006895102ba012445a88b714c638dc3f88043007233dc0b2873d126633e402f87731632244c17188bb19e100e600180c111ae00040068951129a00143e7800712aa004c6a1869d04be008c02583a500ba012445a8e37008600fc45b88050fe2298c50c801d02ba1dd401c891300be24cc2d68f3703a6056c12d405f82260e4c0ba40398182004c6a180970002001445d802519e224cc01c8d01163223747088cf880bb0304000800d12a2057400285230d86093c363891312a60904625840b0ea61d5c3d885e080970304000800d12a20574002859b0b2624cc0b28cf6808f22ec0238cf0809300044a686eb0e263dc43b9876b19ee33e40378952808f000c0608001129a1a7446b825f012e00e40258cf900830c9c33c8baa8073030404b82db05c62eac33c8cf8804b03040aa85ad170d008e0018001129a00344a887cf000e2554375801d11ae057448184b50b2e196c5f688550046246c0098d4304be3baa011c003018200143e78903003a00044a6800d12a2196c0ae859711ae12d45f68b8d116a148c2548037024224cc48980931ac6090445d811f02463ba2003c003003a00044a688d7001a25440ae80050f9e009467c87a308b6113c6a184450046097c068891b0286001c68d805d120612d42cb865b0fa221545f6400780060304000800d12a22534002802519f21e8c227844512361bcc46b8023028610fc48f845b1a86034412f841d003a057402d8385058a3d5c1ae8cf1096a20fc190839d0392240c54c8953122635040038cf6804b0304000800d12a20574002869f004a160c2cd85930b2e24cc67b8903008e025410f85f10f4a19fc3af88410afe00b40be40258002010448d802519e200344a880490efe254c207802705b60c6401c88f88093000c000800d12a2253400287cf0082246c37988d704c20094678865502ba0124227841d0892008c6a1814301a2017c41d88b506ba0dac1c289131176346a02fc0c1000225346a18699104e298c165807500da245a024c001001a25444a687cf0082246c379802519e219540ae87a50f3233dc4a985c50d8e1a2c38988b5115e298c57d8cd10e960b6c1e98026808300040068951129a19540ae80050f9e1c1422281590ece113c67b85e70ed21e642c985c50a06254c30186c70d1622144418a6314323cd4352402580022534006895102ba00143e7868d004a23e417a804112361c1422281590ece113c67b85e70ed2164c2e285031ca2180a020c0030182000401288f905ea1a7c006867f12a2253432a801d11ae05740028cdb165200dc49980390b0614b42c98597165a33dc48187690efe087c4f98095089e254c51a808f1c3e11b43a9403980060004006895111ae253432a801d19b6204c54c83850de605745d9836b0e32294c3b489130d8627344a94025818200040068951129a195400e815d000a1f3c0128933077a00e448d86f30082244c023836b116a22dc5c68a1b110e240c2d6861900f623ac67b80a3010a23740ec80d4808f0004006895102ba160c2c9807b19ed01060608093000a047c0244039818200143e780251266024c00e8001001a25440ae801302ca00e46a18cf70112020417185930b8a1e2c28188dd0162078c23d4025800200344a8894d0caa057400287cf0b36009448d80130e0a11140ac8d430ece113c67b82e3008a1e640ef89a112a500960018047004a0004006895102ba166c4a68655003a235c00287cf04c21bcc09e8387006e2e345318651110e010401f89030ed21e2c2278cf7083a112404e8d43122e2092023c003004a0004006895102ba166c4a68655003a235c00287cf019200e448d8387008e00dc53180410ed2113c2248431004501063468001129a1954002814105c61a946a18503089233dc3d2844e8073000c00280130e0a111421880450ecd00de45a87ef0b363c5a012c003000200344a8894d0caa007446b815d000a191c32486991a860c34224801305aa113c48d80c90ed204f41c387d70759007600180c10002253446b800d12a205743e7805f003a24cc2cd806900ce01844818d1b11ba0c9400a8e1119e233e43468655006e255401283cf013a23ac67b85d1016e07ac3c585030c1a22144418a63175e286435285371e6900de0608003000200344a8894d0f9e235c00e893300d2240c03088dd02ba019c68d8e1119f2) (ReplayFast.packedGroup 6 0x33e400c8cf700022534499892702c2057407181f90a3e00cc4a8804f1206124432b80a680670c0c0fc8791010a164c32a888500a230bc4d284f7006601ca027cbc3078619ec2e48013008d006600287cf12662f0c000894d124e05740418b01003225441e1856512aa013c424809919f20c0c34b877b0152240c02a80db11d60784217846707c20fa448980d912a502a60028001124e0c0c4a68161096a14043424099800a013c41d8933000200644a883c30b522f0c0ae87b3052619dc06f8c5112361ba42bf80af050628ca027c7cf1266000400c89510786020c5808bc3129a05840ae89a5171a013c48184b50922019428084c90ca6238c67c87b3111e314435d8cf10afe0b6c6b281d31465013e0028001003225443e78083160224cc49381611536015467c88eb0606013a00cc0050f9e020c58089330b5200044a6892702c2057404c8cf9016a22d445788ad171a2bec55480a9122602e4481808900de001c4a980790b9e006434a8cf0817300044a680b902c102d600287cf1266020c580809919f216a4000894d124e05840ae80bd134a2e3405a82f719e201e40038089120602e624880651ed902d6002809919f200044a6892702c202fc48d80b9122602d402b80a905062aa442180c2817300142d48001129a249c0ae838d01762aa442180c10172240c33c80890a22004c036857d1c61030e0028001124e05840658b0318ea1da40328707120503060e982830426109c70488ea817f16a45e1816107560554644818103a60a0c00980cb011231d40328902817b00143e7893301062c0404c8cf90b522f0c000894d124e05840ae87fb107602a448980bb12360eac0aa8c890302074c10981071a4a23aa05dc0050002249c1c685a9178625340ae86f3015e002c141817d0026022448180b98cb60482057c005000225340b08261124e109c54640a98b522f0c02b8023076e0a0c0c0813502aa246c13086f307022b9a04cc0050b522f0c000892702ba149c1818099109222d40548913016a015c01183b70506060460e8155123502a60028001124e1e342d48bc302ba1b3c1c680a9123632241418213172623aa04cc0050002249c3c685070606253432a8161134a298c77286af1a3e23ac3468953002233c2041c0050f9e24cc2d48bc300022534493815d002a020c10e8cf1122632241ef891b06ea02644a8824f015e22d44578a1914c6211c05c8cf90caa0be43c68f2f08c6350c20e8427061e062c16a40b9800225440ae8e1100b212e448188eb12a612442cb85d2815f00044a6815d015233e41298e110ca6048448140a9800a00044a689270caa290a04cc005000216a45e1821d1912246c00a8cf1124e057404f80990aca057c03d88eb084e255467c81070ba2075c05b877b1661029e27f85c50b221e4449540a38f1e11a442588471436286430685330e2d00f62b6803c8107020c060407980f20302008c0110181000e00180ee81430384060409f8a9e0302045c08b018100c601880c0813b000c218409b967a030204bc3410181005600a80c0812b1564060409387460302048c0f1018102362d180c0811316ac060405980b20302040cf310181015e02b80c080ff390c060407b9c3a030203bc0d30181007e00f80c080eb3654060406d89b2030202fcd4d0181017626880c0809b2e1c060404b91720302024cb450181011e001856e808702fc0604041823a030201fc08d018100e605c80c0805f000c25f402d847e0302015c02b018100a612180c08047048c06040218482030200ec0bb0181004e01680c0801b00bc060400780520302002c0c1001a05740028523000225444a6800712aa004c47c80231226007401c86c30a5a1b1c4a9840b135a1d4c3ab8cf90f62178469b812906e60e6c1a989330042047a01cc0c1003a00040068951000a004c47c805b129a001c4aa86eb02ba00e438c87150b36164c2cb87690ee624cc67b8903007e33e201cc0c1003a00040068951000a004c47c805b000e25544a6839b070a24cc48d816500963dc467b401d8006030400080231226004c47c894d11ae00344a8815d000a1f3c45a8b8d003a0dcc1cd83851266246c0aa812300962d146048902803b030400188b70fe222d459480010046244c0068951000a004c47c805b129a235c12c801d02ba09fc16d856919e20b7419e898b1a8633dc46e85931ac603bc30a89328047000c000801311f2253400689510f9e001c4aa86eb11ae057412783910046240c2cb8b691811008e06080050f9e00040068951003a001c4aa801311f20574127802319f20e4402d894d0dd600e438c87150b36164c3b4893319ee00fe10f85a28073000c06087cf000200344a8801d000e255400988f902ba093c0118cf90722016c4a688d704b222d44578b2915f609f413f822705b633c46a0839d004e33dc4a983d307ea17143ba87470e6a247a011c00301820e4402d8001129a235c12c86eb0ee61c540df889b116a23746a18b29062609f4112822700fd004e00180c1000225340068951000a001c4aa86eb11ae057401180970026246c13080390b06166c2968593126633dc02683bd043e036c092873d00ae10dc67c89130ee60dec57a403980060304000894d11ae00143e78013123609840118097000e255400689510072244c1d888bb00ba33c401f8cf90caa)))) (q (q (ReplayFast.packedGroup 6 0x213401f800f04f2375c5ef89511226074c040401b800e00140168001124e0f9c3c488f905e205742908941169a16b400b800f119221345ef81f903e2079446e803111d500660038005005a000449383e70f1223e41788019125a2d3400780171192213400d8bdf03f2237200bc007000a2d34007815d0a4200044a085ad0b8e249c3c488f902c21d2c36186c70daa254448980250776008c040894d0f9e246c02481d304b204d42bf800b16221cbc31f8675002e33e200cc005005a000449383e700320082016c0010d2a24d2010c005000e058400088f900d605742e389270f1214844a0874b0a6e1b1c36a8951122616bc1dd894d0f9e03e427e800b1e7a074c02f4019800a05742c88001124e231c4648a1b109a006c46e81f90a16006200dc007000a000449383e70f1223e4178815d0a42250401f800f17be118c0e981f103ca1074475800b031600f4018400f800e0014000892711f20574290894107120e5c1be891312a2246c2d7800e80331e2469c400f82aa0132003c15d12e2001400787cf02ba149c0b08001124e253400c8cf7000e1da400a8cf90e0e240c25a859900d2006c4a8865b0f062fb44a98b8d05321fbc1ea88ea803700140ae87cf001e006467b80070ed20004493801519f21c1c481816102be19dc4478b0101be33c40f982f707e50056000878d0ef600464a8856512a9001e002800102ba25344938161002233e400a8b0103e6006c678802d063a01e403d82b7014a001c47583d30ba204340cc87fb171a008448185a50111008628080648037058400a8b0100c207cc000894d02ba02c417b801b120616642488f748037005458082f703e600040ae8a9b00de25444a983990d8e173c7884015800225340b0815d02be384402c8951120623ac0f4815280230014000894d124e004427d84e709d2141c27f8b0112062d9c00a85a519e20be401088eb0072085c045805701fe0c3c411882b104e02746a18afb1462212400d8f2f0c3a194c32a85db00da25444a9857b0aca0f9c3a589550d8610b46a2872e804300140ae8001124e00442838b01002a33c417c8b6709fe240c27584e903d20f9403f87fb12ea206c42282b308ce11ac112839906fe254448d85650cf62a444aa842d1a850046002800102ba2534493816100421fec00888a9113e26a453c8821006633c417c805316020194481851300ee015c47581e900fd015e01c805680ff17440624077800a000449382f9014a02dc02b88ea80cb01a47c34057800a085c5b38001129a249c0b0808b01fe0c3c0648d43013a097c34c801b1b0a0b2c6d68955083a36bc48d405383e601ca019c161002a00b4580830303e6018413388cd1a8602945ce4011800a05740008927004221243fd894d02c2149c0298cf1002a2c0418181f300c22ec427984f70d1623344a987e1002225944758f87021a240c0cc819507a60f841ec81871226247c1e680d9083a289c4a84021800225340b089a514c6014c678801516020c0c0f98f26803300143e7800102ba25344938161001e16542e28019004233e42818bd9110a298c0298cf1002a2c04030803280a71a3475940338a060c0c79280c680431f3c0ae81610002253402a89030b8a07dc2ca807f1c222f645808885110622044d28b8d158225d457d802100e600cc678805312a501560348f4c80a700040b0815d002a009c58084150b6e244a019c00102ba00cc678801500f62c045a488ea806700044a6816102ba1a5403983e716021d2c7088537120601a45df402186520c74580807319e10066002800f02ba16543e78001124e05843b4878f0efa1e444a8895519f219dc44786ff00fe037c35d8cf10ebe0ca40228b01016225b2007c0050002249c499801919ee00cc007878f0efa25446038954801f00143e7801919ee00cc03f815d0b8a24cc5e18001124e058402a88eb03e2003c27784f700ae01dc67883e50042240c2d68e110cf22c04047807300a61f7c0058975181a0602010c1f102ba17144a684b50b221c245e68065110a22045808b8d12ea0ca426281990ca6046414d8021122501de000894d02c2057400a802d063a2c0414d86791e46240a02bc0050002249c0f887cf02ba17141e183b712a2244c2c98bb8801f00143e7800100aa23ac00c8cf7006601fc4a68933124e05740078cf1002a0c7403c8b01014a015c481867900ee0dcc1e183b712a2244c2c98c910d9e14c203fc50509fa2c047088902801f001405b8001124e07c40b0815d00ae240c7088b0105ee01cc00787e70a56269c5e640578b8a12442c8836f11022f3202ac0330f9e006467b89330002010403d8cf101062c0401c809f041e01fc4a884fb00ae0152041c00500f633c4000892703f2141402a407b808601e202bc0050f9e006467b8933178600044a6892702c205740e981e500ae284c005891306e638c436789030cb612447194055800a05740008161124e01544a885930b8a25343068885134a01cc5808e110126240c1b98491093d01ce0028001124e3cec0b0405580822f0c0ae809f0b5e0f0c6038ab900f62c040508955026a074c07d4033800a1f3c00c8cf700022534499892702ba33e4281879100662c0400a8cf10d1a0be45d888a91146286402788eb0126027c1db895112261954043404f9436171405b8bcd0a5613e2019c0050f9e) (q (ReplayFast.packedGroup 6 0x222c67889530a763eda00cc007000a005c0ae8001001a23942ca892703ee23e41ca816100ce13ec4a68259126a3d342828503125a23744a780190d7a0b6c1918ded19e22544019895317be3edc78f884a8033001c002800102ba24d4281894f0a0a237400b892711f2058400688e500ce25347a6892d04b207dc1ca86530cea25446f68f4305b60bc413e8905044a007415c4017800a005c27d8001124e1e3c4a88791129e1da449a86b909fa19d44964017800e001400089270f1e25440ae852112821df44aa86ff0ed20034472859503ee23e41ca816100ce24d43af85c50bce0114302896b19090036003800500020034496892711f2058400b88dd015a25440ae8521128200641be891b0e0605542d7850b0b22253401784b50b0224d42f3807c8033001c0028001001a24b449388f9002e237417e8018802f0004006892d007e003c00b8019800e000447c815d02c225340168934802f0014003800100322414006892d11f2249c00d82e5121a0b6c00e803f0c02057429380270572089401580291226005c08c88eb041e106420080750bbe062c03881a28037001c44c4017800e0f4c0078161000223e4006892d00d60064482815d0a42250400b8ab31236167440589df06860d1419986d5123e100c4a94017800a0574000892712a2093c4168086801b001c0028001003224140ae85211282249c47c8b4d001e005c46e801d00360b6c17f80270572253c1e98225001a00a428a80390976011c48988eb12a2194c043824f023220b200dc0250002005c46e894d126a2d340078019120a008400d894e804b0014000801711ba057429089410b5a249c0f8803080430014003800111f205840ae85211282005c46e894d04b20064482801d169a003c49383230a2a00e425d802705721af4475895107a608943298ac71271006e0038005003a000449388f902c21e4428186590036261c11282bd05720f4c1848c2914d5006e0028007000223e432c892710262ca451888491e5e11ac48683d30612009a00bcb4d001e000400b894f000e0014000892703f223e417e816100c624d44a686591e19005e00380050002249c0fc88f905fa2d340078019120a058449a85050036254c3c4802108d6212442289a515f6233427b801680430014000892707a60f8c1f4891311d600a402182bc803700140038001126a141447c8161129a096449381f905fa018c0ae85211282006c1e980270616243413380cd0fba1f8441089791b0a043c4aa863d0f2a37c4227401b800a001c00089350a0a23e40b0894d04b2249c0fc82fd00c605742908941179625443d386750d760c2c4868267019a1f744d288211092361401e84608033001c002815d0a4200044a0892711f20584178801912a6006c4a6893504b21a34274894f006a237403181f900e600843f089a50cbe25e4424892d169a003c13b82270552244c2308025009a246a01ac005000e000400d815d0a4205844a089350d1a253c27485c5129a00644a988f9124e0bc401f800f005a24b401c88eb07ca07c401989510f1e24e44258a1b0b261832019c7a7099500b62c880f28043001c002801b000205740b0893509d2253449388f903f201cc3f0896512f23e244c5892d169a003a00dc007000a000400c8953124e23e40ae8161003624b401a80330a5614a42c9893512a200b44a786750f4e1ae427d851500422372016c005000e00040ae80350066164c4a889350a5214ac00d892d169a003c47c892705e214844a081610f22140c010802d155a23744c380b7044e23ac04a8912806b001c00088f9006a253c024c659129900d600380050ca6057429080011282006c4968b4d0032254c49388f902c224d44a6805b0b8a09644a887a70d7213ec28a88dd00c602c40108483091e244c239802307760122019c007000a000400d892d169a003c49388f902ba14844a081610066253449a84f109ca013c4a7803511d600e446e81f900e625ec08740398b5a145401c404f800e00140198001126a1394276894d02ba14844a0801b125a16b449388f902c21e4476680511152237450d804f0c1a00c647581e5006100ce0ae85210002250400d892d0b5a24d401984fb0a0a13ac28188dd129e00d44758039806200e40484035800a001c0ae8001126a171447c8161129a096400d892d169a003c00c8953124e0bc4290894107ca07c47788225044e244c012891b009a1184424884b108e2ca43fe8a7b143209fc0cc80350a760d5c308833112a21b6c04d404d800a0004493815d0a42250420e842912aa1e542274033800a001c0ae8001126a17144a6801b125a2d3400788f9124e0bc4290894102c2008446e802d130e089c489803311d60f940f880b7175e212423584610ed21df401ec41d089e2552019c005000205742908941169a009448d800f0b5a249c018809503ca109c4a886f3014500b600280070002058447c8927126a05742e2802111ba25342908941003624b42d68811102613e451880a5016e3b34475894f00621454048402185e2018c0fc8bce80370014003800111f2249c178815d02c201ac2c8894d016624d425a80f317da171427e8491001e215c1b7803f0162237200cc007000a000449388f902ba14844a081610f12171c1f3802d00322434128801b125a01ac2c88021131e231446488dd1652) (ReplayFast.packedGroup 5 0x243434e80d1022a2d6c472803f001d000e0038005000205742908941129a24d40048947124e23e40b0801b129e0bfc001892d00d6124425a8d3302f20042001c00700360004004894702ba14844a0800311ca16a45a6800b11ba0874289805d004a32d4009c013003e011c2ba801c804b001c2be857909c2007631187270cfd002e00280070002000c4728b4d001e05742908941129a23e400d894f0cb2249c17f89350012251c00581608037001c0028001000623940ae85211282253449a8009128e249c47c852702c2003400d8951072e005c5a68511003a008446e800b80c6043c4088a7918fa32e4005828311d6010471840218a222d342d4821d007202343d685e50c3a15d42bc801f196900760038005000200244a3892711f20b6c17e82f111ba241400e8e7e802f00140038001124e23e44a8839702ba253449a8009128e058449686830b2e03cc16d82fd002e1af200dc007000a057429080011282003400188e5129a24d40048947124e23e40b08a9b0f6624b4017801900d6124425a84c913522044055837d001e246c01f80ed01ea2372006c007000225340048947003623e2001c00700022534004894711f200344a780210006006e32f805b003500860008009128e05742cc859b003724b454d89508007001c0028001124e23e41ca816100ce05744a68259126a00244a3852700061da400c827f01e6204449687f1153604c44a888eb0f060a644a94019800e00140008009128e249c47c82db05fa1afc00bc51711b9000e002800702ba00040048947124e23e40b0801705b60bf417882e511ba2414486828b0a2e000c4a886bf03ba05343d686c712a5005e00380050002249c47c839502c2019c0ae85211282253412c89350012251c13f80f3102624b454c85a50a222a6c4a88f430266074c6158954801b001c0028001124e23e41ca816100ce253412c8009128e0574290894105fe005432c8a770d2e25542b289510b363152004c007000a0574000892711f2058400688e50b2a0064004894f126a171402487d2801300140038019002e000447c8161001a2394033815d124e00243298acb12a219d4496894d00aa24d2004c007000a006400b815d000200344728595124e07dc47c839502c2002449684c717b2171449a4009800a001c00c800111f2058400688e500ce0574493800912a2016c5654009800e0014000892711f2002416d82fd11ba145435e4009800a001c0ae800111f2058400688e500ce005c493839500323aec0fb801b11ba3204466803b001213d449a401b800e001400c80170002249c00688e503ee23e41ca816100ce057449a84bb0066))) (q (q (ReplayFast.packedGroup 3 0x14005800309f605742908001128200244a3892711f2149c0068a9b12a2005c00882db05fa006446e87ad13a200844a9808b11ca04ec4754017800e002c0008009128e23e40ae85211282149c0b0806300ce237401088e48023001c0028001124e23e4005815d0a4225040048947153625441cb800d0b4a000c27d8161129a096413f880910262aa454c801112aa17c43d08c2b0ebe074c374857b0e0a319c48d88e5015e0a0a008c3970dd61ddc093813280170014003800309f6000447c816102ba14844a0894d04b224d40048947124e24b403584ff0a0212d44a788dd002e169c3d98565094200640738955062e) (ReplayFast.packedGroup 2 0x5447c82ff0b4a13ec4a681610022239410e800f00ba21f444d802516522434718809700962124011818b11d62e4c4894011800a001c000815d0a4225044a688f9001a253c32c89270012251c00a82ff02c2096449a8395022e226c4098b29121a28c458c869712aa17c42b2849512a200dc48d400d800e)) (q (ReplayFast.packedGroup 1 0x1694006894f0a0e23744e8800500ce239410e805d004a004c7184005800e00140058001000624d4006894f0a0e23744e8815d0a4225044938009128e) (ReplayFast.packedGroup 0 0xe0004004894702ba14844a088f902c224d400184fb0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44297 : (runProg 6 (evenMask 217) (s44297,get4 s44297 0) p44297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1911 := (m.upC 36 1 [37, 52] (by decide))
  have Z1915 := (m.upC 36 1 [38, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3910 := (m.shareC 4 1 52 1 (by decide))
  have Z3926 := (m.shareC 8 1 52 1 (by decide))
  have Z3936 := (m.shareC 16 0 52 1 (by decide))
  have Z3938 := (m.shareC 16 1 52 1 (by decide))
  have Z3944 := (m.shareC 44 0 52 1 (by decide))
  have Z3946 := (m.shareC 44 1 52 1 (by decide))
  have Z3953 := (m.shareC 52 1 56 0 (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4442 := (m.outerC [2, 38, 49] (by decide))
  have Z4443 := (m.outerC [2, 38, 50] (by decide))
  have Z4444 := (m.outerC [2, 38, 55] (by decide))
  have Z4671 := (m.outerC [7, 38, 42] (by decide))
  have Z4673 := (m.outerC [7, 38, 49] (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z4675 := (m.outerC [7, 38, 55] (by decide))
  have Z4881 := (m.outerC [11, 38, 42] (by decide))
  have Z4883 := (m.outerC [11, 38, 49] (by decide))
  have Z4884 := (m.outerC [11, 38, 50] (by decide))
  have Z5014 := (m.outerC [13, 26, 38] (by decide))
  have Z5073 := (m.outerC [13, 38, 49] (by decide))
  have Z5074 := (m.outerC [13, 38, 50] (by decide))
  have Z5075 := (m.outerC [13, 38, 55] (by decide))
  have Z5077 := (m.outerC [13, 38, 61] (by decide))
  have Z5244 := (m.outerC [14, 38, 49] (by decide))
  have Z5245 := (m.outerC [14, 38, 50] (by decide))
  have Z5363 := (m.outerC [19, 31, 38] (by decide))
  have Z5397 := (m.outerC [19, 38, 49] (by decide))
  have Z5398 := (m.outerC [19, 38, 50] (by decide))
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5487 := (m.outerC [21, 28, 38] (by decide))
  have Z5503 := (m.outerC [21, 31, 49] (by decide))
  have Z5531 := (m.outerC [21, 38, 42] (by decide))
  have Z5533 := (m.outerC [21, 38, 49] (by decide))
  have Z5534 := (m.outerC [21, 38, 50] (by decide))
  have Z5535 := (m.outerC [21, 38, 55] (by decide))
  have Z5623 := (m.outerC [22, 31, 49] (by decide))
  have Z5653 := (m.outerC [22, 38, 49] (by decide))
  have Z5654 := (m.outerC [22, 38, 50] (by decide))
  have Z5655 := (m.outerC [22, 38, 55] (by decide))
  have Z5758 := (m.outerC [25, 38, 49] (by decide))
  have Z5759 := (m.outerC [25, 38, 50] (by decide))
  have Z5760 := (m.outerC [25, 38, 55] (by decide))
  have Z5803 := (m.outerC [26, 28, 38] (by decide))
  have Z5849 := (m.outerC [26, 38, 49] (by decide))
  have Z5850 := (m.outerC [26, 38, 50] (by decide))
  have Z5927 := (m.outerC [28, 38, 49] (by decide))
  have Z5928 := (m.outerC [28, 38, 50] (by decide))
  have Z5929 := (m.outerC [28, 38, 55] (by decide))
  have Z5931 := (m.outerC [28, 38, 61] (by decide))
  have Z5993 := (m.outerC [31, 38, 49] (by decide))
  have Z5994 := (m.outerC [31, 38, 50] (by decide))
  have Z6046 := (m.outerC [35, 38, 42] (by decide))
  have Z6048 := (m.outerC [35, 38, 49] (by decide))
  have Z6049 := (m.outerC [35, 38, 50] (by decide))
  have Z6050 := (m.outerC [35, 38, 55] (by decide))
  have Z6091 := (m.outerC [37, 38, 42] (by decide))
  have Z6093 := (m.outerC [37, 38, 49] (by decide))
  have Z6094 := (m.outerC [37, 38, 50] (by decide))
  have Z6120 := (m.outerC [37, 49, 50] (by decide))
  have Z6137 := (m.outerC [38, 41, 49] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6143 := (m.outerC [38, 42, 47] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6145 := (m.outerC [38, 42, 50] (by decide))
  have Z6146 := (m.outerC [38, 42, 55] (by decide))
  have Z6150 := (m.outerC [38, 47, 49] (by decide))
  have Z6151 := (m.outerC [38, 47, 50] (by decide))
  have Z6152 := (m.outerC [38, 47, 55] (by decide))
  have Z6156 := (m.outerC [38, 49, 50] (by decide))
  have Z6157 := (m.outerC [38, 49, 55] (by decide))
  have Z6158 := (m.outerC [38, 49, 59] (by decide))
  have Z6159 := (m.outerC [38, 49, 61] (by decide))
  have Z6160 := (m.outerC [38, 49, 62] (by decide))
  have Z6161 := (m.outerC [38, 50, 55] (by decide))
  have Z6162 := (m.outerC [38, 50, 59] (by decide))
  have Z6163 := (m.outerC [38, 50, 61] (by decide))
  have Z6164 := (m.outerC [38, 50, 62] (by decide))
  intro h39 h117 h121
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u102 := (R u117 (R u101 Z1911 101) 117)
  have u103 := (R u117 (R u101 Z1915 101) 117)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u101 Z2713 101) 113) 117)
  have u119 := (R u117 (R u113 (R u101 Z2719 101) 113) 117)
  have u125 := (R u117 (R u113 (R u101 Z2724 101) 113) 117)
  have u85 := (R u117 (R u113 (R u101 Z2726 101) 113) 117)
  have u33 := Z3893
  have u97 := Z3894
  have u69 := (R u117 Z3910 117)
  have u73 := (R u117 Z3926 117)
  have u17 := (R u117 Z3936 117)
  have u81 := (R u117 Z3938 117)
  have u45 := (R u117 Z3944 117)
  have u109 := (R u117 Z3946 117)
  have u57 := (R u117 Z3953 117)
  have good : Claims4 f s44297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,Z807,Z1553,Z2435⟩,⟨⟨Z172,Z3759,Z172,Z172⟩,Z1015,Z1669,(R (R Z2677 u114 114) u115 115)⟩,⟨⟨Z403,(R Z5503 u114 114),Z403,Z403⟩,Z1220,Z2043,Z3032⟩,⟨Z615,Z1420,Z2221,Z3276⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,Z823,Z1574,Z2485⟩,⟨⟨Z192,Z3827,Z192,Z192⟩,Z1106,Z1750,Z2849⟩,⟨⟨Z498,(R (R (R Z5928 u39 39) u103 103) u115 115),Z498,Z498⟩,Z1242,(R u41 Z2085 41),Z3087⟩,⟨Z718,Z1442,Z2242,Z3298⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R u1 Z102 1),(R u1 Z102 1)⟩,Z923,Z1603,(R u49 Z2578 49)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3875,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1148,(R (R (R Z1836 u97 97) u103 103) u115 115),(R Z2892 u118 118)⟩,⟨⟨Z522,(R (R (R Z6144 u39 39) u103 103) u114 114),Z522,Z522⟩,Z1319,(R u105 Z2145 105),Z3176⟩,⟨Z759,Z1458,Z2275,Z3332⟩⟩,⟨⟨⟨Z146,Z3672,Z146,Z146⟩,Z956,Z1646,Z2639⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4675 u39 39) u103 103),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1204,Z1888,(R (R Z2993 u114 114) u121 121)⟩,⟨(R Z564 u73 73),Z1389,(R u41 Z2182 41),(R (R Z3259 u119 119) u125 125)⟩,⟨Z785,Z1531,(R (R Z2377 u102 102) u109 109),Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3508,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1557,Z2459⟩,⟨⟨Z176,Z3763,Z176,Z176⟩,Z1028,Z1675,Z2747⟩,⟨⟨Z470,(R (R Z5535 u39 39) u103 103),Z470,Z470⟩,Z1230,Z2047,(R (R Z3047 u115 115) u121 121)⟩,⟨Z621,Z1424,Z2230,Z3280⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,Z1579,(R u49 Z2523 49)⟩,⟨⟨Z259,Z3831,Z259,Z259⟩,Z1113,(R (R (R Z1778 u97 97) u102 102) u114 114),Z2863⟩,⟨⟨Z502,(R (R (R Z5994 u39 39) u103 103) u115 115),Z502,Z502⟩,Z1246,(R u41 Z2118 41),Z3099⟩,⟨Z723,Z1446,Z2256,Z3302⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z933 u81 81) u114 114),Z1607,(R u49 Z2588 49)⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,Z1171,Z1860,Z2959⟩,⟨⟨Z532,(R (R (R Z6151 u39 39) u103 103) u115 115),Z532,Z532⟩,Z1350,(R u105 Z2149 105),Z3182⟩,⟨Z764,Z1504,Z2342,Z3336⟩⟩,⟨⟨⟨Z150,Z3679,Z150,Z150⟩,Z979,Z1650,Z2643⟩,⟨⟨Z375,(R (R Z5014 u39 39) u103 103),Z375,Z375⟩,Z1208,(R u37 Z1927 37),Z2999⟩,⟨Z577,Z1402,(R u41 Z2186 41),Z3264⟩,⟨Z789,Z1535,Z2388,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3514,(R u1 Z40 1),(R u1 Z40 1)⟩,Z815,Z1561,Z2475⟩,⟨⟨Z180,Z3780,Z180,Z180⟩,Z1036,Z1742,Z2752⟩,⟨⟨Z474,(R (R Z5655 u39 39) u103 103),Z474,Z474⟩,Z1234,Z2073,Z3065⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1428,Z2234,Z3284⟩⟩,⟨⟨⟨Z87,Z3568,Z87,Z87⟩,Z899,Z1584,(R u49 Z2527 49)⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,Z1120,Z1792,Z2883⟩,⟨⟨(R Z506 u73 73),(R (R Z6050 u39 39) u103 103),(R Z506 u73 73),(R Z506 u73 73)⟩,Z1254,(R u41 Z2122 41),Z3103⟩,⟨Z737,Z1450,Z2260,Z3306⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,Z942,Z1614,Z2600⟩,⟨⟨Z317,(R (R (R Z4189 u39 39) u103 103) u114 114),Z317,Z317⟩,(R (R Z1196 u85 85) u119 119),Z1869,Z2963⟩,⟨⟨Z546,(R (R (R Z6158 u39 39) u103 103) u114 114),Z546,Z546⟩,Z1357,(R u105 Z2153 105),(R (R Z3205 u118 118) u125 125)⟩,⟨Z775,(R (R Z1518 u85 85) u125 125),Z2347,Z3340⟩⟩,⟨⟨⟨Z154,Z3713,Z154,Z154⟩,Z989,Z1656,Z2647⟩,⟨⟨Z379,(R (R Z5077 u39 39) u103 103),Z379,Z379⟩,Z1212,(R u37 Z1931 37),Z3007⟩,⟨Z587,Z1411,(R u105 Z2199 105),Z3268⟩,⟨Z793,Z1539,Z2414,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3530,(R u1 Z44 1),(R u1 Z44 1)⟩,Z819,Z1565,Z2481⟩,⟨⟨Z184,Z3789,Z184,Z184⟩,Z1040,Z1746,Z2794⟩,⟨⟨Z478,(R (R Z5803 u39 39) u103 103),Z478,Z478⟩,Z1238,(R (R Z2077 u102 102) u103 103),Z3076⟩,⟨Z697,Z1432,Z2238,Z3294⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,Z903,Z1592,(R u49 Z2532 49)⟩,⟨⟨Z284,Z3864,Z284,Z284⟩,(R (R Z1144 u85 85) u118 118),Z1819,(R (R Z2887 u118 118) u119 119)⟩,⟨⟨Z518,(R (R (R Z6120 u102 102) u114 114) u115 115),Z518,Z518⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u41 Z2126 41),Z3158⟩,⟨Z749,Z1454,Z2264,Z3310⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R u65 Z129 65),(R u65 Z129 65)⟩,Z946,Z1618,Z2635⟩,⟨⟨Z343,(R (R Z4444 u39 39) u103 103),Z343,Z343⟩,(R (R Z1200 u85 85) u119 119),Z1884,Z2984⟩,⟨⟨Z556,(R (R (R Z6162 u39 39) u103 103) u115 115),Z556,Z556⟩,Z1382,(R u41 Z2172 41),(R Z3210 u118 118)⟩,⟨Z781,Z1522,Z2368,Z3347⟩⟩,⟨⟨⟨Z158,Z3719,Z158,Z158⟩,Z1011,Z1662,Z2673⟩,⟨⟨Z397,(R (R (R Z5397 u39 39) u103 103) u114 114),Z397,Z397⟩,Z1216,Z1950,Z3017⟩,⟨Z591,Z1416,(R u105 Z2209 105),Z3272⟩,⟨Z797,Z1549,(R (R Z2429 u103 103) u109 109),Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,Z1554,Z2456⟩,⟨⟨Z173,Z3760,Z173,Z173⟩,Z1019,Z1671,(R (R Z2678 u114 114) u115 115)⟩,⟨⟨Z404,(R (R Z5531 u39 39) u103 103),Z404,Z404⟩,Z1221,Z2044,Z3035⟩,⟨Z616,Z1421,Z2223,Z3277⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R u65 Z65 65),(R u65 Z65 65)⟩,Z827,Z1575,Z2486⟩,⟨⟨Z193,Z3828,Z193,Z193⟩,Z1107,Z1751,Z2857⟩,⟨⟨Z499,(R (R Z5929 u39 39) u103 103),Z499,Z499⟩,Z1243,(R u105 Z2101 105),Z3093⟩,⟨Z719,Z1443,Z2243,Z3299⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,Z1604,(R u49 Z2579 49)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3876,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1163,Z1837,Z2946⟩,⟨⟨Z529,(R (R (R Z6145 u39 39) u103 103) u115 115),Z529,Z529⟩,Z1328,(R u105 Z2146 105),Z3177⟩,⟨Z761,Z1459,Z2329,Z3333⟩⟩,⟨⟨⟨Z147,Z3674,Z147,Z147⟩,Z967,Z1647,Z2640⟩,⟨⟨Z353,(R (R Z4881 u39 39) u103 103),Z353,Z353⟩,Z1205,Z1889,(R (R Z2994 u114 114) u121 121)⟩,⟨Z565,Z1392,(R u41 Z2183 41),(R (R Z3261 u119 119) u125 125)⟩,⟨Z786,Z1532,(R (R Z2379 u102 102) u109 109),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3509,(R u1 Z37 1),(R u1 Z37 1)⟩,Z812,Z1558,Z2460⟩,⟨⟨Z177,Z3764,Z177,Z177⟩,Z1030,Z1676,Z2748⟩,⟨⟨Z471,(R Z5623 u114 114),Z471,Z471⟩,Z1231,Z2048,(R (R Z3049 u115 115) u121 121)⟩,⟨Z647,Z1425,Z2231,Z3281⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,Z1580,(R u49 Z2524 49)⟩,⟨⟨Z260,Z3832,Z260,Z260⟩,Z1117,(R (R (R Z1780 u97 97) u102 102) u114 114),Z2864⟩,⟨⟨Z503,(R (R Z6046 u39 39) u103 103),Z503,Z503⟩,Z1247,(R u41 Z2119 41),Z3100⟩,⟨Z724,Z1447,Z2257,Z3303⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z934 u81 81) u114 114),Z1608,(R u49 Z2589 49)⟩,⟨⟨Z305,Z3880,Z305,Z305⟩,Z1173,Z1861,Z2960⟩,⟨⟨Z543,(R (R Z6152 u39 39) u103 103),Z543,Z543⟩,Z1354,(R u105 Z2150 105),Z3184⟩,⟨Z767,(R (R Z1514 u85 85) u125 125),Z2343,Z3337⟩⟩,⟨⟨⟨Z151,Z3708,Z151,Z151⟩,(R (R Z985 u81 81) u115 115),Z1651,Z2644⟩,⟨⟨Z376,(R (R (R Z5073 u39 39) u103 103) u114 114),Z376,Z376⟩,Z1209,(R u37 Z1928 37),Z3004⟩,⟨Z582,Z1407,Z2195,Z3265⟩,⟨Z790,Z1536,Z2389,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3515,(R u1 Z41 1),(R u1 Z41 1)⟩,Z816,Z1562,Z2476⟩,⟨⟨Z181,Z3782,Z181,Z181⟩,Z1037,Z1743,Z2753⟩,⟨⟨Z475,(R (R (R Z5758 u39 39) u103 103) u114 114),Z475,Z475⟩,Z1235,Z2074,Z3073⟩,⟨Z690,Z1429,Z2235,Z3291⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3569,(R u1 Z89 1),(R u1 Z89 1)⟩,Z900,Z1585,(R u49 Z2529 49)⟩,⟨⟨Z265,Z3861,Z265,Z265⟩,Z1121,Z1793,Z2884⟩,⟨⟨(R Z510 u73 73),(R (R (R Z6091 u39 39) u102 102) u103 103),(R Z510 u73 73),(R Z510 u73 73)⟩,Z1255,(R u41 Z2123 41),Z3104⟩,⟨Z739,Z1451,Z2261,Z3307⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,Z943,Z1615,Z2628⟩,⟨⟨Z331,(R (R (R Z4190 u39 39) u103 103) u115 115),Z331,Z331⟩,(R (R Z1197 u85 85) u119 119),Z1875,Z2964⟩,⟨⟨Z547,(R (R (R Z6159 u39 39) u103 103) u114 114),Z547,Z547⟩,Z1359,Z2169,(R (R Z3206 u118 118) u125 125)⟩,⟨Z777,Z1519,Z2348,Z3341⟩⟩,⟨⟨⟨Z155,Z3715,Z155,Z155⟩,Z1000,Z1658,Z2648⟩,⟨⟨Z388,(R (R (R Z5244 u39 39) u103 103) u114 114),Z388,Z388⟩,Z1213,(R u37 Z1932 37),Z3008⟩,⟨Z588,Z1413,(R u105 Z2200 105),Z3269⟩,⟨Z794,Z1546,Z2415,Z3439⟩⟩⟩,⟨⟨⟨⟨Z61,Z3531,Z61,Z61⟩,Z820,Z1570,Z2482⟩,⟨⟨Z185,Z3791,Z185,Z185⟩,Z1041,Z1747,Z2796⟩,⟨⟨Z479,(R (R (R Z5849 u39 39) u103 103) u114 114),Z479,Z479⟩,Z1239,(R (R Z2078 u102 102) u103 103),Z3077⟩,⟨Z710,Z1433,Z2239,Z3295⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z907 u17 17),Z1600,Z2548⟩,⟨⟨Z285,Z3865,Z285,Z285⟩,(R (R Z1145 u85 85) u118 118),(R (R (R Z1831 u97 97) u103 103) u115 115),(R (R Z2888 u118 118) u119 119)⟩,⟨⟨Z519,(R (R (R Z6137 u39 39) u103 103) u114 114),Z519,Z519⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u41 Z2127 41),Z3163⟩,⟨Z755,Z1455,Z2265,Z3313⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,Z1625,Z2636⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R (R Z4671 u39 39) u103 103),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,Z1201,Z1885,Z2985⟩,⟨⟨Z557,(R (R (R Z6163 u39 39) u103 103) u115 115),Z557,Z557⟩,Z1384,(R u41 Z2173 41),Z3233⟩,⟨Z782,Z1525,Z2371,Z3349⟩⟩,⟨⟨⟨Z159,Z3721,Z159,Z159⟩,Z1012,Z1664,Z2674⟩,⟨⟨Z399,(R (R (R Z5398 u39 39) u103 103) u115 115),Z399,Z399⟩,Z1217,Z2030,Z3018⟩,⟨Z612,Z1417,(R u105 Z2210 105),Z3273⟩,⟨Z804,Z1550,(R (R Z2430 u103 103) u109 109),Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3465,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z809,Z1555,Z2457⟩,⟨⟨Z174,Z3761,Z174,Z174⟩,Z1022,Z1672,Z2745⟩,⟨⟨Z405,(R (R (R Z5533 u39 39) u103 103) u114 114),Z405,Z405⟩,Z1228,Z2045,Z3044⟩,⟨Z617,Z1422,Z2228,Z3278⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,Z1577,Z2487⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,Z1109,(R Z1755 u33 33),Z2861⟩,⟨⟨Z500,(R (R Z5931 u39 39) u103 103),Z500,Z500⟩,Z1244,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3095⟩,⟨Z720,Z1444,Z2254,Z3300⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z931 u81 81) u114 114),Z1605,(R u49 Z2586 49)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3877,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1169,Z1858,Z2957⟩,⟨⟨Z530,(R (R Z6146 u39 39) u103 103),Z530,Z530⟩,Z1333,(R u105 Z2147 105),Z3179⟩,⟨Z762,Z1461,Z2340,Z3334⟩⟩,⟨⟨⟨Z148,Z3675,Z148,Z148⟩,Z968,Z1648,Z2641⟩,⟨⟨Z361,(R (R (R Z4883 u39 39) u103 103) u114 114),Z361,Z361⟩,Z1206,(R u37 Z1925 37),(R (R Z2996 u114 114) u121 121)⟩,⟨Z566,Z1400,(R u41 Z2184 41),(R Z3262 u119 119)⟩,⟨Z787,Z1533,(R (R Z2380 u102 102) u109 109),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3510,(R u1 Z38 1),(R u1 Z38 1)⟩,Z813,Z1559,Z2461⟩,⟨⟨Z178,Z3776,Z178,Z178⟩,Z1033,Z1677,Z2750⟩,⟨⟨Z472,(R (R (R Z5653 u39 39) u103 103) u114 114),Z472,Z472⟩,Z1232,Z2049,(R (R Z3051 u115 115) u121 121)⟩,⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z1426,Z2232,Z3282⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1581,(R u49 Z2525 49)⟩,⟨⟨Z261,Z3858,Z261,Z261⟩,Z1118,(R (R (R Z1782 u97 97) u102 102) u114 114),Z2865⟩,⟨⟨Z504,(R (R (R Z6048 u39 39) u103 103) u114 114),Z504,Z504⟩,Z1250,(R u41 Z2120 41),Z3101⟩,⟨Z731,Z1448,Z2258,Z3304⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,Z1612,(R u49 Z2590 49)⟩,⟨⟨Z306,Z3881,Z306,Z306⟩,Z1180,Z1862,Z2961⟩,⟨⟨Z544,(R (R (R (R Z6156 u39 39) u103 103) u114 114) u115 115),Z544,Z544⟩,Z1355,(R u105 Z2151 105),Z3196⟩,⟨Z773,(R (R Z1516 u85 85) u125 125),Z2344,Z3338⟩⟩,⟨⟨⟨Z152,Z3710,Z152,Z152⟩,(R (R Z986 u81 81) u115 115),Z1652,Z2645⟩,⟨⟨Z377,(R (R (R Z5074 u39 39) u103 103) u115 115),Z377,Z377⟩,Z1210,(R u37 Z1929 37),Z3005⟩,⟨Z584,Z1409,(R u105 Z2197 105),Z3266⟩,⟨Z791,Z1537,Z2392,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3527,(R u1 Z42 1),(R u1 Z42 1)⟩,Z817,Z1563,Z2477⟩,⟨⟨Z182,Z3783,Z182,Z182⟩,Z1038,Z1744,Z2754⟩,⟨⟨Z476,(R (R (R Z5759 u39 39) u103 103) u115 115),Z476,Z476⟩,Z1236,Z2075,Z3074⟩,⟨Z693,Z1430,Z2236,Z3292⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,(R u1 Z90 1),(R u1 Z90 1)⟩,Z901,Z1590,(R u49 Z2530 49)⟩,⟨⟨Z266,Z3862,Z266,Z266⟩,Z1138,Z1794,Z2885⟩,⟨⟨Z512,(R (R (R (R Z6093 u39 39) u102 102) u103 103) u114 114),Z512,Z512⟩,Z1281,(R u41 Z2124 41),Z3109⟩,⟨Z746,Z1452,Z2262,Z3308⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,Z944,Z1616,Z2633⟩,⟨⟨Z332,(R (R (R Z4442 u39 39) u103 103) u114 114),Z332,Z332⟩,(R (R Z1198 u85 85) u119 119),Z1880,Z2965⟩,⟨⟨Z548,(R (R (R Z6160 u39 39) u103 103) u114 114),Z548,Z548⟩,Z1360,Z2170,(R (R Z3208 u118 118) u125 125)⟩,⟨Z779,Z1520,Z2349,Z3343⟩⟩,⟨⟨⟨Z156,Z3716,Z156,Z156⟩,Z1006,Z1659,Z2671⟩,⟨⟨Z394,(R (R (R Z5245 u39 39) u103 103) u115 115),Z394,Z394⟩,Z1214,(R u37 Z1933 37),Z3009⟩,⟨Z589,Z1414,(R u105 Z2207 105),Z3270⟩,⟨Z795,Z1547,Z2418,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3533,(R u65 Z62 65),(R u65 Z62 65)⟩,Z821,Z1572,Z2483⟩,⟨⟨Z186,Z3792,Z186,Z186⟩,Z1044,Z1748,Z2805⟩,⟨⟨Z496,(R (R (R Z5850 u39 39) u103 103) u115 115),Z496,Z496⟩,Z1240,(R (R Z2079 u102 102) u103 103),Z3078⟩,⟨Z712,Z1440,Z2240,Z3296⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,Z920,Z1601,(R u49 Z2576 49)⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,(R (R Z1146 u85 85) u118 118),(R (R Z1832 u97 97) u103 103),(R (R Z2889 u118 118) u119 119)⟩,⟨⟨Z520,(R (R (R Z6138 u39 39) u103 103) u115 115),Z520,Z520⟩,Z1307,Z2143,Z3169⟩,⟨Z756,Z1456,Z2268,Z3330⟩⟩,⟨⟨⟨Z139,Z3658,Z139,Z139⟩,Z954,Z1638,Z2637⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R (R (R Z4673 u39 39) u103 103) u114 114),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1202,Z1886,Z2988⟩,⟨⟨Z558,(R (R (R Z6164 u39 39) u103 103) u115 115),Z558,Z558⟩,Z1385,(R u41 Z2174 41),Z3236⟩,⟨Z783,Z1528,Z2374,Z3392⟩⟩,⟨⟨⟨Z160,Z3722,Z160,Z160⟩,Z1013,Z1665,(R (R Z2675 u114 114) u115 115)⟩,⟨⟨Z400,(R Z5449 u114 114),Z400,Z400⟩,Z1218,Z2041,Z3019⟩,⟨Z613,Z1418,(R u105 Z2211 105),Z3274⟩,⟨Z805,Z1551,(R (R Z2432 u103 103) u109 109),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3496,Z35,Z35⟩,Z810,Z1556,Z2458⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,Z1024,Z1674,Z2746⟩,⟨⟨Z459,(R (R (R Z5534 u39 39) u103 103) u115 115),Z459,Z459⟩,Z1229,Z2046,(R (R Z3046 u115 115) u121 121)⟩,⟨Z618,Z1423,Z2229,Z3279⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,Z1578,(R u49 Z2490 49)⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,Z1112,Z1772,Z2862⟩,⟨⟨Z501,(R (R (R Z5993 u39 39) u103 103) u114 114),Z501,Z501⟩,Z1245,Z2117,Z3096⟩,⟨Z722,Z1445,Z2255,Z3301⟩⟩,⟨⟨⟨Z113,Z3616,Z113,Z113⟩,(R (R Z932 u81 81) u114 114),Z1606,(R u49 Z2587 49)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3878,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1170,Z1859,Z2958⟩,⟨⟨Z531,(R (R (R Z6150 u39 39) u103 103) u114 114),Z531,Z531⟩,Z1341,(R u105 Z2148 105),Z3181⟩,⟨Z763,Z1486,Z2341,Z3335⟩⟩,⟨⟨⟨Z149,Z3677,Z149,Z149⟩,Z970,Z1649,Z2642⟩,⟨⟨Z374,(R (R (R Z4884 u39 39) u103 103) u115 115),Z374,Z374⟩,Z1207,(R u37 Z1926 37),(R (R Z2997 u114 114) u121 121)⟩,⟨Z571,Z1401,(R u41 Z2185 41),(R (R Z3263 u119 119) u125 125)⟩,⟨Z788,Z1534,Z2382,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3512,(R u1 Z39 1),(R u1 Z39 1)⟩,Z814,Z1560,Z2466⟩,⟨⟨Z179,Z3778,Z179,Z179⟩,Z1035,Z1731,Z2751⟩,⟨⟨Z473,(R (R (R Z5654 u39 39) u103 103) u115 115),Z473,Z473⟩,Z1233,Z2050,Z3052⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1427,Z2233,Z3283⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,Z898,Z1582,(R u49 Z2526 49)⟩,⟨⟨Z262,Z3859,Z262,Z262⟩,Z1119,Z1784,Z2866⟩,⟨⟨Z505,(R (R (R Z6049 u39 39) u103 103) u115 115),Z505,Z505⟩,Z1253,(R u41 Z2121 41),Z3102⟩,⟨Z733,Z1449,Z2259,Z3305⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,Z941,Z1613,(R u49 Z2591 49)⟩,⟨⟨Z308,(R (R Z4187 u39 39) u103 103),Z308,Z308⟩,Z1191,Z1863,Z2962⟩,⟨⟨Z545,(R (R (R Z6157 u39 39) u103 103) u114 114),Z545,Z545⟩,Z1356,(R u105 Z2152 105),Z3203⟩,⟨Z774,(R (R Z1517 u85 85) u125 125),Z2346,Z3339⟩⟩,⟨⟨⟨Z153,Z3712,Z153,Z153⟩,(R (R Z988 u81 81) u115 115),Z1654,Z2646⟩,⟨⟨Z378,(R (R Z5075 u39 39) u103 103),Z378,Z378⟩,Z1211,(R u37 Z1930 37),Z3006⟩,⟨Z586,Z1410,(R u105 Z2198 105),Z3267⟩,⟨Z792,Z1538,Z2401,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,Z818,Z1564,Z2479⟩,⟨⟨Z183,Z3784,Z183,Z183⟩,Z1039,Z1745,Z2792⟩,⟨⟨Z477,(R (R Z5760 u39 39) u103 103),Z477,Z477⟩,Z1237,Z2076,Z3075⟩,⟨Z695,Z1431,Z2237,Z3293⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,Z902,Z1591,(R u49 Z2531 49)⟩,⟨⟨Z267,Z3863,Z267,Z267⟩,(R (R Z1143 u85 85) u118 118),Z1804,Z2886⟩,⟨⟨Z517,(R (R (R (R Z6094 u39 39) u102 102) u103 103) u115 115),Z517,Z517⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u41 Z2125 41),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩,⟨Z747,Z1453,Z2263,Z3309⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R u65 Z128 65),(R u65 Z128 65)⟩,Z945,Z1617,Z2634⟩,⟨⟨Z334,(R (R (R Z4443 u39 39) u103 103) u115 115),Z334,Z334⟩,(R Z1199 u119 119),Z1882,Z2966⟩,⟨⟨Z555,(R (R (R Z6161 u39 39) u103 103) u115 115),Z555,Z555⟩,Z1381,(R u41 Z2171 41),(R (R Z3209 u118 118) u125 125)⟩,⟨Z780,Z1521,Z2367,Z3345⟩⟩,⟨⟨⟨Z157,Z3718,Z157,Z157⟩,Z1010,Z1660,Z2672⟩,⟨⟨Z395,(R (R Z5363 u39 39) u103 103),Z395,Z395⟩,Z1215,(R u37 Z1934 37),Z3016⟩,⟨Z590,Z1415,(R u105 Z2208 105),Z3271⟩,⟨Z796,Z1548,Z2427,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,Z822,Z1573,Z2484⟩,⟨⟨Z187,Z3826,Z187,Z187⟩,Z1095,Z1749,Z2840⟩,⟨⟨Z497,(R (R (R Z5927 u39 39) u103 103) u114 114),Z497,Z497⟩,Z1241,(R (R Z2080 u102 102) u103 103),Z3083⟩,⟨Z714,Z1441,Z2241,Z3297⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,Z921,Z1602,(R u49 Z2577 49)⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,(R Z1147 u118 118),(R (R (R Z1833 u97 97) u103 103) u115 115),(R (R Z2890 u118 118) u119 119)⟩,⟨⟨Z521,(R (R Z6143 u39 39) u103 103),Z521,Z521⟩,Z1316,(R u105 Z2144 105),Z3170⟩,⟨Z758,Z1457,Z2274,Z3331⟩⟩,⟨⟨⟨Z141,Z3660,Z141,Z141⟩,Z955,Z1644,Z2638⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R (R (R Z4674 u39 39) u103 103) u115 115),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1203,Z1887,Z2991⟩,⟨(R Z559 u73 73),Z1386,(R u41 Z2181 41),(R (R Z3258 u119 119) u125 125)⟩,⟨Z784,Z1530,(R (R Z2376 u102 102) u109 109),Z3393⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,Z1014,Z1666,(R (R Z2676 u114 114) u115 115)⟩,⟨⟨Z401,(R (R Z5487 u39 39) u103 103),Z401,Z401⟩,Z1219,Z2042,Z3031⟩,⟨Z614,Z1419,(R u105 Z2212 105),Z3275⟩,⟨Z806,Z1552,(R (R Z2434 u103 103) u109 109),Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44297 ok44297)
