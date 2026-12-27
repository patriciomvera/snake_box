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
private def s42313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (lf 123708011454623) (lf 103915996946589) (lf 70925010313297)) (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289417) (lf 9445602264933595545760) (lf 136904835670185)) (node (node (lf 114910844690577) (lf 11543543852) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849681) (lf 62128917192777) (lf 69826975162455)) (node (lf 7969714099905612644488) (lf 66524279119913) (lf 66526426882121) (lf 70927023611969))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (lf 55528894308389) (lf 69823216705591) (lf 9445746397716005191888)) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 96768634421388) (lf 4899528711) (lf 8523735143)) (node (node (lf 46732801187861) (lf 12885721152) (lf 46732801187861) (lf 46732801187861)) (lf 102816619602099) (lf 6241853525) (lf 113643749955258445145505848)) (node (lf 8117288054694580748428) (lf 106115288703145) (lf 136903762043081) (lf 141304358969569))) (node (node (node (lf 4764852231) (lf 3408193) (lf 4764852231) (lf 4764852231)) (lf 25841275035655) (lf 105015911309487) (lf 6778560549)) (node (node (lf 1140973575) (lf 3187075) (lf 1140973575) (lf 1140973575)) (lf 855780697969049742) (lf 99135754527523827993837576) (lf 141303419117745)) (node (node (lf 30238650343447) (lf 16107044966) (lf 30238650343447) (lf 30238650343447)) (lf 134702322458773) (lf 16443482325) (lf 114852675792889672121417788)) (node (lf 8191210140627843104918) (lf 104466222637210) (lf 68725718556701) (lf 3391749))) (node (node (node (lf 1122313) (lf 3539279) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 96716463925156082222497824) (lf 66527500755017)) (node (node (lf 26940249612301) (lf 8993406982) (lf 26940249612301) (lf 26940249612301)) (lf 35737416605713) (lf 909393) (lf 64328208916533)) (node (lf 100615985488007) (lf 9076653869361651826838) (lf 103367511432038939215052822) (lf 141304358756543)) (node (lf 35736342732817) (lf 68723839311901) (lf 6510338079) (lf 3375377)))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (lf 106113677893777) (lf 9298023808194401697948) (lf 106389051217826615441096736)) (node (node (lf 92919001325703) (lf 3391845) (lf 92919001325703) (lf 92919001325703)) (lf 8560118005452542083208) (lf 1613893) (lf 136355079848104)) (node (node (lf 7674638256168252850316) (lf 11677777966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 132506252353737) (lf 140204444672183)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 66526963769429) (lf 70926889525345))) (node (node (node (lf 11074117765) (lf 3506479) (lf 11074117765) (lf 11074117765)) (lf 55528357404677) (lf 69823216672799) (lf 9445746397715736690848)) (node (node (lf 24740957921293) (lf 3457393) (lf 24740957921293) (lf 24740957921293)) (lf 26941189316623) (lf 6912925767) (lf 1974385)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 6241820741) (lf 141303956283625)) (node (lf 1302559) (lf 136901614280873) (lf 136904298930389) (lf 141304358772929))) (node (node (node (lf 79187223900077411688054791) (lf 3522881) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 56627600613383) (lf 140200551866527) (lf 7047274567)) (node (node (lf 3154239495) (lf 3441021) (lf 3154239495) (lf 3154239495)) (lf 35737416622125) (lf 128107132035269) (lf 140753663295664)) (node (node (lf 47832447000599) (lf 139654889193596) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424645268) (lf 16443416725) (lf 140754468700348)) (node (lf 18144022470673) (lf 35738222026797) (lf 123709890928797) (lf 3457285))) (node (node (node (lf 22541666164743) (lf 3490133) (lf 22541666164743) (lf 22541666164743)) (lf 31339370061833) (lf 96718788228421268019740704) (lf 62129454227529)) (node (node (lf 82209907429028706310520840) (lf 10201366552) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446953) (lf 581647) (lf 139104664330421)) (node (lf 819742003801809030) (lf 31339772813337) (lf 14564384919) (lf 140754602934462)) (node (lf 53328528744465) (lf 106115557187765) (lf 8523603999) (lf 3490065)))) (node (node (node (node (lf 1409392645) (lf 3424553) (lf 1409392645) (lf 1409392645)) (lf 123705863905425) (lf 69823350956091) (lf 106390194929469984315408416)) (node (node (lf 92918464454789) (lf 3539301) (lf 92918464454789) (lf 92918464454789)) (lf 163831125229611) (lf 55531042021381) (lf 68726792429613)) (node (node (lf 15944596496389) (lf 139650057355316) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607913) (lf 131956429430984) (lf 1144050661371592886)) (node (lf 10604478619) (lf 101717107974297) (lf 66526426865689) (lf 70926621089857))) (node (node (node (lf 13221798021) (lf 3424565) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 106115691405471) (lf 7852597349)) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (lf 91277957943850287122169870) (lf 118210990497927) (lf 111225898279995991999184944)) (node (node (lf 99516339626117) (lf 14362132566) (lf 99516339626117) (lf 99516339626117)) (lf 93091568025196665124454420) (lf 5704818709) (lf 9187586568371679461560)) (node (lf 86441664369572614550798350) (lf 136902151184537) (lf 136903762026649) (lf 141304224686305))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 140200551768223) (lf 7986798663)) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (lf 26941189333009) (lf 8560262142083443769540) (lf 68727597867093)) (node (lf 47832446984199) (lf 93696104730989123407757334) (lf 5973401671) (lf 70927023792191)) (node (lf 35736342749209) (lf 33539064504349) (lf 123160135106716) (lf 3522821))) (node (node (node (lf 22541129293829) (lf 3490135) (lf 22541129293829) (lf 22541129293829)) (lf 89464347826474012186542088) (lf 106115691323553) (lf 57731139051561)) (node (node (lf 88520417992845) (lf 10604019742) (lf 88520417992845) (lf 88520417992845)) (lf 106114751783085) (lf 12322920488879407022094) (lf 138554908508340)) (node (lf 48932092846089) (lf 66524816023607) (lf 16577650887) (lf 70927023841393)) (node (lf 88521357631633) (lf 103916399665309) (lf 140202699579551) (lf 3408153)))) (node (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (lf 29140078370853) (lf 35738356146207) (lf 141302345474257)) (node (node (lf 110512261111941) (lf 3506535) (lf 110512261111941) (lf 110512261111941)) (lf 90673421238059478307651620) (lf 14228693124) (lf 7584211047)) (node (node (lf 46730922074117) (lf 12483067962) (lf 46730922074117) (lf 46730922074117)) (lf 8855234388183685070992) (lf 712789) (lf 113643749955258445950943320)) (node (lf 15944730714125) (lf 136902151184567) (lf 66526426767385) (lf 141304359002353))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (lf 98967322140804) (lf 140200686117047) (lf 7315693637)) (node (node (lf 94568470151309) (lf 3473785) (lf 94568470151309) (lf 94568470151309)) (lf 105015105872015) (lf 1646665) (lf 111225898279994892218925104)) (node (node (lf 954848893111279748) (lf 16107044964) (lf 954848893111279748) (lf 954848893111279748)) (lf 134702322573477) (lf 14564368581) (lf 207816154374202)) (node (lf 105014032031887) (lf 34638576115755) (lf 1810525) (lf 141303956250817))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (lf 100617059360903) (lf 1581121) (lf 1908841)) (node (node (lf 95668115996815) (lf 3473791) (lf 95668115996815) (lf 95668115996815)) (lf 62125695688721) (lf 8560262142083443769480) (lf 66528305913909)) (node (lf 118208171548823) (lf 7010591510958326464662) (lf 6376054807) (lf 115457138711704186634747966)) (node (lf 53330676293663) (lf 35738221977629) (lf 6510338135) (lf 3424519))) (node (node (node (lf 40134925950981) (lf 3375457) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160359) (lf 141300197695665) (lf 66527500509225)) (node (node (lf 114910844559503) (lf 11275108392) (lf 114910844559503) (lf 114910844559503)) (lf 97318524493969) (lf 5436416017) (lf 69827109511223)) (node (lf 84628054252196339615170568) (lf 35737953542185) (lf 1777753) (lf 70927023808609)) (node (lf 106113677910169) (lf 139101174472885) (lf 139652943757470) (lf 3522841))))) (node (node (node (node (node (lf 1106053) (lf 3408159) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 139100905971885) (lf 53332555735073)) (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (lf 6789194545579406164104) (lf 9445602264933595480224) (lf 136355549880520)) (node (node (lf 6493974569610265067656) (lf 11543560236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 53331750363153) (lf 69826975162423)) (node (lf 7969822190145161576596) (lf 66524279119897) (lf 48934106505241) (lf 70926889590897))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (lf 55528088969221) (lf 69823216705583) (lf 8302034753247350751392)) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (lf 103365905588364) (lf 56630687899719) (lf 69826438291503)) (node (node (lf 46732801122309) (lf 12885737536) (lf 46732801122309) (lf 46732801122309)) (lf 12215287987) (lf 5973385285) (lf 113643749955257345633878072)) (node (lf 8117414157133615939732) (lf 106115288703129) (lf 119311441666201) (lf 141304358969537))) (node (node (node (lf 2617434119) (lf 3440961) (lf 2617434119) (lf 2617434119)) (lf 56628003282983) (lf 105015911309471) (lf 107598678076773038304034852)) (node (node (lf 2080514063) (lf 3375485) (lf 2080514063) (lf 2080514063)) (lf 104465350049934) (lf 99135754527527676485877768) (lf 140753663492304)) (node (node (lf 47830836387863) (lf 16643981414) (lf 47830836387863) (lf 47830836387863)) (lf 6936804533563976614036) (lf 14832803989) (lf 114852675792886373586534460)) (node (lf 8191210140627843072142) (lf 104466155454618) (lf 1567305453124878364) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 13745036271623) (lf 13745036271623)) (lf 31339370061863) (lf 96718788228421268288241712) (lf 66527500754985)) (node (node (lf 44533509529617) (lf 8993423366) (lf 44533509529617) (lf 44533509529617)) (lf 62126769446957) (lf 663567) (lf 139104933028053)) (node (lf 118208171532423) (lf 1515577) (lf 14967054551) (lf 140204310257855)) (node (lf 53328528777233) (lf 33538661785629) (lf 69825498701855) (lf 3408145)))) (node (node (node (node (lf 1409359877) (lf 3522847) (lf 1409359877) (lf 1409359877)) (lf 123705863938193) (lf 9298010295745849426076) (lf 106390194929471084095537184)) (node (node (lf 110511187370119) (lf 3424613) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 55531042054213) (lf 68727060930661)) (node (node (lf 7674638256168252850312) (lf 139649654702126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 123709085524113) (lf 136905775308983)) (node (lf 1269787) (lf 66524279021593) (lf 53332287332377) (lf 70926889525313))) (node (node (node (lf 13221601413) (lf 3522863) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 69823216607263) (lf 9445746396616225063072)) (node (node (lf 24740957888517) (lf 3482023) (lf 24740957888517) (lf 24740957888517)) (lf 61026184060967) (lf 5839052807) (lf 70926084186161)) (node (node (lf 99516071190661) (lf 14227898452) (lf 99516071190661) (lf 99516071190661)) (lf 93089501971846011145191444) (lf 7852499029) (lf 9445854497302812360920)) (node (lf 86440483642843358226989070) (lf 136901614280857) (lf 123709622493337) (lf 141304224751857))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (lf 30239724199943) (lf 105015642808479) (lf 7047274535)) (node (node (lf 3154370575) (lf 3473789) (lf 3154370575) (lf 3154370575)) (lf 26941189365777) (lf 128107668906181) (lf 1153054011328954544)) (node (lf 30238650327047) (lf 1499191) (lf 9003002018649834291348) (lf 139104597278908)) (node (lf 35736342749213) (lf 35738222026781) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 40133852209159) (lf 3359063) (lf 40133852209159) (lf 40133852209159)) (lf 89462576903014139050622984) (lf 96718788228420168508112928) (lf 62129454227497)) (node (node (lf 82209907429036952849072140) (lf 10201382936) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695639569) (lf 909407) (lf 138555110105300)) (node (lf 963870386419851398) (lf 66524279136309) (lf 14967038151) (lf 1153061708849987774)) (node (lf 53330676293657) (lf 106115557187757) (lf 140202833862871) (lf 3522833)))) (node (node (node (node (lf 2483134469) (lf 3457321) (lf 2483134469) (lf 2483134469)) (lf 123708011454617) (lf 35738356211759) (lf 141302345490641)) (node (node (lf 110510650499205) (lf 3359079) (lf 110510650499205) (lf 110510650499205)) (lf 59926672416781) (lf 117111478853765) (lf 1639378441600868396)) (node (node (lf 29139004497941) (lf 12214632502) (lf 29139004497941) (lf 29139004497941)) (lf 132503030800529) (lf 123159329702032) (lf 136356019486902)) (node (lf 12483526811) (lf 136901614297269) (lf 66526963769417) (lf 70926620958785))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 140200686117051) (lf 7047258181)) (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (lf 91277957943850287122137102) (lf 14362935495) (lf 111225344864161882050265136)) (node (node (lf 117108525670533) (lf 15033204832) (lf 117108525670533) (lf 117108525670533)) (lf 93091568025198314593222676) (lf 7852433429) (lf 9445854497302006923448)) (node (lf 86441664369572614550765582) (lf 136901614182553) (lf 136904298930377) (lf 141304224686273))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (lf 100617059377319) (lf 9371810785588751548590) (lf 7986798631)) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688745) (lf 7969930299079227113608) (lf 68727597867061)) (node (lf 10256777044239291965446) (lf 101717107957927) (lf 7986683991) (lf 69826975227967)) (node (lf 53328528793625) (lf 68723570860085) (lf 138553499295900) (lf 3547567))) (node (node (node (lf 40133315338245) (lf 3539287) (lf 40133315338245) (lf 40133315338245)) (lf 89464347826477860678582280) (lf 106115557105825) (lf 66528037642313)) (node (node (lf 97316511015049) (lf 10604036126) (lf 97316511015049) (lf 97316511015049)) (lf 97318524526737) (lf 1712209) (lf 2023543)) (node (lf 84626873552489231146975240) (lf 31339772715033) (lf 14430036119) (lf 70927023841377)) (node (lf 106113677910173) (lf 139100906021045) (lf 139653010940118) (lf 3424537)))) (node (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (lf 24741763391493) (lf 69823350956079) (lf 123709890896033)) (node (node (lf 92919001391241) (lf 3539303) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307602444) (lf 1630279) (lf 62129856897071)) (node (node (lf 46732801155093) (lf 12483084346) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 1761493) (lf 113643749955258445950943288)) (node (lf 51131384602653) (lf 101717107875993) (lf 123709622509769) (lf 141304359002337))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (lf 98967590576260) (lf 106115691307167) (lf 7315693605)) (node (node (lf 94568470126724) (lf 3506553) (lf 94568470126724) (lf 94568470126724)) (lf 104465417232550) (lf 99135754527527676485877828) (lf 141303419314385)) (node (node (lf 954862087519248516) (lf 16643981412) (lf 954862087519248516) (lf 954862087519248516)) (lf 134702322573461) (lf 16443449557) (lf 70926889492573)) (node (lf 105014031999119) (lf 103916399648923) (lf 68725987057749) (lf 141303956119745))) (node (node (node (lf 13355901063) (lf 3440975) (lf 13355901063) (lf 13355901063)) (lf 95668787273862) (lf 35738356228145) (lf 66528037642343)) (node (node (lf 95668115988614) (lf 3506559) (lf 95668115988614) (lf 95668115988614)) (lf 35737416605737) (lf 8560262142083443753096) (lf 68727329300565)) (node (lf 100615582834823) (lf 9076653869361651925158) (lf 7986667591) (lf 115457138711704186097745982)) (node (lf 18143888220177) (lf 68723839311925) (lf 69825498701911) (lf 3457287))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222821) (lf 141300197630113) (lf 136905372803273)) (node (node (lf 97317584773261) (lf 11275124776) (lf 97317584773261) (lf 97317584773261)) (lf 132503030849705) (lf 7584096337) (lf 66528440279127)) (node (lf 84628054252200188107210760) (lf 35737953542169) (lf 53332287348809) (lf 70927023808577)) (node (lf 123705863954585) (lf 106115557073053) (lf 1843297) (lf 3391773))))) (node (node (node (node (node (lf 1097860) (lf 3440927) (lf 1097860) (lf 1097860)) (lf 106113677893785) (lf 139100905971869) (lf 70925010214945)) (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123428) (lf 9445602264933327044768) (lf 136355549880488)) (node (node (lf 7674566190327676371080) (lf 864786792678162478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 62127843385361) (lf 65427854778423)) (node (lf 7969822186296669536392) (lf 35737953443865) (lf 66526426882073) (lf 70926889590881))) (node (node (node (lf 13221568645) (lf 3440943) (lf 13221568645) (lf 13221568645)) (lf 29140078338053) (lf 34638307647519) (lf 9445746397716005191840)) (node (node (lf 15944059559941) (lf 3408241) (lf 15944059559941) (lf 15944059559941)) (lf 103365704188044) (lf 47833655336967) (lf 7449927727)) (node (node (lf 86321931657349) (lf 13422592072) (lf 86321931657349) (lf 86321931657349)) (lf 12483723443) (lf 7852466261) (lf 141303956299961)) (node (lf 8117414155484147122316) (lf 136902151184565) (lf 136903762043033) (lf 141304358904033))) (node (node (node (lf 4764917767) (lf 3473729) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 105015911243935) (lf 7449944167)) (node (node (lf 3154255887) (lf 3391869) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 99135754527527676485861384) (lf 140753663492272)) (node (node (lf 30238247673863) (lf 16912449638) (lf 30238247673863) (lf 30238247673863)) (lf 9002857885867424759956) (lf 16443416773) (lf 140754468896988)) (node (lf 1318945) (lf 1548349) (lf 1567320846489067548) (lf 3424517))) (node (node (node (lf 22541129293831) (lf 3424597) (lf 22541129293831) (lf 22541129293831)) (lf 26940786663433) (lf 96718788228421268288241696) (lf 57731273269289)) (node (node (lf 82208726765350394861289480) (lf 9664495632) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62125695672337) (lf 778311) (lf 139104933028021)) (node (lf 118209782210711) (lf 35737953558581) (lf 14564384967) (lf 140754603131102)) (node (lf 53330676293661) (lf 68723570810909) (lf 8523604055) (lf 3440913)))) (node (node (node (node (lf 2483101701) (lf 3375401) (lf 2483101701) (lf 2483101701)) (lf 123708011454621) (lf 1564735) (lf 106390194929471084095471648)) (node (node (lf 110512261111943) (lf 3457381) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034107016) (lf 46734143692805) (lf 62129722662957)) (node (node (lf 7674638256168252833928) (lf 12080414772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 132505178546321) (lf 140204310192311)) (node (lf 32437673631771) (lf 106115288719541) (lf 66526426865737) (lf 70926889394241))) (node (node (node (lf 11074183301) (lf 3277107) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 106115691405495) (lf 843877)) (node (node (lf 86321394720901) (lf 3506545) (lf 86321394720901) (lf 86321394720901)) (lf 61026049810471) (lf 6912794631) (lf 62129722499121)) (node (node (lf 117108257235077) (lf 14227914836) (lf 117108257235077) (lf 117108257235077)) (lf 93091568025198314593337364) (lf 6241820693) (lf 9445854497302812360888)) (node (lf 86441664234464075638292494) (lf 106115288604825) (lf 136903762026697) (lf 141304224751841))) (node (node (node (lf 10134560903) (lf 3375433) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 140200551833775) (lf 7986864231)) (node (node (lf 87420906365063) (lf 3506557) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688749) (lf 128107668971721) (lf 2007157)) (node (lf 47830836371463) (lf 65424633258007) (lf 1761367) (lf 1153060609204125884)) (node (lf 53328528793629) (lf 68723839311931) (lf 139103053717661) (lf 3490053))) (node (node (node (lf 40134925950983) (lf 3424599) (lf 40134925950983) (lf 40134925950983)) (lf 89464347826477860678582308) (lf 106115691421857) (lf 66527500738633)) (node (node (lf 82209907429036952849072136) (lf 10469802012) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 778255) (lf 138555110105268)) (node (lf 18143619768329) (lf 35737953558569) (lf 16577716439) (lf 140204243140798)) (node (lf 53330676293649) (lf 106115557187741) (lf 123710025162911) (lf 3162391)))) (node (node (node (node (lf 4630618117) (lf 3506473) (lf 4630618117) (lf 4630618117)) (lf 123708011454609) (lf 35738356211743) (lf 123710025113761)) (node (node (lf 92919001325701) (lf 3424615) (lf 92919001325701) (lf 92919001325701)) (lf 59927477723149) (lf 14228717765) (lf 1639378441399468076)) (node (node (lf 46731190542357) (lf 12214648886) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 131955422724240) (lf 139654554370230)) (node (lf 12483543195) (lf 106115288719529) (lf 53332287234073) (lf 70926084087873))) (node (node (node (lf 1006706695) (lf 3506485) (lf 1006706695) (lf 1006706695)) (lf 98967590600869) (lf 106115691372719) (lf 7047258149)) (node (node (lf 85771571798148) (lf 3424633) (lf 85771571798148) (lf 85771571798148)) (lf 97318524477583) (lf 13423403142) (lf 111225898279995991998988336)) (node (node (lf 117110136348821) (lf 15033221216) (lf 117110136348821) (lf 117110136348821)) (lf 134702859460787) (lf 102762974726248130400518164) (lf 9445854496202495295672)) (node (lf 86441664369572064459407374) (lf 9150449853405433594024) (lf 136904298930329) (lf 141304224555201))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 9371810785588751483038) (lf 6912794663)) (node (node (lf 86871083442310) (lf 3408255) (lf 86871083442310) (lf 86871083442310)) (lf 35737416622097) (lf 8560226109437932765320) (lf 66528306045013)) (node (lf 87421443301511) (lf 135802505322675) (lf 5973401623) (lf 69826975096895)) (node (lf 35736342749201) (lf 68723570860061) (lf 138553297895580) (lf 3358983))) (node (node (node (lf 22541666164741) (lf 3178845) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678565896) (lf 141300197728433) (lf 66528037642281)) (node (node (lf 97317584773263) (lf 102265856147496) (lf 97317584773263) (lf 97317584773263)) (lf 132503030849709) (lf 6510223433) (lf 69827109511271)) (node (lf 84628054144109948558278664) (lf 66524279136297) (lf 16577650839) (lf 70927023841345)) (node (lf 123705863954589) (lf 106115557138605) (lf 123160269340830) (lf 3473689)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3440941) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528357437477) (lf 69823350956063) (lf 141302345474209)) (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (lf 103915460010125) (lf 5839069255) (lf 8523751535)) (node (node (lf 29139004465157) (lf 138550948364346) (lf 29139004465157) (lf 29139004465157)) (lf 32439284441139) (lf 1753300) (lf 113643749955258445950812216)) (node (lf 85837127663781805736230924) (lf 136901614297257) (lf 136904298930391) (lf 141304359002305))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 140200686117039) (lf 7852564549)) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 99135164195684672269221896) (lf 141303419314353)) (node (node (lf 1237015) (lf 16912449636) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 14564368533) (lf 70926889492541)) (node (lf 7010483411371519295630) (lf 105015911276699) (lf 53332555767837) (lf 141303419248833))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (lf 100066833784966) (lf 35738222010417) (lf 62129454243913)) (node (node (lf 1187857) (lf 8859189252) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 663623) (lf 68727329300533)) (node (lf 118207768879239) (lf 9076653869361651925142) (lf 5839052823) (lf 115457138711701987074490430)) (node (lf 35736342732825) (lf 35738221912093) (lf 53332690001951) (lf 3490055))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289445) (lf 7121298999747529801888) (lf 136905372803241)) (node (node (lf 114909770817677) (lf 783720899873718316) (lf 114909770817677) (lf 114909770817677)) (lf 106114751783057) (lf 6510223377) (lf 66528440279095)) (node (lf 84628054252200188107194376) (lf 66524816023605) (lf 66526963769431) (lf 70927023743073)) (node (lf 106113677910161) (lf 139101174472877) (lf 53332689952801) (lf 3473693))))) (node (node (node (node (node (lf 1089541) (lf 3473695) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 139100905906333) (lf 106390194929471084095537232)) (node (node (lf 110510650499207) (lf 3375461) (lf 110510650499207) (lf 110510650499207)) (lf 8560081976655523119240) (lf 9445602263833815416992) (lf 131957033337000)) (node (node (lf 7674638247921714299016) (lf 11677761582) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 62128917192721) (lf 140204444672215)) (node (lf 7969822190145161576584) (lf 66524816023593) (lf 53332287332425) (lf 70926889590849))) (node (node (node (lf 10000375941) (lf 3457327) (lf 10000375941) (lf 10000375941)) (lf 55528894341157) (lf 69823216672815) (lf 9445746397716005126304)) (node (node (lf 24740152582149) (lf 3441009) (lf 24740152582149) (lf 24740152582149)) (lf 846773498580074636) (lf 56629748359175) (lf 8523735087)) (node (node (lf 99516339658901) (lf 13422608456) (lf 99516339658901) (lf 99516339658901)) (lf 12483739827) (lf 5973385237) (lf 136905775456441)) (node (lf 8117414157133615890572) (lf 101716973658265) (lf 123709622493385) (lf 141304358904001))) (node (node (node (lf 4765048839) (lf 3506497) (lf 4765048839) (lf 4765048839)) (lf 56628540153895) (lf 140200551866543) (lf 7986815079)) (node (node (lf 2080497671) (lf 3416479) (lf 2080497671) (lf 2080497671)) (lf 26941189365801) (lf 128107132035271) (lf 132506722107568)) (node (node (lf 47830433718279) (lf 17046683750) (lf 47830433718279) (lf 47830433718279)) (lf 9002839869819446395028) (lf 14295802005) (lf 140754468896956)) (node (lf 18144022470681) (lf 35738222026805) (lf 139103322218709) (lf 3449251))) (node (node (node (lf 40133315338247) (lf 3473749) (lf 40133315338247) (lf 40133315338247)) (lf 31339370061861) (lf 96718788228421268288176160) (lf 66528037642341)) (node (node (lf 82209907356971112272592904) (lf 9664512016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416572945) (lf 909383) (lf 136905641074869)) (node (lf 118209782145159) (lf 31339772813353) (lf 16577667287) (lf 140754603131070)) (node (lf 35736342700049) (lf 68723570745373) (lf 6376054815) (lf 3457297)))) (node (node (node (node (lf 4630585349) (lf 3408169) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 35738356244511) (lf 106390194929471083827036192)) (node (node (lf 84122371432581) (lf 3506533) (lf 84122371432581) (lf 84122371432581)) (lf 32438747504683) (lf 55530236715013) (lf 68727060930605)) (node (node (lf 1220629) (lf 12080431156) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 132506252353681) (lf 139654621749462)) (node (lf 102815008792731) (lf 101717107974313) (lf 48933972287513) (lf 70926621089889))) (node (node (node (lf 13221666949) (lf 3391797) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 106115691405487) (lf 7315726437)) (node (node (lf 95117487743109) (lf 3539313) (lf 95117487743109) (lf 95117487743109)) (lf 91276186993368266130636814) (lf 56630687883271) (lf 111225898279995991999184976)) (node (node (lf 117110136316053) (lf 14362116182) (lf 117110136316053) (lf 117110136316053)) (lf 93091568007182266614972436) (lf 7852433477) (lf 9445854497302812229816)) (node (lf 86441664369572614550798358) (lf 136902151184553) (lf 119311307448473) (lf 141304224751809))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (lf 56628003266567) (lf 140200551833759) (lf 7449927719)) (node (node (lf 96216999387271) (lf 3539325) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622121) (lf 128107132035209) (lf 68727597867109)) (node (lf 47832447049751) (lf 93694038668630720082395158) (lf 6376071255) (lf 2089087)) (node (lf 18144022437905) (lf 33539064504365) (lf 138553499295956) (lf 3514795))) (node (node (node (lf 13745036271621) (lf 3473751) (lf 13745036271621) (lf 13745036271621)) (lf 89464347790445215167578120) (lf 106115691389105) (lf 66527500738601)) (node (node (lf 82209907429036952849055752) (lf 10469818396) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524526761) (lf 909327) (lf 136355885252788)) (node (lf 31338296188951) (lf 35737953558553) (lf 14967038103) (lf 2105473)) (node (lf 88521357631641) (lf 103916399665325) (lf 140202833862815) (lf 3375385)))) (node (node (node (node (lf 2483200005) (lf 3522857) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 69823350956087) (lf 141302345490593)) (node (node (lf 110511187370117) (lf 3457383) (lf 110511187370117) (lf 110511187370117)) (lf 90671650296583557193433100) (lf 13423386756) (lf 69826572574823)) (node (node (lf 29138736029701) (lf 139650191573046) (lf 29138736029701) (lf 29138736029701)) (lf 8855301943827497320616) (lf 131956429430928) (lf 2039929)) (node (lf 1286173) (lf 106115288719513) (lf 66526963769369) (lf 141304359002361))) (node (node (node (lf 1543577607) (lf 3522869) (lf 1543577607) (lf 1543577607)) (lf 94569275629700) (lf 106115691372703) (lf 7852630117)) (node (node (lf 94567664820356) (lf 3449251) (lf 94567664820356) (lf 94567664820356)) (lf 105015240155279) (lf 14362927238) (lf 111225898279995991730552880)) (node (node (lf 117110136283269) (lf 835684) (lf 117110136283269) (lf 117110136283269)) (lf 99517816152213) (lf 14832836821) (lf 69827377979451)) (node (lf 105014166282383) (lf 9150449853405299277976) (lf 136903761928345) (lf 141303956250849))) (node (node (node (lf 13355835527) (lf 3539273) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 9371810785588483047582) (lf 108203214782563847118569510)) (node (node (lf 95667176464518) (lf 3441023) (lf 95667176464518) (lf 95667176464518)) (lf 62126769446959) (lf 8560262138234951729288) (lf 66528306044981)) (node (lf 100615985504407) (lf 135801968418967) (lf 7986733143) (lf 115457138711704186634747998)) (node (lf 53328528793617) (lf 35738221977645) (lf 1826911) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402149) (lf 141300197728417) (lf 62129453998121)) (node (node (lf 114909770817679) (lf 105564391079976) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783081) (lf 7583965257) (lf 69827109511255)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 9076798002144061472918) (lf 70927023808625)) (node (lf 88521357598865) (lf 106115557138589) (lf 139653010940062) (lf 3490073)))) (node (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (lf 29139809902597) (lf 34638576148527) (lf 141302345375905)) (node (node (lf 110512261177481) (lf 3260781) (lf 110512261177481) (lf 110512261177481)) (lf 103365905588388) (lf 6912811079) (lf 7584210991)) (node (node (lf 46731190509573) (lf 109964048269376) (lf 46731190509573) (lf 46731190509573)) (lf 168229171806259) (lf 1744981) (lf 113643491687329514818043960)) (node (lf 6936696433977169445004) (lf 136901614297241) (lf 123709622509721) (lf 141304358969585))) (node (node (node (lf 2617368583) (lf 3375425) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 140200686117023) (lf 7852564517)) (node (node (lf 17043571204103) (lf 3162491) (lf 17043571204103) (lf 17043571204103)) (lf 104465417232526) (lf 99135754491495030974873608) (lf 132506789224625)) (node (node (lf 17044108140551) (lf 17046683748) (lf 17044108140551) (lf 17044108140551)) (lf 103915996881045) (lf 14832804037) (lf 114852675792889672658419772)) (node (lf 8191075032088930599054) (lf 104466222637234) (lf 68725987057693) (lf 9482770506746634698944))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100067236438150) (lf 35738221944865) (lf 62129454243881)) (node (node (lf 26940249612303) (lf 8859205636) (lf 26940249612303) (lf 26940249612303)) (lf 62125695672361) (lf 778321) (lf 68727329169461)) (node (lf 118209782161559) (lf 9076626847213796245654) (lf 7986667543) (lf 141304358953183)) (node (lf 53328528777241) (lf 68723839311917) (lf 8523620447) (lf 3522823))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 40134926016521) (lf 40134926016521)) (lf 128105521225897) (lf 9445602264933595545776) (lf 132506789159081)) (node (node (lf 97317584773257) (lf 864785693166534700) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607919) (lf 7583965201) (lf 66528440148023)) (node (lf 6789122479188201341064) (lf 31339638497305) (lf 53332287348761) (lf 70927023743041)) (node (lf 123705863954577) (lf 139101174472861) (lf 70925010329633) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p42313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d464ce8274969f1b745984b4d815a041259dc069167625d25a5c075022e2cec13a4b49818627825a3c77f083a2b7423448118d6e2a2407647e9914e22b43e387cf10221fa413a801313a52d1655382b2968712dc2684b4184aa0af259fc4691307260c3f94b3d838a23163a188c508d52cee4a881729673025c0458004966f084c502482f949a20ba4c6c743119320c445b88c8918b26344624b358e361d744b188b093f322044fc89049667033c179810696631ae4581c64316062292597cb2104e92cb610c8b2b87ae0cca507ca0f10212ca609e81c503011fee3e187fb033927a64f482b2949322f4524846a964f12fc592ca110d6d2c8e0588102964320bc463880e963b0bb458e4b1f8dfa0dc438d4b1d8cb61a6427f8acb0e352c6e4e08272963322ac4094b178f8e204458ac273001a09b2589c39f1623056c0c34b0f91a21d723ebc7d71126195a50bc4fb0d322baa468ca1711a12c363de862a96171eec3974b09882a2892583c68b0dba2c1613a8643101e2c0e46388889603060402d84d295ff03ac00480ec95fb10541b8846895f71eb42e5862a95f318c413a4af78fd209d43e7881495eb05540f7818095e7231c4624af1942e21623eac7d500912bbe35c8a6f0c192bb605f89dd836627740764a25944a0d42543c251082a0d4454381b295d7195c35b8a1711252b8e571827295d309fc3424ae784e62b9632b880d11a6224a571c81515c301243e787dc93b701244ed80ec95bf25bc0774add8eba2b6e4b1883e95b309c41a8883910192076408881d053514f60bf853d030d2b5e21d82c095ab1c842ab860e95a714e426a4ad1875208b41464acf83fe042a566c7a30e692b2e45c8ac991521ada534ca690bed2b1e17b825505152b16550872294370ecc50d4ac38ca61c82560c31305152afe3e387f2957b26643074abb84aa0a0a55cc3b303092ade016828c956b057c0c24ab392fa183a558c43506c12abe4448642935f1f1c4d7480190022ab64698878955715f43074aa9916220e6469883886b710b4190835a954f208c4064aa5881a1202551c5290c21207645b881c90131f3c40448638f86218c29a4aa18fa622f254fc3b3030d2a7612982888acb135426d8565096d2a6e4f5846495331c8c5278610952f094c1414a9587fe069a549c1410dfa05dc548c721151f1fdc44188ba951b0854545c30f02192a263f489f9910622b2413c82713f2118a543c805107722dc41d4a858f9e1fa2541c7eb150322bc35b4a7f8e4629f651488a694f727d43f74a798dfe1c7a53bc7ef02ed29d63c9872294e71adc538c8a9108929be43f88a9915622a2536c30f072a0a0a535c0cf04b2017a3e5c7cb104d208e469882294d310e41b04a61841e2982533c20f140129963c9841908d1298e1098a61872e061a52fc7830da21c8a52ec3f90f3a11fa52dc20f02fd2966528860e94af16f452ac7230a6a294e45988c710c529463908a4f945221f2526c8c71165292e2cd85a70a3929263e98848948f1b941a44a458b4616bc28e4a438afa1e3c4d44a418d7222be3e988ae947f234c4584a3d8932134a51dc4b709a528e620a879508d128de40484610f9e211a51ac9650fe125fe258897e9467033c17e81029463167c2d5851c935726ac2344a2f8a661c8a4f4c9e9104528b64238a2b91062202514c8b71169289e41389f908d128962348a2393d220e2510c3a3143f06242b4817e93fb08444fe4a1d87b6118a50dc211030d28560978a149433208c50bc8d3114528561d5818892a325444094a13898a1ae4508c851141f22dc4534a0d83ea282e2f7862494130c441454a07886e0d82502c3ad030d280e3d485eb0c4928062d283b1030d27fe0aa808913fb16ac0c049fb8fce27e6455884493ef0724061818d01ce27740d849f591a620024f9c5a90b3a14724f8c5a10b5a14724edc9db0fa927be0a78415036627b623489eb900227a6469883e87db06840d383ed0329279e199884113cb231c41749e384ae0d824f0c0ed13bf13c43f088d310b1277640089db91a61f824ecc6e70f7616a439749d792de039a4eac0e712de130a4e9c0e509c603ba4e8c20d034d273e0438093000927362ec84fd1397183c4be80ec939308c40488032938f127427c84ba938b0e1c03882749387043402581089383204c4dfc8ab117126f6174894c9037231c40d49bb85c226e605389b781de26d600e87e31367231c3e049b190d615824d7c8b50e4126b637f87209357260c45a49a98e42269e2b088b1134b234c43549a387f21ecc3a349a1808600dc138499f8982267640a899b910621524ccc7d31109265e45587e6932b1fec463887a9327029407349918b2613d4262498f90362636463884093170fe43d9874c931304440be498784ea11a44c2c811130722dc4214981811a13524bfc5a309a525f63f388ab10fd25ee3e7888112f3182c26f861092ef1ec4315497584da00e413a497381da25bc25f497181da25be428896d916e1f924b5c26f12d31f944b3c8b71021259646387fa92c7234c468481f8f96207a4b0c8ab0ff9257e3f988b710f925760fb80da92b713144acc87d12af22dc428495582f2254e429895191561fd24a7c2e3129b1ae427086b087930f24147829892970be415d490585ae23fe34f86b691fb23fc17182d711f923fe48282cd11fd) (ReplayFast.packedGroup 6 0x254c26147c98f920072636c79f0e2931ae02c818498d326fc39049fb93f611aa633c17d0aaa05ca632c4d700b60612631c65d094e14042614c6181a2070a62fc15f0736061a4f5c9eb08cd31761c888b582560612442c885116a05f2603c39d180d316e12b805e98b3010c5b54c57827e05ea62ac1ff01a2112c0b281c28c4f158c3134c5384e6011c2614c3182b230c2628c0bf01d9313e2f6820102ca30b2626c44b06c1312e21e8768989300fc139481390fe2214455884b10261fe4139804302f5311e076803d02f531162f682010c51310e28184c2919f212c4674971808a00f44b884c294d31c2c2bb8a0714d131063dc86ca987f17ac3144c3d901e09d261dc01304e9307e3868c1e987308140938182986f17c461ac43f038530ce0ff81c2986327cc2f68576985f17ac4f98576985b10dc0e14c2b949e182a614c6e50e95309e2fb8576984b27cc3994c1f8b3e307a611c3f7034530862818608983f17ac2bb4c1d889e070a60dc08d01320012418c8b7106130662da862494470d445118462982f105c1b284649103220c440860697d319945f449b191a626c24aec10712ba043260ac79f0d89304e37283f90691304604781250301303e1e282a495770bbc55d4c0d898a30262a884be980b14140774c038f421daa56fc0730a0a02941a0c34101dd2b06262803b097527de56f84c292d712ec19dc52f0e310cde19b862d067525864ce826e8a3f026c56044578c7625aa1a5c5a3012e06121a0c96f09890cee28f851d12461b14361836306760d04475845712c20d2c1b68365121e23ec00182fb0462025412f828886830d8c1c2836f06812586002833b0d8a0b1436184f306c6057422b836d06ca243c47d88df12860bec18983070112169448488e71206061c0c28735018a029c0e2810f024e1b944fb8afe8fcf25843f34457922a300c4a1434191f624544a1831308ad0cee1b1838906e20df41c3890f11d61b0c362833b000a057416284f311f6245446f82fb06260c1c04482571212302c4738903030e0a240c280c5014e071419f8341021e049c57f874713ef23bc3f3894512c30f842e0896103390cee09588fb122a0c4c04a815f13ed0cde1b18bff180a248436186c505f60c4c1838337000a0cec22b893b07120df4474890d012a057c09589f79816061222bc70b18110cee5ff836304be244c1b7837111d224ec2d2809518120a242ba802d03090cde6028bff06c60cdc489837112760dbc4748c090b4a15c438387351226147c001849909e605740448187030a135c28981fb040e115c0c8813b06760f0c46e890711ca240449f892511da23c448c841300e6029c2f489f6866f147c001849917fe0d8c12b8167066e159c2b8870b12760e244748089030e017c26b80d903f6144a19bcbff02ce095c001836306be302449d838911d202241448c0b04760cdc0c24c0b8b3e168c2894c098e6616742d08512980f1c2c3994889894222225fbc65705662fdc44a4c05980a24ec47c8387124130165ff836311f224841c2836d122623a4601c70b180316943994bff8a3e1472438c8710ac12ff6162828a97f727a42314bf98f4e1d9a5fbc8b710492fd60f78bca97e7095406982c0955b25f4077486b8ac2183c556886a97b30d4432b8bd9107920060ec88010c1d2fc6261800f09752fbe16b846895e3031416c84f115e21ada5f6c43b01a6070a51fc24d06ee224e32b8721147e224a5f2c1d102862f92554c35115521c825f5c8b710fa18425f4c4a309852f9e4ac860897cb05ec4d2c561134a1fba5f1c017003605e45f0c95309812f7e139899d09852f763c9872097b71a1426c4bd99156225a5ebc6a30eb92f5659284c297a70f7c2334bd182ae05fa5e7c2db07be11aa5e6c30515a12f2e093817e979310540a781b297830be45e04a2d8c1e28b42344bc7941e09d25e2c69f120a2f0e31786b497830344081498f931e0a6a5dfc27512a205f25deca6f0d692d4e0428b52977728b42354bb98abe1c7a5dbc6ff176b1c84318871c976319bc5d84bb38d5e18dc38c4bb18dae0e043914baf811202540024bad8e862bcc43d4bab96fe05e25d4c1df0b7e182a526c035007e09c2444c0c100ce13c4261885911a6213242bca4d11111f4e3e98856974f0ccc3218833111b22ac4464ba582fa25b607787f392da1fca5c7cb8f02f92e8e26289b3803a26cc4274ba1847a017a5cfc5bf033926564ca819c900320040d94b9d90f618425cdc23105192db65b682709733009c0864b9787b20cca5cac41308c1200e3f8880302f62e4e01a81b2972302b40864b8f92a613125c6c3f9090d2e2e547871e971320bc1994b87816204325c2c68d129d2e0e10a8b81861e042a5bfc33316fb27943f84b7b83960f64235499f92a605f23e1c99f04e91f063e187c100392de6029804d0215214e455885296e719bc5b94b77967e05f2439c9b513a51fde2b087d310e51f3e3e787f702f122f645e817b116b1f4c3fc47c78f8e22d438c4b758dfe2dce36b871e96e305845034b6f818203b25b6c95102f52dae0f3817a96d31bdc2f289a70e392d9e1c8818296cb19fc04c84da96c7220c3fb4b618dee2d7e367871896bb10f43b34b5b8efe1a7435b4b59898618cc25e41098212007c0854b57848208741374b55803a26cc3f849bf937e214a5a9c0910009)) (q (ReplayFast.packedGroup 6 0x365626289bf0e45364e2c8838b02f936460be85b90d9a34d26c7c9531a5d363605e805e9b171c2c2bb4d898b820672553c697164d0abe55382ae9b0f17b40df4aa7954e09ca6c2c98508c52b0e56182728cab19542604d83957e28a46aa4d8188560aca6aec50b1ab935fe05f87d49afb02245024d7b8b1e33326bcc6b90c8a1ad25c3c203170d353e2c38d4e9adf35bc13a4d7785e60a826bac8a50d6535ce0c38185040a04ea6b8c40305492a7e2d28a9e9adf290440b4d6d898a284650886b29ad70a3402782849ad316ec3688862971b083c1d187b317191d061ef87409acf020c107810a9a5334a442f4d658f921ff40ce4d63953235862dd86d11739357e121826e910b22143074d5d813a04126adc06907163552409c38505d2204a6acc03702ed355e08d817c8ad315a40c24d538c2221f455f8a291aa6191c6aaca2f02f9354e0be85330e392a662c48a989aa30ba41394d4f8c22256466648a186e62282328c65109812a66294852f1531310618a8c409a9b1e4c2c4852d0a6618446a5ca4f14e935261ff874c9a8f1cb42b3873492df25bc6664d458f62340c6a1c6890d85350653e871a9a7f1f0461e4d3d8d1a08a44334d3b842a1eec3154bcb84062f2a69cc7231a6f270413a4d3590c61fc2699c5911a3d34260ae82110106061c0ae821101060eac6844d3193e6346a697c07502f934b603b8389171d34ae45486ae9a53214c2624d278fca03b2692c2750c761ae2691c15d0106299a690c3ff07ee1bc256bc0d315ad347e08a817c9a3b0b4457f4d1b875e1eec3994d1983ce029c1708ba49a2f25f40734d158b4a0eac0c14d13898a26fc53a4b9d90c62e72688c35f085a0c92687c38714e928861028a209a1b0e9c50f4d0b8f0e1c8a684c13b0301341e1d585a50e5d32fe1828cbe9a0b02140ae8211074e061a681c50f062634063d886c899ff1bd43904cfd8a1e1edc33e86c299f7143c3db830d0d9133e63a386190e9533de579874299eb17ac6254cf3830a081c09d4cf1932e03ba677c50b139e134a676c08d11a533ae28487b719d319ec3614ce78096013c15e4ce585ba09ba671c4030dca1d1a670c67d19bf0c1c3624cdd8f5a172c203874899b7073c0764869828205e2410c86910420a6a66cc59b0a16273c25884d299af02c466ac4070549334e19983c50e950a9e0588401054d33463c88722999f1d243a284050ddd333626286490979332e33f809f09b5189e313862a99931f3443341a18342067c20285ce994f19bc6534cc783da0b9c0774ca7870e329a662c7af19871d1c3a283ff0ba133063a38745080a174261bc0cd186d32fe201829e997b1ebc65dc3f90e8d2efe1c282e903d62efa653c9c5138229d2557c7c910bd234e4f8868109ad231e4ac84bc91830b1436448bf845a0a7a45bc3ff0e8d22ae3d984869143091c139489f87ee067a44dc159037d226618a8512912f043c1b18a1e912b159c2b884d69123167c0af8186911f10e42f5870d0ed5221e450889e9033228440c4883918222fa3f6c8c10fd9212e425888690d3212c43447df90961f7a438c88310e114d6441853489e3220c27847cd91061f3232bc8ab0cad216e455885a8f9322ac3e4486d916e21b2432c8b710c9218645b886090bb22dc42e47d1916e1f423e2c8b70f89222e4638aae8fb3234c3ec47d591a61f5232bc8970cad221e44d865690df226432b486d912a195a321c8870c8521a6448864290cf223c32148659116190a2b0c86f0ac1218643685608a6b21a429a485f90ce14d242ec8650a6913c642f84f090b72174278485990b613c23efc86109e11f6642c84f080931f7c02447d18fb2012200ec7d100391f363e6801c8f8b1f1400e4a69873229a251fc6fd147d2a1e0a58a86902701a44094971806e25c2578c4ff15e12c763c88b1c96970dfc5a54803827e200a529c59114a50156042805497d702445f54c738cc231ca617c707185d2f1616b8bc494cb07645324a3983b228e24e2c2e713892cb61bc8b2c9437026c50d43c985920f224ffc1fb13fd328e0508ca6952f0e5454b4c118406304261cc3a31871307e0af8c1e942b16c450a497f811625fa1adc38d06b527661d289d8911b14d4321888d10cd294e36c83831946294c3914cb982ba32b265bc435057532d650f85a3195a00bc659c57309a532c611780af05412d565aa817c995f10ec0de4cad8b46061a2b4c5690ae6135a655c7f301d932a6547817c994f168c62f4ca586221ee433e86c499471b6408d8534956f0eb455b8a1e90a321442624ca18606327e11782a0993b1c1c64c4a9386ee2a4a64dc3f5054d32663d18764992f22343214055861e2e0402a828a97d70c3c5458029051921465f58850992b09141b38272954b1dbc1e28aa4992709141ba827299230ffc3a549ad86ea26b2647c3f7191b04c40d34c8b96c622b25cdc3a11735322609f87f9101605ec01a81ac984704c46114a9785ee2a5a643c1750ab218224b6c96d02f5321621581b299071bd45734c818036131263fc013002a31f613a899d098931ee34586b897db17b40b18bec98f30064008834090ab09cc3eec81511061f7442a80490aaa130a591c305164531de50c82b28fb722ac3ed804895372a6c0d94c75889a1db242bc8570c8531ce2c086fb09461c84638c9bf17e1176e2ed860e98df) (q (ReplayFast.packedGroup 6 0x3c962f681630aed3c8e11082709e43129c2614cff8eee33fa78fc65304e13c7638387649e3713e403f84c280fb01f42cc84c29e33094c17c82bc9aa309246a84c33889630ca623cb63150a311a3b5c44f0ed53c5e2ce8d8a9e2b19ac34686b29e2707142424f1189521a643ec4bc397861ada787ca7d17893c363338f0b8dee26a2784c06f16d524b6496862d12553c1e5a98c5a94ef26c453b4b778ef60e2420d8b769e0b1a743bb86b69e031dfc34e8f009e071a74176877f01d61fac4578f0197862d6a702c1d31c0929263c0841d10010f863c183e1071207745248cd09dff02bc04781029dfb291404b84d699a30e246684e8f8c523a3c3104efb97520f9c2df8bac9df30ddc37f89a7176d3bde322864b1deb1f4442c4021805e00842694ef38f1e14cc2968723149e385a778c62d11d53bbe35085df0fb12bbe0f2879515dd0a06269828109a13bb6323871c9dd7000c4704ee98afa2f72600c67d0f3e1c1c1d98c009dcf05ec29381729dcb179c72d45b38b660e643848732972700dc5c94ee388361a8c1594ee183ce05cc2938b6a9dbf12bc0a387d49dbb1f5c458871e9db712b412780c90fa93b6609381ef03053a6e1fb8e9a804b134401284d89daf14bc3914ead83da3ab276ac3f50616121a769c7bb1da31724106862a952b173454a4ecf8aa61c6a766c12d0b56152a765c5cb14053b260b581849d8f1cc43d786f09d8b124c26b4ec383d205f2760c97d12f1344668889e29d7f04ac50f4ebd875a3aee1098e329d730c0c11782849d6f0eb404a8eb583f214f261ac2010bde30d2740c1db015203aa0f9c1f31d013ace0f4860e9d6319643904eaf83f638ca756c79308d13aae2c9860e94e329c4235476b8f4a1daa160c2fb05813aa62ec88709d4f1b641be8a749d4b057c1934ea382be097a74ece9d030d3a8627789cc9d3f280474ec02103053a6e0f981a69d33084c0ae859f1af93a5e46787429d2b12742ec8af18d3e2bc24e5c0c30bc2272a749c6d906d61c8a566c3af15993a462d78dee80f707a403d4e8f841a175203dc07b01d93a3612c8ab09d171e047434e898b7639d25becb7d065d3a1e2ef860e9d0b1eec1d887349973022c65c4e8382c2316a1f7c3ef064d3a060c781c09cff07847134e7d80fe03ba73dc5c70a9539e62e4854a9cef16fc3064e758bbe1dcc3034e7383d239c62ef87790c1d39be1a4834707d20c9a736c52b14e939ae0fe8bc09cd31b9c2a54e6783a61de430542c188960b02732c10b020a0c2405d4e638b3e0602730c43f0ed52b3e0668ace9cbf08442cf81869cbb032c2f381b2983b17bc60e4e5b83a2050c0d945398a721362516c4190bba28b272cc159153d395e3b786c2979f1e341c281eb179d39560f586109ca704cc0194a819502205a728c43d0909393e55e81769c9b2b1440b4e4b841e3926047810c96fb2df40be4e4782b216946084ab58b4a2ad25e8c39b17a139160af85a514c1390e5158834833306640d64e419a220d8271fc0cf0602041a71ec2e904d9286650c89049c7710641ee8466957b2af43fc4e39908a119a71bc4e70d6538d627b869f0d6538ce2d5812d031138c64a882709c5f1e441c484689c5b259c1374e2b819638a62f384f09c4f0f842354e25819a07fc0824e2393e61eb43154e21880a323270fc7910e41387626e84c09c3704ac4e44e1982be317270bc5890f1e1842707c57f03a6383a2aecb63133605e42ae84c09c2b34dc3904e138fae22c2708c76f1125349658c88a91a49383e0a1817a9c1b1a6c1218ae69c171eec1d884869c1319ac16f821d12e9381e029853c9c0b050c0bb4e03848e09c2700c7b51bff0ffc3a44b0d8a122c325b8c39504ae2dc26fec3111bcd1d7e0e184810ebe1c3a505c7a9141537ee0ab853c9bf30bdc15f4c4980ca22b44538a8512ce31240744c098ce230246f64df784b232da6afc65f1abd37d61098db89bc31a246f048bf87ea22fa5a1cdbf168537ce537860e9be3055c0c14def825e06126f6c67109890d06039866d068137ae21b848493a317244e84de98b8e1d226f3c5091bcb1ef43644de38d9a1c7a6f0c6c50d8e1ef42894ddf85d601c4111866b15ed377621e82be9bb70ff41514dd9878a0a8a6ebc1f902d53756139863504d5374e21d82be9ba30ec43dd82130e6a15043154dcf887a0b026e6c5130d91372e0a3817a95ab01c463f89f692db0b7413a482d878a0d2240cc99915422b521dcc78f0c1d03960728814863f03bc4b687eb0ab22af2148c32b08c60ee420b841b063e0a4440c882c9b93056c0c2474d8dc61d326e3c3c508d53716097854a9b1b04f46c64dc3848e2b9a1ddc3bb03252f1e5e386b695ef2bdc0774dc18b5e022c26b4dbf89b601442684d498dc63522556c015155a30826dec9590c0d36ee1d885b1025208146dcc183009a0622678c691160931e60f383890b3231e40be8d2d0fea00546784a7394e611aa6dbcabf02e536d62d582071b6704a40c448218d2220826d8c43b17e536be08b838302f936b637387349b570a2414583030475256e4ad86089b53095c1c782889b4f085c55d4da58da22952588c39b1621368e2c7811903ce36864cf8d7a9b3f10fc3b44d9d84ba0af26cdc70d089a1daa6ccc5eb0f4a18a26cbc307054136261f08d889a2b049c68a496f92de03ba072ca8501c9) (ReplayFast.packedGroup 6 0x7645164341891e0d026adc5911ab535162878d449a5b16646964d558b223552689c5931a2534de1c08d368ad302542b44f95870e3e7a04dc09b1f29336e24e8cda9eaf07a47ab4fa18cc63e8277bc4ad1ded3c0e27f8f029de716247794c4780c6311a7a5c14d1e953be62c28ef8939713f44e54e0d8cbe3832692c66b1a4920662be88189ac31e146b04d098b4a342263cc06f18f134660378d1898ff01e463f4be3801a2f8a6cac58d1b291cae2b6872a941f0b7c5074f9380ee3faa4d2c0031f2517762ee89a495571e4c5554fa789f63e9a524c5e31491399e2cb8e669d3f169474f4ab7812a2ada444c4f911112d2e10f8b4a9eab19f480340bf80c602fa794c3811e512dce1c08b729e2b0b7c78a4f3f895a3d5267fc65b19fd30ce0688c328ed717bc3b545b38f7616ca160c253058137462d88dd09abf0b4c6af4d698b1235a265ac097196934162cf8d0492ef169c4bb4bed84022fb2742c20d1e7d16d62da8e849d7b025475e4ab5873e2ad26edc30b1bb5282e1008a0aa0530bfc6ee4e0b8426382a588c08916212e3618a8b8c9abb08446ae4ccb8a1a332a447c7a9111d28860938a20943716d450d48bf860622fa002c005204f238c3168eea9b2b19b424586d51b2940962cc84f90dea127c3308c6900f90a1e12a8286a0471bd432b50218f62175280fc58d0e4626fc5604b39948a2ce40c0501d80d63c8280dc5b1025e2ae280cc49f048e2f7a395c51b0ac61ccc39583a50de1405e1c282cf1ba9283e335821d1e2a283c1374173870a07740b94c9b8466326a5a9cb5305054056124901380d22b8a776ceed0e454046317863714e934d669a817ca01f077c4c44a4181de26dc3f586331481403604a83b3143d2d9e0af8b66a01716245ee4d838c22360c43e5009826602b401949778b8e14244bb500787661eac802c6e30e69400e3bc86f90e3915a61468031005a15a2800c67f0a1a3ef2143c2ef050d3ffe31688f89327030c4c94c0580e630127fec07309fe1a6432e849f0d6e2c9c4568015150a274a7fdc669097d3fe6767807107020bac69288b89fef3c444514ff59d8e1cca597cb2f065d3fce176806f0a0a19cc63c4ff18112095c6b985671c813fbe0b3870b1a23095c6884fed878a0cca7f5c1170b2a05f27d8cfb10fe93fa6044825707360a2a7edcfdb0fe93f9e1bf817c9fcb1c2c1cc8e409faf0e0c0f48fd69b5f16146d749df93be2bfa7f1c469108a20fc4cb896315fe13843ae4fe192fa2bfa7efc46b108a210c4cb88310666002c7eec01113a53f6e58c89c49faf01bc7eb4add982e1c0c20b8adc9f1716547c54fd989e221ba442c59711093f5e2cb8daf151e1c727eac9e50fc50ee62be83b89fa70dec0f38c669fa30de47e7c26b0c9609d2511c24d14450c7e2bf831e9f9b087c1bc8071178f197c5e34fcb814e0b844e947f393a61fcc6334aab83da17645554fc983da13f42ec857d0f26352c3074fc78afa1e4c40c4fc5950a03a27d6cfad1f213f0e307895916b13f0608b837b16fe319a7dfc27500160cca7dec3130d8d3eee3c88c729f731a9c3ec4e0582f2157c5b949a58afe050c4d28e049f6f22e442984c09f6b160c0e3814319b605d27d9c07506fe087c1238e311f5d3ec64298ccc931f263c2354adb8592106c2338adb17ad2ee65dc81788ab7160442788b30982156c38f4faf822e0da40a481789f5b1f3441a4e638422398a7d5cb5302ba3e527d4c99d097d3e9e34c82e90f2a1ada7cfc665093e01e427a87930b262fc4429899b117220547cf4f5189f63d42637c0750b2a13d46378d2e9f4b13d45f84fa393ca3e427d0c7f50ff22c645508f9f8e423c7e3238f1e9f3b13dc33b8bf09f3715ec5f84ecf8dae19bc1c08ecf17613e4e1cf815b01062c4c7c981849f33212c42484629f2f0c1411d4f958b4a2a7c55c8f93840604ea7c8c3d91f1f04741994f8d9c3a13127c5c07709ea22127c4c49f0cba13dc5f84f87949e183a7c2c5950cd2123c5c74f838de61d92754c57f1d513e061cc84848c7f0b1c10c826a87a3018c0f4857f1b950cae08983d118ce1fc44f2832b0c7e0cb20f9c43103e53c9e25585d9136128de51b8f269eff0f6c3c5846a9efb126426b4a5b8106296a7bdc5d909fa21aa7bcc1ed0afa1e4c4e64f778ef2177c3ae4f75862a359a7b9c2d11ee301fc1394f6f8b6a18a27b6c6ff06ea26a2554c6ff15510abe163828f055d3dae42985609ed326fc38f405f84aa033c5a9805e9ecf191442d4f658fbe202a6a8c65f1aa13d8e37b877b135129ee53d81ac967f104c59f81769ec31f543f74cdb8fea1fbc42989b109be130a05fc0bf19b53d7e0f486089e531b5c7944f5d875e1e8c2424f5b871207740bd4f5983ee06fa5f7c79117dd3d5e031857f09fa32ac6e54f5581921a9442d4f539dde21e24d3c6ff02a20dc44d38bb49ea31e5434f8bc50fb2228a7a7c7a50d913d3642580489e97031c2f38f38995f07f40688cae9e93027c26a4f478e36154c3914d379762088469b4d8b82ce362a7a2c65f1e870bac4504f418862070a79fc7b50b96189279ecd170c113cee1d882130b6a060a79cc7db0ac13cde386876c9e6b104c12682b296372c6c3904f338cda1312798c4fd05a2031403d4f2f84863cb633282729e57013c6b948ff85a623fa794c221065d3c9e0d784ed0355)))) (q (q (ReplayFast.packedGroup 6 0x39ba89cc367210d290611580a5023a290431c89b68663089c19851378dce0d1a89ac8a91299380e1b38e02a267083c0478188a2631784755512f8cc616241c384fd03da30ec43f88b912f214ac687512d8b421a04399512b8b4219ec39951298f720c542435127861e4496104848691570c544554d838b2e05f46c187f90a562b1288ac0812229393e307887d157e05ec0058e4e93171ba44c54abd8afe2af463351238f1e15fc08881df0772393c43e855f135d0d661af835908721c3a7f0c77d09f607a406282d91fc23a1a890c2cd0d6d3c7e45c88151e3d3f3e10d82db1f9d447e275860ea23b02642b2508b8cbe1a6427d80810b2a422a5dfc11900ea19ac1118bbea1f301bc17690f902f9446e1119062a23313ec0bb8e4f0fea13ac88bc8a91785445627a84c2a1cf13f487351138bd63272694c0790b1a34a24dcc22905ca26e2888c215061e121a887c9b31999443629a8814a2170bf415e51098fca039a883c0a5033905060a08350a20b01bc1729103814e2e92880c2d9018a03b268bc4fd0bc2030c68b41bd886e06f2540ca8104e536862c58119091a01dc27a8da0a1ff0bcc15150fd85da3ff287dc86310f527a64f4846692d325a44e24b9d8db616ec5ce50f9a1d61fd27d8c1eb09ea3ec287bc95f12f1322e0f3806f05da13fc0be8c8b0d6d3ace2ec8eb2a1eb0ddc5db50f389fe0b6434f80c501da2a245e148bd8b0a05241bb88bd176d2e0e04f850b170543c617982bca1d713fc4cb88a921d62bfa877c9f30e5d43b627d904ea1d713bc5e148c78b0617640f584f5118e183a874c36d1b85439e1c38aab187621fa872c50f20ad438e06189dea1c313d463950df8cbe3e9c27d8795209e22b2396c7090f3e1cb286ec78f0b121c8a86dc0a521b316f4557429593ca222c3e082950665435e3c7858921ab420453eca7d1dd9295e3c7858914ad22362dd868b11190a4e10d80751a5e2d543fa8b190526325a869c5910b761e146c150d18cd60bac69f50cf8cc61fd43fc8b1915423c7e78f871ea19b1234865c6611ed241d2864c55f02f1419e0ef9066a18f160c863496d843225b2863ccdb02f1430e37f8247218612a440689b109d61f5a149c29304e9431637e86632186270438f50c3848e198c13850c190122f2285bc66f1a1d3f6e11181e7216e19bc7ed49b5814a26d484f50bf83ce046427e858b18761fd469750bd95122bfa85dc65f023207ac2c58fa7191634ba83fc66720fd2c5e1748fa7048e2c5c4535037860a40da85cc957216930ee03882e7132e2c6485c8cc70c9630ea85cc07105ce265c58c8cc7002609aa0dec165037942de08c85911a5d39b62c4879313322a847368978a16b161c27a8deca1331e5484c4bad975a18426b1c4fb0b123bcc6b150b389ea36527d1cfa3101d370e25486990e0a197c6e150b18802069a857c0a502221fca856c85316b142ae4cb8b1913a6004c4e250a98cd21312853c49f097d42963c8865b14e53ec67d8817ca147123483a50a18cc213e403e4aab89fa2aaa84fc0a503c2274a3e1c66f044612742c0848f00f21f0a84ec1dd13112b560f38ad498f313e463c506f8dc20874418906f10c92e9e3468229174d41fe2c8879105c61a3436a907f1299426e53e894ca13313ec539509788d6211c4218a2b106239542958332a12b13dc24e80770b062fc44a98faea127160c7ce4fbb89ee3eea848c6fb1f4e423e53e8ee8974f124409186e1174d423634c858f09ee01dc845c49f17a9421e32f9086a113086c45388a512ce206c13a80090535421e34c84a9048e1c14572826ca10b0b8c538894ea10722e445490818d32196c35b507f94fa33427f5cfeb102a148c4cd84bea0fb0b84053806f03ce086c08c907c9acb02ac6b2507d93a61f8c3f287c1157e148c0be507b891a163483a50798ede1c8a83bc691111538763368e1d1e6541d624f8661098141ce2cf850f04223662838c2e103aa1182837c531165941b62958eec9a5b07ac08c848d09ea19846964e1580ea161470a506b881a1d72834ca4b16c90c7e27e831e9f1715fc2ec849d09ea3e2c03b860f0032231a7a4c67f1e91419e05585bf022226545d4505984360b6c5e7807520b22112831c49d09ea15ec8314b2196423f42832c95316b1418e03c8ff8a0c33f0431e8b54a0bf1ba43a2505d80ea044469f505b83ba01d40888c670fea416658c8fcea0af0844518862a8fe701bc3f9505583ba04446335053843e3f42828c7ad0e69413e2bf8b631456412a826ca2917692f8e33284a30b0601d40a4824717c609c2553c77f154d412e0f5860f0ab205ea799c58d09163cca0cdc19b0665412610e826c98f71e2463d504792b2130a822cc4505fa036a819c20f03112dfe5bf817c87a708841e99032a0870484370858709162e72820ca9914a940fe3678f46a07b28a4776503b951e3bb281cc313206f024408650358f421c241ce8732a0671b741994bbf8b162efa443c13d1e2d21de44388769cff1e1c73f4e69826e39a2818c12d012a00ca817c57b0a02183a816c3df0b761d0a68bcd170c1d40ae0478e329c47171c71150198f2a0bb430784ed01d92e561648b949477169c51d5007875a0c441464e7d85ba39f27fcc67116a22d627f5c66520313f3633a8ff89f6b12747da4f8580ee3e127cfc2ed1f993c363bb8f0c945b) (q (ReplayFast.packedGroup 6 0x162c1c48d531dda14b4654523d8ff205f291dc65f1f4d2dbe27e8b6ea47319847904a998bc218224bdc6630f2607ac73687f902fa25ec54c52378ede1b227ecc5df0d421bd47ec4d278b7a18222ffc0c1095a13fc34c858718c6480c44489570bfe349a73acf531ce948d62f080c70fb131860fe8c60a4671e3c840523195124202779c78f1de548be2c784f901da1f9455f895702fa14c46664b2184322c845964fb789ee3eda8d3c65f234d48b62f681651e2d48ae1288145232901060f38040a4530e7c4484fb78cba09241748fb69e5b0924796522782262e9203ec59900f947be2f691eea44b19941738972a3df0e348f74f619ec205e28d3c249234d47d635091f4a447094437e87d6a4430924641c6630d42320a699c1db1a65487e0ed8cab1a6529f632d8a7d0d6d389e3c58e26988f13fc3c882ed03ce311c8404d59a3d607746ac521d827e4652713c1dd1c4d486e17d825ea43313fc0328a80a42f076c020407d9ed201f290ac4f50cca12fc426869905d61f6459385ff12e52e7e0ef8b9ea42707f42425211807e010c2b051b5a36a15542ac8888a41f1bec2c0886f13362fa201fc6990cb613ec32b803f10b5455e8ab84eb09de3ce28abc4af0cae455c7a6520d8cee0ba435b520b8cba13dc34c84af115a228c4cd919d0aa6153c3eb803f09e1260e4c18f7ea41313dc35b8bd5115a153c2785207915a266c7904d7f8b1e01ac09f81cf1afe1fbc42681750a6235ea4b5c58d0cae1f5c45c884d12d5481629784baa407019c8b94ed787123b5a5a9c39b04a62d4a900c1e50b7a25e2724c2111c9147fe34c9172966f2ebc59b51818a4612fa6aac3892301344e2c586f50e4222ec5b18a2b1b2614b430549af8ca626ba54cc6631aa921464288a991a251f1e3e387e4a38b023c8e24c47988e22b28fec20711dd314e1b3891490a3161c54c8850808301b462987e501da010401f8bde98a701b44ab896718a547ee3d685d4950f1bf454351cb8132234a7dbd1cb0a462f7a70bc1df0b7a385a779cef31b053b5e2c88fb70fea1fe44298ed69f6f16440be8d550a623eda8c0c79303d6460276bcaa11dae13028fcc70b073245ea7b9c2431ee547de04082d31af6267479751f58dea1f5a8f9c7db107a0d428f8c20d090d47be21b8165040211f40e083e907ee064a8f6c7850e45342e3688d0aa07302b41059038a3d7077468f51e983be347a8f3c5cf034d47961628bdea39701b48e540e58cc60b440724d538b22354a8f1c24905ce09ca8f0c815102e2d8c5508d548d2f196c34b8acb19fd477e0eb80e6a3bb05640f78e9ca3b7129c332824915cd47663c68d4ea0830b141464d4d8f2616246a69040a3af057c65651d5872e22428e9c2510fa93fb64f28fec9cc31e7473051d1872e057c74e51cf841e023c75fc3a31d7d47361b5871ea39719dc2538fa91aa1472609583ab143d34360958d0ca38f16941cf815f030531460ea8c50a38b04ac55a51c38302009c0824fe782363f9a6bfc063027e35fa8e0c6b3151202fa8dfc3851aa136f66de8f2092c301b44b04c5783a6315a8dec3df11892eee1ee8bbaa3771b4c3a14a958266082454a51b994e21ae28dbc5e513c1378e6f18744a36b12ac024884b0aae1f7a564c6990b0a1bec1c487911c3e26a445c84df159146ce32d86fb0f222baa8d8c76f10312f7e0368bdea35f04b41d885b122650d5e1ab872ea35b1724477481d8faa228a136c81d04d9039607282729b9f0bdc6e751ab8fc2039a8d4c30f16a51a8e3518892946b05dc51a819c9c3f1bec70f51a785d609ca621c7090ecd176e3be85da894b129462151a58a021e2416f8bd49c1b0b4c7064c4b8f46312a4b0c2490cca25848d1c6651e41468643f8608952b02b454a519f8a0633328cec65d1e41272605689c8a337030417680eca333162c0f587e50fd62afc4cc817d232f14b472a51959ec23b9a8c9d11f17a946462c1806b028e12ac3fa87ef10a64074323864b136213b476f518f8af613d42ec84ab0c1e21fc43c8853231a130c32386451e4e00f442d518d8bb2183c43f84ab006e00d4435864d10b5462e0358dcaa31309243328270a30f07ac2c4879309f6196c6a68e6d1b061fe46ac4a8f83d61bec2be80690cc6372c5478ee8a30b1b342a551838df6198c4d4497b917614b44bd51819a9a360a8bfc139068545f636c821f219d440627f9100a2f705945035179893e42828bbc8a1048e45d63818ae4a2e72c9c2918bd4a15701d41c382e703ce34bc85587f4a2e31fac8b7c8af1299027e340809f051145b60ac81fb195945ae33f80a1051145a611480a70d1a33228b3c1db215d459610a8309090d458e1a3834307f21baa8b0c4f71b2943e60f390f897c32f8484e515f842e00ca8aec68b0f062532828c6e320a140ae108902aa2b70e1c3e151598d1626f28abc4ed0ac1455615e82bb087603528a9c37904e92b561738583070a2b528a8c0a501862752841d0830e41453e1768bd4a29b076c4fb514b87f60a928a4c11f1369451e1018127143d45163388c7c9a5316f469451438d1a08a459850bda102031485e4d138a56344a8a0c8ad14562a1489fc60f09da2bfa5e9c2e117a544f60ac81f71d3944ee0fc81591d3d3cf62de80a50bc2030c79e49dd818610744ee4fc38bb212742bd8fc2994f088c6534e6f8dce) (ReplayFast.packedGroup 6 0x20c47284f9247e0294483910f19ce086c1788900854f18b4492848d00f21634331849f0982255c453885310fe24cc926893f1ace24841c387932402492c7ca865111da239410b821b058a0a9c4804d678c5a249449984f51ace2264919893891331e9c96288990d85359e16292c51272144417582d311ca241c0678d66a58b1e9c362505d85be4172961c2eb22cd39e609a8e78a5830bb40f685069f3b19dc03c87890b7e4a144bc84e710fe214c7ce52bf86e62bda743c7731d0d4aa695484c4a57b19e41738c78a16304d42e4820b016242c2634c6f718d1453637f914ca57726fc60652b983ce13fc3ca8ab38bb201bc2bf8ab313a543a617490e8a0cf1e2483352b7822226240ba8263256d2f9e2ec857b17cd140e2ec857b0a05054e1758152a56f157c3eb505b870a416a95ac57b0bb213d45f3cbe71f354a5e2bd9296a20f13fc0ed89d30fc61fac4b288af0d6e1acc39e873b220d4ace0668e82a20f04440ed9106a29b0ddc0a490c696a32d447c4431f80de0c7a282c505014a4532958c5a904222ab2957c7090e5d4ab62e48a0c972b21141ef8b94a557021418283ef04ae0a0a954c8530fea4272556c12f075636e2281c503155a256a512c36f0292104c51252a7872604bc2d880831b913f3e1c280751f9d4a9621a842f064d4a8e09780830b620eac0c287310e6a056c63652a1874a04bc2d8820f1b714a7e09785b11b71490609785ab074e08446dc5165825e27fa32ac3870cc64902328c6610ca22b0c32a4b1b87ea4592328c6631586194458d4df5825e16ac1d18df49d53420445688a714563aa451483b902de1c825f9c45117e5393e2af8e4e9d4301d48a081e91d414a760fe810aa5371a6425486630b0201e427b920f164a098c6394be387ee11f22fec1490e0a01d42518be3102a2d8c4cd887102f617f45f4529984864a6289fc4fd227d4a663528ae69f433e84633506787ce419a94bc5d909ea183c4ac8be8a52b083c5bc9293825e296a948c3f7026a0d2270ac38b1c291d7e1fb832702b6081461c817f0a6e012c02781a3032a10dc3af8a06942319745088f88a51f3dac7cd528d979616dc92b810114794a2e06289de97cb179c5f250df870a437a8a0c1e92281289e51382b2a5132d8c633528389f231ca528c57d09fa0e2c5288eb28a0f164c03985070f1e19cc9419284a50f07fc2f686289a13146c0ae82111a2a3422942c4fb17aa1adc2728df2a507139c27789f7002a25ca0a9c1e900ea13ec32f849f0b2a422c4fb8011002a054a940c65504e132063318375048e1bf439088b91632214c6408270988f0e246234ed78cbe12b403684f723fd204627f80c100ca0bac40844a7894e01ac76b4f6f84223dba93fc60d0a42183a90ac06b0cba45ca551c58f0f2a07ac35b88ad133628ac55184ba9e8701b42c391a2986f0af415f843504b92e3e28081eb171d1f9e84f80a50fcd0d361a687d6977b162c2dd868f177a39523f6c5e112b5058e0b18c368d2b16e43a241538cbe13fc24f84bf133620547a1869905d6255c45386b30fca214c3fa8001242a1e240f480c302ea39f40a987ed0d2940660f69018a4fb05749024d71816a35c409d5205975e2a7a34dc2430d360aca434c37310d10fbe1a383ef069129f632d86990d6e22b44cd858d093e481453e4141882a05024d7c6990cb626ba93dc14504a21bf47a650bb870a42ea561c853133622e440a8ac2964b1a647c484f7164944fe0f6913ea4f3149458f5277823201bc2838d52a4eb0b2c0745273891a16344b752718eee1a5a937c15d148a35f2936c67317e140ee03991009aa716246a9817d0a5640ea85ec2d9217926be8408a81135e229a009c2eb018a004c6af514189f60bac8a086b6a4d704641c58d2e912f266c40a87d3003a225c13852699dde21e4745526780da09241678419168a3cb291cc0672471499612686a2a4c716448c950cd80ee43327f5c4f512b5099e24682669b4b16ec6d24f7183da39b27aec1fd087e3d7203fc4f9093e199403f824706da3fac7b851a190b646824cac5890b7a07944ca92009a9f1234296800b1a9d49860628f349b4701cc2468da297132e2438f525f870a07ac6d0525d819e0c04085525b968a2c5292cc84d0d4a1f62829c07105ce414a8ecc5bb23b1495e0c08187075604ea92ac1db014a2e92929c5e90fb149461b382709a3b031468e524d8cc2161c27a924c953316f454c4c218b723082926c5df117221fc92187792499493e11e826ea49b14ac30346a38dea1a8a8f1c065070e198c8f1524b83da140c428c3870cf22142924c7cd102a09aa73ec0a71cf9491e21a906d84b20b0a428c79310a135ae1838d6a99531e4c0f5859102fa32a43fc84df13322a84836860aa19f006c29790cea33f106c2344267a33e25bc42782670f8149161ff88eea4871bd43bc8718a33f12348cf4da58b121e146d2524184860b3c58d50bf870a42fa61bc1fd186d44be3c9912e81cb029c072523f933620544ab87e500e2031412182d104de004e00980e8a327198c855497b80ea25ea4cfc591023201dc4cf90a281cb090c0724d138cc60e2c2ef87791a25455e2c284af895e455a409c1eb0f2a165403584a109f619dc40982e9232542961be90a4a30f48d4451489d8712461a3f6c7ed11390ad615a80d6995332a42958d529953))) (q (ReplayFast.packedGroup 6 0x241c379893d018a1b443c187c701d1165e2c8806f014e18b424f90a109f2255c85587e5039e23c45f68907018a49d212ac06f117e18b448080a70742165c0f484fd04aa24e41888a5b125a146c869892f1a2e2acc47882cb1b6336c44834a5b8c5a029c037859703d2095449c84fd0232296c855910b1249095627e862d0f1e42f468b890711e2095417b843b0575442e316867f06220a2c36282570ede244c1bb8d52a157029c3168661093e49cc82bc9d5058a0b2c05e8c839682241a52dc0a70c5a02344929273058a0b2c673890692d325a474c8df50a3925a645f80890742001c4b4854d0a3a04bc641830f1a26083c52d8dc3a52a014c02c85110206147c05d86bb07ee449a641c54d0a3a1bec31684a9126623942be85d921a613f464189250cc226ba641c54d0a3a04bc5228e91031204f40e28f7a935f15f47cd884d10a626c443f813d1d5625ee0e2853c92d322fc04483a10c5a001c497851b144224b447680bb120224cc08f80ab0b1225a4187820f020632e454580cd124a13cc28888f1091a2e340e68d61127925a628d892d0c5a24cc2c485bd000e23940f1895b124a01cc33082a692b7146c24c8089148a12c44bf8f7d0cfe145a153c4fd091a127c4ad84ed13a901360008005054e18b47ff897b009a146c49d892f0cc61bec4d783870952320c47480750b0a005c47289cf0a162f944788acf058a4a64483830105e624e448087910436385200bc07505ce079c8558011002e25a44e94c838c5a01341538fff12f626bc28d892f1276169c097808b2122244c3898c8311ca084428589fd00b62de467784d90a7e1a1435e90569907091c25483870df6198c316807105ce4a646e18c8315ce2c544838939127e138427788150f4a1d9c542845101da075447850918116056c1c88e90935f18b4026893b0a3624bc37d8fff12f60a9c2d389211bea23a41c58075095226bc47289cf0a16424449c86851c1a1364483805d00ae442a4d7c51b0c5a24bc2c280750716442449c92c305d613fc47689af07ee1dbc3c18de91279442628d892f0b4e14243de8de71da20b148b388eca1230c546f3404d9ffe25ec153862d000e1264496893b0a3a292c66c88e5009a248461a88e90232498a61ac4b1011625fc7be85090d0901367ff80070c5a0a9c4bd84990a3a336447280710962292c49d892d206623a41c5859101ca24e434282eb09fe3df493889af009a012c49f8783186a17ac49e88f11d0a030c90f88ec81cb0e2c038862d0a121ef46f38c4505fe0c2c47889071202030c0e780e4a067022c0ae83a3042632b24bdc2a70c5a25ec28d893b125e198c37d89330afa12a42ec903312420e1c3c98bdd21ce424445c88bb11ca24e458c8a2b139e14346408907019e0c0492e82bd038a08f430784e10cad40ce31685d9095215f437d8663206623a41c5807521a62944390918311ca22ec0a1814916c623c4489900f019a07f41c6843711da0fdc23e9247058a3dda869c78f0f0a24e449e90cf8dd2268a819c5d9025e16bc04583a31a2636e40c288e5038a08140fc813d09fa01c447688f110c2029406191089e7b033494e4d13825e16bc1d1903292f70a9c3168007093224ec49589330a3216244978d1312420e1c89788e5139e3cbc4bd88e89e5f12c4522897f1efa364628686849a271624331862d1e7a3cbc47480751a2624e43c7869909f645044d78ef311ca0b1416981d3120e23c40678dd29a2701d43168d9111ca14344e783150d921e9c49f8d13038a074c085905f819a23c26c8c07502321624331862d09fa07a46a98d9321a61dbc867893d07f2268c6c887489e5f1464497808b074628844bf8cb911da13cc0e2820f1e5d3cf628c892f0b120d8c1c5837511d2244c522808b02ba28844bf8cb914c223b427981c51e5f07e447288f100e23cf2640c2cf04862c52153c001000a0a9c28d86890c5a24ec47c892f124a3204797892124961dbc3c3905ea49718b41c38fbb127201e42c086fb18e64a0c32a84f311ca241c18086c69e5f18b425180790df6198c6fa88e907163cbc3b7923312721e0c82fc93d0b8e417a919c62d15863e5616282ff1eef4a644834f2f8c5a4a6c639893909e61ef43614ddd8b8e1d126cdc50f0d85320628d862d125e24ec64083871266359e3c990e09903146c316892f1276248464088e9071624cc870878f0ef224e444c893e990318b4490851b125e128c03c893b0b021bec33183a31266176427a8be9109a255c4b189b1114e04f46b3870f127e1de435091f519023ddc11e8913081a0d82153c62d00022384344862d054e24b449d88f90a3a1644331838b00ea24944cf90a310a6266c45c88150ca224cc6cd8921257a07746858fcf11ca23b449e8901080a02c47ca82a5042e09d26cdc0750716198c3168d9b162a3cbc13a88a1047a241c10d891312020bc465b4d9b8c5a0b14561893905d60b4c67f88e5120e24fc0678ddc95871ef436246518b2201d485188530716267c316925f03d2074c926892111ca23c40b1893e854f1a2431688e9125a24ec47c851d0cc624940ae849f0b1a123403c84c110a6266c45c8815054e28c43288921070e342c49e8f95162a2b0c79782470ede1dec4838913127e17ac6cd4f9585d20b9c49c8d4511c9194603c849f098218b41d18213187236e40c388ed021e) (q (ReplayFast.packedGroup 6 0x197c3dd807101ba0e94316800707ea338c49e8d6105e2241c06280130d361034240820d11da0294883401389fe01c44148825150a259c0094d61890e0a8c10680b4974b146c496862d000e054c49280dd197623a408c8071096213f42c581e91a9e240410d80a705ba274c4db8ba50fd614a41b989991ebe244c2eb8d8a9a9f18b466589390cbe1a648a0876f0f1234b6671893c999719ec3dc830b0d8932ee258851b0932022c4bf903317db3df44c4c67b0a2d054e1d2851b125a18b403c8665093e12340a988e51a4623a408c858f0982213c4cd8815131224cc3dd82151636240410d87c1015623b41fb9129090e24e417e8d5f120d262624f866500f218b427a898912721a645f6890105be4694845893d0ede31e63728cba97db0fd4184829f0546085c051910e931301e41d2862d0f72099c480821b221e02ac47683f7041244a2133c3150d920fd476a80fd0545054e246849f0cca01e41d2854d0c5a13e425f884f10a648fc3fa890713120fdc53588e90232163c0a989330f762fb4106848111e210d4434891282a7163c08c862d09f21994246849f00f212fc91f890712ae1f940f4815318de39f449c826712020bfc05182a294d705741028d14931303742468079000e02d4476811f014a1f0410b821b12020bc41504885845a35aa0b1ca6b0c550136000800502c618b449d804d110a262447483890d2e146c49786fb0b0a267c48384a90d4a296c4998c73124a400449c865b0f220b5c70f8a3f159222c4489813d0ab2050c4b188f103fe033460e893f08361d72639c4a90b0a1bec1c480850c5a01dc7dd8be5127223c4549c50f06262b3a52dc62d0df61e4c8708925200224e432d84fb211e24124cfc2f914b51a5e1c480850c5a001c24c851d125a164402f893319b224943308077091a127c4cf90a317c207140e8885311da23c445c80cd1a162c8c49e89011a0624e43c882e32119017e2c88119071218b43c981eb1a5a249480084b11272196c27d8e6d0ff221240bb813d00be241c16b8bef14ca1a5c206841311e224fc48985f11e6d2626042862d074e262428d812f248224bc37d893309521e4c2ec857d1526249452290011d22062449c813d038a13ec4354a938bb212a437d866109ea26ba4c4c3a7010a18b400384990a3a24b4682815d228e23b449985bd03ca1e4c2c4897910fe214c4548969124a29144bf8ccb09623df4279893900be1964482890692d3198424f8fa4910b058c316893b009a25a447483891506146c497858515262494046888511ca079c4c48bf30ede1e4449c8bfd8a1219fc3614bf38c5a1bec39086590cb624e428486c70d860b1417d87a5120e24fc062841b0bca3f8a4c4c06f03ce22e445d899716c63f2c633898912020044476822d0802274c162829e910b161437d83890c5a239449984a903ce01bc3c984fd0bb2413c7bd8885117605240088ee912260c7c32c8257071e2ff2549c62d0a3624bc2c286fb0712198403b84a311ca31e49418be5058a0b543bd88f1120e2fcc49f4a83871218b4003851d125a04642c888e503ce01bc4cf8ca9124a24cc04684b1149628f47be85090cb224e43c88699191525a60b1862d127601341d380890b32146c097892f0df625a48488a451d22244c0c4813d00a605541b881c511ca23c425480c30bce10545e48805101620ec1a8864f049a1f7c48384ff16820bec49c49698c5a0e9c2cc851b125e04bc04489250cc216042518969146236d48b28189038a239447688f100e613e48a849698c5a249425186610df60224472893309f21e4c2ec89ae8b3302243168007093214740ae88e504aa32e44ad897f22da071410384f30a1223c44768939018602943c882ed246203aa12ac62d11ca24b449280730b1a123427c907512ae1f9412a8a31030e07140fd820711e2264c47642558c5a2494496858d091a2394039907512ae1f94429887f09f224cc289879303da4b04926913f1a9e358449c893f058a24f43cc86c882c718b449d8921009a25a43168007117e23a412a8085061e296c0b1821502de240449c8907059a2a4c2cc892514962e0c2858057019a2a3451e8cef0176146c54145998cb616645924a9387421dbc3c1911107f224f2541c53f1da229ae31187a90bf105be2878de482c722fc31681630a3624bc49985850df60c3c52d862d02de400425485d91202434c49c89070cb613ec1668ea894b7033c5a0416f8b0a1bec31689250cc2128c2ec84f521a62fc4639884d10a626c443f816f1d55058e04288bf0c5a147449681190b2224044998a5b124a400425889390cb61e3c34c84fb02c623c40e985e1152649fc489887f02ce29ac4549121120d058e18780850c5a03340b18e83168224fc489890706ee0b3434b4a5b8c5a24cc2c88119074201dc851848d109e214c6b4924d127a24fc1fc879d224e17443a44255917e18b400380b712022394053806f04aa24cc2cb851b125e16142548a5b1e4a24946fe89390cb61a6417290a109fe2a0c07750a18ede1e0c82bc93d07f237a2792c62d0cc213e482b89f694b7073c0ed88f111da04d42e48e9a8b2f01bc053862d000e147449681190b22165c492808d0962292c51e8f7d09e6142432c893905ca1f1c88289d306ee1fac48988af111e3c1449f47c78b22073c0ed88f111da17b45f68f251d0a) (ReplayFast.packedGroup 6 0x2a9c81d893f089a241a442c3a90cfa22123fdc62d11ca01cc495800111c2001c044815d0b4a481455c81c5021e049c47680b50ff6240411682a11ae20b143f3893c8ff7029403984f9091a0b847e583dd12de1f8c29087fa854f18b4492848d0002238465288bf1272240434c865d09ee0a9c691899f11d2241c03b858f059a35b4347893d0c4f1b9465e42a78c5a24e44728627014e0a9c4744bed8a3a02344f884b10d023df2313c62d11ca01bc49c82e5014e13fc34c89250a2a12342c7865d093e25bc59285051ada07140f4876f11da1a3c49986270b9624f2153c62d11ca0004470800702ba16949028a6b1d3232ec0e288ed126624942de865d00e6161c15347ed924a1fa64f886810e622b3414582570e29086e39a861f0a2d01fe33e87ec8027000400980048037160c4d984c0802701fc026862d1ffe1474373892f003627c40098c2111d201d41c287e911ca2e7c4998ceb0a1624e432f82e9185e23b4088905b03ba319c10d87f512022c6458a8c81047a2fb44834c2f85d2082c85885c91c4618ac480893d0ede0f7c3479089129d2e7e1c280750c5a437c49c867b0a1a1b1c361830d0f56240482c893c8fd30e1403a862d05ce079c8b388ed173e24cc67585c91272197c34c84ff0fd21adc3b7878b15112e7e0f3838500ea18b42ec84fd0afe30ec3fa887f209618243b7878d173d3086316804d21222f9c489893906da43a4174800d210d2fb606790f097cf19ec37383ab21221fb639a8c6d0e61004e316892f0dce001c49083a50026239495089cf0e52193c47488ed127232f449e87ed12662f2e3dd850b042a2c6c69d80bb0a7e041402b8cee8fdb18b42ec857f0fda419c48047ed8c5a0fd4184829f042e1fb42dc85bf174b1d2c49e47ed89f6077c2bf85d90d32197c0888075095218b418c86091632216c43e88791abe02f455f8907256e493c15e40138c5a0e94373800700e21fb44998df519d61eec47489390cbe1a641758013046e240494880a711da441c82b47ed80e218b41d286e7000e13f43f688e903d215fc6a7823712024a4405382dd11da2acc4e981110ede265c18c85b90b7e2a223f6c62d09fa17641d28007155a42440978dbb038a07e473788ed11e208dc05280c31996039c49c8f110fc1193e33d850d1881128e33d850d16850c662bf87f510fe321a00dc04d0dce3ffc3168007092e249403c866509461fb418c85a91cf223b400d88e90b060e1484e87f51632214c7e78f891e36240449c850399f6239200dc5a90946199403c862d155a4ac40e281fb11ca23c417384f90186179c84f897313c21f9400d864f1c590c66251866500f218b449984f50af62fa4429899b0fea205428188e5148e23a41c2909d1f9e320418c88ec948f13d437385b1155a04bc0e2854b0b722f9a281c4f500f21b9c17381ed15aa140c47485b90b6237123f6c62d124a128c7ff866500f2001c24b804d0dce24841d287ed0b5237d43dd8e7911d21cd42c186870ffe23b447280a503b613e478d89f713aa213442984ef0fea4ada3ffc31502dd1fb63168921074a2494251866500f2001c24b86e71266176427a857b17d2213c426885312ca1fd443f87ed11d21ffc52389390d321ca447681df256e4a5c5f38f9d0ede2e7e2dc8a898e8a24f2523c3a5062a1ee44d18267182624f448088ed01560f9c0888b9e8fff18b449289330af601e427a8be912ae1f94429887f0bb219944728513247e3acc0f48f5f120e1dbc73e85b912021d14178893d0d921e2449c47ed8dce16c49508aad025e152c47281c518411ca61fb9291046e0c240a9c0b1054501fe000807f000904e62ba8c2480ff001c28d8499009a18b47ff892d0272248403f88e502a624944f884b1139e33647be84d31266196433d84f312723e9c85d8795115a23a451583ab197207140fb927f0bc223c20a9c0070c5a01e4332849f091a054c4998d0911d2163c1c284c117c2266c47688151f9e320418cc901120e100405890fe82a7123433280790c5a497c27a858711d20eac0ae80830b4a2f2c0c388ed038a07dc2de87ed11e101fe28d892d0c5a01c4173807f124a27c40a98ceb1272197c34c84ff063223a40f3838520fa1fa448086b70ede1e2c696431989fe12c41d5815d197230bc103893f11da2d6c544909e82a712c406e80070a3612643168933217e23a40458bed12fd01fe17380710c5a199424f848d09f201fc25f8913247e0e4c3858167120e096462688f103aa030c9124139800e146c49684990c5a054c49289f109620c6447289cf1a4633647be84d311d224cc32c867b09e601d42c589390d321ca411b890104360b7c5d2813905fa241c6af8817115e1adc3c48c79127904e62c58119074a001c60988ed0272077c3ff8487148e07f449e88f10bc2419a3ffc5bd01560f141fc819d1aca24f43ff852f0d1e1e2474b4c1387ee44925d2c76f0f461ebc35b893f127a22b45158e888e53162c1d2862d07ea0c2414f82a3042e03f4058848708fa23b409c876f0e5216f40ef834512f24a9443f89071632357a18cc62d02a624941d280070a3603740388cbb11d22e944998ceb0f7624e432f869905d613fc00982371202086c0538c1307ee083434d8481063210ec21a88f11226073c95f4c13874a001c4768139220e304c49e469b87ee47c2009c2eb0d32))))) (q (q (q (ReplayFast.packedGroup 6 0x43c08c8527154223ac53a815d010609a2149c387058a0b3c48480cf19ce0af411e805904e2205440b87cd1542043c08c85271a1e23ac134ce631269098e4a18387126e19bc28e80070932088c17389c51fb6234440b88eb1ee224d45188c35124e163427c8c7e81c7004c49b892d12861b5433784910a3a088c000800501c61fb413182690022270c1498275160a205440b8aa10a0a23ac2c885350e4616e439d4505938600040028013126e0e8c04191470a0a23bc18488e08527000400280070a3a24b4009894301c61fb41318269002224dc36a866f092212641b1838b06ea23ac48a8083041e451c797889111de249c49a84f51a5109a600989370daa19bc248822305262c1413483150612250434689028527004c49b86d50922088c1b1838b06ea23ac48a815d0106083c8a3817f14c22244477810f0af2436449a426380260004002894301c61fb449b892d0daa19bc248851d058a098c0518011112e2844475859113860a8c48182c7052624240e28ce71465270e00983f71385289647088ee942300040028013126e0e8c04191470a0a270e47783f511c302ac481489780020014003851d125a004c4a180e30fda098c00880a3058a24dc36a866f092212641b1838b06ea23ac48a8083041e451c7978891138623bc493893509e634a2131c2c5002624dc337822304c609a23f6c51d000e1264030807500f223ac797892684d3004c49b86d5092209a428288eb0b2204645578cc9003a16e455087230e771dbc39d8749128914161d1815d0106083c2438cad1cbe1dbc49390b3126909a6009893709220fe41fb83f5128a23bc481811f0d223322131c66f0922088c1b1838b06ea09a413188eb122a0574041820f14c232b444b85791c3a249a071c013126e24b436a866f092214741118001000a239c03880e30a0a1fb413a8b05102a205c4cd8a85115e2a8446880a3014e029448188ef05460c2c1788941121213fc34590dd22023c147998945126a07144a3892714963b2a468c2230cde01c413a8815150a266c2488d3f13a6043c08c8527038a23ac70e815d10432ce449347ed802624dc111892d092219bc36a88e701c61414038851d000200141b1838b06ea23ac48a815d0fda028c05288ef1442081461c8127009e159c0cf8a0706b606523f6c013126e124400080050fda23bc08f801d0f8a1f4c3f289d3038a32e449387fb8b1a38723f6c001000a05740098937144230e4027808b0af2167c2b3917b124e24d447984f903ae0d02282c013126e0f141fc83f707ea25144778903014a2082071c013000e239c0388937125a124428e82230002001416282dd05d60b44481894112120fd467382a3014602d451088eb0716164408c8b55003a038c0f487d31e6624d46f38926858308fc92442a78f0e40fa026cc7d0a4e34fa009c04d00260ea4316800111c20a9c28d86e7125e12a416088e5010a267c48386a50a0a23a43fd89390fda248416b892b13c624944f886810e622f3439a86f31202234427984fb09be1364499805d00ae1eb43d08289127a24fc10b868f07be106c56d875d038a2364082881f01460a6a468c6f30c5a12a446889330bb207ac2bf860f10d621e40a4896312261c2449f841b17ad234616b862d0f5a1e8449e893f0d1e179420d8bd711a235e24f1c58312df1974592492b8ede1e543c589331bba24f23f6c62d009a004c1d48001054e146c49782c111ca2384254899f120e1a9428288e90ff624e404286e7117e32f41878901127a0b3434787ed09ee24aa3fdc00111c20214652867d0626400467e89210d8a0a2c49289330ede095c0f58f8b06de244a282c0850a3624bc37383a90b622ab49509241254e406c0e281f7124224cc489807f027a23c42ec84131272032c72e84fb1ec90b06316804d00260004153851b125e1b9c47083a90ff623a403782c112721a6427f896f12420bb40f38505124a02344f886810e621cd4379876f13c624040538fcb25721fac49988af20a21ad4347893c93c708b455d8da90512241c489823d144914160f3862d12720bb4037851b125e12a42c1865d21fa14143b787950f1623b4499893d0b921d124b7c62d058224e427f82a70a3624bc373800111c20ea445f8cbd120224f4172868f1256249404689f10d021cd45638acd0f76241c49f89330afe3f82495c6990b062842160c06f0c5a0a9c28d892f0dce000447083a9194a19f444289211202079c17080a71f961f943f58abf12ae2664160892513e233ac39a89330ede176427e857f0c1d0b06037862d0952160c27c8ccd13ee006432281750ab2050c0a489df11e2244c05e80c50582241a3fdc62d0002013400982a70a3624bc25486e711c20ea42d88aad0112071480d805302b6055403f88f11272030c2f3869909fe277c16282d919050a9e316800111c2001c495851d17da2494246849f054e24843fd899f120e1a944b788e900ee278c49c865d09ee0b5c8ff8aa3154e1dbc4998c41927e30be3838c218bd61d924f1c62d0cfa0c4c67e8fbd0d8a24cc27987ab03d6476449e496f8002238404283a9000e05749028d09228e07140fb893311da23c42c384f50b7a178406591a08ff718b424f892b091a000447083a911ca13e403987fb11d235ec0f38da312ae0dbc3f289131f961c2c0b389e31202221449c865d05da) (ReplayFast.packedGroup 6 0xb3c4738909019e339c02982bf057a103411e8259122a1bfc15888eb00ea052456c42b18026146c49886ff070e24dc3378223025e27f449a87930afa3ba455488b9029e2c64479827103ee01e441040e3858a004c49b89430cde014428d893100020014158835f11d60e2c03a858502de25041698909019e0afc15e9247081a10f411e891501c6251a0b7c9430b0a0004002893702de24d427489cf0a1a1b243b787b3128a1b3c7a388bb16c6383c79e88f289d3250c49b89270d12123c96286c51322251c3b78c6886bf24dc4a1866f0a3624c404183a31bea344c94a9293126a249c3448511027a056c2ec857d093a1b1448a876f1ed90ac61628013126e250c33780510a3624c40008005000e239c16e82eb05a2240c4a0890907ea0a8c67380b500a60ac44758de11bce24d419c8785219e251219cc1e909fa17642c2838b1c9e2942158c3a3040a14f2029c05300b20af211bc50b04222de44fe40e382921ddc5544051800200140098937000e126428e892d01c6014411b892305620d7c19c806100ea01e44758927075605742d28d09228e12c451e8cb90a1a4a340c2893511de13cc07e81f712820cfc2de88f3120617843468aee8673004c0008005000e126428e892d00a20d7c15889370922088c19c88eb070a09d440a899b07aa249c4f884b119b2273c51e850d126a2efc4a043d58b1e130426e8dec86bf147449b80070cb219c449389f10962273c7be4339800e24b424c8013126e088c0008005075605742d28d090106451c0c29257126a23bc2e8810f038a16f419c80a30156240c19f830d05e604044a0890912fe1e5434f89270b0e19ac942433f85460cfc1504339802624dc24887c90ffa36240ce8945078a30a2158c0070932147449680510002001400982c505d20b3c16d89411212240c67d80cf19ce24d415e805900ba096448a836d056201d403c88eb124e169413342b1802624dc248851d0446001c15888eb023207ac2c58b551a5e028c3fa8e3f10a6143419c42b1875616948a3925711de07140fb85bd11e6178413389270ce2161c7f542678a1a28f211bc0070932147449680e300a2004c49b8491044600040028d2311d601d411b82c70562028c4e1826712820d6c481868d06be24541b98b050d9a1b6c65e894486bf004c00384990a3a24b40288001126e001469188eb0562028c4e1835b1206099c4a082c700ea0e94248870b02ce3a3448482c10d3e249c4f884b119b2273c51e8a6909e608f4507435b86120a8a160c58f0581099e1d280130f720c541338c1314490b0627b869f1ada1a2c34689450582240a158c013126e0b1c08c8075074a12441118001000a1f243e287cd0ffa209440a8d3f04de0dcc11e89150e16059c55882b112110b1e33586711282193c49342b1874a0d6c5038361123623cc20684390196251c35382b1051e240c1fa830905820a8c4a280b111de17040e383d5033908de1d28007125a00040028013058a0a4c48480cf19ce0afc15e8435254a10ec11e805d122a23cc16380a31386040c1518209046e45fa163c373023201d449b84910446001c3e487cd0fea205443482710af2163c32c8f7d124d0a4e1d282d3058e250448187b904cd014600989370922088c000800511ce01c4149892305ce452447784e90146029c008890308020a8c152805106be196433586711282249c67582f513e212c46df84d7126a242427986c1011607b468e8ce311d646643c6894486bf004c49b849100e2088c173914911de00040028275102a2d8c4cd835f11d6079c697858b0b1e149449a8927160a33ac66e89410a0b1a2c4a2435f875605742d28d15024e0614103808b126a0ce685a892680a30004002801306c60e141b688eb122a05742d28d15024e1c2c55a8ed9040e013c028836106be15dc19c85f70ec2341a274c013126e1244038822305ce452447784e90a6a196433586711282249c67589f1096236fc26b893509e6022c0f68505136d14d60388013126e12441118d3f04ea046440a88eb150a057468a81c513a513a60098937092201c411182e7229223bc1c2836d11d624540ae8d15024e07141038ab513a624d404587e52172249a149c01311ce24dc2488223000e09a414980a3014e270c48182a306160bc44a089090cd613fc34f82c1128a1b6c345888b1ae90b063d78ce28527001c0098269074a239c03889370922088c000800509d20a4c32c866b0ce2250449387b913e244ac3628cbb0e160bfc475891512120464160429389d2001c009826911ce01c449b8491044634fc1498505823223aa274c3a5000200140098937000e13a433586711282249c3dc89f1225632ec38588eb06e62452274c007002609a41d288e700e224dc24882230002001414988eb02320dcc3e287cd122a1f9440a870b02ce274c13781cf047a281c47942938026239c49b84910002001400385a514d632ec4778927023e13e400e87c50fa61f9425f84e901d109a61d288e7058a0b74175890312820fd466587b91ac23732071c013126e24b424880070a3a12641118001000a250c33786d501c6248c1c3826311ce1fb413480a3052609d440a881713362a843fd892719b224d42c490b685270b1417482cf05b625044848903019e339c599810309e6143428781c5124e214449a4269870e0a4c13a8d3f102e)) (q (ReplayFast.packedGroup 6 0x32e4258916d0a12071410388e71286248c479894111de030c1768791014a3c0c8758947108a307c57e8914802311ec1498051074e004c49b849100020c640028baf02ba239c4a18927124613e42c680731f1a213c429895710fe1f9400881ef11de078484f80a51f960b543e089031b4e24220f7c12717ea287c47981c5040e24d43c991308023043c008811f143e23bc0e281ef01ce14d606188f288f7146c4964293800201440038293000a3a644ad429380260c6414988e700e6249a18cc937128619b44934293844609a400989370922014400080051d3224d44a18927132216f436a884f0b12218a134c11f044701440098baf144223ba071c1df0b7a34d2028c01311f600040028013126e088c028851b01c61b9c49882690526248c18c86590c5e19ac3388941124e4a8c2868ceb11d61b1c361893500ea0e14162830d0ede1eac0f58903128a0f7c5e7898f108e0044944431984d2004c28d89310dce24dc111831908f623ac03a838504ea205440b8b1916c6266c45788450992249c4f88535126a142c67589410bee415447745f7841642c457d8903128a1a343c589bc8a6b00044e78b63002600140f5857f1c1e05ec84e88f3029223bc0f88915072614d44a0879521d914d633d850d0e5a1cd492e89470ede467c48444c9891e12742c184c088f7004c28d8931126e088c00080050b620eac95892a7253e24d448a81c503ee17641b688f320c6249c5f389410f2a13ec51c89ef108a13bc88b431984d2004c28d8931126e088c0008005058a0ba416782db1282242448180cf19ce014c67d82bd056224d411e825911d607ac2bf891500ea0e140a48b6c8527014407182690026146c49886e7126e088c0008005000e0e9465e92a1058e1ca44a288eb11de01d40888293063e006c49389f10c9e273c4a0868b06322f2c49a43198f12077c2df84fb0d7222a418c401b891e127400d431f8026028c4e180ab06b6240a149c2c50526242406782bf057a10d421d823d122a23cc1b981c71c62319a134c0130a3624c40008005126e001c473807104d2132449185350cd619c44a0892719d627c449a8be703da23ac1c2916711de0c7c3b7878d08f6251218fc4fd0bb20c7c0088abc8a6b01c4009851b126224dc11185350bee23ac0f3838504ea20545b18a851fba319a2fbc51b12620eac94f909101163a440e2891502aa0db447982750186179c86088148a6b01c4009851b12621b9c49b8007092e249c247849d09f2302456a895711d61f942d8812f148e427c2a591ad126913263738013126e0e94264866b0ce2250449389f10e75132600989370a6a23ac3738cbd128a0e94003826911ce146c49885f713e21cec4a0875f09fe1a2c49a87bb13b21cd43ab891506e6459c4778e7909923b423abc6f30e12251c2f2869d0ee21acc45189630eba1d5c206873712360fa419083be8ebf15fc3c48ea08e771ee433d87348bef004c3738cbd128a001c13488e700e2146c4988937092e249c247858309f2271c429895710fe1f9445385f7126a16a473c88ef014a076c4e945f780f607a47438f3118f602f44a389092052250229ac0130dce32f44a283a5000e09a447380710a36000400289370b6204bc6fa8dbb253e24d447785d3038a13f4052854b13a6125c3f58be7115e25043358c7a84d3239c13482e7124511ee2e684050e990ac62d883ab1bdd038e028851b002624dc1118931128619bc07182b112460e1c23d88eb00ea161413a8815102e2d8c550909d054e23bc283c945080a17341d1447b8002004c49b851b1262250c8ad892708f6239c4e783870cde00140979091122a1bfc283853511722c644548b15047e242418082f31282240c3c8868d137914d62d789430a3624c449b82a71dd2251449a850b042227f44bb805b17b5141e28d89310dfe00044e78387000a08dc49a8ee911722c6458a823d047e2424274c0cf057911ee1c38013126e19bc28d8931044601c44e28815102e28ac5428aa11556427c153893511de25142e4840507471ba43a542b181c6004c49b89430cde014428d893104460ac41d188eb071601d413a8817115e11ec4a2915d12820c540b7447b802624dc337851b1262088c37483f90e8e1dbc3ce8e150dee251a1d1c0130a3624c40008005126e020c1d18d132526249c0ad87c306ea2452158c0e3002624dc4a1866f00a2146c498822311ce01c415888eb071616148b387c304ea23bc493881707ee22bc1af89350b4e08342e48471161a2502238c4ff1e0a45744a389450f521ba43a3435f80e209d440a8b6309fa07a457b80111a5d0ac600988e700e224dc4a1866f0a3624c41118001000a04bc1d18df5126a15f4158835f0e2624541ba87c304ea249c40b85af154236e45db847b08e21de43b3894686bf004c00080051bea24d427e89430a3624c42be83a3025e01c449b866f044642440ad8927091e271c4cd881504de08f41ac83210ebe23bc05281e306810ac600988e7000200146fa893509fa0e8c0978071126e250c337851b1262088c158891506ea1f0c13a8927102a16bc0458a851b7206140e280531a3a2422158c013000200146fa89350746239c4a1851b126242440ad89271bc22504283878f038a3a5429e8ce71211038e0098937128619bc028851b1262088c0008005058a038c491838705ce) (q (ReplayFast.packedGroup 6 0x44a1801111d6049c28d89310b0a014445f890311c600244cf8909126e12cc493866d00ee1324429895710fe22e445381a312821ffc49a85d909ea04bc3048eab0b721e144c5894483471a341668e34825f161418783a1010a077c0e988ef11e6304c066876f1d0643d448a4127802624dc0008051117e240c11488e30012267c4848943000e147424c892d09221b54093900119b2250449a86670d1a0b343c784fb1661049e009801111d624b408c89430b2224dc36a849100a222fc48182290742002418c892700ee3874427899b0f82222c69e89c3063e1a444a088ef128a08244554011802624dc0008051117e240c11483a10012238c0428943000e083c008851d125a05741348d05228e088c93784910daa061c49a80bb0b7a0c642bc8a8b10be144464b8b8d043504462e6874a81d704bc1d3822d060a4aac141853b18d502de10a830f07422e0c28585a7159e2a3402b84d30176151429f854707ee068c1a2847d077a0652008c30f0742083c92092931a26370a004c00100a2004c49b8011001223ac00288e70a3a01bc07586e7075224c405b892303ce044449389f10d02306c39a876f024e240c05382e11f961fac45781ef09fa13fc49a8ceb128107be3b781e7156624d467587a112823c044a34127845a2214143894121e62422088c1e700de004c49b848f093a160c27c8127097a240c4ab80ef8fca3f2a05bc0130dce239c0378051126e001c65288bf197a250405b8903128a13fc34682e5022208a405380ef0fc61fac40d899905020a6c1f388ef026a274449a857f0f123aca075c01311ce01bc000800500a224dc498894301d6249c60d81ef1246079c1f7890306820e3c48a88bd0ede1e444a0867f19bd0fbe0f383890b0a01bc1708fcb215e1f943f588ef157e28a44cc8f091556157c0a18935176a23cc2d385c90ede1dec50689468683079c1c4806f00a2004c49b822d1576242416a90af11de04d42008349053e1ba4183894512821e1c87941ef8002014400980eb124e306c473806f000a24dc00383a1117e02dc4818229014e04440f789d30fc61fac40d88af13320a041f7893509fa0d021f7cdfd1282199c23843418b0a17641dc8eb312820cfe3b783110cfe1b12140c3c507f20a6c10dc691128907be17282cb1282242433f8ac68223076c4778135003b0fdc00e40eb8b0a004c473806f126e123c24e866d09f21324427885312ae21fc45c87e501d6248c1c481e71fe62aac95482a71f96250449a88ef128a240c20087b11bd103ae00988e709f224dc247806f000200140288007117e02dc4818229014e1f04087811111de0fdc00e89f701ce0b1416580bd1682242200ec1c503d2069c2e48934801300440008051074e001428e8baf00121b9c2d8929f2036016c0ad807f003a1a0410d84d8803b01441d386e70b6200040028baf2036056c03f8155253e071400988e7126e001c24b8931124e23cc4a0848f093a01cc27c80c30cd2291c4b9893505da37d449140098026000447380110a3a04bc0288baf000a0e9c00e8a4521223a446dc871302aa01640e289311286245447980c30bce07bc00480eb12460dc420a8bc9101627d44cc883f155624d46da88ef0502240c1ee907085030e9c1168abb22d624245f7894081d7055447985e7018604f445f8df5120624d42be84fd050203ac3f087eb13ea26640d98e710c1e10344a3876f0ecd0a0616282cb00a624220f7c013126200040028051074e2ebc748815511e6179c0619091122a04bc6dc81c500b2016c0f789231792201c4cb8fcb120608b41f782930506151427982808527039c57f80a3058a0a820f7c01311e624c4000800500a222fc6fa8903126a17d4053857d1a2e1dbc3bc80a18eca251a00ec01d000201445d78005074e004c49b89311286249c491848f0b021274039866d09f21304429895710fe1f94555893522ca36d447988ef03aa264a00ec12f000201445d78005074e004c49b88bf1bea144c49888e71286249c4818935091e1604039866d09f2029c2ec899110a621fc00e8fc306820ee43b782c50d92250200ec1c503ae05fc0aa88f2802300040288013126e001c28d847b0922004400e88eb000a04645f6892711ce01cc2c784f90142248c0f38127120608a44dd412780e601440098937045a22144a0866905da3e3456f895711de1f942008c0501460a92050c01311ce249c27c807300a23294050851503d2073c49a88f30b3a1eec622401d8022004c49b847b09220144475811911ce250c03786d50b220074491838903ce05f43fa87f9132e214c7e587fb1206249c11681270c6a199c3e489410146365a093caa1071216447b88cd10e4624d44a0876f0cfe142418386ca803b164400989370daa01bc003851b0232000400284910932014445f89030452029c00e87d313321fec49384b11836049c32c866709aa135c4a084f30b360c4496289351ce6251a093c0a7045245a466489410d220c4433f86c50f662512008c013126e11ec248851b0002014400380110b4a00145d7815d24fa2fb455c81c511ce249c087812700e613e447780b5014a028449181ef0fce26dc4a28217045235c448141ef858a0b8419f8902814301440098937194a22fc4a089b91205004602883a708f6146c00380010932004c49b829300220284002895b12fe) (ReplayFast.packedGroup 6 0x2b3c3648b790f4a27f42fc85430c45147e1898089076619f42d8851f1fd201fe03f80590a922ae24ddc3db237526e64a98fd2936f0dac53c453f8a8614fc58049af8b9246123f4c2e70fd126560f587931f41264e7ba8b7900ae2ce42a384d293231b4c8f6498f879e09b24c0c57f02921ca2301c2051b650a761ff85cd0c0502ee1878085042a16ac1d68a051b6a171402c81030ebe0a0c05d8683053a382a0b1c30f010a08542d3850b17062b3c02b84d30a7e058a38ac6870b6913a611e84e88b5b0ebc0428519125a15342d686810ebe017412b8ced0a8a2b3438a8730918f1e3c463497b843e01e47014959841e14f24aac1551d692386041820f02b60e5c29e412f843e04ba44bc9b3112d23461c08692918f15f403781e9022e0e0c40c923c917b01c4115811706fe434244bc073181922162a3805b157121de34084d890a3187c39a482181120ecc2d8868119da13642a285470e6a187c6dc47e9843e0de43f447fd843e1fa60388af68fcf0524382841314451f4e12b839d0ebd1f360a48b3e8f931b8c3d68ddc8f8b04a410181888ec31e2c5a7474d843e1d323afc2891f2e0a2a3abc1eb06f63e4a3a6c2e922a51ca603b811712aa3032349c22b0d251c462d38211162114e629c89808d97056c1da46b9948a021c2858b4309b2151c02d89fc8d271b5c42b8f468c0b01d41c58274845308a416d91448c071ebc3a6460186c60a2a2fbc437087e1c422e2c04b1c0d154618386c6874719bc27b83a28a0f256493f44d5817a3d42238c5e11f0d100e53d817687c31be45a34119871604641f086030c0a29521f0c38b00ea04649358d350ff2180456243bd9ad221ec4bc43a38daa13146ca8c7d109e1aac445434582ba397a1a0c6d521b90c7e16f91428583083c65c429b8ef6107423342878b1e42a2140c68d1ad909a6262899b1a7908b63c48e7684470e94585421b840e345209ac3a50f7244aa097c2eb18f9047e42f8d0b0b8a21dc349411189f231f2077c0c323bd03ae05288e4816f01dc4d98f8c80a3029c08c806f03ce1f1407740138f262652008c4f900e62e8a004c051002624dc000800900220ea44718085133e242405b8923023e146c3738931025e23ac075892713e21a0480087310e6a2f344a086f30ede240c16b869f04521a340888135178613cc26f84e309f624d43d0894708361d7446c88db103e202414d8ee50146389447941358026000405b8923023e0044373800900a2238c04280eb124e1a045e68903022240044a089370d1a08a44cf890905ae0ea44f887350ede04bc47588a51152206c42283c912360a6c05588ef026a0fc41a28321122a0dbc0f7c41308c504461e283dd07be23bc088894481d7004c000893700a2002400888e3133e242405b8923023e04bc475851b1262123c24e807703de250416b869f09ee19a40758b270d1a1a2c3b7890319c625120f7c49d0cfa33f418986c5126a1dbc463412f8a3624c437380850752285480d92410b624a9c0fb813d126a245403f88f30bb2104c4a080cb09f61e547a885511001047e0098001016e248c02888e30012267c4848011126e001c28e892d17da1244493811f11d604642c78077024e250416b869f09ee19a46b6868d0d16240c4a2822d197d049e33e8cfd06263ef4362893509e61dbc3d581eb173a251208fc085075234240ae91470b4a49f449a85d1030a23bc0e281f70b0e13d408785bd11e610642f080cb0c1221f443c885d13ea1b3436d81b1128a06343a583f3123502de009800100a2238c004899f1212021400883a9126e329445f830f1282240c34f868d059a02dc28d86e7254224c447580eb0fd2249a075c48f00ee160c27b86691ad902de009800100a2238c004899f121200446528941117e240c1668937000e14744968bed1a46124449388eb00ee19a41604011801200040288013126e238c4a1899f1212004449180b70a3624c407588eb0712047c49390011282199c3c882d7024e24d428585a7025e07bc481868d210a0f141ee83df11de25142e483a283df199c28d89310b0a08b4182829f2162100c47789450d9e0f82097c7910cce146c4988585071207140ee81d111de23cc85885c91206188c34685ef129e251c45386f72099049e3c885d903d613ec4fc83b8823f004c28d89310b0a0e2449b848f093a19b403b8be1098223bc42988b9054e141a075c013000202dc28d89310022248c02888e30012267c4848085128624dc1d380eb2482240c49a82c90f2615f408f8927212240047488915128205541b884fb145a23ca08fc51b126215f42ec800111c6127433684f517e226bc42986ff10fe2454755815b12f502de00980010022248c02888e30012267c4848943126e001c28e8499125a1b5405b88eb0b22047c8008cd9128224d4333879119a213ec787411f928624b42c88389126e1b542488319124e01dc70e88531172334453a8d0b128224d46818944816f004c49b8001128624b436a84910a3a0044491800900a2238c04283a71a0a451c49a88ef0f26162408f85bd21f64802008c013000201444718009133e24240428943126e001c1d088bf061e240c00888eb024e146c4988585025e400405b8941126a199c34682cd0d3e1e3c2ec84fb0d6622b44538a2b1452183c87a81c503be074c48a88ef11e610dc5f1412f8026)))) (q (q (ReplayFast.packedGroup 6 0x17d423b876896f3153428e8001000a18b4552893b11c20dac48947e3800200142a6851d003602241d68955023a1aa4194800701762a9449b88f311ce08ac27f80a50392030c07387e30f821224247892719a601746764aa58c5a2f8a05dc5ad01760eb404485ad061e083c4ac851116f1061e00d83ad00020014044811d0a9a14743548329000e2fd44a189370dae199c115819b1976084c5188187027a01640aa8cc911e6239c2f380c309fe02940e480e70fc21f8c3f289f513ca28a40d98333154a3d1a0cdc4fb0bb21e3c2be8723117622cc51589e50772066c3034bf5875a000400280890a9a147435480070c5a12a449d865b0df60f9465d82131462061c02c815519922f8e47888e501d62f8a1f2c4fb0bb21e3c2be89a90e4204f45fa88ba8037047400080050652001c1f28363192e32fc475893706d208ac48a825719a6249c24786690036298405180a50156266c47389030d5a0c3c15183fd1289334e04686811b5532fe1f28c9706c6000400283290c5a1a6425488e906d2244c65f8cbb0f762af447280eb09fe2f8c0ed88f1040210dc5b884850e120b1417b893f120e17949454cbf8002001412b84a90c5a15fc0ef8cbf11ca03ac5f188f116e21c2449f8fe1120e0bdc56b4cbf8002001412b80070b5a0214536875f124a08ec32c92b50b7216fc634893c992f14043168943070623aa280c8e9070624ea1f2c11d0a9a147400080050652001c64b83af0a0232ec3e48cbf11d624dc4a2822b07ca1b741998833106a214c5b18c6703b6239c2d689270cd2132265fc11d192e0ebc2808cbb0002001431688e9197e2af62a6851d0f9218b449e84a90f760ebc00080050652001c2d6830f042a267c4928485120e13dc32e8583081a42542618913109a10e44b1893f0e0217943b88bd68a03153428e84fb0bb2334c31688eb03be140455e89270ede1e244f88681200a2512669c8e90afe403c0ef87f9157a26643b787890c1224f42dc8cbd8dc61d1264bc11d0a9a147400080050d520ca40038c97197632f4316894311d61b5c3338b8b122a0e5412b8cc911ce459c666c2c505b232dc4844cc982c60214341875e997b23a449b893b0cb632f465fc8e501d6459c5f182c505b236c44784cbd926e1bec2a68163010a12cc4928fb5229a23c49598912997724d43168932995323b431688ee992f176427d8c970c5a250c47586672245325e2ec84fb11d224dc49d865b2245321e27b848d0cee31f25e3c699178d27ee1ec81e113f6427a33ac37d0f2219d4726874c99071a0c02c8daa98ff1e3c0f48ef324ee199c49b4c799c2e257c56f47618d161d82365c6cb030131b67ea8f9098d71e8c4e94c6987fa1ebc3a44bef86f62fba630c4fb15952f9e37d8be69873160460686ff1ed130a608e89b4971f426c7a345958b2a2e3a60dc6690d161b74356888b1336229471b84be95971e3c56590dc982f1b5c6684c0587ae27ec7e54bf5945614f40e283b892df15ec3ca896e97df13ec2ec879517dd2f6e12b8bda97df07ac55e4bed849a10945ec4bdb909a15645ed4be789f615f43c7865b21052f8e27f85e70186072478891aa81bf13fc633817901be15647884b8b8706161437f8b8b1f5d1aae11586d70d55219e0f48abc8d5b1a2c36e88668d57123c333855b11161aac35692bb1e8d2f864f28cd296a3197c10f83810b022d42572c705048e2b947014bdb9e2236344d84bcb893a424a00ac2eb002a087c13a8815102e2a1445780e909de1aca53cc815102e2d8c5508a78979316547d8488d8db622325dfc07121a127762f489dc954f15fc82548d18cba2a9a18fc66b063d0f5633788d0810302041ea46b98a361ae25dac00317d9129e33084a694fb13dc53e4a8786e22a1a5d7c38919512e8e3c18d62973b0e048be451f89f6435a280c5011f0908de28d851e813b027411b428789160a1a264c07709912e3616a926096430b6c5904b6d822a35625a7c65b1c3d2cfe03691da967313fc8cd44a58af6129259ac59522292cce24590b4951f0e245474b3189ea3f0a593c00322392c961ba90c4962b0e247ed4a3b8cde34da4e5c51b147515a62d185688137146c04d49bb83ae272a4b4c787137514e604685388b27164c4b443418cce0d02077c4fd01dd068e33481a292f719944bd47fb89161fea0a0c36f02812c2e3328f72960f01b47964b0180da468a57fc5891d4d2b7e2c591e895bb01a48df4ad98cce457256ac06d23112b3628490688bc7178c733434581060d12563c43b18c12b1610991d49577143c81c4ab3812a3432558c0af206d2abe2868f48955b000c8134aa98df210a459a43a38b1a0e8a551c5bd1fd5215e3338856951b162c1af48578d16215c52f4a7b9f461d32071c58b01c5294627f81ed14a129e61bf85851c0929ae3358b0692a325447e94a69841e0ec46dc4a6189ee3032528c7951f85291e3c88ece8abb160c2ae4a3986f6368a516c77b1b2928961eb8ba6944741943ab4a21999a214c4cd8f1e94231994407884f250128362d88f5493f31ec42e390e493a70e7c95749d1873e37c24e7c37d15ba305c2a7903d1085271e28c892d148a19fc2a683b300fe0c1c11d916b00b2017455c85471b8101fe1d98fe900fe0a2a2d5c5ab01120ecc33e87b719c21cd411d85490512016455c49c38b560224189850f0422) (q (ReplayFast.packedGroup 6 0x6c2a6851d00020014316829112421f8c1be8365011204a449d89130b623722148c62d00ae0d8c00d854d0a3a000400286a90652001c14b88e90a020da4154891311ca095c66989250a2a160c7c4885312ae21fc1488cbb13e63b4a148c7e509fe12a434c862d0bb207a42ed8859220224fc05e8dcf120d015e00d854d0a3a000400286a90652001c02b829111d602240948297124602744a185b107662ae457a8db50f8a36e40ad88f3126a239c0e289150bce030c3ca82ed13dd027649b854d0a3a000400286d70cce1e447a388b9013a239c1768fc921d632ec0ea89ff11e5027649b86670f223d1c45c88a90a9a14744cf890905ae2f145c784f709f61a344938cbb12060c1404e429781120eb46dd82050c0614f42d78c828523015c49b822b0036065c2a6851d0a32000400281170522250c14b892317de32ec3e489450f160f6c34586dd06663f044198837106207140e881e7103e233c42188f311ce1d0c39f80cd010a267c2e18b23121221d448182d711060f24231841b0e710a5e02b82911286045c00d854d0a3a000400286a90652001c1d7822511ce2af427f854d0a3a1764433876f0f1229c44a24225926e00040028329000e16b41128927122a19a484a4291822e015c49b822b0036000400286d70cce16145c589150522248c5f7879119a232ec87c88b9117622cc473885316c6279404284c91b5e0ccc49381d107ae142c4798903060a2b3a148c001000a095c49b86670dae153428e8329000e089447384ff118e32ec2e48ccd1c0225143c1868b171d089612b830f010a29b411d80df87f6054a02bc01b0a9a147400080050c5a1a6425480df1242015c4748089025207d449d85b107662bd46da87c51b7223c449988e5038a179c27d82ed169107d62a6851d02520004002808909521a64316865b0df63eec4928a4515ea23c42f381f511ca13fc17681d521c507d6316808915ea23c4101899f162206044838913027a2fb202bc62d01be24842a6851d022e2fbc65d81f512761f2449e805711ca3f4c17681e71305015e316854d0a3a045c5f78cbb0f9224f43c589f3003617240008005010a267c105890705ae278c49286810a16136c29c86230c56122402b85d70f422c8c082893f1202028c380841b044a1f0446a8bd683eb153428e801b022e18b406f892117de32ec2e484a90d320004002865b0df63eec3c8858517ca2494645872111e2169c04688e5117222cc51480cd03ea267c285881f13ca210c5918e250c46240447e80a30bde08941eb8297052224fa06fc4a90c5a006c2a6851d0002001406f88e901120eb46dd8db5127624cc32d86fb07c9037e316801b0a9a147400080050d520ca4003811701be24ec1d782a911ca2a6c55eccbb13e61eec76985150d02334c39a805d0a8a33b254dc4ff0bb2219c3b78789127a29c63718a5b8b9a1d12154c62d0036000400286a90652001c2d6808504122af44928511126613dc2c18f891702176442680bd1e21037e08b862d0036153428e865b0552239427f88c71976172406f876f0f0637fc49e40df89fe161437d865b0e4222e445d88b111522d8c06f90808553161437d865b095218b42a6851d00020014042899f120e061c65d81630966249427b914d24da431c5ed8912830f1bec32d84a90d3213ec2ec878f17ce224c39082a91e2222c200dc54d0a3a000400283291952006c0c3808914b60d8c538893712460df41b28943122a16c40ad825716262ae40e285490a862a6c47384ff05da29043b7878b16f31d144a24a9b926e001c50d875f126a1a043ca8b31124d29c652d8363000200140c38089003632a42a6851d0d520ca4316892106fa0d9449d89130b62056c12b8b13157207142a38549125625bc55288e503f60bb47fe8517124a1a0426d496f8c5a00040028089000e267c50d875f120e24cc34082d712de249252dc187003632a4000800514b624dc491822b07b220bc4a1815511ce0bb4614909f0c7a31b20aac54d0a3a16c449b8089133e24245388cbb0f92084450d8945162604f40aa878b122a23cc20985e70396032c54d4a718d3e0b5c27d879503ca29c45e1482f84561b5c33387911f2220bc7a34a5b800200140c38089003632a42a6851d065218b449083d914b624ec2d88b09154a23940aa82ed157227ec2a4892a96130ecc2a6851d0b6212a434c862d00020014044899f120e0b5c5bc8cbb0f92084450d893d162604f40aa878b122623c4382824d03962c225bcc001000a267c48382d70112153428e800709f61e540f28a7308d61964423875f1c56016447881f70a79296e654801b0c5a24841ec81870f221c4447282ed13f51c463168fbb124a1e4437d865b09521a642a6851d000200144cf890705ae296c65d87111226104c1268f98830f006c0c387e30c5a23ac1bd89228fc724841bd88e8830f006c654811d0a9a14740008005030e1f8c316822b11d6248c0ee8bef07b23f0465d86dd15231f244a247e38a9a147449088e917de077465d8c670f922afc49e88431efe0bb416b88e5133e241a0c3c187128623ac49b89230dae077411583d91f81061e316892111d224ec3c88585213a196c37d8a90803732a42a6851d00020014194801b01120eb44aa81910fc6061c5bc894306d624540ad82571a220d6429e870f06aa0c941098be38782) (ReplayFast.packedGroup 6 0x18b4497847b0246000400280071a4623a4042859d0f760aa47ff821f0cbe02ac160892509ee12348fb858f120e015c14842c18a36021c28584b1147902ae10f86cd0a5e1b7c49e874707fe0ff4654890101564172154c01b010a1eec00a862d125e167400080051a4623a423d81230a361a641948bb5075e267c4929111120e13dc246865d1af6127c2c783c5109e213442989e50fea05e409e829d1a221cbc48986cd049a0d34196429d8c5a1bcc38587d702cf093448940858c5a00040028015125e006c69188e908f6048c28d86a9126613ec2c580851ffe087c32f80df0522059c38580570732241c1698b2f178e0c6c3be835d087224fa148c62d06520c8c4898e03102a203c5b189e510d20cbc19988f1063a0f1448c8431077d037e36686df198a24f2042c62d126600040028bb5010a24942888da1038a074c82f8b8080370054316892f08f61aa449d86d900363ffc342821f044a2c9406f891311ca13fc17592710a3e24fc4478cba844b11ec49d80070a36126400080050af216342c88589124a23a461a8cba81bf11ec28d862d000200140038b251226015c48382d3190e147c4928cbb010e292c2588f7c80370054316892f08f624ec32d86d90002001419480070036037c4748e9912b624cc49290dd137e41ea06fc62d11ca13fc00a892f08f61b64091851b000200142c88c7f1976165c480830301be0fec151829f0146089437e82778dea244c447893e844b11ec2c884ff0cb6146c31680070e3e433445d892516c6023452584b102fa3df43e381cf04ee0b644788ad7120d037e0038ca9016a076c15082a3042e0f145bf401b8c5a000400286a9003623a41d68e990582083c288868300a9006e3168001000a267c4838085061e11ec49d865b000e146c24c86990d52006c65d82251226059c12b83950ebe390434185670ae2037a112c5910c5a1bf412690cd1dba249424d8a4b01bf142c269401b8c5a13ec28f8c79059a23b406f8900802b000400286a90a9a147400d822511f600541c0837906fe0d9c4a1892311d624542d8815b052232ec5318f3b0116152438a42918036089447d854d0a3a00541bf88eb06f2248c000800506ce245447088e705d613fc1c089431b7632a42d8893703c629043be8789128e25143718c6a802b006c11288fb126e19ac115854d0a3a005449182e90e9a205c4578aa1148e250c11f89450f921b8c49a84fb0f2a3c044de89470c6e1e5c53d87450b9a23ba11fc66b0f16456200ac01b044a23ec49b866b0456153428e8001000a08fc47384ff05d609d440789e5002a251414888eb053a250c6dd87c9195224d405281e31bbd0a7627f822b0a9a147436b8fcd0ede1e3c65d85c71bd238041e28f8f19510a46112823f11ce00544a2801b11f624dc115866b05d609d42a6851d022e4b0c53c88ef053a250a00ac01b044a23ec17584ff126e19ac1158a6b0d16005211fc01b044a23ec49b866b0456153428e8001000a1aa414888eb0106032c1d889430d0a0aa447785db12120b4c3e18275124e205c35c8aa1126a1e3c76740cb800200144708915041e020c49b866b0a7a2554479832b12120b4c34f823f084a032c92d432b85fa014a154c11d0036089447d89370cd608ac2a6851d0002001435489430d0a1b5c0cd8cbb0d72249c27b848f0d5616048a242918036089447d89370cd608ac2a6851d0002001408b829112860cac48a805712120b4c13a8815102e2d8c4cd88af18ce2f2c49389f10b861ce416989370cd613ec63d88ff128a1dbc15445c38002001404381c5000e170c654432b844a0a444a18117003623ec49b866b0456153428e8001000a42540a48927010e27c419585db12120b4c13a881516c605e42bf87399976142c76945db841219ac06782fd14660af415f80a3016208f4217890312360b7c346898e865700040028225003623ec49b866b212a249c0438149000e32a4195890905a62d2c0e285c383be071c65d88f30a160334732432b819e0bf415f843b085e23cc48d81c7063a0caa148c1170036089447d89370cd608ac00080050dae29e45c58605122a0b4c02b8908844b006c2a6851d00020014354862d0d3212a47ff821f0cbe2b94489822506c60e041bc837f1276248447485b11b76056c4708ca9154a07e44aa85c513a2022c61685490d0e31ac2da85f2844b18b4000800500363ffc34c865f0952087c57289130a9a14741488921044a239427f8f9f0f2213263c5892b12761b8c49e42258c5a0004002801b1ffe087c34c865f09522b94489829112420ba47e88817115e48ec65d822511d228c42a6851d0d52020c1088b1312761a145a886b912490896000800500363ffc316821f0d32197c2548ae512260a4449082e91fa220545b1811718ce3f4c11281d111ca241c47880cf089641b2148c65f09521a643168291120e383437987010df624fc49d87a3079310e43b34291886a096402b82bb0586239416280bd01a613fc13a88f11c522052112cd5f1c1a20542af85530f9d015e17e8df68037153428e8001000a006c02b836305220894491837d06f60d944a188eb122a16c404481291b91089614889370456015c1b1801b0a9a147400080050d520ca4003829711d6325c1b48225122a239c12b84ff19a63334493848f18360a744a242a98b9a3522148c05706c6))) (q (ReplayFast.packedGroup 6 0x1b64194851b0dde196c00a800b001e23a4280805f14a6295c6d289210b7223b4648893c82db18b449d865b0002001400a80610df612a40b6818712420df438881f507b232a20c3c54d0a3a23840b183ad122632ec1b583e482db153428e862d0952267c483893b0cb61a6447485010b0a061c65d816312421e4416b8ac9169e28fc09e816d028628a448988f1108603340ff8c1d1c5e106c49f426586f613ec3ca909681c71e3c5f3857d04ca224a046c3d903c2429200dc41317ed005619480070002001400a801b1262146c04680e306c60cbc47d832304d2248c65d837b0b3a23ac0ae927d011233ca197c3630a3600040028329000e0dfc1b3837911d62454491815d0b4a3cac7f2426989f6038c0468015003624c423d89370922146c00080050652001c5da8323124e248c334858706f60cba071c08d002a006c498847b126e1b84248822b01c6248c2038cbb04d223ec33582e914f629ac58288ef128a1a3466e890284d3101c65d801b01c6248c0468015126211ec09189370dc21244115851b000200145da892709ee19a413488e705da45a44da834c84d3006c49b80151262146c0468001000a2ed4493866909ee101c65d80e3124611ec370849104560ca40038fab133e23ac484858f25520b5c134834d91de306c1a68902880f006c0718923011a0054498847b024624dc370849104560ca400384fb0f2a101c11c88fb0cd60ba453d831f14d634fc4778903128a028c66a440789f611ec49b84910a3600040028007176a249c33485870b2a0cbe7c688eb10a6255c7d5887f0fca406447340e3811a005400d893108f6048c49b86e1092208ac00080050652001c191823911f619ac071832f11ce0bac8b48bbf014a29ac1d1c90311de0d3666e8944865f19ac23d8491000e348c15488eb124e163c05b84f718fa09a405182c505230a8448140e3803624dc19188fb0cd6023400a893108f6048c003851b09321b841158001000a1aa449a8291124e038c473851705d625fc54688ea81c7006c00a893108f624dc11586e1024602341488927064623ec335849100020014691808711d6038c2c588ef111a176c4a289090f5e0ffc169874904ea16e48864323811a005400d893108f6048c49b86e1092208ac28d8001000a2ed449384f70cd20a4465d8e9911d60a1c2c7884f133609a443186ad120616e46348944852324dc33484f70922161c4468f8d04d22514427890310c616e4634408d802a006c498851b000200141948007128602341b1826386fa325c1b583811246057448a8ff111f5023600d89371286199c00a89310a360ca4377847b024612441158001000a001c04688fb0746249c14889230f22098c14e830391ce0aa465d429180360054498847b126e12444a1822b011a23ec1d189270d521a1419480070472199c28d86ef024612643708001000a026c65d8a4b186a0aa46df88eb11ce13cc2c888bd05d645a492a80a31206452c477408d803624dc4a18667002a24c428d83290dde11ec09186e1092208ac0008005000e0a444918791053a32ec8b08927011a292c25882a9147a239c27982ed22d227ec3b082c1920623bc4a2840719f10aa652582c0853b24dc370858915fe369452a88b3128a16e45f04291803624dc4a18667002a24c428d83290dde11ec09186e1092208ac0008005013632ec74c88eb0b22215c4a287b50e8e0f141fe8ba71205026e49b86670b121e3c52b8da514aa23bc4a285b91921006e00a8001000a0ca4003862d125e146c00d892105220de43f1837d06ca23e40ae80891276244c5da809b153e2ad41548924852318b400d8921002a24bc23d812300020014194800705220a747ff821f0cbe0ba43a68815102e266c457923b1976167418189250582239427f8bc716b61dbc620430389ee1234853429d8a3618b40008005000e2ed4492829d11d205742d283b31f5649f40448185055323940e2813b05da3ff4103879512650a7623d862d0a3600040028bb5124a123427b865d093e12fc4ab88a710a61fd442686991b462f242c788e5197605f44cf81d1120e23c416b8905053a17b4468876f0eca24fa148c62d0036248400a892f08f624ec36c812f1ffe089433a412f800e146c24c847b0c5a000400280ab11d204bc4728599163a0e6c37e8912825f1e44316899f120e0b5c28f8a7d19762494285897e81571a5c541401b802a18b4497851b00020014194800700360d8c02b808511d205742d28d73009e02247f28fff06ce244a042c36306520dfc1b488f91fde244a02bc3630a3600040028329000e24ec64b836b070205744898ff111f1006e00a862d125e146c00080050d520ca4003801b00ae02142ce80ab11d205741d88e9904263cec65c8687027614542da8afb0de102ae00d80850f760054316892f0b3a015c47284ff08f6048c28d869900020014354812f176a3ffc10f865f05d602ac13a8bc7101e205c4f288af06661acc1e2873d127a1d242e58ca901d6076c57b412f8c5a23944928515091a35ec2c78c4510a623c43fa81cf02f90216316805711ca13fc00d8007002a24bc28d849908f6000400286a9065224cc28b808511d205742d283b112fe35cc4928089091a19742c3812f1ffd021600384990c5a000400281e91b4224945da89f11b7e3ffc32c821f05d62a3202bc01b002a) (q (ReplayFast.packedGroup 6 0x8e447d865900e20cbc4738d230552248c49a82e9144a1e543b081f51206251466b88ee8017026c02f8937013a11ec3708001000a005435489430cce002c493868300e601e427b858d11ce23ec4cf890900aa02344914055841e0eb474c851100a9002e02f89371286199c04e851b06521bbc04d847b0dc2001c24c8001000a0054006800f00c21aa425885a312fe135c27986850016239c28b8e9912460bb41be8791144a1d840b682c080171aa400a8061000e027428d849900020014258809b0b46135c342805f126e250c33383290dde11ec005800d001e0aa40c3893512461e3c1be829c8137017c49b809d08f61b8428d8001000a0054005800d001e0ca400388eb00ea01dc03788fb124e239c1548bb5126a250c3778c970f1e199c04d829d1245027602f89370002001400a800d001e01843548329000e24c428e809d124e12cc039807900ee13dc24e866911ce23ec475899f1212030c2d883b301761f144918ca905ae0f643b08155128a0d943e48915126a056c78385d909a9030e02f8015013a249c03b88eb00f223ec03988e7126e19a4498849d09ee0004002800f0d52250c34186d70b0249b4429899b117234f448183051fd226dc48a409d8a3a0004002805f002a018435480cb11ce01bc03888eb11f6291404e83b30185027602f80150196239c03888fb00de23ac28e8931126e250c04e805f1286005406588e700de23ac522807111f61474000800500c21aa41948007075a0a5c4aa819102a60dac48a825702b60d645888e4114c60d541928be30e1d054e00383290d520004002805f002a032c473807111f6147403788eb052e32a41d689370cce1b5c522893100160034007819b1976084c6dc85490a86054c4a2868b0f061a4a0a9c7b50e89032e28e805f126e0054006800f02a627c40f788eb04d223ec33580cb12460de4174831f19761f244a2868b0dba2c0c11f431f8a3a017c49889370002001400a800d001e018427d85d90f2a1d840fa894511de1b8c2e6812904062bd43a58b1311e60f1448a81d913de13bc53940cb8002001402f83b111c2314c065426980be07bc475815313e214744988001000a00540308329000e0ecc2d686810f8a1d7c4918ca904ae0f6448a836502a907be0a989f10a3a017c49889370002001400a800b001a0184194800700ea23ec2d68681133e248c484837b05ae058c65d850b0f9221dc4a2805d0f160f6c36e875f06660e744188915108607ba0b1c57f09f617643ca81eb1be62f120a9c51d00be24c449b8001000a0054005800d001e1aa4194800712861b5c333815302c608e447d868507021ae449a878f09f6066c1ea831f11de1a2c4818cd71289058e0a9805f12861474498893702c60276491837d105e027409488ee82c7054c02f89430a3a000400288e102c60dac48a415380be24dc4a186670dae24c400a800b001a003c4758c9700ea161447d81631246305c3c8882f11661a4c47789e50d1a0ccc48183c5060a054a0b1c05f126e199c36b851d12620004002801500160034007830f02c624d43c7819b0d2623bc345868d128a240c1ff8152849b162c3ca911883eb005400683d903ca46e42358637108620c47c8416d83c20f647ef412f83b211c2071c001000902361be879114fe241202fc01500c21aa4000862d000a017c04688e500de01cc03888e9124a23e41d985b7176a030e34080c30a2e208402d8ab90a7a152442840c38a361a042db8877110a2d0a046c05f0c5a00040028015001a01841948007011a23e403a865f00f223a449285b7018624bc28d8d23055226944908cbb12260de458b40c38cbe18b434c854d0a3a030c490837905d244e4489839f16261f140e28211195232ec1ec9098818718b41d888e112b2244c195913905a6241a046c05f0002001431680150652001c046892f0a363eac5da88e900ee2492046c05f00020014316801500c21aa419480070a9a147404683b30b6202ec3e2892119520f6458483651226095c0ad896e811b18b40008005133e241c02f801500160184194800711d201dc49285ad0d0224843f182d7011a32ec3ca857f03d61f343e98912811b18b40008005133e241c003832900be00544748077124a16b449082d70fc627c4340854d0a3a018428587c910ee24f402e878b07b61d7c1ce87e71225017e00080050c5a0054003893b00be2394037807300e223a449288f9011a24bc23d895b0db23a64097408d8c5a005402f88e500e223e403788e909fe24ec32d869900c20ca437d80c312420df417681f5011a32a2061c54d0a3a18b425488e509fe1a6400080050d52001c14b83ad195202d44aa88f10bce030c0e489df10b20b1417282d910da2404483823d05460af415d846d0b89017e316893b0002001400a80610d52001c02f88f90d0a01d41c0807911d22494071892f0a36126479740e38cb61a642a686fb0952147435c80e31975017e316893b0cb61a640008005002a01843548329000e267c483805f124a1a0c03b849f11d205b4126892f08f616347c4884d0fae1bf4489825707361d7a126c49f0cb61a6437d85810fae21347c4416d8c5a001c11e824d0ebe0e6c489405f8c5a24ec000800502da24bc23d86d900be061c097c92106fa04ba0c3c20f24dd017e316893b000e0004002816d125e0aa465d878f08f6) (ReplayFast.packedGroup 6 0x296202ac0bd018a241c17d8b40802b18b400688e50016038c044892f0df612a400089390a3a0c441d6895511e2179c00a8cbb146237f41098ac3124a35f432c84f90b022fc409e8f6a802b179c18888e50bf615f427e81d7002a196433f8a590a2648da00ac3111fd213140a78912801b18b449786fb0952000449c800b0a3a038c4e19001133e32ec49289071ace19842c986a5124221343eb88e102cd002e28e83290002001c0068015128224c449b88eb0456045c005823911f60dfc03a80551246017c47380c31fa6079c17389270fea066c3f98ceb132e240c0518cbb1e620a8417a890880bf0154491800b11f601d41bf8329000e08e408b89370002250402f8cbb0f6e33ec3e48ceb1b36240c4a289270cb20b6c36e848f0655017e03a837f022e24dc1158001128215fc0f58d2f0336240c18682a1053e028c1e2906080ab002c47d837f022e24dc115800112821ee402a88e701c2249c33d8ceb19961b0c65d890309e615fc1914055800225043dc800b11f60dfc08b89370ffe0c5432782c719761b24493857f09e6123c24e8729130231bc0a18915038a23cc1cc8dea8017045c49b800112823294491837b00aa239c03780c31fa6079c49387f519d6265c65d8fcb0016240c3b78ce080ab00044a08ca5124624dc8008cfd124e32ec2c1849d01750056006851d0c5a24bc4748117002a23e403a805f124201541de88e480ab01d41bf811709520004316893900aa32ec3db8cfb19d6143c6cd8901124a1b2432c8fcf05b6160c1808815120e2d8c864929880ab0dfc08b84a90c5a2e7c02a892480bf0dfc25480010c5a24e4071805f11ca023465d9109124a160c33284f91e363ecc91f8913120e0bfc6fb408d8c5a017c472807506fe045c00089390afe07a427e8d2f02aa1fd4480885319962fa4492405f800218b449c87b906fe045c25487ff062a193c65d86c5124a15ec2fe865918de244c0e281d30732121421b88f0802b23a408b8001127219f465289210fc6157400a88e500de3f4c3fa89971f962404670876f0f6e002c65d4015800224e433e8ca512421574189900119fa1b144928cbb0ede3e2a006c51d065200040038c97001a2504498893711d6250c11586d7022e005411c88fb00ea29e43378605011a0b141e2829f12060f5c16e892302de239a00ac937002a249c08b80011282400433f88e700de017c4918fd307de1fe44818999060e2aac36385091975017e33f83111bfa1b1402f8cba802b01dc04d400d992e038c194862d125e23a449d84a9022e161437d800d11f2087c03a86631f66244c00a8921076e464c1ac8be511ca32ec47880cd03fe058460e870f127e1a843bd88930caa08f46268906802b18b4497893b001a23e433185851f66244c37d84a9000224e428e80150d12052465d87ff221223920a4c21f022e000449c80e30bba23c408588e506be0b14168890704b22b5a085c315019a07f4043850d02150056316892f0cc616147d9891300ea087c37d81170952000449c80e3246632ec2ee88f1002a23941af8339058a032a00ac161062a03340fe92c50be630b2006c62d125e24ec37d81170952000449c80e309aa24840068cbb029219fc4928c7300ee005447241498c5a24bc49d84a90df61354490800d197605242c28117000224e42ca870f0f4a153436286c311ca0c1c2798d19120100363c985d90019165631680011272157437d8585022e12a428f8a77028623c42ca893f0ef6003465d854d11ca01bc8128fd3124a1fe45508bf2801b045c000862d1272359c4929001001a23922cac6fb000218b449c876b089e32ec3b387931ace1e64492893d20021b4c7eb88e482931354490892f1276161408b80011272038c38989130292147c3fb8a770ff2079c0f581d11f5e239465d88f100c22a4a28fc5e50a3e24fa2aec1e703d6239465d854d8a1e3ef228fc5d70bb21d943d28cba89ab24ec0008939125e038c18884d5028605244788913086e2dc41ca870f0f4e4b143b486c907ca19fc280c5ef0a25135600089390622161408b84c50cb219fc4928077218d131636292c50ede1ecc49f893d0da62da2238c6d90dc224ea1aac2cf1475004627c8073002213141aa80a7109e214c44588b9023d104e37c8b88880f162c76143e5862a484a1eac0750b2204646aa43bd92a2414a1acc58513290d362c4834c86ab02947d6434d83da13f48018a4f1ce104be3c984f5025e29d2195c22b052a30f2192c5bb07790c8e0f48154863f16dc25142c18dfa432a154c1ed0f1a0f6c7ef429781120e6c7f48289060e08ea0f7c0a703dd09a627a8c7114e907d63528ae483df20540628fc483371fc44f287f516320b6c57c8b2c830f077c5bf40e180ea160c24e8671091e13e40088ff916b203846c7415580ea0b74881415385c2029c43940cb8ede1b12061c49d0b0613e48328fd2817701dc27a8a22813b16140a486ff1361026e08b848f0b061b5c1c1866d1f1a157442988bb0fea2ee2046c5851712157c5d5405f8ede002a02ac66503d631ba00ac9b922f1003e1ca8d1080171764005400d80de002e27e886680030ca40038001002a017c002809d0a36026c005800d124e01cc03c88e71f5623ea006c09d0136002c2d280070a36126423d805f126e00040028015001a003c0308329096225fc5da84d709e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c162830d128a060448186dd07b607141018691195216fc462400f801a24dc115893100022504005851d01c6250c36b8015001e32ec518801911ce0164491807f124e123c24e84f90cda16040398bf11872156c4cd891513ca20547c889c511de23ec1038b1080ff003402c89230032239c071851d001600044a08943002a003c65d8937045624c403f86590cfe23ec03889c505ce205440b8a851542427c15388ef128a081c4bb407f81c61474005800d000225044a18015001e32ec284808b00b2248c00c88e7146224dc36b822b09b22d0c36386c300b6151c162876f030205b48fe4059801a0064473800b01c614740008941128600540078cbb146224dc36b893104260164493848f09f219b40398c39122a2c4447d8de1058a1f0a02cc2130116142429f8b0c8033038c28e800b001a00044a08943002a003c65d89370dae08ac498808313861ffc4fc82110a1e23ec491894524ba19bc1ed82a7121222e445982cf163227947df401586c60df41c0836b124623ec00a8914801f003449889430afa17ec49b86d70002250400580e30652006447384fd00fe248c02c89270a26123c24e866d00e62fc461c8853122a22e40ad871f0e461bcc3b7800f1a8501fe00689310afa24dc36b80011282002c0718329000e329c55587931f9223ec43e865914522edc02ec07f122901660058a45001a239c49b822b0002250428e80e30652001c02c88fb0cde01c402e82c506160bfc13a890303de242202ec00d11ce001c19480e30a3a002c0008941148a016447d8071126e19bc11c893100ba245437f8b7311722c644b6890305420a7c05ac3fb0169017600680070652038c28e800b00022504522805911f608e404588e702b60e5c301853d195202d40e280a505421ff416e890280b3022c33f8311075a401c14586c50c0608ec02c80b5054611dc6be4019801a24c44a1857d126e1b5c11580011282002c28e80e30652020c00c8927148a400447d866f00ba248c68788b313ca3e44477812904061b2c3e2405d8a1a020c10783151325006600689310afa24dc36b800b0a3a038c24e84f50cda2fc41348853124622e4470871f0dfe2452006c00b01c6000419480070c5a24e4006805d124200641bc836511f2244c04dc67d00ff095c14b40198c5a0174490851d001600342d88001127224bc0718329000e026c472807f19761f242d58ceb127a23e424b892507b6087c038905305ce199427c8815101e266c54289e5181a427c00c8ca9066604a44d7407f8c5a026c472805d12421474005800d0b62000449c892f01c60ca400381ed017619f40448a0d00fe271c49e82c5060e24943c6890100e6301205dc1ed09fa000431689390652001c47c823900e2414c40a8a851a3a331c7e589070146240417a82a081371474005800d0b6218b449784a9000224e40718237010623e410f809b19761edc67582110a1e366c4928b1324ba196403c891303ea241a04dc62d0016000449c800d01c6147411b88f9043e0174490892f0952176404d892509ea19947cd8079133620546408fd104e2241c16284e88137020c2d8862d0cf60c7c286854709b21b0c363805b0ede1e7c3d5830d0602060449f893d1202241c0e2870107b62b6a02ec51d001600342d8862d125e12a4000893901c60ca40038ca507621ee46dd88f9047232a402e88e5016a03ac038808d124a199404d8cbb0f92084c6dc85490a8616d43978c190c561afc24382a1090a102c21887630bf1026e2fd84fd03c6144c2bd88c113ed02361d885b1011619ec39d85450a92319202ec00d000218b449c87b900160ec449784a90a3a038c04187ff11c20c5432789591976244c36286c9124a04f42ec87050cb213cc2bd928e801b0004316893900161474071893b001a0d8c1be838106d6248447c8913002b0c44044815b11c2095c7f48955196e19fc06c84b318b50036316892f12761bec25480011272002c28e80e30652003447c8663002a32ec518805d12420234472807120a60b9c40a899b150a427c6548129040e36e41da815b0302022c49285811e350236331862d010627e4108850f127a49743698787120e1c6c35282431c250176316893b11f2198c00089390ffe239403892330d123e546f340158c5a24ec00688f90cc624bc37d84a9000224e400580e30afa176400a892121ce1e4c6b38bdd11ca249445c80830a1a2c646408907019e0c0492e82bd038a08f452c84e111250056316892f0bb224ec2be85fb001a23e4331821f0df6000449c800b0a3a038c00a88e500e213f402e891302b60e5c04689250a261a2472b90e0811b022c522853d030a07142a4854314b21dbc3c28a8880bb198c254862d21862b940a786a50d4223c4483893f01a640a200ac62d125e176449d857d001a23e425480011272002c28e80e311c20c544898015124a1a2406590e0802b0c54316810b0a1a23c4364814f0ede460a006c62d125e1bec254800112721474071800d11ca0054490805500be32ec02e89250cc213e4941858117e21dbc3c38853127a22e42e38de280bb002c51880e3011200043168939125e147419480070cfe1424363853909b61b0c18382fb00ba016c2a3876f0f621e944808907052e060449e893f07ae1a9448981c50da6273a02fc6fb095215f42ec84fd03da2aac3c9887f1ece) (ReplayFast.packedGroup 6 0xb14185832b1205014e00689371286003c47d866f001611ec2c8851b06521bbc248822b00022504091835f1b4a0b744a289030f660ff43a34015801a24dc3378075001611ec2c886e1092200044a0812301c6143418a87ff02161b2465d88f30ede04640e98d82801f00344a1800b08f6164449b86e1092208ac000894102460c440078927063201dc05b8f8d0146213c4f2829506663764481400f862216446f3867f200232ec36288e70ede1ecc0f483251289003600580e30c5a00340078055002a014c490837911f1015647480850fc5003e00680010c5a24e4005847b01c6001c00788e9002a248400c8925091a127c02988f90cca01e402a88e520a613e47d4405580aa32ec316800701c6002c0008939001a003c4748019124a014c47c8665093e169428d832920e6269449f89130d42091c8ba897a80ab18b400380e30016000449c800d001e23a400c892500a623e403c8665043e0ca411c847b091a0054490812309ea161c8878c7d01460b1416d82a11201014e316800701c6002c0008939001a0064492849f002a24842d2815d08f6146c194927d076630040448fab038a24fc0c288e50276015427c82071976161c93440198b4a146c04584b10cf63df200ac00b001a1694071815d000218b449c847b0a360ca40038ca50762348c47c8d7311ca0184045804f124a3f94246849f0cca13e448984bf133a25ea007c00d000218b449c800b08f6048c0078925091a163c03b801512422f2465d801911f219947c6899b102a3f3c829850312010066000862d127200343db800b08f619f467e86c311ca13cc51c40158c5a003c4928077001611ec2c7848d001a000449c81230652329447c821f0cca3e34429899b0fea20540bc897b04e204f4489823d1fc9003e00680010c5a24e4005847b0246001c28d849901c612c45da85a10cf633ac26b88f909a232ec04384f30b1623940f480bb02aa24846658900801b18b4005893b001a015c1be8920801b18b449d800b08f611c400089390246001c28d849901c60ca400688e9001e248400a8cbb002e249424686610b1a006447c8239043e01e450887c114422c8405184f912020a8418688e48033002c23d862d1276038c003851b0932000449c800d11d2005465d8017124a1634330849f091a003c490815d08e2022400c88e504aa01cc1cd82c112250066316834520e6267c1cd893f120e244c3bd9264802f14244bf40158c5a003c490800d11d224ec005847b08e2000449c80070a36126407185890f263bb445c88530b26249404584b10b4625fc26b826709e619fc4728c3b11f1003e316800d11d224ec0008939000e002c28d849908f6038c0078cbb14623a643ff88f9044a30d44728de1043e198c0388925058a1234088400f8c5a0034474893b001611ec238851b06521bbc0008939024616240078925091a19842c98da5109e24f443187b30d29003e00580e302ba18b449d847b08e2000449c851b0652001c04584b10b463df41338d730cfe23941cb88f91226087c0388b24801b18b449d800b08f611c400089390246146c0718329000e16440068921015623e411c80750cc62c845ce8017120247ac472830d054202c4654400d8c5a24ec005847b0b2211c40008939001a32ec3ff88e500de003c492848d219a0b0413b400f8c5a000449c87ff11ca002c2cd80e51bfa23e2006c62d1276002c23d859108e2038c0068925091a194403b8da1219a0b0447c81d30de6244c5b888f0801b002c23d8591000218b449c8123001a2394037840709fa07a45ce8d53067e23e2006c00b08f61644000862d1272048c0719001021623e4478807503a62e746c9400b81c6000428e800b001a250449889370456003c00a8923194a36ec04688fb1952249c3388079023a123c00c88e709f2029444b4015802a003c000800d1282002c0718329000e0de41b288fb0136245200ac00f001a24dc115893100022504005851d01c60ca40038015124e123c02988e709f201cc02c8cbb0f9216ac4a2823911f61b743388c09109e266c44588150d2209d448182c505ce0a8414f80b5124501660068015124e014c473807309f224c424e8937091e003c28e85d90af612f4429887f00b2248c0f68b310c121dbc3c685b9197a251202cc01500a617ec289800d124e003c49b89310002250465287b911f61b24162911a80a7003449b8015124e123c007822b00022504005851d01c608dc47d867100f20064491805319761f2467d894512061b7416d8cf080a7003400a89270032248c00580011282003c071851d046e23ec03c89370ce2020c498849d096608ac27a911b1f360b14167899b121220540678053174209c200cc00d001600044a0800f01c6147411b88fb00f224dc33880831262127424785b104560ec453487ff041e0c542e2810f1976040c27a8f9b014626ca00ac00f001a24dc115893100022504005851d01c60ca4003808b19d602344e38cbb124623ec00a88e700e20b9c00c86330c6230a415488ef128a1b8c3d58a5a80330034071851d001600044a0800f011a248c0038329011624c44e388fb002a239c173807119d632ec0f684fd047216c449b822b0fd209d405380a5102a240c4778a85052604a457a8534802b02344918ceb197619ec04585b1126e0c7c28685470d861364363876f0f56)) (q (ReplayFast.packedGroup 6 0x7642dc8125015a0fb403c409b80e621fc0448ca9014e026c65d8075839a01d204dc073011232a404788450a36167c108809b010a042408285d70bd2057c16280270c52188c50f876f08f2175403c879b03962bf448b40a789be13ec04d8cba814b25043168938813701cc0448ca900060014063808f108a201c28d859f042202140848105027a15bc0af82c5004e18a43118a1f0ede11e42ea80790f36072c57e81b3083a245a03bc87f00e6146c03b84f30102020c0448ca9011a32ec2cf8211010a15bc31490210c4502362c485bd011607344bc408b8ede1e4c364831500f1022604782031699021e2c48d26810b023c8e1407780e6000c28d80050102023c0418077038a01fc6548125015a0414081850d0a1e0b141898315092a32ec01981d90b12085c48f88f712c2248a03fc1cb039a32ec3ff807880ef01cc04787170a3601fc03b802b015a009c65480751976143c2cf8e630ae615bc26986231a8a1752041c8f30c5a23c2040cef111d101fe0478077020a040c28783151976178493f879300f3248c316892080ef08441018cbb195201d62c48a9880e7000446e862d11bd01c64eb8f3280df161c27a8b5880bb030403380ec80b713ec47f40598cd61c8c69c88b90c7644d202bcc77178501562f48fb880a31a74929404f88d2012e02585eb0ede3c743168943009617ac3b7862d0a361e1c47988e3128a1d943b486f30e1a031c206891502960134654804f1236111c484824b06a220ec4028825036613ac159404f8796063451b404d8b96333a025c00100961dbc31688df11e6251c001877f083a1dec3ba88e31282250c4a28ceb001212d423085e9018e211c40481b3027a052c78b8914809700043b7862d0bae158c47988df128e2ab43bf841d0ef61dd40638941128625140048461108a211c58c88090366010c0a58915002e2e4c00ccdd511f5005e33e8c0680130f143a487470b961b9465483d9121d001e56984d88003001c0008009121d00563748e7a80231b3c83b400f8af6176424e886a80171ddc005400d8d1a35ba005c6670d3a1bdc5d94007800218b4004890c8003001c194800101c6002c0068941001e004419788fb0cfa3294491837b06ca01744754011801e0d8c006800b0a36038c194800704c6250a007c00b08f6003449b86e1092208ac00089410246038c1948007001e00444758019124e00544918017047223ec33880790096239c27c82e7009a09d419580a3101e240c7f682a4809700040068941001e012c65d87b7000e038c005801111d60064493801711f601e449b867108f61b8424881230a1e33ec3648903058a0caa025c00d000e038c00580011282003c00888eb0032249c00b88fb00f20ca411c8015124611ec49b84910456048c27a8587166608a48a2884f12060b143e080a30541005e00680151246001c071800b00022504007801111d6006449385a502ba11ec49b84910456048c28d832924fa19f40448fab038a2ae4473813b00e6081c0a985130aa2240a00ac00d000e038c00580011282003c00888eb0032249c2d2815d08f624dc37084910246146c1948ca50762348c3dc88fb1ae6239c3388079009e012c02a82bd0d92242428982d11e76382c195813b07f6240a008c00b08f6003449b86e1092208ac0918011124e163c03b80171246005447d86710102213c429899b13ca1fd440a833302fa117c13a4015801a005c4918011124e01dc005847b0b1e003c49b86e1092208ac00089410246049c00a88e6802f0034008892700ee002c23d858f001e24dc3708491045600044a081230652001c652823911f619c404080b700aa213c051829505210046007800b08f6003449b86e1092208ac00089410246001c28d849901c60ca45da85a10cf633ac11c88fb1b7e32ec03a84f30a1a162c47381e902aa2d545bf89030146303a007c00b08f6003449b86e1092208ac00089410246001c28d849901c60ca43778943001e23ac0288923002e249c18c858d00ae32ec518801111ce020c6a282110a1e01644a2925d11f61e1c48487ed06a90046005847b0246003449b822b0922146c19486ef1286014449180e3000e12640008941001e23ac00b831900ae249c2c686e1002101664a18d45042241cc4a28c5f128e0f6c2098914802f022c25885a3002e135c65d865900af1e4c14e4051801a003c47589430016146c19486ef08f624dc24880011282048c0718051124e0c640298e990ffe23ec6f0807900a9014e65d8da5128a1ecc66140518016038c006800f11d605744a1851b06521bbc23d89370dc2124411580011282048c0038499011612c42d1897f002e35cc7be82670d7632ec1d6865911ce16246d288fb00e2251486d92450e8d003e0068943001611ec49b86e1092208ac09180010b22003c4918051124e0c6403b87fb109e214c4f2829511161fd445c8f910eae047a028c00b08f6164400689370dc21244071800700a223ec58a866f07aa0c0a028c00b08f6003449b86e1092208ac000894102464004473806f002b079c0288b5516fe240c05183c5060e0a8a007c00d128624dc0008941001611ec00788fb00ea19bc02a8015124e1a2436386c509e61dbc6ca4015801a003c47d8075126e250c33780550002250400a8de711ce014c65d4055801611ec00689370dc2124400089410246) (q (ReplayFast.packedGroup 6 0x24f468186c311f2196480a411f8c5a3bb423586cd0da20f143a3893c823b18b40e2876f0c3a3bb423586cd0da20f145d24119871204540e2859b00e6024c051802b015e03ec26984db0ad6196408c862d12020f7451a85b90a5641e43104119871224dc48186d520fe1c8c91b80a4822f166c039809301ca000c002851b0212041401580ad09a6136c654856b0ae619643148623010a1dbc35e85d5010202943cd87b5022201e41c48b6d0ff22a843918cff0daa24da072c0730af216242c8858d19760204108808f019e3574285802b1966021203bc0e500ee16242c68cbb0a16033e493862d124901de0728077017622e438b851b019e07fc28785ed014a038c49b8cff0cb6044452f893d0f3601343b287690aea11240c981be819f03942798077017622e443f8cbb019e020408c81170ede1de43c981111b3e01e208bc4f3023201cc00180050e2e146c08e8111023e18b477686cd0a561b442388e55127a243403c81171346029208fc9370daa038c39180a50cda1434493411d8e2e39c474485df038a07ac0ef860700f232a42dc852b015a323c77686ef1922251208cc5d70be2044473887791d1207ac0ef860700f232a42958eed0e46400c49b89450cde199c05883ff038a23ec0528395115504464a3862d127d033e65d80e509e601dc43f871700e6146c0ac81f7011e033c2eb85630be230440c08ca90ba204ac2de86ef0c0e1dbc3bc87850e8a2522067c073011e01dc0fb81591976039443f851b1eb2033c0e180790f2648046548125015a026c608818f020629142b384950a2200cc189830d06021b0411a87650722114a072c07300ee21fc072808102b207dc0448085195215e42b1859f019e32ec03c8793240103960398003000a01dc05d88b90b22039449b8111014a196c67f8a5f127e24f42f88117197607fc3cd87650ace18a208bc65b0b221e3c44e872100f21bcc730411180e6039449b85910006001403b80bb11721fd438b810b1dda1b3429986d108e224f448689a300f22db465481f1015a388408285cb00c22ebc65d410b8e2e1dbc04586c90d8632ec189868901d7166c94340e58b2201dc05d88b90fea01cc28d862d0daa038c4a080e51976022c39186590cde3ef447d40e58daa18b42c88003000a1c5c0ff87ff021201e41898b6d11f632a433787231a161dbc026894481c71b5431686670682030c391871f1976251c3b786f301b317b43b240cf83ee05640e18f59011e3d040c9809b08de038205dc36300e602ec040815903ee023c89e809b143e32b472f8563004e226c0818105032614447a086c10d7e0cda05dc36300e60e241c5837700f202c40fe843702ca06f4616856d06ba02ec065cfff11f502ee048830f01c20eec23e407790fe1fd4039800300ee164405d862d000a020c09f80cb07120e2c03c88fb01220c3c06c80e1195204540ba806b124e2e0c8008cbb1282178427d8086819701dc03980830006001409f80bb0daa18b42c888b90fea032c03c81d11dce01ac034892711f640044a0866719a1032e03b80730106000c002813f01761b54316859111721fd438b851b019623ec33780690e46315c773876f1976071c3ff8ca91282013452f89448197000c002813f01220c3c06c80e10195030e33387770e4502ee03b88f1017613cc0398eeb027e164443f87f5126e030c03c80cf071623e4048830f01b20384654811500ea05d465d806b0a162492070c209015a040a06cc1c5038e040c069c0ad1951033e0398eeb126e030c03c84ad018e04fc2c888b9019e074c65d850f0a1624e4492865b0d3233fc035893f24f6223c05840cf926e164445c87f51dce05dc03481150a66046c47c8ca91dda2434187876f0742304a061c13f0b2222e43fa838903a23b9c0bb806b0a662494776850d0f2224e205dc0731dd604fc2c888b90fea24dc06380bb127e030c03c838916da07446548ee702ee02b40308533020a3bb410587931975030e0398eeb126e12b42c880c3019a04241628315061e24e447c865b202903360e28209019705dc08a8ca881871c5c039851b06c60e2c1bb838311f202c44868091061e2e0438684390462041c52e8767004e1bac23b834881773bac063813f1172201c2f480b500f202ec1c5837711f202c40488b811e3207146428906817724dc37a8cff12721ffc18a8cbb0d8e022c75840b583a210740d940ab8b2222e43fa8a2f02f1026e04781250406287a03bc077117221fc422880700e6000c00280810106023c052809b09e6029c65d850b0b3e084425a80ab195202d403c91cf158a02c405d8777018618b432d86fd124a24342c680c58db24732061c937124e243c4a386d5091616340908a030b72217a05dc0bb126e249c48786670b1a3a4a05dc62d0cb612b434c82510dfa25ac49240b5842201cc0478791016a0b141718eff016f240c3168900816b072c2cf807315fa02c460f815f18ba22441b18b7b08d2107448840b1922a18b448940ab8a3601cc28584950422167c0528003000a020c063808f0e2e04940568c11143e040c019813d0aea15bc0af8363058a09ec12e80ab0c321d9405a807901621e442f4892914fa251a05ad1cf061208d2058c27b076a0cf4119819f062e062c161840d036902ae0d383ed067a0ed2053c073010616243c785e100ea183c3038ca9038a) (ReplayFast.packedGroup 6 0x70c22780b082331e3c32d86b7058a040c05780b7059a0b8c08e8dd300f101d6279807300060014429850f0a16029406786730942045c56084c30916018401c806b00da24dc04088f90d32167c32b8c5f0dfa02c2027c07300060014063801309e6039403b88a910a617840278ca9015a01d449b81190252040c08f803b10b604ec052850d0626033c03688fa82770b143c786670d3e04ec4a6411f858a13cc45488530ff6033c28680a50f1e199c5e1894d023e04ee346811d05e602da094c06101261fec06741198bc2031c2798101040608240408079027e1e4c083880080eb13cc429862d095a3cfc483885b02321a6432286a100c2029408883012052040c0a48078809f01cc2f08003000a031c00984f301ca01dc45481cd00ea21f443c8abf106228a44fa804f025210340a787d9027600dc0d6818d02a618b434c8f3f120e02940aac301057d054e20681a9032e064449b891b0daa0f041e1831b02a601e408390b7083223ec17c811c82a70f1449b83e907d6243c05b81210661053e20684f300ea21e44fa887d145206a40cb8191039a178406380450942139c25681ad019e24dc0c6850d123602941e0878f0682199c3578bc30d161a3422d8945016e0ff403c413b89e6214c3ec811f0232047449b82bf0daa0bf417c8079216e23ea094c9f50352065c0c8807300060014063801309e6039403b8853036206cc5c9818d027a011409f814b0fb20204058811f011e047408c893712361fec22080cf05860f0c1a98cac823313cc34c8645014a130c08c404f93ea031c2798101009e02041078079020e06c40d98b93031a01140a587d90162047c08e82bf08822464316891a823f13cc4298f3f0d3e24dc05287fb023314340674107881a1064094404f93ea031c279813f022a05d40d9803b00d610343ec80cf057e143408e869f0149004e07280730006001438b851b009e32ec08f81c5002601e40fe820f0412020c0408ca90322031c2f0813f0b7a045407d887d10f621e455f896513ea03340ba81ad03660d8c1c58377070601840c6840d0162048c0838473061e0f0447a4107881a041c15f80a3015e00a4013811d033a02dc8b1842b078a0f9c190811108fe1e7448e40fb8b7a1784305808d0f1e0292009c11f009e32ec072807300060014009808303ee07c404081431951004e07d804f19761e4c08f81c501ca01cc00180050bc2004c4238a2b2402183c65484fb0292029432c86c6802701cc0278cbb0bc203ec3c9811f038a0394001800500ee214c08c813b07120dc41be845b08ba02040588123011e02240af8c5d020e32a452280a32402033c009887909ea128429889f5172612f209dc13b023a0af415f823d081a11940a78107015e02b405b83dd1951053e0018005018e0184049808f019e0204250921c827710641648465016e0f1405782a282331e4c08c846914ca1034094c2bf023b24243168906823301cc57e80b107120df40408123011e02240af8c5d020e32a42b18567015e02dc1ee84670536103407fc76d022103ee08f81c5009e32ec07280730006001403b851b058a03ec07f8495019e13d408c808103ee02240418ca900ea2664424811d070e0df40918e1b019504763c9811d16f611ac05b8123078a08cc15240ff823e03fc07d82c5009e32ec3c981c501ca01cc001800502761594017812901020e240a18ca903e2020c09f80c70bc2053c30585b90a5a05dc2018abf0316210c6e381a4829f04fc1c4887d10f2266455f8a2913ea21246448177036611ac0c58533081a103c1e28eed0782246a0a1c7932402257c0a1412980e6000c08f80ff01ca013c65d813b0aca00bc1628793038a07dc0448a45010632a401292010ae626640c2884906c62dec57e8129024504ee07f82c50f2607140398003000a19640a48ca9240204ec43e899909962afc514884915fe048c0a1808103ee020c57e8e19016105263c981c5040607c40408083071204fc73687f902ee14b42998d4b12f104ee3c9807300060014900887d13322afc514884915fe048c09d808102870e245b6413b81fe0b140e2807303ee291404184d315fa15cc094cc5d0161048e487862d1219047e0278cbb01ca01cc001800500ee1c5c08482c5023e020408c80cf0126041401580af015a159405b8ca9024601e41c4811c82472e0418a8684823f01cc08482c5009e32ec072807711521c5c001808f01120414654802b015e009c50f8363016e047403c8b81062a0bf4052868509f61e3c2b29081019e24dc0d18908823b1e4c0f28bbb2401013e07280730006001403b88530a36013c067811702120b1408c8081011e167c0428089020a15bc0af81591952009c31486230162020c50f85d506c611e43cd87b100f2044405281cb0d3a17a41f04119858a214c58c806b0ff624dc3308f2109ee029418a831300f223e41c48b06822f12840ff8211042a082c041808100f232a409f80c700d604541c48b6d1ec21fec3fc89371542198483a86530a5e1c7a027c0e500e6000c0028093022e07140ff8211042a082c041808100f232a409f838916da1fe455f8aa11086046408382c5023a24dc36a804f00961c74206841d0de604442f5876c823b082c65482110102085403c838916da2afc42187f9154207fc04180c7027e071431684ad023a047c3c88787014a)))) (q (q (ReplayFast.packedGroup 6 0x1dbc3c78777197633d44a3408d8106006c04680a5019a13cc2858cbb0bc20d043c788bb1456029c0a7927e819b01cc04680a50026000c06d801b010602ec03c82fd000a1c5c07280810b2204fc078810d042a033465d87f915420d02078c0730006001409f85910036199c36a862d002602b40788ca9022a071c0bb87f913322a8407d8723018632ec3b789470b3630fa072c20f1c96291465a802b09b60eb4342408d802601cc00180db0036020c05d807905fa1b54316804f20021ffc286811111f632ec36480770cde16243d98723128a22ec2dd8a2b0bc602340408ca9015a392a05dc003000a1b5431680e5058a054c05d812f11f619bc1c382e9007e0b6c05280b705420a8c0118233078a045c48780cf0a1a04340e28143066620d441b8b63154239b46ad8cbb1c9202020a1c11b024202045c38ca8825f02ec07282c50122056c0ae8142817718b407282c502a61b540578029015a007c05b8ca905b60b8c0e583dd11f602940ad80bb2002033c2c68723025e28a465d88430276119420e811081cb1b5431680e511f6024417c8153196202dc0ad815d028602b465481cb07ba11ac4228843115228a45c28723014a163480080ce82bb0df405d82310245056e3368667019e40040524143996202dc31681530122000c0028117019e40040528b8520fe229c0408a290682056c65d41178c5a054c36a848b022d02ee1b1837101760a0a08bc58d203e1c8c09784f3117232ec0868853022d039600180050daa18b43378387007e25d44078817115e2a8407281530e46050c2c485910b1a02dc65d8081019e02bc0adc50b1c91054e3c9877b0f2232ec4a3813b0149050e36a862d0e462e1429185890b1a02940088cbb019e1434680894481cb0c0417980a5016e1e445c2403f842e087405b80af1aed006e0728073007e24fc7758013017a000c49b84ad0286241c06d824f02a610fc227807901621bf40ad80a50cb6046400d415b80e624dc01f893f0026000c0a180db02a6113c05886fd087e01e41b8840d1dd6241c12784ad01ca05243eb8bd911620514805808120e632ea0a4c149126d054e039803f127e004c001814301b617c47758937120e093c25680e5017a1db43b486f30e1a1dbc0588153014a1e9c3d2807919760dc42c481491125054e3b78eeb126e241c12784ad0cb604644258a17105632ec79a87a900f1050e03989371dd612b4072803f127e004c06888f10286029432d8153197617ac0aa80b102961bf412887d71162056c3b4876f0f521e6c03c893d0da22c7a0adc6fd081a10f45ec837100f105563868c7482a7004c05e858909f617843c7885b10fe183c053814f83a602020a1c073002603444788937007e24fc77580bd0602013c03c813b197616242f0879303b22a1c058870d089a1d9c15d879904a624f447c86d10b76198c1c38c2b14e90396039803f127e004c05e89370c8a193427084eb0d4a1a6448380a501a20c04478804f00f2039465d813b8a1e3d3a072ceeb0b121e4c0ec8a59150e0df4058812301ca0e1c47c40e58602400406784a7010208c45a9404f887a1e9c3b4856d0ecd00fe01f89070d4e01cc01f89071dd6004c05e804f11e224dc256824f01ca029409d8cbb0bbe050c0a4c6610cc6033c80088f882871de42c489370dea21b43eb889311ae22c41b18bd72486103420d86d100f224f43d983e482773bac49b824f0dea143c0ff87ff00f204ec425882b1dc60b3c16488f9156202da09dc9370cb2198c2a688f881cb01cc7758907126e093c37a84ad0cb61ddc425882b02323b8c50b8079197607f40724119920e0b5c16982cd00f223e405b80af194103962f68073126e3bac12786f5095a196c43688a7109620ac3bb851b21023b8c15984f309ee01e42118427019e2464058859b02ca311431181f30f6a1752027c073007e004c00181a901b500fe0398eeb002602f406888f10bd224dc25686a10dea00fc180804f081a107407282bb00f223e411e87ff0cc647d44378cbb116213c42c4924309e61b4436487b31279013e03b89370dea1d7402788d9019e143480086c711f21964124902280ef1dbc3bc86c90a1e32ea027c6610b1a1bd43ae88d911ae214c8118a290676013a01fc073126e1bd43508eeb095a17a4052865b0eee01dc47c809105f203943ae88d911b600fc42d9023101232ec27b823d0086094406782bb036602c42cd8435038a317c03c81d1010103962068429129602ee12980b080ef01cc05287770cb61bd435084ad0bd21c5c001826104921a14811886d11b221643ae84f309f613dc20e8cbb019e01e40498565042a0bf4015810c809f011c01c84c0802701dc0398003000a039400980751976013c04180bb03ee07c40fe80811952050c03c40bb80e601dc072801300ea32ec0278083017613cc00180051152214c08c89370252047c067850d014a052409d869d0d3e044408e8451057d0526333878f0daa2b2c35782c50d1a040c05780b6823f19b42458ac0823301cc03b80e5002601d465d804f010613cc001800510a618b408f8119012602440678f4311f1047e34c86a10d4a0294088811d08a2055208cc07300060014256807701ca004c03a8cbb009e020c05d84f31152214c08c80a50a1a033c3308ac10986407429780350072020442d8fd91dba05642eb81110dfa) (q (ReplayFast.packedGroup 6 0xc04186811d16ae02da07cc07300060014063862d01ea23ec338847b091601b425084bf12ae229c426801100ee029c04085a509721aa40288687128e1c1c399876f0f2e14144a640f5802201cc03b80a70102169423d848b0006001425083b3227a020c06380f5058a0be41878313060a047403c80a5016e106427b81a30d3e22b4451899b10463fec01c82b281eb01cc0088077014e02042d283b3227a020c04d8ca9011e11ec2458003000a128431680f51976161c27a85e1039a16f4304887f10fa214c25d86590c620a3442e82310242243a07ac073196202dc0018005002201dc05380810b4a0ecc89e8083018e023c23d848b094218b41088a1b19fa22448e48a1f0aea15bc052890f005a009c33484f70d1a1b8411382830206190c12f82b900a2300c4a340bb89ea2a62053c51b00e612e424a847b0916000c00284a10c5a004403b858f00d6029c47980f5017632c405b80fb109a214c07c88390fea047406882bd057e08f4129840d08761114058807912360dbc0a2834f23d605e418e8ca9021e272409140fb891601bc2608cbb0cd233f405240f98b1e122c316885312ae21fc45381a3014a329467e867d00f232ec362812709ea1dbc8cb40f58c5a01cc05388f300060014035847b0b1e122c25088fb0ce21304426899b102a03d401f80e501e503d631688fb002201cc03b8003000a047412d80c904821f5480b814500f247e405840f381a20af415f844b04b9029e0398003000a01ac23d858f0916128431680c7027e029c47d8671098221344cd89f50faa205411e8241048a0474058803f01ca0aec65b844d00f203c608880eb8bd202d2072c2c505fa25d41c28078814f01cc001800500d611ec2c7848b014e02ee16282f906260c1408e80a5016e1a7c33484f70501029e03980a700f207440488003000a04fc063806b08f6163c24584a1017604442f480b5100e201442987db157e130411e8ee70cb2180205dc073196202dc05380790006001409f80c700d6004403b847b0e0e02ec05280e38cfa305205dc1d10b1e122c33484f7050e1a34171884d1ada284c4fa84eb0ede06cc2068766814f01cc0018005018e01ac250862d002201dc23d8ca5061e029465884f7050e02dc426895700a2229c4a381a30e0e1e8c3b3843d023901de49d862d1285004e4f9851b03fe004c943407588321074485401b836200f40d74013a3f6188a008c51b125a01cc00d862d00ee004403c801307120df41c38081024623ec0fb8ab28027004403c8073003603c4009807701a2047400180050daa1c5c28d807501f203cc07a80bb014e15e42c485910b1a32ec04080cf0bda4a1c3118159196a0604608802f0baa15943d88ae88177004403c80770f22042c05240a7858a18b439188b9163222a405380a5170a253405b863b060a25d447d40a7858a18b4189830d11f602dc120904880eb004403c8073003603c4009807701a2047400180050daa18b40a980750e4622e445d885311522d8c5158129014e13cc08f8bc5019e143405240a780e6000c002808d19522db49008081197605644ae80271cc502360f88b9080eb01dc03985890b22163465d8081019e07fc04781590a162e6473140118e2e01cc05d8075002216242c8858d1976020406787ff011e142c07240758176006c316808d121e01dc0fe871700e60d8c0538381070602c447d8081086e024450f8ab71946121401386830d762a2a008c0bb003618b4046890f00ee07f403980f10daa004405b80af05420a8c1fe821700460f141fd8945021a32a40908333106620dc03a8aa1132232ea008c0bb003618b4046890f00e6146c38b86ef00ee07f407886d501c602943ff8cbb00221c8c38f876f0ef21bcc4a38053887e1d9a008c7ff044e03c436a862d117222cc42989e5025203ac02980110242251465487b3116d03c6316866f02b623ea075c2270a62122c19980cf07c614345c88ca881c7004c03b80d1023a006c36a86670d3e0b3434680e318c222e465d88a900ea1ac471a876f01d6033a05dc01b0c5a0234487807700e6000c00286d5062a0c3c18480a511f602dc333868d07020874704880f102e222c550852301c5023603b80730006001400d862d239e02042c8808d062a0c3c18480a511f602dc1c58e091382038a046c073239e02042c8807703fa004c0688003000a006c36a862d0a36033405b80bb011a02c412f80f119761ffc05280e311722c6470488fb074208c48d440f1800600140a280cd016e1644068811d0c5a02f42fd80fb022e32a42e880f10f0a25141fc8748822f07f4056813107ee06840dc848281f717ec0018005028a092c0fe862d0ede03c465480ad0262323c0d085cf031e1ecc48d80a5083e1a7c16684fb00ad03c608a81df0b7a43dc0bb408d8c5a059421b838d011902ee03980cd016e473c040859100ee07f400d86d50c5a0d8c05380b102ca10dc046d1ef090a11f465d876f07ee0fe41f48ca9032625140e086910bae3bea03bc01b0c5a004c039800301b6020c05d807905fa01dc05380b1196e094c47d838107160232066c0af1935029e039836b06ee023609191cf010101de0398077019e024c0464077802601cc00180db0036020c05d807905fa001436a862d0cda122c05380a5009e1ffc0888cbb00ee13d480f40a780e6000c00284f7203e) (ReplayFast.packedGroup 6 0x193c052862d0006001428d816102de243c370822702360f3c88c891b027a04fc0a2803711e602c45be84430e160e6418d835c82df0f1431389450b9e0f9c65480ad041232320b0c58b0d1a13ec31681610246189c4a286db0b762eb20b0c58b0dc2089c08d9119006e2dfa07ac073002201dc05380cf01e201e432780a50d1a023465d80930c5a000c002847b0ede1df43c48947128a1c1c64c87670c4e175c2b785f1081a10cc21e8439121e299c041891b023a02c41138081051e0f3c16683690b16074c14c881b100503c6039808d1976029c067862d002201dc001800508f603c447d8161016e03d4040806903d60e140b7876f0f2a02942868ce882df0b6c316800d014a143433d86c30f56251436d85bb0d2246f2006c21d09f619ac00641618c5a03c447d8073011a32ec05380cf002201dc001800508f602bc07c80a509f61e54174816105e60474064869f0482015c2068419083623cc4a3870702db17c43b6416185d219ac3ca84fb0c5a000c00282a10546085c11983c5121e1b841bc8975102a203c40b8a2b13ca22bc1998bc30a5a149c093c4eb0c0d03e6286830d0cf61b1a07ac62d01e223ec039808d1976004403b80a7019e27c4049847b00060b6c07a80a50a1a19ec36180250aca1dbc3d58573005e25141a581810db616ec34883df06c62cf207ac62d01e223ec039808d1976029c0678093002201dc001800508f61e54335868d137a229c4b3906f1c12048c1b6812b156a02c2078c073011a32ec05380cf0126004403b847b0d024004052816701e232c405b80f501020ecc2b440f58c5a000c00281eb01ea0a341b1839d075202c448781450236093207ac58b03d6085c118890f02360f5c13240f1811a32ec05380cf200202943ca84fb0c5a004403b847b05f20c1408e80b7178a1a3445688a514562bcc078894501ea02040f5858b24fe3a2c2eb89470e0e1e5c3b240f580e6029c0679001014a023465d84fb0f2a0be408e8bc51152211418280b702ce004403b89f10766026c89e8ca90106073471d40f18db640b2046c01100e601dc05380cf13e2024c3168003000a11ec675850b014a03c447985ed250e07fc00986230ede1e843dd87ad015a02342dc811100f2251408282c50d3a1b6c34580bd01a2047420d80f511f61a045588b27016e00c41ef87431196233c3e588490566118c11e8363013d03d633589bd048231da078c073014e033c008807719d6029428589f1012618b423d8003035203c465480ad04162bec082810d128a036c36d868b05f20bf417988fb00f202dc335803f047e1e2c1ef88a7114a219457985290e8503c603980a7019e142c008807713e2024c3168003000a11ec28d819701e201e410a87bb1a7618a42ea856b0ade189c43b84d3004a280448788fb00561964040811b06fe0884086813f038e0b1459d40f1824e03c458c81a900e6029c067801100ee33ac052850b13e218b4001800508f6146c0e5816111f619ac17480f5010203e41c28abf108605b20b0c12701e201cc0018005018e029c067850b002201dc4f8809308f61a0443b8b27093615cc0188a1b010204fc0b087db100a08f455f809f06c63b9a093c0f1163206a403980a7019e004403b8ceb014a142c4f880930c5a000c002847b007200dc0938081022a071c03488fb0d0221dc0b08b270ae220144fa84891a3620fc03c816702da0d8c0b8912d0e621eb436689450b8221720b6c073014e033c008807719d6029431680031c4e012c004c94508d61eb40044167858a0b8c65880b6824f01cc05380cf002201dc67580a50a16024c3168211239232d4487836307660ec447d80790cd6088471e40f180e6029c067850b012618b400880770006001423d8807106603c401b816111f601a4093416180e6000c00280c7014e033c285801100ee27c4049862d0d0221dc2b585730ae2286c68d808100f203ac4a3814f8f421d92078c8070fea01cc0018005018e029c067850b002201dc4f880930c5a11ec0a788fb0d0221dc2b985711436346c0408079027e071c7738363225a1e84078414f90661fd403980a7019e142c008807713e2024c3168003000a11ec28d80f9024f020410891c9196a243c1b183b10dc208840908b9700f103e60cb813f022a071c773817306fe01e40918d3b0c4e175207ac073002201dc67580a50a16000c0028211029e32d2053c62d002201cc03b8003000a11ec250848b014e02042d280f511f601b43388127014a13dc7fd884d10a6266c43f8815029e026c89e8ca90106031c02880f90176251c1748cbb222601e205dc587039a02ea0a7c3b1022e0ba403c4127824e18b407a88fb0ce201cc001800500da029c040847b091612840088077025e266c40a81291976053c1b1839f075602c448782451e45053e23d8587002201cc03b85a5013644f4654808300fe178455141298a1e04a20a1c4f309ea1b243db8cba825f122c03784bf197613cc094c7b70d91049e31680f511f619c40398003000a01b40088077014e02042d282c5024e13cc27184e109ee13d40528cbb062a0c0407d82111b3201e408e880d02220904411841b0565049e162862d01ea23ec338807300060014036801100ee029c04085a508f6122c25084bf1336205407d80a5022e44f407c8082822f0d8c1cf82730217091405840fb858a))) (q (ReplayFast.packedGroup 6 0x1cc04280a509f632ec27184f3002201dc23d8003000a023449b802700f2048c1bc80f9019e27c404982e9049217b4009928703fe02b457d876f0f42041449e811101a20f6c08e8ee30836209a0b0c13f20290436108839f23ad040e0398085014a13ec65d84df08f6000c002808d126e009c03c812306f203e406780930cbe0ba41248699095a004403b876f0f421eb4088893d083a0f6c2318845108e2c6432b88091aa22b743818b93010202c40e2922881f312b47db408580e6009c03c812308f6023449b801100ee000c00280f511f20de404240f5895a33f4800867d062632ec06786c509ea161c3b787ab0f3e24f408885bb0d42177c7448e7510f202f401a80c912c636f44838647019b41ac15f408580e611ec0468937002201dc0018005010a02dc057830d01f233ec15080cf1976085c56a899d01e902160398003000a023449b8249004e01e4091801100ee0f5c16d80850cb21994067850d019a1b0c36388450f3e0c043e58111014f04740648ee2810b01cc0918219004e01e416d83d70006001423d808d126e12b4008807712ea205458c899b108a029c04085a5019a033c07a8cbb0a1e1edc09482110c520c042b7928701b6021207ac4f51e85037e039808f002201dc2d2808d126e1d3c38180b1073e057c89e8e5f184d0336286867b0d861b1c3b7879f0602118c088841b0239029e10c82db12ea203c4f2881513362d8c08d8069165a1494297817d098207ac0678ceb1975009e039812308f6023449b801100ee000c00280a7016e033401380a5194a23e410c80de804f01cc23d801100ee023449b8123014e02dc0668103004e02c400180050d32043447c83af01ea020408d814502c205bc0bb80cf0b1e01ac27b817912a646720b7c07300060014046893704a212b400880770de615b42ba870717b20444214842701062b1c483416180e6023409180cd08f6004403b8937014e02dc08180270162043447c830f075e196432e828d019e00c444a8176821b01cc04689370d32000c0028251014e02dc256801100ee086432f82df12ea20343eb86f30e06044464c85f10bd6020c65d84fb2469040e001800500c2024c0478091019e020447c86650b1e092410c827101be2054052899b09ee4072013c01100e601dc1cc870b019a048c05380b70006001423d808d126e12b408188f90432009c06f80a50d32197c16f8975101a205c4578161197627cc10a87bb184a1a1c2858105208a04320b0c4fb246a1adc041876f0efa10dc3b3811081bf0c54094864f0f721b2465d80cf09e63d0c4ce8ad4804f01cc05380b70432023400880770006001423d851b014602b40138ca9156a0f8c090808100d2058405283150252193c65d80df019e161c0c3416180e6000c002806908f6048405380b707c6086404689370492004403b83990e16197c16f827104da2054407868f16c6279449e8adf06661ebc65d86cd21dd040e008807300ee0e6438580cd0006001423d808d126e12b41878ca501ea05dc0528081019e040c34c865d09ee163c0358029015a40748d48a9719522134429823d023a046441187f5019247fc1598d1f0ede103478940cd80e6048c001800508f6023449b84ad002201dc1b180cd11f2024465280a50d3203d4040836901621c2c0bb80cf0cba13dc2c7806b203a21344118103005246a454b823d023a04643eb80c923fe0acc3ec876f0ea2175c3b28110820701cc0088077194a029423d808d126e033c32e84f701ea020400180050b1e40744268699061e024425681031976144491a8a8b03fa020a081c073000600140468937095a004403b82150f76223c0818485022202f421b812780a2020a07acca5061e024400185a5041e317c8998ab7005a009c34091a91516040c12f8511057203c63dd8484819b0044039807706fe0d9c04080b1011e3912053c08d002201cc03b80af061232c415088f9005a029c1b1837f0102169489940a788f601cc04680af06b60ff449e86df07f632a40908003000a24dc1848cb111f20924150802d042e0f140088077066620cc58c8ad5019e27c432780a50cbe09c40348081076244ca046c01100e601dc23d862d014e033c0468cbb01e201e432780a501ea02dc0578309019a0d6c658890f02e60f141fd83eb07fa23ec3708ca9123625142de81210d161e244c683d281eb01cc0468cbb002201dc05380cf01e201e432780a509f618b423d851b0d1a03d40b8816102e6473c313816f010225142c586db0b761d0c46588cd115228ac09386b482e70d8c0788079014e033c316801100ee243c0b9808106fe0da447d80b10e1605da0b9c62d00e6243c1b180f100f2029c0678093002201dc533857502be05dc058836711f5058607a8073011a32ec0088077014e033c07880790c9e029427d89f10c5a11ec0b08081239e0ec4899913b121e026c08780830dc2089c65485e1039a0f8c93f8e43066505860b880f500e6004403b80a7019e03c403c864f014a023465d80930c5a000c002816103a6077c4798ca9015a05cc47d8681061e39ac1d7828b04be1c2c5cd81778d0227c428d8ec7225905ce034800c82e301cc0088077014e033c07880790c9e02944f880930c5a146c16282df11f61a041d78b9b051a00c444a8ff482c311ec039808d1976162c07a801100ee029c06780f100f2) (q (ReplayFast.packedGroup 6 0x3e465481df08f6162c04680bb022a006c49e85bb12f221f455f8175028a02c4385813d074a10341ae83211232064c06640f9815a04c474d40cd881a01cc0088077011a009c0278079239e020405d807f010607f465d847b0c4e24f42dd858b0a36173c00d8c231952077c08a897910fa2afc0ba813d038232bc2f8811d0846044205dc003000a01840358069019e23e41878681173501fe0398cbb08f602340088077004e013c03c8627127a16ec8e780810b16146c2e7801b000600140d480c70bc204fc0e9860b10f227d40d681b30316103403f8919031a32a4056820902620fb203fc3e90781013e0398cbb0036009c00880770006001423d804f00fe32a406680810b4a023c1d5812b030a44f455a813d0ae6020c05880c70bc210540d9880b133249fc05d84f309f6033c052867b00490336027801b00e6000c002847b011a24dc256801100ee162c900887d157e2db41c2836f11f202c407a870b014a1a640b38105019a020c088844f02d901fe0398cbb009e006c0138003000a11ec0468937095a004403b807f0106031c0428081027e02d447c80f5014a1a6408240b584920e140349194813712b41b183a9072623e40588069245502161d5809a80ff01cc65d804f0036009c28d847b011a24dc008807700fe391c040407f83e202b465d8003000a162c0428e2100fe16e43d5879712f20294088887f09f6177c58c8f3f15ba241c47c80911781021665d858b03e204c40568003000a24f42e785bb034e25e42008999016e21245e788f9012203d45e080a502321a6427d8bbc80ff1b942028746809f0044039808500ed006e008807300ee013c03c801b00fe32ec042c1d903d6079404180811c8e32a203fc04f00f2006c0e2876f011a004403b89f3185e04443bf8775014a24f4287928715f6020c03f8ca8809f1dbc013808d002201dc313893d009e32ec3ff8c2f014a1dc4088404f80e602340088077004e189c49e876f0006001423d8937095a1e243b980a50222329418a864f0e0e013c64c88f90d92033c08e85d709e63d0c064925880371dbc013808d002201dc28d801b19761e3449e80758dca330200dc76f004e01cc23d808d126e004403b8003000a27cc61781110efe1dd4052893d01ea143c09486e511f24a1c16283010e8e0924041811d00ea10141f980c702823b8c654891910520634404801a804f004403b802700f2021405280f9016a1dbc3ca877f197630bc08840f980e6040c041808d01f223e40138079002201dc0e581d1195202041d9809a816b01cc081808308f6000c002808d126e12b40138079010a029434c810519760504008807713e6031c07c88f902ce0244091810d09e613dc06788770ad615cc2b88a1b01021f8c09f814f022210744f680b48283004403b85d70bd20444383814e821b0044039807708f6000c002808d126e12b40138079010a029434c81030106041465d89f3018e03e447c81670122048c42d84f1107a22b435b86590c96197432380cf0a1621dc2b98a1b01021f8c0a08b47016240d4088410589f607642f0923510f249fa081c073010a02940138079011a03e447c816708f624dc0088077000600140818cbb0f2a043406681110e0e17c43b287970209033627d8699095a177c93f887f10f222a479f885b12c61adc48380bd0c8e0be4066410d80e6040c65d808d01f223e4048802700f2004403b81c503d63964040410580e60214052802700f2040c65d8795011a03e447c8167126e1a64091801100ee000c002893d0f7e0f6c38385f10eda1034228844f023a02c4064824f05660d94413410380e6023407c88f901220214052802700f2048c008807708f627cc2f681ff1cb202043f1810509e6004c943862315622bec3b781030b7202dc49e884107ae1a3c36f8cf6820b07fc0398085014a009c03c808d01f223e40b389370d32004403b8105021a1dbc3d686b71af224f432e868f019e02dc2858ab0821b04142f6801100e601dc4f98085014a009c03c808d01f223e40b38937250e142c067865d16b63c740884105811a009c039812301f223e40088077012207fc72c87e3010227cc04280a500f211ec49b8003000a22b4454899b108a040c943850b019e163c035919c820707fc0b380910ede1e843d68111127a0f6c71384631952106c0568bc1120d03e6039847b011a24dc04280a50d32009c03c812300060014256801100ee092417483790cbe03e406789f102060414041810d1976142c943876f0f421eb454086b715d6044449e8035115a22a41ed84f1108a1d54231410d80e604140418103002201dc23d8003000a023449b802700f20214052812306f203e406789f10cbe0ba41248699095a48ec3ca88ad114e228c5408aeb12ce00d403486f312ea3bbc2788081042e086408885d702b202dc3b68765182202bc15284490f2e1022082c10300e6023449b8085014a1a6401380790006001425681051976461c91d410580e6000c002847b011a24dc2568085014a009c03c82e902460de432f80c702c2020407c80cf0126092434c801100ee142c08680b1082a052c5ec870302221e842f58f6e82070044039807708f6000c002808d126e009c03c8085014a048c1bc80f9019e27c4049865f05d212b427984e309f632ec0828083020605840408f6f0ad615bc0108e62820b) (ReplayFast.packedGroup 6 0x23448c801100ee013c07a811100261eb449e87370f7601e405a87b7014a043449b86a10036208c4b187590eb6194c38185d709da17a477180b10106315448340cd80e602340088077009e1eec03c87b7014a043423d893701ea0444350801b0006001425684b5019e13dc8ff803900d62bac04086f301bd0216039808d002201dc02787bb00f21edc052810d0036000c002847b126e12b4279850b0c3e184c30c80cf020a197403091fe802701cc23d808d126e004403b804f01ea0444350801b004e000c002801300f2473c1d286270ffe2c6c040893d014a02dc05d868f010a13cc28580cf0cba163c90386ae810b08544f9851b1a7631142ea8195015a04c444f401380e6023448c801100ee013c4f98003010a02942878cfb02524a1c05b8301032a036c066801301120202042c01100e601dc02789f3004e023449b810d010a19640a0c65f0cba23e406783a90a1644b42b88024821b0ba40b388f8810b01cc0468937002201dc02780f502221a8400d802700060014256808511f202441d482310206241c17c828d05061a0411e8253019e02c427b870315d5040e013801100e601dc1d4808d126e013c07a81110d42006c0018005095a03241278ee3104a20ac43688af0de61adc89684f7019d0216008807300ee013c4f9801b004e000c002847b011a24dc2568ed7019e142c9438083032a031c009808501020e140b040f58f4230ba066c0b5002201cc03b804f13e611ec04689370006001407a8ceb0a1e04a43db88f9019e4a1c180824900d20e143328083023a031c157407f8d1e1a6439b87411196230c4548963129e191c3ac4013811a24640278013016a01e410a801100ee013c05a80790f76009c1d2840d00fe12141878102816b1034027801100ee103c2088083022217b43838c0280ff004403b804f13e61ffc2878d9900f2104408840139952023448c801100ee013c4f9807f002602d406680a50ffe143c09487b71b320c049438454819b01cc65480b5009e006c013847b011a24dc00880770006001435480cd11f2040c03c83cb05d23b5c0678093239202041c28d8515b9040e4f9851b0c4e1eec08685d50c561cac2858686819b146c039808d126e1a6465480b5002201dc02789f30036009c0018005095a0ea41188a1b0102033403c86270f762c6c08691a9017624f42ea862b016e17b4395823d09e61a3c04186590d5e031c09f881c819b01cc0088077009e286c040808d126e1a6405a801b000600141e5816703ba119c42388090206020c6c380d1023a093c0664103818e04fc0c681aa816b013c00d80730006001423d808d126e12b40088077038a085410881ff00f2020404183cb018e050409f81b3016a27d447c883f19fa119c0b380a4802701cc046891900fe32a40088077009e27cc00d80270a3624dc00185750ade040c0a7810d014a01e434c83cb002623e404883a90462059c0b687ad0baa041410881ff02de11540b48f19056e0a0a082c07308f6023449b8699002201dc02789f30036009c0018005095a05c203fc0731952004403b804f13e6006c0138003000a146c23d808d126e12b403f85750ade053c08886a10206029408680790796004c08288f90122059c0b687ad0baa05bc0b8d1c90c460204279850b242a033a0b7c23d0006071410881ff019a094c0b4416d80e6146c0088077004e013c4f9810d00f2059c1d4847b011a24dc0a781110d42006c0018005095a1ccc397912d0cb21b9406785d509ee45cc312806b04220202086c627042a1eec2ea8624820b01cc654807f020602940468937002201dc02785750ade053c08886a10036009c0018005002623e404883a90462252c0b3809f0512047406786590192093c15984f71431004e0398ca90796040c052856f009e006c23d808d126e004403b8003000a0ba476b80cf0a16004c04180c7028206340e589eb0361040e2b7813d002201cc03b804f13e6000c002847b011a24dc25687ff01ea143c3db807911f2004c3148f6f0106071404080c7016901fe008807300ee013c4f9801b004e11ec04689370006001403f80b10206041405287ff01ea33ac094807911f2033c16283cb06da361458341058006001412884ad0d3204141d283ab00f202041e581dd021a0332082c1050d32000c0028251095a0514086811d02320324159882915c201ac03480cf11f208c404f410d828a09444a582bb058623e416280bd06e6197c809410380e6000c002847b011a24dc0588251009e009c256801100ee097412f810301220ea41188a1b05f20294040828d057e1a640a28681017a0344067808309ee01ac0a08ef480ff00440398077009e27cc00d802708f6023449b80030e160e4c1b0835d00fe01e41e58103014a03e4082c081011e22d207cc1dd01f1040e00280f502520c0412d40f9847a000c0028699019a094c47c838515ba261423240cd8006001408e8119019227a203fc2150f76088c19a8480809f006c013851b00e611ec0468937002201dc00180051976013c03c91cf074a189c040893d0b9e162c2dd807f010607f405d80f91952077c08a897910fa21e455f896302ea04f40a280b10e16033421b835d064224640c981c1195e175c2f8811d02221a9439b875a819b0044039807700060014013804f00f2473c0408cbb0a36189c2e7807f0106))))) (q (q (q (ReplayFast.packedGroup 6 0x21406080df126e015c03f80a506220bfc18588fb01ae047405b80650cde313c12086a7043a020c672842b168901fe28d8073125a24dc36a888f022200440428003000a13fc3bb869d0cce1adc07c88ad114e033c5428a2900fe027c0408591017e1c6447986f302ca313c15a8a06813f025c10991d680ff1b541b1839701861644040405780e6037c49b8717111e04440138003000a004404280c1013e03c447d807f1586029427f87770d3a1adc40888a7114607144b38057090a0d8c1c689750442048a02bc69d081a10d402a811d008e015a04fc6590cce027a078c3950a3601cc49680df126e1b544478111004e00440428003000a03c405284ff0eee1a7435b88ad114e2a1451480f9019e026456280810b2202fc06188f3070647bc09140f989fe019c250917281e303046f386c9019e13cc03384a109163ccc4b9884d038a015424240df8e2e009c05d80a501be2b0c6f386c90cb201fc06784f3009d037e03980bb014a223c08886a10dea000c00284ad0c5a004404280c106220bfc47c80d7023a09243318c4f1096020c4158d80817701cc44781110d421bd40018005095a18b4008808509fe1ddc32d8aeb2102092412788a311f2047417b80b4804f01cc00880850a3624b4162802700ee029c05d80a505ca0b6405b811d019a02c465b80db84a6032a066c01b02461b64001800506d60334316865b0dfa23e4117829f07fa24f425680c50f0622c438d40cd8036048c1b586d9126e23ec117829f078a0ff41fd83eb128a32a448d831d0f061a2c2e081210e86232419640c58cb61a6491140bb80e6009c03b82c50006001400880850182146c4968ac31bce1b2432c807f019e13cc2c680670942130c42688530fea22e402780bb02460314058888f072a044402a8485042608340408ca9070634ca02ac435086e047402a8082818b146c49680c50de61be46108946817701cc162802700ee2b0c32c807f1bce033c36484f3009e24dc00180050022021403380c10a3624b400d83a1016e1a6c65480a900e207140ed8ab30101013e0398003000a1284008808500ce146c496858d0986214c45c884d018202d405886fd04a2031402787d502462acc0a28080816b01cc0018005111e04448fa823d049e32dc08e40a7858a0984175807f013f2b0c052408591ce18b4472407f8d12379c3424027858a01cc00180050a3624b400880130246009c05b807f0c5a239c04288fb05d60b441108065014a04745618ceb0cb2033c250812f1336205404680b1086a0afc06a82011f0102361229250810b27cc00880730a36329411783af053e0a841fe801f0de20a3439786810ada1454747407f80e6004401380b7002627cc1628003000a146c49688e5126e01fc05284ff05d623e411783af053e0a841fe801f0de20a34141872f0d0208f42b680cf0a2a013c314407f8a3601cc49b801111ca004c09182c5000600144968ac319d61b246528659096a033c27988f904920b44483804f00fe02041d8913b1d3e057c06a8d9c80ff01cc00180050a3624dc124801111ca019c07a81110d4212b4060892d0236163c1bf8f61111204f40a285d71e2e02c2027c4ad0402084c0418d7f0101009e013862d11ca0b74172804e80270b1400d80b7004e18b4472801305ba013e0528ca511f1009e47382dd05ca23ec65280a480370fd4119829e80270b9417580b7117e23e2008c073002201dc0468027009e004c00d82c502520294086811900f210bc1d2821501e1006e0098073011a24dc0088077009e03d408886a1004e000c00284ad003601e48e783a50ffe08543dd83e9010202948888481017623e4216865f22ee02c200dc01100e601dc02789f3004e023449b807f003619646cd81410149006e03f807308f6023449b801100ee013c07a81110d4227cc00d80270006001404288f9013e033c76b80a50a1e04a49438301010604740639267070a0db404091c50161027e039808d010a23e403f801100ee013c4f980270006001449b84ad0126142c04f92870102020c1c280c702c1021603f804f0036009c0398003000a11ec0468937095a004403b8091075208c467e809f014a0204081890705f20a3434080cf09ee01ac8ff407f80e6004403b804f01ea044400d8027011a24dc00180050f6e1eb4052893d00fe033404980a711f21a045e68085016e20ac347916e814f01cc0088077004e013c03f80cd0126027c04087b7014a023449b80f502221a8400d8003000a12b41248add00d20e1440a880d22ee2a0441180b109c605847718ae10106241c09e85ed1865027e10891c8810b024c1d482310d02027c146823d05f2029a03fc073011a004403b804f0f5a24f43db80a5010a004c07a811113e6006c01389370006196432f865d11f2033c04883a9046221dc5e68565013e0a342b980b7005e0be450d83df023a097c040841b01f20c8465483f10685004e039801100ee013c07a811113e6006c04689371232004c3db87bb0f5a029403c893d021a02d41e6808501b620fc23381c501be197c32e88f9019e024443b8ab10ad602dc31185b900fd037e039808d1232004403b804f00261eec03c87ad127a0f3405a87b7014a043400d80db107e119c0e2846306c620344518085126e03d408886a10006001406686b10d1e02dc65a8ab101022b7447c40db80e6) (q (ReplayFast.packedGroup 6 0x11c25682510092020402b802700ee03d406f83b1022244ec38186a1010621bc2f484f0804f015c03980490102084c02380550162009c00880850006001438b80bf013e0284067868909f20c4402740a18a12028205fc07300aa02c402386fd0e2e015c02480810426167c001800504a212b40138011010a030405284ff0d3221bc57584f10eee175c08886290eca14542b885750205027e37e862d15861b0c17f83110a12047447c80cf0d4a0dd459f405780e6012404080470c5a196402b80770cc2198c32d80cf11f237f4052405784260ec409c8e9e809301cc001800500aa02c40238251095a18b40138011010a030428d8063028a1f5402487e1101a015c05284ff0d323d1407680bf0fbe23e40ed80830bae32a404f86590cb6197403b80cf13e60ebc69880991d0a351c2ba88950de234840f98031005e0c9c1a1409f80e6000c0028145002202140318251095a030493d8f4d00ee1c0c07a811080af01cc001800500220214060806300aa02c40238251095a05143ea880d0c5a009c04f86591142015c47c84f306221b2204fc62d15861b0c17f83110a12047447c80cf06e62c2a02bc0730006001400880850182018c02a80b1008e094425681450faa20343168027114223e46528dfd062201dc02780ce808f01cc02a80b1004e000c0028011010a030428d893700fe011c03b8057019e166c04f808106ee018c0a28105014a379c6fe850905fe23ec622811d0cde2b8c041842509ca13740e78aec820b24b427f8667243e32a4026894515b21e0c45480aa813f01cc02b80cf0b36011c03b8937004e000c0028011010a030410980a109e614240528667020a027c03288fb166e15d42b781590eca020c088805111463c12082c073126e011c03b8057019e084c0508509014a199c02a80b1012e3afc091836b0a3624b436a849b09ca139c08185750ade05643b2808302221ddc5544103812e084c2cd8b3703021a140178efc8143025c2cd86290ad615bc0108180813f01cc02a80b1008e01dc1098057019e025c75f812306d6166c0018011000a01fc49b8027010a030404f87d5114620346ea88fb1bfa2cdc05285750ade199c78280a0813f01cc02b80cf012e084c2cd804700ee24dc02a80b1004e000c002851b027a052c59b818111e623ec0178125188a17b43378c930a12189440b80a50d0a17544578f05112a39844a3405780e6011c03b80030022001402a80b100fe24dc01380850182146c496806709f21284799866d020a21344cd80810faa20542cf813d19262cdc47d404780e6000c008800500aa02c403f8937010a030428d892d008e027c06f80571952083408180cf0916041404083b1024a3a7c806813d11f61f54338884d097d04160a2858f0faa21345ac410380e6000c008800500aa02c403f8047013e021406f80571952083407a811113e624dc01380c119d6029434e80f1010205143ea804911461f7c5e185d70ee23a144a240f18762049404b8a1e81bf13fc27c80c3814a33ac067409f93e601cc008808500060014032806700c623ec0678081075e2cdc2ba912c80af01cc02a80b1004e000c0028011010a030402b8081028a076c4ed407f847a091412588fb023a0bdc8aa405780e603d408880550162009c0088085000600141d8821322763a7c041813d0bd210a40e48aec808f01cc07a811113e624dc02a80b1004e000c0028011010a030428d892d0076011425084e509ba139c0678ceb014a015c47985ed0402189402386f30aea01fc65485d50c4e048c04f8081012e0ec4656409f83b6045407687e506d236da03fc1f30b96246c4a284210ee22c3c5e1404780e60044042802700aa02c44f980f50222000c002803b008a139426e84a1019e015c4798ceb014a139c023849b126e146c4968c31010201fc1b183a5075e048c47d8221023619ac5078b3b01e2486203fc0730006001425080cf19d6029427384dd008e011401d80f5022227cc49b8011010a146c4968733225a196447d8a0f06e602dc1399219102a1dc45b189451dce33740ed8ca880af000c002842915da07140e781c9010232a404b83b1024a062202ac02700e6000c0028011010a0304447811100ae01dc4f9870b07321ccc32c8055014a13fc34e80c30c5a037c067912d013e23ec040806501f201fc24d8047245a020c05f8457238103e6316869d09fe1f8445180ed0d6e3c54078c1db0ee20e8a06fc0c300e600440428055014a13fc00180050a3624b403384a1091601fc4268ffa818701cc008808500aa029427f805700ee27cc1cc870b0e66196400180050a3624b449b84ad00fe213406180cf00ce46048ce40c380e6015c03b8055014a223c08889f307321c2c39986590d3a009c008808509fe000c0028937095a01fc45186b70ee224f43138123101a44b404f88f9010201941bf91a680ff01cc447811100aa029434e8011010a13fc02b807713e60e6438587330006001406080510fb2020c2eb8c4502ca14542638f1680ab01cc02b807713e60e6438587330cb21cbc4478111004e000c0028011010a030428d892d19d6329425a80cf00ce13e425080550916148c49b88f916021a84124884d0fb21f542eb888680ab13e425f8973109a255c0e280550fca121424080e90616348405b80a91951015e039888f0222009c00180050022) (ReplayFast.packedGroup 6 0x564479404b809a01cc0248081008e24dc28d892d000600140088085005623ec0328055102a266c3fd80cf012e1c5c013807902460ed4025916d03aa020a026c0730092020402389370a3624b400180050022021401588fb00ca015440a899b0ff6033c04b859f004e01e40af8c5d0246012c0e281e103020494654404b80e6011c49b851b125a000c0028011010a00ac47d806500aa20544cd87fb019e2a14027802700f20b9c02480810b3e013445c884510662ce405280570ede012c0fd80a080af088433786d50e4611ac4c38527078a0f1c2068f2912360c6c1df405580e60124040859f002202140138079008e00ac47d82e7126e19bc001800500ca013c28d892d0daa324c4ba80b1044219040af812318ba04ac5b38097038a07ec067804b09f2407a026c66f00e6000c0028011010a019428d892d1632214c64989750ff602c411080cf02be048c04b8c5c809301cc0088085004e01e4023802b11f60b9c49b866f00060014032804f0a3624b42c88055117222ec58c8b6318b23752015c073008e24dc01380790006001400880850182146c49680490102079c031804d058a0bb417080a5016e08bc15080a30056015c2cd80cf09f201c2026c51b00e624b402480810b22000c0028011010a018c013807903ce013c02389370daa013402a86590c5e199c33680a5019e14245fe86c70ede1e943d8830705f604444a280b7023a0f7c5bb852d1189015628d8073125a16440138079002202140f3804f008e24dc36a80030e461c7c3b7877b00961bcc06c8946809b146c039892d009202042c88003000a00440428063004e01e40f3804f008e24dc38b88b9117628a44cb885316c6210c59c87fb02fa2dac05280cf021e046c0a2859b00aa2ff409180b100621dbc3d8838f08d61bac4164049809e146c4968047126e1b5438b802700f2004404280ab016202d405284ff05da1e4433380bb128e17ac02489450f361d943b4804d0de61034654871b03c226aa024c073008e24dc05a80a50cce009c03c8011010a0bb4027851b125a1a2c56c88a7114a22a45148af3108a297c73f8521195225a410380488177199c3c886f91a823c0205ac073015602c42cf804f008e009c03c8003000a004404280c10a36015c24a850917fa19fc363876f0f4a1ec4162830705f604444a280b7023a105c1ef824b0d4e2fea02bc04f0a3601cc4968047126e1b54013807900220214001800500ae0154067858d00ce13e47998d9510a61dbc3bd88b9128e1c7c2f58f82815701cc04a859f009e146c4968047126e1b54013807900220214001800502be0e6c62f8c5d030a07141038123021e00bc65483d900ae02ac0528055096a033c60f806709f228b408840ab89fe0bb43c891b908d618ec4f340578cce19b405280cf00ab14245b2404f808e01cc013807907120dc41be8387010202c409188fb0b3e02d2023c073004e01e4001800500220214060862d008e1964322864b0cb6198433180a5019e23e42cd850917fa1b1c3b787a50f620b1418382fb022224f405b811d07be106c15987cb108a2f4c23181e701760202023c07300060014256862d004e01e400880850a3624b402380a5009e02042cf80ab017601543d287b1022224f435086f50da2015c38d80cf1172142458c902323c6093c47c811d05f619fc36340bb80e60dc41be83870162048c47c80b582be025462e4055815601cc02380a500060014256862d0022021428d892d00aa044437a8057019e14245fe86c911f20b14032922080af163427c8721137e48e202ac0ab00e6000c00284ad004e01e400880850182146c49685eb0eca1da4379870d0162094405a86a500ae04740ea8054816b1f5c44988b124f102ae0398003000a12b43168717004e01e400880850182146c3b7877b0f0e044449e85eb0eca1da402686f30e1a103465480b103c20dc4128805717b221b40a5882501062e3404fc4510239015e27586a5150e047402ac4510105013e0398047014a000c00284ad004e01e400880850182146c49681e70712018c91580b1009e1dbc3bd81110e1a3082027c59100c60e240f384ad0c5a129c8f080cf23c6142447c867f0d8e1b0c17d87a5023a044412786a2808f01cc0018005095a18b401380790022021428d892d09fe0bb43c886992102480c45388a31152033c4b380c5108a478c05888f9008e02042c88c46808f01cc04c859b004e01e4651815f073645b41038c5d010632a4091837d16f5009e0398011010a000c002851b125a009c3b787a90f7a1eec3da8111014a01dc02780810b22011c05880550c5a12b437a865b017624f416286d1016a22c438c405580e6146c4968011010a009c3b787bb0f6a1ea408887bd014a013c0408047016201dc2c88003000a018c34e84ff126e251436a86670d161abc45688a7133628a43fd8723019e0e2c1c188fb0246026411888bf152e02dc06b82e5189e4704041404780060014031869d09fe01dc37c814506ee011c49b89450cce1a2c69580aa809f01cc01387a902221ef4052869d0022021427f87bb00ee1ed43b7851b125a167c10991d101621be40238937128a1b54333868b0d5e229c514871b06ea0dac47d80499566048a023c0770cb6000c00284ad09fe094457582c5014e0b9406680b6804f01cc00180050022021406080550162))) (q (ReplayFast.packedGroup 6 0xd241a5834707e63a92013c87d145221fc429851b00e624b40048cbb0b12005c0918011010a13f4001800500aa1c8c77680a50cb224dc85b811f0196033c11880490132020409583a70ad20d2c14482fb1d45005e03980091976004404281ed09fa000c00280c10a3624b4194801700ee11c437785890f260df4025805700aa029402881110bbe39c41a6887f10fa2664058899710a62afc5148849004e2bfc38e8eed0102196449b90b7023e032c0678045073600ec2b4885b058a1d4c75640558f2616240f684fd05da435449b83410cce22ec6308a2b223d01463c985890f321d143a385b9078a18446a689991092196423582c50d89012e1be87930b1216ec308887d10f628a45798eed12d2404449b404583da13f40608044809307b427e80c100c64664022cb6f01ce0b14170802f814600ae64f80b6802f01cc0048cbb002202140f68003000a146c4968017022200ac065802f0102018c01387f5132e2ce45b780a5058a038a017c0190e0e01cc0048cbb0022021400180050a3624b42d283b3012a30040528517008a020c2f881590aee061425a802f0d021592022c79503da13f42f0927f10fe21e44cb89f517262ce2015c073002e044400c8707001232ec008808503da13f4001800501820de403282e701da1f944cb8967108a118423483c507ae0f643b780b719521d9405985d70be20a94041821715da010c13540198e0e01cc0048cbb002202140f684fd0006001428d892d081a1d9c3b6876f0f3e175c2f880a524fe0354041887f083210544cb811d01622ce4161806501b5005e03980091976004404281ed09fa000c002851b125a177c3c0927f10fa266455f8849002e020c013808102b2169400c840d082e106c058811d0e160e7c1b091dd04a632a406583d906f20b9c235401980e6146c4968003000a00440428009197613f40f687810bbe49fc43e8abf004e020400b808310fe011c052899910920064065837905ce11a200cc67d0031009e0f6837b0b16018c6ab4019876605642d291dd012a32a40c283d9005a4104233401780e6000c0028011010a002465d84fd03da177c28d892d0f0249fc43f8047014a21e44fa8997018210740d98b93008a052c09f80ed009602c404082c50cfa0e6c36385690a2500260398011010a000c002802700f200ac03b89f301ea037c088804902460064004836306ca0de41bd80b10102057c74e81fb040e020c65485e9083a0f640658051014a1edc00b405185da1dfc0238e38801300640398049024600ac03b80f50222009c03c8011010a000c002851b125a002431686a100aa033c67580a50efe014447c865f10210146039802b00ee01540678ceb014a0044042802700f2146c4968003000a03d4088804902460064004862d009e12b406f80c10132026c422883f132e0144076808300c602041d9916c813701cc02a80cf005601dc34080f50222009c03c8ceb014a1dfc00880850a3624b400180050092048c00c80090c5a013c4f98f7f08d224f420b87ad180e02c202ac073002202140138079005601dc28d892d0006001407a81110092048c00c80090c5a013c35084ad01be0304033805d245e27843f280810bd2259c041809b03f6025472c404f85da0b9c17080a500aa23e2004c00905da0b9c17080a500aa23ea004c9370dc2037c060804f1066211400480a50f6e33ac06780670942122c02e89730fca196431a867112ae1b1447d8b59060e149c59580b680133dfc3bf8008809f037c4cb88a900ba3c04061401980e60124091802b00ee03d408889f3004e01e40088085000600140e281e103aa079c6548083010204948ee85ed02b240348e38363030202c40308097082e12d40678c310e4a1c9c31286290b96145436282c5009a015c02788451632026c00c8936813718b458388f880af2514316893c809f1dd450e404d848a094447d4049805601dc01380790022021402481e103aa079c65480830102056410d404980e600ac03b80f50222004404280df004e01e400180050182146c49680490102018c02780cf009a1284041813f0bd203ac4ee880705da0b8402580a500ab02dc3db8ce0809f000c002806301be030467580a505da2ce43f087e50fd6208c4578f0116b624dc32c86490c96197c771809b0fa223e408e81450462026454e80b0809b01cc001800500220214031802b00ee037c01380790182146c49684b5019e48b4250858f016205141b78ee124561fd48568936809301cc015807713e60eac0248061012a025c026808302b207ec74e404d80e6000c00280cf094212d4015807701ea0444008808501be27cc01380790182146c49685e9083a012c40381b3027a052c74e80b10e163c5c30a804d0c2e1a1c612404d8f6e309432c86c9058a25c429189728097265c42d80ed0d420b9c47d404980e604ac0158077075603d40888011010a037c4f9802700f2000c00280c10a3624b48e48185156a07ec09e85750162020c20b85e90366201c4298047014a1edc6758c25019e196403384a1097e148c2614047932e030459c869d0076216a015c073004e01e4001800500220214060851b125a011c49b802b11f6019417380490102167c02a881513362a143fd80cf012e01340588245009604ac02780ed09ba2b8409e814b030207ec479404f802202140e281d50302) (q (ReplayFast.packedGroup 6 0x2e8a024c0670b1213f402480a50f1e141c03740498942019c25c84fd00920b14188804b0d12395a024c6c90d8e1dbc32c904724fd00be008800900e612e42898003000a12840428067004e146c4968cbb003201dc2c4801700f213f406081f902b200bc0248ca90b7a0134065831115661b24091876f0f4e410c4bc81111ea624da026c4b900ee021413086791bc2275418580a9016d012625c851300060014250808500ce24b465d80770b1213f40608125008e032c3448de10cf21b0c4ea87b308ea028c8f34047875a02540bf402f80e6000c0028011010a019c25c80270032005c03c8009197613f4060851b125a0294341806f12ae1f9407682c505d62adc06540278a3601cc49680091976006403b8589002e01e4008808509fa000c00281c503c6075c0f48ca9010602040928159004e0d8c1cb83ad0162032c0268047019e128433c802f17be0bac0524047948a025c0c0402f8972128433c91e51bc1009e03980091976004404281e90102075c041815903c632a409281c50a3624b400c80770b12005c03c84fd000600148ee817f0696158c6058061003e025406786890196128433c84c312ae266c4538815004e02946f086c30f6611d48f3402780e6006403b8011010a002465d84fd00060014175878f1e0a324c02d81110162055408e401980e6005c03c800919760044042801903ae07a40418081076244ea00cc04700e60064091801700f200440428009197613f400180050182146c4968049004e033c289805501963294052806f12ae1f9407680e7058a0b94017406f8b0e12840378c63126d01562c384a109fa030402a80a505d619dc4b985ff091624da02ac4a109fa03043dc86c90d860b1417f865916de04744b880518fc209043ea404989fa03041b18399075e0ec405880cb010201342c5814500a246543fa87f909ca265c4cc860901da039c2dd82eb05ba028c02b80a51bb602da013c04700e60064091801700f2002465d8011010a000c0028027019601243dc867b199644ac36280b70e160b1417f80b116de04741b3804d0fca259c31f404980e6009c06580470032048c00b8079002202140048cbb09fa000c002851b125a029428b82eb16de1f943f58abf12ce26640248051010244ec65a8083040a178465485d124fe08b43b7877d00ae04443a4846d0ecd01462c58fe6809327c402380730032048c00180050e1615c405880250cb23252013c9f1003201cc00b80790012004465281770132009a023c01900e6005c03c800900220214001800500c2019403380cb019e32941d7817713e2009e28b857110ed0066039801700f2002465d8011010a000c002851b125a0e940098019004e033c02380550096018403280630092032c04087b90256145c028405580e6005c03c80091976004404281c503c607a465480f10101012e27e927f12fa2dba024c073004e033c4f8801700f20e94008808500060014030806500c6032c040912d025615d455c4047802e01e40048cbb0bae177c64e8110804f006403980091976146c496801700f2189c02b85bb0022004c1d2808509fa000c00280670b0e26ec041913b010207a4760805c803301cc00b80790c4e015c0088013010a002465d84fd0006001428d892d0ede1dcc3c48111014a1c1c64c8ca5009204d43b385f10e56032c067840d01061964032858703ae25c45764017801232ec28d8017024600643b787930f1a01dc03a8056803301cc00b8123001232ec008808503da13f400180050182009c1b1804b00ee011c052851705da0064076805d00ca018c06780cb010204ac030805193e221dc2b98184803301cc0088085004e012c03b8047014a0bb40048cbb03da13f400180050182146c49687e10fd6208c457899924fe175c27585df0bc21adc5e18111010624dc38380190eda192c159809e80970d8c03980170246002465d8011010a07b427e8003000a030428d892d0b120e241b88387010202c4065812b012a057c118834b092a033c01980670942028c4ea80710cc224da023c02706c601cc00b8123001232ec008808503da13f428d892d009249fc43f899700a2011a024c0091976175c2ef81110e0e1e7c3b2404780e6005c09180091976004404281ed09fa000c00280c101da0174030806500c6033c06580810cf608c4095916b0ad22ad490d402780e6005c09180091976004404281ed09fa000c00280c10a3624b40138077009249fc43f8999132e212402380a500960444028846901da017420b806100c6033c058808113e23862028c003000a0b1417382e1019602dc33e804500c22b42025c047014a00440428009197613f40f6851b125a012493f89991092009c03b80190f3e11a416282e70d8a19f4065404780e600440428009197613f40f6851b125a012493f8999109221fc013807700060014176804708d20064088404980e6009c03b80091976004404281ed0006001406085d709d6177c2f0811101061c1c00c87650eda1e7c2278451014a02c408e82ed0496289a013c0170246002465d8011010a07b427e851b125a16240138e8b240225e40888ca90b7214ac2dd805500ae029420287990e91009e28d8073125a002465d8589002e048c008808509fa000c002887f1632214c01386cd0da21b5402b893723c648e406580cf04620124040812b074e) (ReplayFast.packedGroup 6 0x8744ba8815101a2a145b78b290fa901e611e8241048a047465b80b08033006c00c812300ae1bb43c289910a9622ec2dc888080eb01dc55680c10956051c1c58075197613f40f48f5707a20b1416e87f9016e206400c878500ad01d66f380a705fe01be57182410239015600088df155a02140608519125a124c25589371dfa02040a3805500a201dc337838b00de32ec3de85090d8501be06084fd03d23d5c1e882c50ff246c436240518f7233ac36286c319760b1417f84f300f6014408e40558002237c5568519125a124c77e8081028e021406084ab000624dc052866b05d6015403b89f1004a145c02c81110b6602c41b9807f15c5016617584ff0cd61a742f287d901f10156000808505d613fc49b866b11be2ab40a380c10956000c28c892d07163d5c5718cbb047a090412285a7023a02c465b843505e20b0c05b80d50d1a08746b787830eee00fe4a281110b8e282a013c0011262146449688df155a000c25b800d124600541308493095624dc049802b197617640138efd1d8a001c040857913e214340a38077014a199c3c7838b1df226a478680b10de6044421c876d0ece17d43ce80570d9e016416282d3006703cc08e4027800224c428c892d11be000c0498493005632ec2ec84b7001a248c55684ab0cb2009c33d850d062a01dc04580490d9215f404087a7028e0e2c7858110804f000432c89310a3224b446f80030126124c0158cbb096e00344918261155a24dc052868513e246bc04081470066251431387af152a048c0138ca906fe08841fe811303be02dc16f8b3a806732ec28c892d235e02042bf8aad028e13ec2ec82610956000c3458789006621fc43e88a910c2016c63d86af0de60474162869d01e604442fa8c98806746bc04086070c1e2ea42dc81c5195239a409980ad2012069c1fd8234802b000413088df092601a403288eb010a3bf402491af1b21003600082610a3224b446f8493155a12ac0018937001a018401a806900ca23ac042812d1dfa0124522802b0cb213cc2868cbb014a1a142ec82e91ea2047401f801500ae08fc453896712ea0d8c1bc87c5121e174c734401580021e5417488df155a24dc371854b0b72173465481e515de1834346887f016e2c64057897500660de4119890e801b000428c892d11be124c5568937001a021406082e7002a3bf40408147070a079c7ab8cbb0b4e0094279850901da02943f287eb157e22bc5b5823f0b0a00864a287c900ed0056000808505ce237c55680c10a3224b424989370cb201540408147070a079c7ab8cbb0b4e01bc33d850900ee00842c28b6b0fea1fe458c8aa104ea0a9c1108945002a243a037c261014a1a1459c87c90fd6015c457823e80ab000432c808505ce237c55680c104c214644968493126e04b40248a45012e13cc02a806f0a12029434287c900ae08fc345878b189235bc051915e80df021465d85171ef219ec03b40558002237c04b812d09260d8c1bc83870312243c03b8e690cf6186c28b400d8002098428c892d11be124c0018937012600ac65d85d900de196402a88eb025a012452284f30a1a029434282e9001a0d8c1bc87c50312243c65480fd1cd200cc2dc823315de1a3405b400d80021e54174826111be000c49b800d1a4a02dc43f80af0066085c13a8d6f102e1a2c457894500b61b8c08e854b05e616e4079860d00e30764041405584c22ab40018147070a15fc0f5817b0fea1fbc58c89f500aa047401f8271149a039411e80f30576020c2068e5a80df146449680030126124c0158cbb155a3bf47628007010215e44f884f30a1a051c1c281eb02f601dc05287f90cce3f1a02ac241202d013604c8ec5000e292c28b404989262914024404b89261424024c09709a5004604a8493148a19fc008403b860a32c2015c50b139500a62a285490065009e3a385410e9100661fe8ddb00520a7a00bc4931df9004628b84d280131e441748058800b004428d892d010a002465d84fd002e01e400c80770b12009c01580051ce2012c08885d70bc21e9c017c769087e020a002c049005601cc01780cf004e006403b801700f200440428009197613f400180050182146c496887f10fa265c51480ed058a2afc07380a3009a032c04c867f173600ec09180810706046c203404d858a162416e80b71bb6006c02b81230da21e141c08bb11dda24da025c58924fe021c304876f0f0a32a42dc8dff00ad01260158073005e033c00b807900220214001800500ca018c0658081062219fc01dc3ad0ad100ae0138073003201dc00b8079002202140048cbb09fa000c00280c10a3624b4052878f0092035404185e124fe00ac43c803b006e01944fa92350366032c34f840d1bf20472024c073003201dc0048cbb014a1e3c01780cf004e005c03c8011010a000c002851b125a0124015806100ca018c065808103f205645228a04805713f493f887f132e000c00280c10096039c16282eb05ca028c01580ca8093004400480730a2e029401780cf004e006403b801700f232ec28d892d0bae177c088843f0eda1da42b385710aea1c343ce8021004a02c402b865917460d8c1bb834b010100be0138073003201dc00b8079001232ec00880850006001428d892d0972144c02485d70bbe17840888083087e00bc3b6876901021c343d3879d0162029402b83770ce6)))) (q (q (ReplayFast.packedGroup 6 0x44403dc5e51ec501662c08313007602dc04a8519125a04b455684ab000617644d380b1003e003c30786f710fe21f443d811110a628a457987990976015c31c863d054e0f7c0ae874312ba16fc06940558b020c4c25586c909e6143c65d85d9134e02c400f800f0de61bdc08887650ece113c2fa401f838a07645e88082803b00042c088df012a1464496812d155a12ac49b820f0ffe0eb40c4853d197614dc29d813d09ea0064793884d116212ec31e808b0e31006637986f70dfe007a006c0010cb2033c46f8aad095624dc28c892d028e01ac2c1800d003219f403b801d12461ffc65d85d909ea2d6442689b1013a1bcc37b801f8162044421c8bf8803b0004189858311be2ab40a384ab126e054c1c4801d09e613d426f86c919763d8c3d28110803b0e242c18aad00d6051c5ac88530fea21fc7ad8aa719522aec65d40198002237c01d80b70cb2033c5568937014a1a0c27b868d16b221344ab88a7034604740088923129e1e543c58a911975004617c8011017a031c15f843b010500463ea823d129610f421d812702210036000858311be2ab403581470956000c49b8085018213e45ac884d10a6255c3ea87f50fca229c006892300fe02c400a811d002202940d18055016e03a40518ca08023000446f8aad028e01ac2c18085126e12ac27c8b5910a61fd44ab87e5001a248c00180c1109a1f5403f80b1002a04741ca823d1172196428c892d0cfa0c4403b801102460e0c36b817b00fa1c8c0e286f70ede121421c81108023000427c88df155a030409b88bf046202dc14182cb1d02007c02e801d195100365b581e707122ce403b867d0149001e000893111be2ab42558003096e24dc28c892d0926003447d91cb013201dc00c8923000e19fc0528011197600ac4e5808509e6030417680590102051c1c4858500c6079c6558b6a80b3000c2498099139613cc01580850cfe02943c8865900b204744828af1114e153c2ab85e71452020c390836300f501660968003092602644e5802b0b4e19fc0148059013e09e415e82bb01aa06dc0dd8180813f04b4001807b1d91016613e827f05de40c46da80b88053000c2498099139600ac33f839b04a601ec6da8e3301aa186c15e8ecd04fa0bbc05c80288023000446f8519125a124c8e58077126e001c33f80a50f22196404c8aad095617ec2ec84fb0afa269c058805911d604b40248a4500220e6c0c4818503ee03dc080813d0106041c063880080b3176425587910afa269c05884fb028e0e240b181eb1ec6206408e81110ff2094c22683d112960212003c519125a124c8e5807701322ab477e8ec5000e02042bc8a4b09e60e2465d85d90f2607ac307887f10fa22a455f83d1010a056c01d9001016e2e1405240198002237c00184b7126214644968493001a23ec8e5807701322ab4255893700323bf476280810a6e14ec52581471976176402c80b11df2022e3b7878516f1016604c8519125a3b145258cbb0bb22ab42498efd0102051c2bc91cb00ee12ac1ca8015023a032402c8085009a018c1888a09258a08f408886f71e71016604c815b061e00ec8008b9b016e0294091868d059a1e3c1c1803f8dae2e3a00cc00111be000c25b89310a3224b4249800d11f6472c03b8099155a12ac49b86590cfe029400c803b005602dc65d868d0bb213ec3c7803f0162005408e80c90d3e1f6445186ae807f1e3c0a886ff1df2290c4758363025a291489940198002003447d867f014a196446f8003096e24c428c892d0926472c03b8099155a12ac49b80850182006426685171d7a02040a380630b0a00fc058871306ee01fc37f91f31e7210342eb85e501fd00fe00088df0a3224b475e80810b0a2ab403184ff018224dc02a8015023a1a7c01f8059016e328445f80a30166048c654838303b6489a02ccaad00c61a3435988ad150a03a474080a31ca632a201fc001002a047434f805511be14644968ebd010213fc5568937046208bc09180b707061b5c3468b8f23821e0c3bb803f0105005617b801480ab0b64666802784a6047200ccaad018219fc05286590a3224b424991cb00ee026425580030092134c4e580810af232ec0a380630bb207a43c789cd15e23be4162811d016200561298cb6801b000449888df155a12ac00184b7126e14644968261001a248c00a8027010a030402a86590032029434282eb011602840248081028e3d5c5718cbb048209143dd8059023a02c404f81108143021405282eb04c21a1432c8aad018212ac28c892d099e145c3dd809b0102051c02c8ae302220904122811d0162027e21a8c4281370ec475d408b8002098400689230a3224b446f8aad002a015404280190d0a02941b1808b099e145c0438ebb11d5021e00088df155a030425589370a3224b41bf837300b2243c04380b0811700041b189f111be2ab40608519125a124c25589370092134c040802306fe0dcc48780b11cd21b9c31392910ba60164043c9d90e12044203dc4cf1d5e145a03acae10faa20543f0826f01d2085c10e80a3054202da00cc0010cb2237c55680c10a3224b40068923002a124c25589370cf601dc03a88eb025a01245228097009613cc35f8cbb0bb215f403c801906c60e040c281890c06243c09e81f91952006c3ea8083016e1f8405480ee80332ab403c812d00ee030400c80b705ba) (q (ReplayFast.packedGroup 6 0x23ac4878077146236b2043cc5100ba020c0e289d080eb1dbc3db87b100ee2d8402b402f80da19c425584f50f022d64598884d133607b40ec8823102a021404180fb01e6047412082cf0192106c35382b28037000406788df155a01b42558937003632ec27a8b5910a6266c45c8815005e1e7c3cc807700ae1b3c85b402f819e01b433886c30d8a03ec289401b8002237c556806d126e19c425580030a3224b43d28d9b0d861b1404284f3058a010478d88eb109a255c51889f50fca3144051805d010607842f78ca90b921892009c001000e033c46f8aad019601b449b8671001a24c42558003002601dc2c0801b005e04443d4807900ea02943ff8ac3010a0c2c17f8f1b016e04744cd821d0482205467240798bae179c3b287690bee020a03ac4ab00da13dc5ac884d0f52016c34f811d087a1d9c3b486f30bde26c40a6808280b701b427b8b5912ae229c426867111121f6478a8085018e032405b8083023a0bcc079402f8b0201b433884ab0dee179401780a509ee1a745ac884d136200f43ec402f8ffe2b0c04282ff11121a9c08e401b8002033c2c088df155a01b449b8671095614644968cbb0bb213d45ac885312ae21fc45c88a70036044437b800b0ef22d7c5b980a50c0e251448785b91315006e00080cf0b0224dc46f8aad095601b465d84f516b2255c4538853117221fc2ec8671113202941dc878f038a016c4d68ecf023a02c4487843d071a00bc3ce805715b20b1416f801b016d00be3b384810de60fe404540138002001c06788df155a032c03689370ce2003449884ab000614644968013014a13dc02a8075010a46bc040858316b221344ab899b114e20540178cbb0bb23c9c3798079022232642fa80538f46014a03cc69d0efa1f6402d86b7017a04741628c36805f12ac28c892d0f7601e437989b10bae17942f3802f022101e63dd89d9184a048c1cc8221011a02c203ac001019e029427b88df155a01b449b86710a3224b406e82eb0a2a01d465d89f31ba23b4c0408ca90b06021c90b4075895617642bd84a51112213434e869f1362044408e86f30f462d7202ac00111be05340a38151010623ac05881f9025a16c44e84013800224dc06780cb0ce2004c46f400d8002001c06788df1262196400686890d0e01544918013813e021427c800111be2ab4067809f010a0304065806d095624dc009830b05fe02dc08e821d04821f7467240138002237c067809f0f722ab428c892d0d92144c009813d028e028447540138002237c55680cb00f20214060806d0956000c49b8519125a01d43ea801305a221344068123023a130c110808d186e160c05880d511d6055c050c12d1e75027e55680cb00da12ac0018519125a46bc18a87ff010201e465d8147166a21343ea80bd019230dc08e40558002237c55680cb00da1964255893700aa01c40408147070a160c0378b5910a6266c3fa881502f603ec0f58129197501be036814309c60b14180806e80e3000446f8aad019601b425589370a3224b4096808f00e213d40a184e319760c0407d89fd023a205409e824115c101c600088df155a032c03684ab000624dc28c892d01420b141678129023a32ec0798071013d02860008519125a16c446f808f025a2ab403684ab126e02840e28189030228541b1839f027a048c0588221048a3fe4571857b019232ec08e83010251028600088df155a01b425589370a3224b404f8cbb20561f240948cfb06c60e7c08b8057060202dc0588b19172a047204fc5d90af62cc45ac876f0f1a214c4a2887f0dc61a5430440558002237c556806d0cb21464496808505ce13e402088eb0b62015465d84a503da255c3f2805c80830b9c1c2858300810156000808509f20b9c46f8aad018201b432c84ab000624dc02a81c503f601744b9808301aa1f94320814d0bce2bb44b3826f081a106411e82c30239015600088df0a3224b409687b709f20b9c556806d0cb224dc02a87e512ae259c60681170c8238cc0c1826f04ea008c12283790162243c3738357226d01563db84f905ce0304036865909561464496805d18a207840418ca913a21724058862b02a2091435f8074801b000432c8007019e24c446f8aad0956000c49b8519125a0034475809500aa021427c8067013e248c050867d00ee16045ac884d10a6255c4fa887f11721f945558cbb014638cc1b1839b074e02c45ba81228147021427c80c1038a07ec02e808301aa0b140a685e7020e06ca050caad019e019c27c80950cb2146449680a50d060bb452883b3197638cc3e481c500ae0174345878b22e1027e55680cf010a019c04a8519125a04b432c80031d7a0eb465d85130bb215ec252888910a622e404f80a50d061a7c2d8811d1572062400a8dd6813f196433e831100ee1b2400c876f0f66022e5af805680ab00044988007001a23ac32c80cf11be14644968055124646bc03b801d0d05015600088df007602dc4988007001a23ac04a8519125a04b432c80cf126e0154052868309ee0ecc2d8902b031232ec0e285d90af61e543078a6f17090156000893111be2ab4003800d11d61464496812d012a016406789370cfa0c4c02a815300ed01660a68151010602c40fb8bd080ab19f403b85810626025428c892d025a196455680550d7601f465d84f500b101f655684ab0a3224b4815813b06c6) (ReplayFast.packedGroup 6 0x8e28d8003096e124c557867f159a021477e8cbb018202041c4805e803b146c00184b7126e3bac49784ab12721a6432d801d124a008c042804d09fe030417691b3049e00e40218251023a3de45648913197600a404040238132124c3c8865b0df612ac001802b02ce32ec2ec8a170afa484200ec7910cb61a64255858109ee00740428167236600e45ea401d8956019c06082ed2411004e22c851b126e3bac49784ab0026018401180990122025400580cf010a02043f184f90182160c0f3836f0246244c373801d1272197434c800f229d007633e872d050a24fc16286a1236d004e28d8003096e24dc77580130062234c067801d09e613dc27c8939010a19f47de401d8a36000c25b8eeb126e004c01888d3019e08bc05b892f0956004449c867d05160b1418982fb010a241c03380c1049e1a940038083003600742ec85590bca32ec76d81111d5e16a43db92ad0fc2020474088ec803b03042558ef713c204f40a381c50a7a020200dc0c100ce46d200cc54f0ab2155c25740118a3624bc255865d0d32003c17180108027146c49784ab05120a0c32c86810cfa0b1406789390d3213dc00780118d6e229c451920b007200d443685571e21003e3c5892b0dc6015a006d1910b06462a005c0610132024404a80cf010a020427c91910b06079c6e540098b620ecc3e24007818e05342f38ef4800300044988519125a24dc46f8aad000e033c0068009001e004c008892300323af4040801d014a13dc00e80a50b0612ac28c892d16b22134429895713ea1fd445c87e5114e006c013800b13e634c437989b10bae0ebc39a85410c49002e03b800b022201e44d8809d0de60f2405840278f761ea403b800b022100761888ac28037071410a8201041a05d404280831952030407385e7033100460008931000e033c0068009001e004c46f8aad0956000c49b8519125a004404284f9003623ac0968095146200740c28eaf1c6604f4041816b038a00845ac858100ee40d408889dd058a0b54013828a804321344ab89f50fca028a00ec36307660e6c1d380770162048c2c0866d0dfe1b5c7b48b588037000427c80c10956237c0a3858303ce2d64426885312ae1f543fa87e5047a2dac02e836306f60b1448782310509004600088df155a12ac49b8519125a00ec2a680b7014a13dc334868d002202042c18b5912ae229c4a787910f160082008c03b016e1a340b38519125a40ac1b183b3074e01dc00881228027000446f8aad126e1464496806b00ce23ac0428ebd007640ac2a68923016e0d8c1d983a7014a01dc091866902ce1a34008c791007d003e0008009001a001c06788df155a24dc4988519125a003c491801100d6019c4758085075a46bc107807717d619b400e85108023000428c892d11be2ab400c80cf197615ec27a85d9095624dc5ac8011109a255c04288a701821f6400987d48033000446f813d029a051c0418eb711d5004e00080cf11be2ab40018937047a01fc0588395002a3ae408e80b703461a9c05288990221004600080cf197613d449b88df155a12ac2bd8b5912ae229c4268519125a00ec18780b700261dbc36280a50f1e068c03b811d00aa0042009c03b016e02441878b9b0246089c0678cbb09ea2ab4255857b16b2214c43f884f103621342ec8519125a2cc430381c50b72004c040814703be32a409980ad152a03840d38057017a0f1434887d50fb200641f68bc10239006615582ad0531004e04880cf197615ec5568519125a04b41d691af00b22fac03b8f2700321442007c001000e033c4988cbb0af613d42ec8009001a237c55684ab126e14644968013001e2d644ab87e5008a021404883130d8a1dbc59881eb03b223ac041812d0035003e0008931126e237c00380090026033c65d857b09ea17640068aad09561464496806100d6019c01a803711d6021409683130d8a1dbc00d80830bea07645248801001e044420686f30ed9006e28c892d03ee2f4405889a700ee16c41d98188802732ec2ec80cf155a12ac05285110cd21e540098067006a02147a8803b023a02dc17c8b85115a28ac81781c503b20424068808280271e54334857b09ea2ab42558b5914a2255c04288a700762e1405b40098002003400380cf1262237c55684ab000624dc065806d0026248c00d80a5001232ec28885d90af6204c528879500b623ac0428b310d3e07640f2811d010632a406880888013000417484f711be2ab403684ab126e1464496802f16b2255c453823f1e02251408887c90b8e1e6c3a280770d9a0e1c004402f80020ba427b88df155a01b449b86710a3224b42bc85810b0601dc47587c9025a015c11f88ad114e266c542896714c2045c320902b12ea02141b680870161006e00080cf11be2ab4065806d126e19c42558519125a006c2bc85550af616042c18cbb00ee23ac3db812d00e21b0c362808509e60b14060802f102a2a145708087021500be08b87350dce048c110837912e9006e00080cb019e237c55684ab000624dc00d8111005e32ec03a85e5008101d63388815102e266c5508f1b00ea366c04240418002237c556806d126e19c425580410f6e01d403b88b911760e1c37b885310e23e3432089a08083000449b867111be2ab428c892d1b361b0c3628085058a2224353811d05ea02dc10e897506c613cc0208379070e))) (q (ReplayFast.packedGroup 6 0x1c25780110105005e0348147001e12ac06087d1002e24e433d8050802f12ac34c865f0032216200ac4f309a60094049867b010a13fc49c401380160024490851b126e24bc00a801309ee13e427a8939010a1ffc65d40158972000c32286990d421a9449c8111023a1ee4652809f05fe40a462586c90a020352009ceeb0a3624dc0048921001e002c49784ab0026032c65289390cba006c04291af061e007c040806b0b06001c25780830e023d7408840139dd6146c49b80091242003c005892f095601b433280070036020c04291af003e02042c184af00231bcc38080530221003e1248011019500368d785b10a36000c25b809700923b1404d89888017146c00184b7126e3bac49784ab00ee003449c86990cb6004c06586850492002c0078081002a483c00b8924802b3bac28d892f126e01dc00980cb001602040068939000612dc27984f700922492009c0770a3624dc00689390cb624bc37d800912423bac2558011001e004c2578f4b027a051c0418eb70101004e2c2857d01023af465d400f8a3624dc49780770df6003449c865b0d323bac255886d10de0024490800f000612dc01a803710e221642c0858509e624940248080801f17642f28cbb02221ea403c400d80ee0024490851b126e24bc775800d01960c440078081028e1614008801300d6018c49290010109004e37d84af0cb2052496286c7010a24fc27980c10bca3bda008c24f04a2047400a8912801f002449083110a3624dc49786fb000612dc77584ab1d7a04b41d6800f1976176400980cf0cc213d400884c3109a26c409e814d008e07e404140118bb21bec255803700221582009c4930cfe3bf2008c0350072198427a80671fb23cfc0428111023a083c3d38e50801b01dc28d8003096e24dc4978eeb00160204007800d00da0044492400f8a36000c25b892f0af216042be801312490036775851b125e24dc03b800b010204b4331824904c21bec0048921095612bc7a5813d007a0544041891303f20e5c29e8183012e023c51880cf0d12021465d889909f23f6449f400b8cc6092437d814700d2455a004c51b000612dc49b8eeb125e12ac00480cb00162494249800d00ee1bec007801d05ce0214049850d0056012465d8a8f0101007628d8003096e004437d83870cc609242558ae704e613bc406881715c63b7c550855501022f742d78013809632ea008c06500d20214040850d0091003e0658077070e198c775824912721a1434c82e91dfa2b9c0348080801b002c49284930a3624dc77580090196092400184b7125e12ac4f8800d12721a6432f82e9001e0044042809309a600ac2798cbb15d61adc2ec85530e0a22b445388a3122628ac2788967246a183c01a8add04e6020c0e2808106c637ea008c65f0d32092403284ff018200647fb86b6801b27c400184b7094619ec67580851dfa32ec17380c101020e147ab400b8a3624dc77580090196092449784ab000601b4332800b127200340088013003a021400f80210aa619345ef8007058a0b3c0198082804319940368249095612bc2bd8cbb02520b141808f76803f146c4978eeb027a051c0a88081122604b42d8839f011e061200ec06d09560b9c060885480273bac28d892f126e0024065800b12720034008866500da09241b1838506da0de40408913024616c43738013010a006c35081110f3e274a009c4ab011e40ac1588cbb027a055c2bd84af01061934003401189f213d40428cbb00220d8c1c2902b010100460a182c509c219940368249095601bc2af8ae6801b032c33284b9049212ac03b8689070e1bec2c0800d09e6138470886c2801b09242c0806d09561bec7a58083070e1994001920f17be1a9416282e7023a03cc042400b80da092428d892f09561a6417484f7241648348d984c88013146c49b892f1dd60034067801d00ee002c048803b016e002449c84f70021002633e831319fa1b1465d876f231e07ac0f28081001232a2005c01d00ee0034067800b002608f428d8937125e3bac04284f900ce030400f808103ce3b7c3f0804500ba013c65d401f810a030403384ab000604b404a85b11572062409e87d50fa21f844028045014632ea00ec00d019e002c009823d0a3624dc4978eeb0df60074330858100420214048802306e20e244898081025a40ac02c8cbb095e13d43c9801f2319008e1898581005a0204096802e801b146c00184b7126e24bc77584930132008a005c51b000612dc49b892f1dd60d8c005800d124a124c011c8d300ee008c00e400d8a3624dc775892f0956003404284f900ce030401480770cc216040138f21010221341cd891302a2474a014c06709f20d8c1ce83b3122602040a8858323222daa006c3630a3624dc4978eeb005201dc1ce83b312260204382815104a2160c03584af0cba24e41898cfd028632ec0f5800c80533bac28d892f126e0d8c00584ab0e2e1bec00e86610b020c4c0168081025a0e6c02c871300fa147c0148cba805b160425580308027146c49b8eeb125e12ac00980770df6007401180cf0cc21604010808501220c4c141802d0462048c1be802f010200c60a3806b00f6336c0888dcb027607ac65d402f812212ac815805919761764014c793135100862c0800301ba13e491c885310fe2aac65d8027010202540108e32804f13e41c481e70019) (q (ReplayFast.packedGroup 1 0x3bac001892f095624dc25b80091242002c0078013124a124c4f8800d23960204065814700d2005400b80850126193c01584d7127232ec32c86990afe) (ReplayFast.packedGroup 0 0x1000600145ff4003800601ca000c62d000a0002001c92d0a36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42313 : (runProg 6 (evenMask 217) (s42313,get4 s42313 0) p42313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1898 := (m.upC 36 0 [38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [38, 52] (by decide))
  have Z1900 := (m.upC 36 0 [38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [37, 52] (by decide))
  have Z1915 := (m.upC 36 1 [38, 52] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3910 := (m.shareC 4 1 52 1 (by decide))
  have Z3924 := (m.shareC 8 0 52 1 (by decide))
  have Z3926 := (m.shareC 8 1 52 1 (by decide))
  have Z3936 := (m.shareC 16 0 52 1 (by decide))
  have Z3938 := (m.shareC 16 1 52 1 (by decide))
  have Z3946 := (m.shareC 44 1 52 1 (by decide))
  have Z3953 := (m.shareC 52 1 56 0 (by decide))
  have Z4180 := (m.outerC [1, 37, 49] (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4433 := (m.outerC [2, 37, 49] (by decide))
  have Z4434 := (m.outerC [2, 37, 50] (by decide))
  have Z4664 := (m.outerC [7, 37, 49] (by decide))
  have Z4665 := (m.outerC [7, 37, 50] (by decide))
  have Z4874 := (m.outerC [11, 37, 49] (by decide))
  have Z4875 := (m.outerC [11, 37, 50] (by decide))
  have Z5064 := (m.outerC [13, 37, 49] (by decide))
  have Z5065 := (m.outerC [13, 37, 50] (by decide))
  have Z5235 := (m.outerC [14, 37, 49] (by decide))
  have Z5236 := (m.outerC [14, 37, 50] (by decide))
  have Z5350 := (m.outerC [19, 28, 37] (by decide))
  have Z5362 := (m.outerC [19, 31, 37] (by decide))
  have Z5388 := (m.outerC [19, 37, 49] (by decide))
  have Z5389 := (m.outerC [19, 37, 50] (by decide))
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5503 := (m.outerC [21, 31, 49] (by decide))
  have Z5524 := (m.outerC [21, 37, 49] (by decide))
  have Z5525 := (m.outerC [21, 37, 50] (by decide))
  have Z5623 := (m.outerC [22, 31, 49] (by decide))
  have Z5644 := (m.outerC [22, 37, 49] (by decide))
  have Z5645 := (m.outerC [22, 37, 50] (by decide))
  have Z5649 := (m.outerC [22, 37, 62] (by decide))
  have Z5749 := (m.outerC [25, 37, 49] (by decide))
  have Z5750 := (m.outerC [25, 37, 50] (by decide))
  have Z5754 := (m.outerC [25, 37, 62] (by decide))
  have Z5840 := (m.outerC [26, 37, 49] (by decide))
  have Z5841 := (m.outerC [26, 37, 50] (by decide))
  have Z5845 := (m.outerC [26, 37, 62] (by decide))
  have Z5918 := (m.outerC [28, 37, 49] (by decide))
  have Z5919 := (m.outerC [28, 37, 50] (by decide))
  have Z5922 := (m.outerC [28, 37, 61] (by decide))
  have Z5969 := (m.outerC [31, 35, 37] (by decide))
  have Z5984 := (m.outerC [31, 37, 49] (by decide))
  have Z5985 := (m.outerC [31, 37, 50] (by decide))
  have Z6039 := (m.outerC [35, 37, 49] (by decide))
  have Z6040 := (m.outerC [35, 37, 50] (by decide))
  have Z6044 := (m.outerC [35, 37, 62] (by decide))
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6108 := (m.outerC [37, 42, 49] (by decide))
  have Z6109 := (m.outerC [37, 42, 50] (by decide))
  have Z6114 := (m.outerC [37, 47, 49] (by decide))
  have Z6115 := (m.outerC [37, 47, 50] (by decide))
  have Z6120 := (m.outerC [37, 49, 50] (by decide))
  have Z6121 := (m.outerC [37, 49, 55] (by decide))
  have Z6122 := (m.outerC [37, 49, 59] (by decide))
  have Z6123 := (m.outerC [37, 49, 61] (by decide))
  have Z6124 := (m.outerC [37, 49, 62] (by decide))
  have Z6125 := (m.outerC [37, 50, 55] (by decide))
  have Z6126 := (m.outerC [37, 50, 59] (by decide))
  have Z6127 := (m.outerC [37, 50, 61] (by decide))
  have Z6128 := (m.outerC [37, 50, 62] (by decide))
  have Z6134 := (m.outerC [37, 61, 62] (by decide))
  intro h39 h117 h121
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u38 := (R u39 (R u37 Z1892 37) 39)
  have u45 := (R u39 (R u37 Z1898 37) 39)
  have u53 := (R u39 (R u37 Z1899 37) 39)
  have u5 := (R u39 (R u37 Z1900 37) 39)
  have u102 := (R u117 (R u101 Z1911 101) 117)
  have u103 := (R u117 (R u101 Z1915 101) 117)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u118 := (R u117 (R u113 (R u101 Z2713 101) 113) 117)
  have u119 := (R u117 (R u113 (R u101 Z2719 101) 113) 117)
  have u125 := (R u117 (R u113 (R u101 Z2724 101) 113) 117)
  have u85 := (R u117 (R u113 (R u101 Z2726 101) 113) 117)
  have u97 := Z3894
  have u69 := (R u117 Z3910 117)
  have u9 := (R u117 Z3924 117)
  have u73 := (R u117 Z3926 117)
  have u17 := (R u117 Z3936 117)
  have u81 := (R u117 Z3938 117)
  have u109 := (R u117 Z3946 117)
  have u57 := (R u117 Z3953 117)
  have good : Claims4 f s42313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,Z813,Z1562,Z2449⟩,⟨⟨Z161,Z3762,Z161,Z161⟩,Z1034,Z1674,Z2674⟩,⟨⟨Z399,(R (R (R Z5524 u38 38) u102 102) u114 114),Z399,Z399⟩,Z1237,Z2047,Z3016⟩,⟨Z613,Z1428,Z2231,Z3274⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,Z898,Z1585,Z2482⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,(R (R Z1144 u85 85) u118 118),(R u39 Z1791 39),(R u39 Z2804 39)⟩,⟨⟨Z478,(R (R (R Z5984 u38 38) u102 102) u114 114),Z478,Z478⟩,Z1281,(R u41 Z2118 41),Z3077⟩,⟨Z719,Z1450,Z2257,Z3296⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R u1 Z101 1),(R u1 Z101 1)⟩,Z942,Z1609,(R u49 Z2532 49)⟩,⟨⟨(R u39 Z307 39),Z3866,(R u39 Z307 39),(R u39 Z307 39)⟩,(R Z1199 u119 119),Z1861,Z2886⟩,⟨⟨Z518,(R (R (R Z6125 u38 38) u102 102) u115 115),Z518,Z518⟩,Z1353,(R u105 Z2149 105),Z3182⟩,⟨Z773,(R (R Z1516 u85 85) u125 125),Z2348,Z3330⟩⟩,⟨⟨⟨Z141,Z3688,Z141,Z141⟩,Z989,Z1646,Z2636⟩,⟨⟨Z367,(R (R (R Z4433 u38 38) u102 102) u114 114),Z367,Z367⟩,Z1215,(R u39 (R u37 Z1980 37) 39),Z2966⟩,⟨Z555,Z1411,Z2195,Z3247⟩,⟨Z791,Z1535,(R u39 Z2391 39),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,Z817,Z1568,Z2457⟩,⟨⟨Z175,Z3776,Z175,Z175⟩,Z1039,Z1731,(R (R Z2678 u114 114) u115 115)⟩,⟨⟨Z403,(R (R (R Z5645 u38 38) u102 102) u115 115),Z403,Z403⟩,Z1241,Z2073,Z3032⟩,⟨Z617,Z1432,Z2235,Z3278⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R u65 Z67 65),(R u65 Z67 65)⟩,Z902,Z1591,Z2486⟩,⟨⟨Z261,Z3829,Z261,Z261⟩,Z1154,(R u39 Z1801 39),Z2840⟩,⟨⟨Z498,(R (R Z6044 u38 38) u102 102),Z498,Z498⟩,Z1307,(R u41 Z2122 41),Z3089⟩,⟨Z724,Z1454,Z2261,Z3300⟩⟩,⟨⟨⟨Z113,Z3619,Z113,Z113⟩,Z946,Z1614,(R u49 Z2578 49)⟩,⟨⟨(R u39 Z319 39),Z3876,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1203,Z1875,(R (R Z2890 u118 118) u119 119)⟩,⟨⟨Z522,(R (R Z6134 u38 38) u102 102),Z522,Z522⟩,Z1359,(R u105 Z2153 105),(R (R Z3208 u118 118) u125 125)⟩,⟨Z779,Z1521,Z2368,Z3334⟩⟩,⟨⟨⟨Z149,Z3713,Z149,Z149⟩,Z1006,Z1650,Z2640⟩,⟨⟨Z376,(R (R (R Z4874 u38 38) u102 102) u114 114),Z376,Z376⟩,Z1219,(R u39 (R u37 Z1990 37) 39),Z2991⟩,⟨(R Z559 u73 73),Z1416,(R u105 Z2200 105),(R (R Z3261 u119 119) u125 125)⟩,⟨Z795,Z1546,(R u39 Z2402 39),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3510,(R u1 Z40 1),(R u1 Z40 1)⟩,Z821,Z1576,Z2461⟩,⟨⟨Z179,Z3783,Z179,Z179⟩,(R (R (R Z1068 u5 5) u17 17) u53 53),Z1751,Z2752⟩,⟨⟨Z470,(R (R Z5754 u38 38) u102 102),Z470,Z470⟩,Z1245,(R (R Z2077 u102 102) u103 103),(R Z3048 u121 121)⟩,⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z1442,Z2239,Z3282⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R u65 Z71 65),(R u65 Z71 65)⟩,Z923,Z1601,(R u49 Z2524 49)⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,Z1172,Z1819,Z2862⟩,⟨⟨Z502,(R (R (R Z6109 u38 38) u102 102) u115 115),Z502,Z502⟩,Z1332,(R u41 Z2126 41),Z3102⟩,⟨Z748,Z1458,Z2265,Z3304⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,Z1618,(R u49 Z2589 49)⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,Z1207,Z1884,Z2958⟩,⟨Z532,Z1385,(R u41 Z2172 41),Z3218⟩,⟨Z783,Z1525,(R (R Z2377 u102 102) u109 109),Z3338⟩⟩,⟨⟨⟨Z153,Z3722,Z153,Z153⟩,Z1013,Z1659,Z2644⟩,⟨⟨Z381,(R (R (R Z5235 u38 38) u102 102) u114 114),Z381,Z381⟩,Z1229,(R u39 Z2002 39),(R (R Z2997 u114 114) u121 121)⟩,⟨Z585,Z1420,(R u105 Z2210 105),Z3266⟩,⟨Z805,Z1551,Z2427,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1580,Z2475⟩,⟨⟨Z183,Z3791,Z183,Z183⟩,Z1117,(R (R (R Z1782 u97 97) u102 102) u114 114),(R u39 Z2793 39)⟩,⟨⟨Z474,(R (R (R Z5918 u38 38) u102 102) u114 114),Z474,Z474⟩,Z1250,(R u41 Z2085 41),Z3073⟩,⟨Z676,Z1446,Z2243,Z3292⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z933 u81 81) u114 114),Z1605,(R u49 Z2528 49)⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3862,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1191,Z1837,Z2866⟩,⟨⟨(R Z507 u73 73),(R (R (R Z6121 u38 38) u102 102) u114 114),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1342,(R u105 Z2145 105),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩,⟨Z764,Z1477,Z2329,Z3308⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,Z979,Z1625,Z2628⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3884,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1211,Z1888,Z2962⟩,⟨Z545,Z1407,(R u41 Z2183 41),Z3233⟩,⟨Z787,Z1531,(R u39 Z2387 39),Z3343⟩⟩,⟨⟨⟨Z157,Z3758,Z157,Z157⟩,Z1024,Z1669,Z2648⟩,⟨⟨Z389,(R (R (R Z5388 u38 38) u102 102) u114 114),Z389,Z389⟩,Z1233,(R u39 Z2037 39),Z3006⟩,⟨Z589,Z1424,Z2223,Z3270⟩,⟨Z809,Z1558,(R (R Z2434 u103 103) u109 109),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,Z1563,Z2450⟩,⟨⟨Z172,Z3763,Z172,Z172⟩,Z1036,Z1675,(R (R Z2675 u114 114) u115 115)⟩,⟨⟨Z400,(R (R (R Z5525 u38 38) u102 102) u115 115),Z400,Z400⟩,Z1238,Z2048,Z3017⟩,⟨Z614,Z1429,Z2232,Z3275⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,Z1587,Z2483⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,(R (R Z1145 u85 85) u118 118),Z1792,Z2805⟩,⟨⟨Z479,(R (R (R Z5985 u38 38) u102 102) u115 115),Z479,Z479⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u41 Z2119 41),Z3078⟩,⟨Z720,Z1451,Z2258,Z3297⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R u1 Z102 1),(R u1 Z102 1)⟩,Z943,Z1610,Z2548⟩,⟨⟨(R u39 Z309 39),Z3873,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1200 u85 85) u119 119),Z1862,(R (R Z2887 u118 118) u119 119)⟩,⟨⟨Z519,(R (R (R Z6126 u38 38) u102 102) u115 115),Z519,Z519⟩,Z1354,(R u105 Z2150 105),Z3184⟩,⟨Z775,(R (R Z1518 u85 85) u125 125),(R (R Z2351 u38 38) u45 45),Z3331⟩⟩,⟨⟨⟨Z146,Z3708,Z146,Z146⟩,Z994,Z1647,Z2637⟩,⟨⟨Z373,(R (R (R Z4434 u38 38) u102 102) u115 115),Z373,Z373⟩,Z1216,(R u39 (R u37 Z1981 37) 39),Z2984⟩,⟨Z556,Z1413,(R u105 Z2197 105),Z3256⟩,⟨Z792,Z1536,Z2392,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3467,(R u1 Z37 1),(R u1 Z37 1)⟩,Z818,Z1570,Z2458⟩,⟨⟨Z176,Z3778,Z176,Z176⟩,Z1040,Z1745,Z2745⟩,⟨⟨Z404,(R (R Z5649 u38 38) u102 102),Z404,Z404⟩,Z1242,Z2074,Z3035⟩,⟨Z618,Z1433,Z2236,Z3279⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R u65 Z68 65),(R u65 Z68 65)⟩,Z903,Z1592,Z2487⟩,⟨⟨Z264,Z3830,Z264,Z264⟩,Z1155,(R u39 Z1802 39),Z2855⟩,⟨⟨Z499,(R (R (R Z6101 u38 38) u102 102) u114 114),Z499,Z499⟩,Z1328,(R u41 Z2123 41),Z3099⟩,⟨Z745,Z1455,Z2262,Z3301⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,Z953,Z1615,(R u49 Z2579 49)⟩,⟨⟨(R u39 Z320 39),Z3877,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1204,Z1877,(R Z2892 u118 118)⟩,⟨Z529,Z1360,Z2169,(R (R Z3209 u118 118) u125 125)⟩,⟨Z780,Z1522,Z2371,Z3335⟩⟩,⟨⟨⟨Z150,Z3716,Z150,Z150⟩,Z1010,Z1651,Z2641⟩,⟨⟨Z377,(R (R (R Z4875 u38 38) u102 102) u115 115),Z377,Z377⟩,Z1220,(R u39 (R u37 Z1991 37) 39),(R (R Z2993 u114 114) u121 121)⟩,⟨(R Z564 u73 73),Z1417,(R u105 Z2207 105),(R Z3262 u119 119)⟩,⟨Z796,Z1547,Z2414,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3512,(R u1 Z41 1),(R u1 Z41 1)⟩,Z822,Z1577,Z2469⟩,⟨⟨Z180,Z3784,Z180,Z180⟩,Z1111,Z1772,(R (R Z2758 u38 38) u53 53)⟩,⟨⟨Z471,(R (R (R Z5840 u38 38) u102 102) u114 114),Z471,Z471⟩,Z1246,(R (R Z2078 u102 102) u103 103),(R (R Z3049 u115 115) u121 121)⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1443,Z2240,Z3283⟩⟩,⟨⟨⟨Z87,Z3568,Z87,Z87⟩,Z926,Z1602,(R u49 Z2525 49)⟩,⟨⟨Z290,Z3859,Z290,Z290⟩,Z1173,(R (R (R Z1831 u97 97) u103 103) u115 115),Z2863⟩,⟨⟨Z503,(R (R (R Z6114 u38 38) u102 102) u114 114),Z503,Z503⟩,Z1333,(R u41 Z2127 41),Z3103⟩,⟨Z749,Z1459,Z2266,Z3305⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,Z967,Z1620,(R u49 Z2590 49)⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,Z1208,Z1885,Z2959⟩,⟨(R Z538 u9 9),Z1388,(R u41 Z2173 41),Z3229⟩,⟨Z784,Z1526,(R (R Z2379 u102 102) u109 109),Z3339⟩⟩,⟨⟨⟨Z154,Z3724,Z154,Z154⟩,Z1014,Z1665,Z2645⟩,⟨⟨Z385,(R (R (R Z5236 u38 38) u102 102) u115 115),Z385,Z385⟩,Z1230,Z2030,Z2999⟩,⟨Z586,Z1421,(R u105 Z2211 105),Z3267⟩,⟨Z806,Z1552,(R (R Z2429 u103 103) u109 109),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,Z895,Z1581,Z2476⟩,⟨⟨Z184,Z3792,Z184,Z184⟩,Z1121,Z1784,Z2794⟩,⟨⟨Z475,(R (R (R Z5919 u38 38) u102 102) u115 115),Z475,Z475⟩,Z1254,(R u105 Z2101 105),Z3074⟩,⟨Z687,Z1447,Z2254,Z3293⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z934 u81 81) u114 114),Z1606,(R u49 Z2529 49)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3863,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R Z1196 u85 85) u119 119),Z1858,Z2883⟩,⟨⟨(R Z510 u73 73),(R (R (R Z6122 u38 38) u102 102) u114 114),(R Z510 u73 73),(R Z510 u73 73)⟩,Z1343,(R u105 Z2146 105),Z3172⟩,⟨Z767,Z1498,Z2341,Z3309⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3683,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z985 u81 81) u115 115),Z1630,Z2633⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3885,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1212,Z1889,Z2963⟩,⟨Z546,Z1408,(R u41 Z2184 41),Z3235⟩,⟨Z788,Z1532,Z2388,Z3345⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,Z1026,Z1671,Z2671⟩,⟨⟨Z393,(R (R (R Z5389 u38 38) u102 102) u115 115),Z393,Z393⟩,Z1234,(R u39 Z2038 39),Z3007⟩,⟨Z590,Z1425,Z2228,Z3271⟩,⟨Z810,Z1559,Z2435,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3463,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z815,Z1564,Z2455⟩,⟨⟨Z173,Z3764,Z173,Z173⟩,Z1037,Z1676,(R (R Z2676 u114 114) u115 115)⟩,⟨⟨Z401,(R Z5623 u114 114),Z401,Z401⟩,Z1239,Z2049,Z3019⟩,⟨Z615,Z1430,Z2233,Z3276⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3539,(R u65 Z65 65),(R u65 Z65 65)⟩,Z900,Z1589,Z2484⟩,⟨⟨Z258,Z3827,Z258,Z258⟩,(R (R Z1146 u85 85) u118 118),Z1793,(R u39 Z2806 39)⟩,⟨⟨Z496,(R (R (R Z6039 u38 38) u102 102) u114 114),Z496,Z496⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u41 Z2120 41),Z3085⟩,⟨Z722,Z1452,Z2259,Z3298⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,(R u1 Z103 1),(R u1 Z103 1)⟩,Z944,Z1612,(R u49 Z2576 49)⟩,⟨⟨(R u39 Z310 39),Z3874,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1201,Z1863,(R (R Z2888 u118 118) u119 119)⟩,⟨⟨Z520,(R (R (R Z6127 u38 38) u102 102) u115 115),Z520,Z520⟩,Z1356,(R u105 Z2151 105),(R (R Z3205 u118 118) u125 125)⟩,⟨Z777,Z1519,(R (R Z2353 u38 38) u45 45),Z3332⟩⟩,⟨⟨⟨Z147,Z3710,Z147,Z147⟩,Z995,Z1648,Z2638⟩,⟨⟨Z374,(R (R (R Z4664 u38 38) u102 102) u114 114),Z374,Z374⟩,Z1217,(R u39 (R u37 Z1988 37) 39),Z2985⟩,⟨Z557,Z1414,(R u105 Z2198 105),(R (R Z3258 u119 119) u125 125)⟩,⟨Z793,Z1538,(R u39 Z2399 39),Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3508,(R u1 Z38 1),(R u1 Z38 1)⟩,Z819,Z1572,Z2459⟩,⟨⟨Z177,Z3780,Z177,Z177⟩,Z1041,Z1746,Z2747⟩,⟨⟨Z405,(R (R (R Z5749 u38 38) u102 102) u114 114),Z405,Z405⟩,Z1243,Z2075,Z3044⟩,⟨Z621,Z1440,Z2237,Z3280⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R u65 Z69 65),(R u65 Z69 65)⟩,Z920,Z1599,(R u49 Z2490 49)⟩,⟨⟨Z284,Z3831,Z284,Z284⟩,Z1161,(R u39 Z1803 39),Z2856⟩,⟨⟨Z500,(R (R (R Z6102 u38 38) u102 102) u115 115),Z500,Z500⟩,Z1330,(R u41 Z2124 41),Z3100⟩,⟨Z746,Z1456,Z2263,Z3302⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,Z1616,(R u49 Z2586 49)⟩,⟨⟨Z331,Z3878,Z331,Z331⟩,Z1205,Z1880,Z2946⟩,⟨Z530,Z1376,Z2170,(R Z3210 u118 118)⟩,⟨Z781,Z1523,Z2374,Z3336⟩⟩,⟨⟨⟨Z151,Z3719,Z151,Z151⟩,Z1011,Z1654,Z2642⟩,⟨⟨Z378,(R (R (R Z5064 u38 38) u102 102) u114 114),Z378,Z378⟩,Z1221,(R u39 (R u37 Z1992 37) 39),(R (R Z2994 u114 114) u121 121)⟩,⟨Z570,Z1418,(R u105 Z2208 105),(R (R Z3263 u119 119) u125 125)⟩,⟨Z797,Z1548,Z2415,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3514,(R u1 Z42 1),(R u1 Z42 1)⟩,Z823,Z1578,Z2470⟩,⟨⟨Z181,Z3787,Z181,Z181⟩,Z1115,(R (R (R Z1778 u97 97) u102 102) u114 114),(R (R Z2759 u38 38) u53 53)⟩,⟨⟨Z472,(R (R (R Z5841 u38 38) u102 102) u115 115),Z472,Z472⟩,Z1247,(R (R Z2079 u102 102) u103 103),(R (R Z3051 u115 115) u121 121)⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1444,Z2241,Z3284⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3569,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z931 u81 81) u114 114),Z1603,(R u49 Z2526 49)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3860,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1180,(R (R (R Z1833 u97 97) u103 103) u115 115),Z2864⟩,⟨⟨Z504,(R (R (R Z6115 u38 38) u102 102) u115 115),Z504,Z504⟩,Z1340,Z2143,Z3104⟩,⟨Z750,Z1461,Z2268,Z3306⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,Z968,Z1622,(R u49 Z2591 49)⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3882,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,Z1209,Z1886,Z2960⟩,⟨Z543,Z1399,(R u41 Z2174 41),Z3230⟩,⟨Z785,Z1529,(R (R Z2380 u102 102) u109 109),Z3340⟩⟩,⟨⟨⟨Z155,Z3742,Z155,Z155⟩,Z1015,Z1666,Z2646⟩,⟨⟨Z387,(R (R Z5350 u38 38) u102 102),Z387,Z387⟩,Z1231,(R u39 Z2035 39),Z3004⟩,⟨Z587,Z1422,(R u105 Z2212 105),Z3268⟩,⟨Z807,Z1556,(R (R Z2430 u103 103) u109 109),Z3436⟩⟩⟩,⟨⟨⟨⟨Z61,Z3530,Z61,Z61⟩,Z896,Z1582,Z2477⟩,⟨⟨Z185,Z3810,Z185,Z185⟩,Z1138,(R u39 Z1789 39),(R u39 Z2795 39)⟩,⟨⟨Z476,(R (R Z5922 u38 38) u102 102),Z476,Z476⟩,Z1255,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3075⟩,⟨Z697,Z1448,Z2255,Z3294⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R u1 Z99 1),(R u1 Z99 1)⟩,Z936,Z1607,(R u49 Z2530 49)⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,(R (R Z1197 u85 85) u119 119),Z1859,Z2884⟩,⟨⟨Z512,(R (R (R Z6123 u38 38) u102 102) u114 114),Z512,Z512⟩,Z1344,(R u105 Z2147 105),Z3173⟩,⟨Z771,Z1504,Z2342,Z3310⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z986 u81 81) u115 115),Z1636,Z2634⟩,⟨⟨Z353,(R (R (R Z4180 u38 38) u102 102) u114 114),Z353,Z353⟩,Z1213,(R u39 (R u37 Z1978 37) 39),Z2964⟩,⟨Z547,Z1409,(R u41 Z2185 41),Z3236⟩,⟨Z789,Z1533,Z2389,Z3347⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,Z1028,Z1672,Z2672⟩,⟨⟨Z394,(R Z5449 u114 114),Z394,Z394⟩,Z1235,(R u39 Z2039 39),Z3008⟩,⟨Z591,Z1426,Z2229,Z3272⟩,⟨Z811,Z1560,Z2444,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3464,Z35,Z35⟩,Z816,Z1565,Z2456⟩,⟨⟨Z174,Z3775,Z174,Z174⟩,Z1038,Z1677,(R (R Z2677 u114 114) u115 115)⟩,⟨⟨Z402,(R (R (R Z5644 u38 38) u102 102) u114 114),Z402,Z402⟩,Z1240,Z2050,Z3031⟩,⟨Z616,Z1431,Z2234,Z3277⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1590,Z2485⟩,⟨⟨Z259,Z3828,Z259,Z259⟩,(R Z1147 u118 118),Z1794,(R u39 Z2807 39)⟩,⟨⟨Z497,(R (R (R Z6040 u38 38) u102 102) u115 115),Z497,Z497⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u41 Z2121 41),Z3087⟩,⟨Z723,Z1453,Z2260,Z3299⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R u1 Z104 1),(R u1 Z104 1)⟩,Z945,Z1613,(R u49 Z2577 49)⟩,⟨⟨(R u39 Z318 39),Z3875,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1202,Z1869,(R (R Z2889 u118 118) u119 119)⟩,⟨⟨Z521,(R (R (R Z6128 u38 38) u102 102) u115 115),Z521,Z521⟩,Z1357,(R u105 Z2152 105),(R (R Z3206 u118 118) u125 125)⟩,⟨Z778,Z1520,Z2367,Z3333⟩⟩,⟨⟨⟨Z148,Z3712,Z148,Z148⟩,Z1000,Z1649,Z2639⟩,⟨⟨Z375,(R (R (R Z4665 u38 38) u102 102) u115 115),Z375,Z375⟩,Z1218,(R u39 (R u37 Z1989 37) 39),Z2988⟩,⟨Z558,Z1415,(R u105 Z2199 105),(R (R Z3259 u119 119) u125 125)⟩,⟨Z794,Z1539,(R u39 Z2400 39),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3509,(R u1 Z39 1),(R u1 Z39 1)⟩,Z820,Z1575,Z2460⟩,⟨⟨Z178,Z3782,Z178,Z178⟩,Z1044,Z1747,Z2749⟩,⟨⟨Z459,(R (R (R Z5750 u38 38) u102 102) u115 115),Z459,Z459⟩,Z1244,Z2076,(R (R Z3046 u115 115) u121 121)⟩,⟨Z647,Z1441,Z2238,Z3281⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z1600,(R u49 Z2523 49)⟩,⟨⟨Z285,Z3832,Z285,Z285⟩,Z1169,Z1804,Z2861⟩,⟨⟨Z501,(R (R (R Z6108 u38 38) u102 102) u114 114),Z501,Z501⟩,Z1331,(R u41 Z2125 41),Z3101⟩,⟨Z747,Z1457,Z2264,Z3303⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,Z955,Z1617,(R u49 Z2588 49)⟩,⟨⟨Z332,Z3879,Z332,Z332⟩,Z1206,Z1882,Z2957⟩,⟨Z531,Z1381,(R u41 Z2171 41),Z3211⟩,⟨Z782,Z1524,(R (R Z2376 u102 102) u109 109),Z3337⟩⟩,⟨⟨⟨Z152,Z3721,Z152,Z152⟩,Z1012,Z1656,Z2643⟩,⟨⟨Z379,(R (R (R Z5065 u38 38) u102 102) u115 115),Z379,Z379⟩,Z1228,(R u39 (R u37 Z1993 37) 39),(R (R Z2996 u114 114) u121 121)⟩,⟨Z571,Z1419,(R u105 Z2209 105),Z3264⟩,⟨Z804,Z1550,Z2418,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3515,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1579,Z2471⟩,⟨⟨Z182,Z3789,Z182,Z182⟩,Z1116,(R (R (R Z1780 u97 97) u102 102) u114 114),Z2792⟩,⟨⟨Z473,(R (R Z5845 u38 38) u102 102),Z473,Z473⟩,Z1249,(R (R Z2080 u102 102) u103 103),Z3052⟩,⟨Z671,Z1445,Z2242,Z3291⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z932 u81 81) u114 114),Z1604,(R u49 Z2527 49)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3861,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1182,(R (R (R Z1836 u97 97) u103 103) u115 115),Z2865⟩,⟨⟨Z505,(R (R (R (R Z6120 u38 38) u102 102) u114 114) u115 115),Z505,Z505⟩,Z1341,(R u105 Z2144 105),Z3109⟩,⟨Z758,Z1465,Z2269,Z3307⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,Z1623,Z2600⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3883,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1210,Z1887,Z2961⟩,⟨Z544,Z1402,(R u41 Z2182 41),Z3232⟩,⟨Z786,Z1530,Z2382,Z3341⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,Z1019,Z1667,Z2647⟩,⟨⟨Z388,(R (R Z5362 u38 38) u102 102),Z388,Z388⟩,Z1232,(R u39 Z2036 39),Z3005⟩,⟨Z588,Z1423,Z2221,Z3269⟩,⟨Z808,Z1557,(R (R Z2432 u103 103) u109 109),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,Z1583,Z2481⟩,⟨⟨Z186,Z3814,Z186,Z186⟩,(R (R Z1143 u85 85) u118 118),(R u39 Z1790 39),(R u39 Z2797 39)⟩,⟨⟨Z477,(R (R Z5969 u38 38) u102 102),Z477,Z477⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),Z2117,Z3076⟩,⟨Z718,Z1449,Z2256,Z3295⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,Z1608,(R u49 Z2531 49)⟩,⟨⟨Z305,Z3865,Z305,Z305⟩,(R (R Z1198 u85 85) u119 119),Z1860,Z2885⟩,⟨⟨Z517,(R (R (R Z6124 u38 38) u102 102) u114 114),Z517,Z517⟩,Z1350,(R u105 Z2148 105),Z3180⟩,⟨Z772,(R (R Z1514 u85 85) u125 125),Z2345,Z3314⟩⟩,⟨⟨⟨Z139,Z3686,Z139,Z139⟩,(R (R Z988 u81 81) u115 115),Z1639,Z2635⟩,⟨⟨Z361,(R (R (R Z4181 u38 38) u102 102) u115 115),Z361,Z361⟩,Z1214,(R u39 (R u37 Z1979 37) 39),Z2965⟩,⟨Z548,Z1410,(R u41 Z2186 41),Z3243⟩,⟨Z790,Z1534,(R u39 Z2390 39),Z3349⟩⟩,⟨⟨⟨Z160,Z3761,Z160,Z160⟩,Z1033,Z1673,Z2673⟩,⟨⟨Z396,(R Z5503 u114 114),Z396,Z396⟩,Z1236,(R u39 Z2040 39),Z3009⟩,⟨Z612,Z1427,Z2230,Z3273⟩,⟨Z812,Z1561,Z2445,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42313 ok42313)
