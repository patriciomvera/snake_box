import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s38580 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220469) (lf 3589) (lf 3589)) (lf 8175442375036068) (lf 59873477) (lf 32407670441)) (node (node (lf 27425579149) (lf 217465) (lf 27425579149) (lf 27425579149)) (lf 25950509713) (lf 24944143) (lf 17343750705)) (node (lf 29173822089) (lf 33468804777) (lf 16263719449) (lf 34291971771)) (node (lf 30249665183) (lf 17062196767) (lf 117988) (lf 34559353569))) (node (node (node (lf 10231303) (lf 213321) (lf 10231303) (lf 10231303)) (lf 8316454742348964) (lf 5912387943877872648) (lf 16806894181)) (node (node (lf 27829026447) (lf 39858180) (lf 27829026447) (lf 27829026447)) (lf 25281260196) (lf 15187877449) (lf 16808995381)) (node (lf 29577265309) (lf 33738815147) (lf 13043542557) (lf 9024618900871356)) (node (lf 13569905189) (lf 25684696735) (lf 64346853) (lf 211867))) (node (node (node (lf 5509485061) (lf 214357) (lf 5509485061) (lf 5509485061)) (lf 8737021485) (lf 105037) (lf 34019330765)) (node (node (lf 23798817417) (lf 60345348) (lf 23798817417) (lf 23798817417)) (lf 33065889446) (lf 32401366729) (lf 126583)) (node (lf 15281267228302) (lf 8201198109) (lf 17071128143) (lf 17347443297)) (node (lf 7394316839) (lf 5766898775895334944) (lf 27037223) (lf 218393))) (node (node (node (lf 3896777221) (lf 210279) (lf 3896777221) (lf 3896777221)) (lf 15183667753) (lf 58038981) (lf 17074789935)) (node (node (lf 4167314951) (lf 50364422) (lf 4167314951) (lf 4167314951)) (lf 16257413685) (lf 23374405) (lf 6777925770117427256)) (node (lf 8732817937) (lf 25414687389) (lf 6345578553394901024) (lf 17345856065)) (node (lf 30917873831) (lf 9020487664492704) (lf 15194181161) (lf 219433)))) (node (node (node (node (lf 18092549) (lf 219447) (lf 18092549) (lf 18092549)) (lf 8175442375035016) (lf 13843598855) (lf 33483510501)) (node (node (lf 6312697351) (lf 201607) (lf 6312697351) (lf 6312697351)) (lf 32397157033) (lf 58565327) (lf 6633810031209914416)) (node (lf 29039342216) (lf 33470902965) (lf 16263713305) (lf 129661)) (node (lf 25946307217) (lf 17062190623) (lf 27576901) (lf 9059872261914816))) (node (node (node (lf 18632199) (lf 221513) (lf 18632199) (lf 18632199)) (lf 5442533085787212814) (lf 29180138121) (lf 16806894125)) (node (node (lf 27694546063) (lf 45111300) (lf 27694546063) (lf 27694546063)) (lf 16792833583780) (lf 15187877393) (lf 16807938645)) (node (lf 81439) (lf 96829) (lf 16801638989) (lf 17347440191)) (node (lf 13567805957) (lf 34275683999) (lf 64342693) (lf 220423))) (node (node (node (lf 9804456457) (lf 211297) (lf 9804456457) (lf 9804456457)) (lf 6589010449) (lf 21273101) (lf 17349582637260)) (node (node (lf 7330465535302792) (lf 66649092) (lf 7330465535302792) (lf 7330465535302792)) (lf 8739122741) (lf 32401366673) (lf 17076899383)) (node (lf 4437326353) (lf 25953662637) (lf 34284617423) (lf 17347441217)) (node (lf 13838864935) (lf 5769115597763797024) (lf 61198023) (lf 217373))) (node (node (node (lf 10342375949) (lf 211313) (lf 10342375949) (lf 10342375949)) (lf 25950510765) (lf 58038925) (lf 34288819919)) (node (node (lf 19111270166551) (lf 43014) (lf 19111270166551) (lf 19111270166551)) (lf 8739115545) (lf 30718549) (lf 33485089497)) (node (lf 13027783185) (lf 8879474759260316) (lf 34553052889) (lf 34560930545)) (node (lf 5334235587691431944) (lf 11428729413) (lf 16270021221) (lf 216365)))) (node (node (node (node (lf 9710085) (lf 215361) (lf 9710085) (lf 9710085)) (lf 48847019) (lf 54104263) (lf 33481411241)) (node (node (lf 10615529999) (lf 217469) (lf 10615529999) (lf 10615529999)) (lf 7933291059) (lf 62758599) (lf 9023792654438576)) (node (lf 12498256413) (lf 25952604825) (lf 33477202585) (lf 6849983639570135100)) (node (lf 30241272465) (lf 34276212411) (lf 28625445) (lf 215971))) (node (node (node (lf 5507387911) (lf 216397) (lf 5507387911) (lf 5507387911)) (lf 32123999887) (lf 8177095005538440) (lf 14656248365)) (node (node (lf 4902733345654839304) (lf 48788484) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 5588619561984091174) (lf 15192072781) (lf 34022484709)) (node (lf 5155427507879029774) (lf 16793237045) (lf 34016180941) (lf 34291445439)) (node (lf 30781297317) (lf 8950050334534814) (lf 31248999) (lf 216337))) (node (node (node (lf 27017945737) (lf 218465) (lf 27017945737) (lf 27017945737)) (lf 15179472401) (lf 28621389) (lf 15195754063)) (node (node (lf 11416121877) (lf 15826444367878) (lf 11416121877) (lf 11416121877)) (lf 8739122729) (lf 32405562061) (lf 34290388663)) (node (lf 8732818969) (lf 25416260253) (lf 34150137550) (lf 17346916977)) (node (lf 13836766727) (lf 25953661617) (lf 62770855) (lf 215327))) (node (node (node (lf 10346568197) (lf 218023) (lf 10346568197) (lf 10346568197)) (lf 23802499729) (lf 21274183) (lf 34288291503)) (node (node (lf 5046004109876406280) (lf 62971910) (lf 5046004109876406280) (lf 5046004109876406280)) (lf 25952612021) (lf 30714389) (lf 34559341241)) (node (lf 21650815633) (lf 8740695599) (lf 9022690991124688) (lf 34560926401)) (node (lf 5335924988247821320) (lf 11427678725) (lf 16267921961) (lf 215343)))) (node (node (node (node (lf 6033927) (lf 222127) (lf 6033927) (lf 6033927)) (lf 5408123594653059084) (lf 5912387943877872708) (lf 32407655081)) (node (node (lf 10615537167) (lf 211867) (lf 10615537167) (lf 10615537167)) (lf 5552520258781471764) (lf 62758543) (lf 9023792384942256)) (node (lf 5119330266396242964) (lf 8738943295645864) (lf 33342984344) (lf 34023004861)) (node (lf 7125357093) (lf 25954180767) (lf 62247653) (lf 220075))) (node (node (node (lf 9808646663) (lf 216399) (lf 9808646663) (lf 9808646663)) (lf 8386960926002318) (lf 40525) (lf 32408717997)) (node (node (lf 4902734447180519432) (lf 54041604) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 33201942183) (lf 13040390673) (lf 33888004836)) (node (lf 29980705439) (lf 16794286645) (lf 33881701068) (lf 9024755801373886)) (node (lf 30646816933) (lf 17331158577) (lf 29150791) (lf 211225))) (node (node (node (lf 26883465353) (lf 212325) (lf 26883465353) (lf 26883465353)) (lf 8737020433) (lf 54893253) (lf 15195741743)) (node (node (lf 7121152517) (lf 45636614) (lf 7121152517) (lf 7121152517)) (lf 16255315497) (lf 30253879953) (lf 34156170422)) (node (lf 13036175903) (lf 34007775925) (lf 115297) (lf 17346912833)) (node (lf 31052354215) (lf 25952608929) (lf 8671741968485542) (lf 211241))) (node (node (node (lf 27560059533) (lf 211321) (lf 27560059533) (lf 27560059533)) (lf 32392961681) (lf 24944199) (lf 123505)) (node (lf 5047131659991002120) (lf 25952612009) (lf 16265818709) (lf 9024343482937528)) (node (lf 25946308249) (lf 17062723119) (lf 9022690721636512) (lf 34560406209)) (node (lf 23800924809) (lf 13578308101) (lf 15194165801) (lf 212277))))) (node (node (node (node (node (lf 3412485) (lf 210231) (lf 3412485) (lf 3412485)) (lf 8174891678910600) (lf 101959) (lf 33481412297)) (node (node (lf 27425585293) (lf 219513) (lf 27425585293) (lf 27425585293)) (lf 32397157037) (lf 29138447) (lf 6633810031209926736)) (node (lf 24738083464) (lf 33468804761) (lf 16265818697) (lf 66713851)) (node (lf 21650289297) (lf 8470158879) (lf 117349) (lf 34559353537))) (node (node (node (lf 18619911) (lf 214345) (lf 18619911) (lf 18619911)) (lf 8315629705185420) (lf 5912387943877871624) (lf 15195228749)) (node (node (lf 23395377295) (lf 40908804) (lf 23395377295) (lf 23395377295)) (lf 32798503093) (lf 10892382737) (lf 16271067733)) (node (lf 15143559838348) (lf 25550747306) (lf 16802691661) (lf 9024618900863164)) (node (lf 13566757381) (lf 34275686047) (lf 62245573) (lf 214279))) (node (node (node (lf 9804452357) (lf 217429) (lf 9804452357) (lf 9804452357)) (lf 6589012497) (lf 21273157) (lf 34019330733)) (node (node (lf 6203464102779016) (lf 62971908) (lf 6203464102779016) (lf 6203464102779016)) (lf 16930540973734) (lf 28105872017) (lf 17077431911)) (node (lf 29846224526) (lf 16793233965) (lf 13044063775) (lf 17347443265)) (node (lf 6319001095) (lf 5769115597764849712) (lf 6453313995429153830) (lf 220441))) (node (node (node (lf 6044260869) (lf 216423) (lf 6044260869) (lf 6044260869)) (lf 15179469329) (lf 62233285) (lf 34288819943)) (node (node (lf 7390114327) (lf 52465670) (lf 7390114327) (lf 7390114327)) (lf 7664325145) (lf 30716501) (lf 6777679273082794040)) (node (lf 13027785233) (lf 34006723245) (lf 6345578553394896928) (lf 17343758913)) (node (lf 30917876903) (lf 9020487663444128) (lf 16267923017) (lf 220457)))) (node (node (node (node (lf 5511685) (lf 220471) (lf 5511685) (lf 5511685)) (lf 7931189803) (lf 13845171719) (lf 32407669449)) (node (node (lf 10607664647) (lf 212349) (lf 10607664647) (lf 10607664647)) (lf 32392958609) (lf 62759631) (lf 6633810031208865840)) (node (lf 7926987291) (lf 24877814425) (lf 33479307977) (lf 16809515581)) (node (lf 30241274513) (lf 25954186935) (lf 27576869) (lf 212229))) (node (node (node (lf 4722237929827078151) (lf 203083) (lf 4722237929827078151) (lf 4722237929827078151)) (lf 5444221935647476750) (lf 31329718921) (lf 15195216429)) (node (node (lf 74257) (lf 45636612) (lf 74257) (lf 74257)) (lf 93751) (lf 13040392777) (lf 16807938613)) (node (lf 12759350807) (lf 8740173341) (lf 12504570397) (lf 6886012574028586078)) (node (lf 13569903109) (lf 34275679903) (lf 60132005) (lf 211217))) (node (node (node (lf 9808650761) (lf 213345) (lf 9808650761) (lf 9808650761)) (lf 15179472425) (lf 24418885) (lf 17349177612460)) (node (node (lf 7330465535301768) (lf 37756934) (lf 7330465535301768) (lf 7330465535301768)) (lf 7664855593) (lf 30253882057) (lf 34290921191)) (node (lf 8732818973) (lf 25953662621) (lf 30257553055) (lf 17347437153)) (node (lf 13835193863) (lf 5769115597495361568) (lf 61197991) (lf 218397))) (node (node (node (lf 10346570253) (lf 213361) (lf 10346570253) (lf 10346570253)) (lf 23802501777) (lf 62233229) (lf 34288819887)) (node (node (lf 78361) (lf 58769414) (lf 78361) (lf 78361)) (lf 16257413673) (lf 24422933) (lf 33485075129)) (node (lf 13036175897) (lf 97855) (lf 34553052833) (lf 34560930529)) (node (lf 5335924988247821348) (lf 13576213061) (lf 15194180169) (lf 220461)))) (node (node (node (node (lf 18106885) (lf 217409) (lf 18106885) (lf 18106885)) (lf 48848043) (lf 60395719) (lf 31332864681)) (node (node (lf 6316367367) (lf 219517) (lf 6316367367) (lf 6316367367)) (lf 92725) (lf 54365839) (lf 8495820645179568)) (node (lf 12498254349) (lf 33470902953) (lf 33344828104) (lf 6849877879488034876)) (node (lf 30249665177) (lf 25954184879) (lf 30722597) (lf 216325))) (node (node (node (lf 9802355207) (lf 218445) (lf 9802355207) (lf 9802355207)) (lf 32128196239) (lf 8177644761352328) (lf 16805829165)) (node (node (lf 4902734445166467080) (lf 50364420) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 5588619149531696150) (lf 13040392721) (lf 34022484661)) (node (lf 5155429569598862358) (lf 16793237021) (lf 30257027741) (lf 9024756340350174)) (node (lf 30783394469) (lf 8949980942916766) (lf 27577927) (lf 218385))) (node (node (node (lf 27022140041) (lf 220075) (lf 27022140041) (lf 27022140041)) (lf 8737020457) (lf 24418829) (lf 15195754031)) (node (node (lf 7120103941) (lf 41434118) (lf 7120103941) (lf 7120103941)) (lf 8739122713) (lf 30253882001) (lf 34156441318)) (node (lf 13027786265) (lf 34006726301) (lf 30123334814) (lf 17346916961)) (node (lf 13838863879) (lf 34544646841) (lf 64868039) (lf 217375))) (node (node (node (lf 10346576397) (lf 219505) (lf 10346576397) (lf 10346576397)) (lf 32392961705) (lf 24945231) (lf 32138698415)) (node (node (lf 5047130009783248904) (lf 65073158) (lf 5047130009783248904) (lf 5047130009783248904)) (lf 24878344873) (lf 6128983214411515924) (lf 9024343486091480)) (node (lf 25946308253) (lf 8740695583) (lf 9022690991124640) (lf 34560918209)) (node (lf 5335924988247820296) (lf 13578312261) (lf 14119375401) (lf 216367)))) (node (node (node (node (lf 10228231) (lf 201031) (lf 10228231) (lf 10228231)) (lf 31855040141) (lf 5911824443228325896) (lf 8742248285573288)) (node (node (lf 23529857679) (lf 221567) (lf 23529857679) (lf 23529857679)) (lf 5552520258781464596) (lf 8389164252630158) (lf 125557)) (node (lf 5119330266396239884) (lf 8738461856125080) (lf 113245) (lf 34560404189)) (node (lf 6050564613) (lf 34276212399) (lf 64344805) (lf 220421))) (node (node (node (lf 3359904261) (lf 218447) (lf 3359904261) (lf 3359904261)) (lf 8386960790473870) (lf 86547532) (lf 34020383437)) (node (node (lf 23794622089) (lf 43012) (lf 23794622089) (lf 23794622089)) (lf 25549696678) (lf 15187874321) (lf 33888004788)) (node (lf 25543392910) (lf 8740166173) (lf 30122809500) (lf 131713)) (node (lf 30648914085) (lf 8740172337) (lf 29150759) (lf 213273))) (node (node (node (lf 26887659657) (lf 216421) (lf 26887659657) (lf 26887659657)) (lf 15183667757) (lf 58041037) (lf 17074802255)) (node (node (lf 11416119813) (lf 47212550) (lf 11416119813) (lf 11416119813)) (lf 16255315481) (lf 32401363601) (lf 127609)) (node (lf 4436800017) (lf 25953655453) (lf 17339563553) (lf 17346904641)) (node (lf 31052357287) (lf 34544644769) (lf 119401) (lf 213289))) (node (node (node (lf 27560065677) (lf 213369) (lf 27560065677) (lf 27560065677)) (lf 25950509737) (lf 29138503) (lf 17343766065)) (node (lf 5047131659991001096) (lf 25952611993) (lf 13042493977) (lf 9024343214502072)) (node (lf 30241275545) (lf 17062723103) (lf 52837) (lf 34560402145)) (node (lf 24874666633) (lf 30789702341) (lf 16267907625) (lf 214325))))) (node (node (node (node (node (lf 5509637) (lf 214327) (lf 5509637) (lf 5509637)) (lf 8175441434724488) (lf 13845172807) (lf 33481412265)) (node (node (lf 73231) (lf 221561) (lf 73231) (lf 73231)) (lf 32392960657) (lf 6020685853485730830) (lf 6633810031209926704)) (node (lf 29033050760) (lf 25952610985) (lf 13042487833) (lf 66188986)) (node (lf 25946307225) (lf 17062194735) (lf 28627557) (lf 34559345345))) (node (node (node (lf 10235399) (lf 216393) (lf 10235399) (lf 10235399)) (lf 8316454742345868) (lf 29178039945) (lf 15195228717)) (node (node (lf 27690344591) (lf 41434116) (lf 27690344591) (lf 27690344591)) (lf 32797452964) (lf 15192072783) (lf 16271067701)) (node (lf 29577263756) (lf 33604335803) (lf 13043538461) (lf 9024618093459644)) (node (lf 7125355013) (lf 25683648159) (lf 62245541) (lf 216327))) (node (node (node (lf 9808646661) (lf 218453) (lf 9808646661) (lf 9808646661)) (lf 15179472429) (lf 24420941) (lf 31869737645)) (node (node (lf 7330463521249416) (lf 65073156) (lf 7330463521249416) (lf 7330463521249416)) (lf 33067462310) (lf 32405562063) (lf 17077431863)) (node (lf 82465) (lf 16793233949) (lf 17071128095) (lf 17347441265)) (node (lf 13836767783) (lf 5769115597764849696) (lf 62771943) (lf 212253))) (node (node (node (lf 10339228165) (lf 219495) (lf 10339228165) (lf 10339228165)) (lf 15183667729) (lf 53840525) (lf 32409243343)) (node (node (lf 7388540423) (lf 53516294) (lf 7388540423) (lf 7388540423)) (lf 16255314473) (lf 23374357) (lf 6777925770114281528)) (node (lf 13036175901) (lf 34006723229) (lf 6345578553393848352) (lf 34560932593)) (node (lf 86569) (lf 9020487395008672) (lf 16267922985) (lf 212269)))) (node (node (node (node (lf 9705989) (lf 211265) (lf 9705989) (lf 9705989)) (lf 25144679083) (lf 22416260107782) (lf 32407669417)) (node (node (lf 6316368399) (lf 213919) (lf 6316368399) (lf 6316368399)) (lf 32397157009) (lf 54894223) (lf 6633810030940430384)) (node (lf 80413) (lf 33468803753) (lf 30255977113) (lf 17346910813)) (node (lf 30249665181) (lf 25954186927) (lf 30726757) (lf 213919))) (node (node (node (lf 70153) (lf 212301) (lf 70153) (lf 70153)) (lf 5444222897855679502) (lf 8177645701663940) (lf 16805841485)) (node (node (lf 6585328141) (lf 47212548) (lf 6585328141) (lf 6585328141)) (lf 8470160919) (lf 15187876425) (lf 16807930421)) (node (lf 12759350799) (lf 16794286651) (lf 16801638941) (lf 6886012573489609790)) (node (lf 10280715588487684) (lf 6768549873409182) (lf 8601235784829092) (lf 213265))) (node (node (node (lf 9808654857) (lf 215393) (lf 9808654857) (lf 9808654857)) (lf 8737021457) (lf 28613189) (lf 122479)) (node (node (lf 3898878469) (lf 39858182) (lf 3898878469) (lf 3898878469)) (lf 7664855577) (lf 32401365705) (lf 34290921143)) (node (lf 13027786269) (lf 34007775931) (lf 34284617375) (lf 17347437121)) (node (lf 7394315783) (lf 34544647869) (lf 64872167) (lf 220445))) (node (node (node (lf 6047406597) (lf 215409) (lf 6047406597) (lf 6047406597)) (lf 32392961709) (lf 8318658068973708) (lf 32409231023)) (node (node (lf 7659074071) (lf 59820038) (lf 7659074071) (lf 7659074071)) (lf 16257413657) (lf 30714437) (lf 34559355609)) (node (lf 13036175889) (lf 8740697655) (lf 34553051865) (lf 34560930497)) (node (lf 5335924437551695880) (lf 10353936901) (lf 15194180137) (lf 210223)))) (node (node (node (node (lf 4686138626356023301) (lf 219457) (lf 4686138626356023301) (lf 4686138626356023301)) (lf 14642600461) (lf 60398791) (lf 33483510473)) (node (node (lf 10611334663) (lf 221565) (lf 10611334663) (lf 10611334663)) (lf 15719492133) (lf 62766799) (lf 9023792654426288)) (node (lf 5118202441940609036) (lf 33470902937) (lf 30121758872) (lf 6849983638762731580)) (node (lf 30249665169) (lf 25954184863) (lf 26511909) (lf 218023))) (node (node (node (lf 5509485063) (lf 221517) (lf 5509485063) (lf 5509485063)) (lf 8385998717799566) (lf 8177645701663880) (lf 34020383461)) (node (node (lf 4902734447180520460) (lf 52465668) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 5588619561984085014) (lf 15187876369) (lf 33484556981)) (node (lf 5155429569598860302) (lf 8740170285) (lf 34016180893) (lf 9024756340350142)) (node (lf 30783396517) (lf 98881) (lf 27577895) (lf 220433))) (node (node (node (lf 27022144137) (lf 221537) (lf 27022144137) (lf 27022144137)) (lf 6588486161) (lf 28613133) (lf 17075330639)) (node (node (lf 11415071237) (lf 44060678) (lf 11415071237) (lf 11415071237)) (lf 16257413687) (lf 32401365649) (lf 34156441270)) (node (lf 8732818961) (lf 25953659565) (lf 34150137502) (lf 17346916929)) (node (lf 24607806119) (lf 25953657505) (lf 64868007) (lf 218399))) (node (node (node (lf 23260897933) (lf 221553) (lf 23260897933) (lf 23260897933)) (lf 25950510737) (lf 29139535) (lf 34288279215)) (node (node (lf 5047131659991002132) (lf 66123782) (lf 5047131659991002132) (lf 5047131659991002132)) (lf 24878344857) (lf 111193) (lf 9024343486091448)) (node (lf 30241275549) (lf 17062723127) (lf 9022690991120544) (lf 34560406257)) (node (lf 23800925833) (lf 11428727301) (lf 16270021193) (lf 219439)))) (node (node (node (node (lf 18616839) (lf 202055) (lf 18616839) (lf 18616839)) (lf 23801973389) (lf 5912387393181747208) (lf 8742248285049000)) (node (node (lf 27824824975) (lf 3076) (lf 27824824975) (lf 27824824975)) (lf 32931932837) (lf 107089) (lf 16808995429)) (node (lf 25274956428) (lf 8471737883) (lf 13043542605) (lf 34021432029)) (node (lf 13567808037) (lf 34276212383) (lf 61196997) (lf 222127))) (node (node (node (lf 5507387909) (lf 221519) (lf 5507387909) (lf 5507387909)) (lf 90673) (lf 106189) (lf 34020383405)) (node (node (lf 23798817423) (lf 58769412) (lf 23798817423) (lf 23798817423)) (lf 16930540973734) (lf 15192072721) (lf 33350338740)) (node (lf 29838360206) (lf 16794286637) (lf 33880905884) (lf 17347443321)) (node (lf 30648916133) (lf 17331157553) (lf 31247943) (lf 214297))) (node (node (node (lf 26887663753) (lf 219493) (lf 26887663753) (lf 26887663753)) (lf 15179471377) (lf 62235341) (lf 17074802223)) (node (node (lf 11422415381) (lf 47737862) (lf 11422415381) (lf 11422415381)) (lf 8739121705) (lf 32405562001) (lf 6777925770117435480)) (node (lf 8732817945) (lf 34007775917) (lf 6345578553394901072) (lf 17345864289)) (node (lf 24473325735) (lf 9020487664496816) (lf 16270021223) (lf 214313))) (node (node (node (lf 23126417549) (lf 214393) (lf 23126417549) (lf 23126417549)) (lf 23801975441) (lf 20745743) (lf 17343765041)) (node (lf 29167530633) (lf 33470902967) (lf 16263719497) (lf 128635)) (node (lf 25946308241) (lf 8471211551) (lf 92851300) (lf 34560402113)) (node (lf 24876765833) (lf 53579973) (lf 33483510503) (lf 217397))))) (node (node (node (node (node (lf 9703941) (lf 217399) (lf 9703941) (lf 9703941)) (lf 8175442375036040) (lf 10622373383) (lf 31333388969)) (node (node (lf 4165213703) (lf 199555) (lf 4165213703) (lf 4165213703)) (lf 25950507665) (lf 54894279) (lf 6633282059200667696)) (node (lf 29039345817) (lf 25952610969) (lf 16265818649) (lf 66713274)) (node (lf 30241274521) (lf 17062194719) (lf 30724709) (lf 34557248193))) (node (node (node (lf 18624007) (lf 218441) (lf 18624007) (lf 18624007)) (lf 89647) (lf 29178038921) (lf 16806894157)) (node (node (lf 27694538895) (lf 44060676) (lf 27694538895) (lf 27694538895)) (lf 32798501540) (lf 13040393745) (lf 16271059509)) (node (lf 15143559838348) (lf 33604335274) (lf 16802691613) (lf 130687)) (node (lf 13569907237) (lf 34275684015) (lf 64342725) (lf 218375))) (node (node (node (lf 5509489161) (lf 221525) (lf 5509489161) (lf 5509489161)) (lf 8737021481) (lf 28615245) (lf 34019318445)) (node (node (lf 7330465535302796) (lf 66123780) (lf 7330465535302796) (lf 7330465535302796)) (lf 94777) (lf 30253883025) (lf 16271593015)) (node (lf 4437326361) (lf 25953662645) (lf 17070595615) (lf 17347441249)) (node (lf 7392742919) (lf 5769115597764845600) (lf 64869095) (lf 215325))) (node (node (node (lf 6047408653) (lf 221543) (lf 6047408653) (lf 6047408653)) (lf 23802501801) (lf 62241485) (lf 32409243311)) (node (node (lf 7390113287) (lf 54041606) (lf 7390113287) (lf 7390113287)) (lf 16255314457) (lf 24422981) (lf 6777925769845846072)) (node (lf 8732815889) (lf 34006719133) (lf 6345578553125412896) (lf 34560932545)) (node (lf 7663276581) (lf 100933) (lf 14119899689) (lf 215341)))) (node (node (node (node (lf 18094597) (lf 213313) (lf 18094597) (lf 18094597)) (lf 45701291) (lf 31058662087) (lf 33481411273)) (node (node (lf 10611335695) (lf 215421) (lf 10611335695) (lf 10611335695)) (lf 6767586187497616) (lf 58564295) (lf 9023792654438608)) (node (lf 12490914317) (lf 33468803737) (lf 33479307929) (lf 6849983639570143324)) (node (lf 25946305169) (lf 25954186911) (lf 28625477) (lf 214277))) (node (node (node (lf 3359904263) (lf 215373) (lf 3359904263) (lf 3359904263)) (lf 25681548967) (lf 7614145052117128) (lf 16805841453)) (node (node (lf 4901607445747996680) (lf 47737860) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 5586648824694721558) (lf 10891858449) (lf 15729994293)) (node (lf 5154301607972187150) (lf 8202775069) (lf 16801634845) (lf 34560917183)) (node (lf 24338846373) (lf 8950050334534830) (lf 29151847) (lf 215313))) (node (node (node (lf 22722978441) (lf 217441) (lf 22722978441) (lf 22722978441)) (lf 15183667759) (lf 20220429) (lf 17075330663)) (node (node (lf 7121154581) (lf 40908806) (lf 7121154581) (lf 7121154581)) (lf 16255315509) (lf 28105347729) (lf 33485082295)) (node (lf 4437324305) (lf 25416264365) (lf 34284084895) (lf 17347428929)) (node (lf 13838868007) (lf 34544647865) (lf 62770887) (lf 210207))) (node (node (node (lf 10342373893) (lf 216433) (lf 10342373893) (lf 10342373893)) (lf 25950510761) (lf 106063) (lf 34288291535)) (node (node (lf 7659074069) (lf 60345350) (lf 7659074069) (lf 7659074069)) (lf 16255308313) (lf 22317589) (lf 33484550841)) (node (lf 21650815641) (lf 8740697647) (lf 34553049761) (lf 34560926433)) (node (lf 5335924987307509768) (lf 13578310213) (lf 16267921993) (lf 213295)))) (node (node (node (node (lf 3936775) (lf 220481) (lf 3936775) (lf 3936775)) (lf 14645746189) (lf 102985) (lf 33483510441)) (node (node (lf 10615528967) (lf 210303) (lf 10615528967) (lf 10615528967)) (lf 5550549658663143444) (lf 58564239) (lf 9023792653377712)) (node (lf 5119328341847451660) (lf 33468797593) (lf 33344828056) (lf 34023009005)) (node (lf 84517) (lf 34276212407) (lf 6417214692226533412) (lf 218373))) (node (node (node (lf 9804452359) (lf 210255) (lf 9804452359) (lf 9804452359)) (lf 8386960926004366) (lf 8177645701662856) (lf 32408718029)) (node (node (lf 4902734447180520456) (lf 53516292) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 33200369319) (lf 15192072777) (lf 34021427893)) (node (lf 5155429569463331854) (lf 8740170269) (lf 34015124125) (lf 9024756338244798)) (node (lf 24204365989) (lf 8740696609) (lf 31252071) (lf 197911))) (node (node (node (lf 22588498057) (lf 200035) (lf 22588498057) (lf 22588498057)) (lf 15179471401) (lf 5984586550283110412) (lf 17075330607)) (node (node (lf 11422413333) (lf 45111302) (lf 11422413333) (lf 11422413333)) (lf 7664849433) (lf 32405562057) (lf 33350864054)) (node (lf 13027786257) (lf 25953659549) (lf 34149866654) (lf 17346912865)) (node (lf 31050257063) (lf 34544646833) (lf 60657319) (lf 198949))) (node (node (node (lf 27555865229) (lf 203659) (lf 27555865229) (lf 27555865229)) (lf 32397157039) (lf 21274127) (lf 17486885526702)) (node (node (lf 5047131659050690568) (lf 66649094) (lf 5047131659050690568) (lf 5047131659050690568)) (lf 33468804789) (lf 13042494025) (lf 8777846451450040)) (node (lf 21650813585) (lf 8740691487) (lf 9022690990071968) (lf 34560406241)) (node (lf 24876765861) (lf 13576210949) (lf 16270021161) (lf 220463)))) (node (node (node (node (lf 6036999) (lf 211273) (lf 6036999) (lf 6036999)) (lf 31859235493) (lf 5912387942937561096) (lf 121453)) (node (node (lf 27829019279) (lf 37756932) (lf 27829019279) (lf 27829019279)) (lf 32932981413) (lf 13040393801) (lf 16808995413)) (node (lf 29569923724) (lf 33738290859) (lf 16802691669) (lf 9024618900871388)) (node (lf 7124306437) (lf 25684700847) (lf 61196965) (lf 210183))) (node (node (node (lf 9802355205) (lf 212309) (lf 9802355205) (lf 9802355205)) (lf 6589012521) (lf 105676) (lf 32408705709)) (node (node (lf 23794621065) (lf 59820036) (lf 23794621065) (lf 23794621065)) (lf 33067462839) (lf 30253883081) (lf 33887209652)) (node (lf 29846225055) (lf 16794286621) (lf 114271) (lf 17347443313)) (node (lf 85543) (lf 8739119649) (lf 31247911) (lf 217369))) (node (node (node (lf 72205) (lf 221541) (lf 72205) (lf 72205)) (lf 8737018385) (lf 54893197) (lf 14925209135)) (node (node (lf 11422411269) (lf 48788486) (lf 11422411269) (lf 11422411269)) (lf 8739121689) (lf 24425045) (lf 6777925770117435448)) (node (lf 13027785241) (lf 34007775901) (lf 6344487631432228896) (lf 17345864257)) (node (lf 30915776679) (lf 9020487664496800) (lf 15194181193) (lf 216361))) (node (node (node (lf 27421384845) (lf 215971) (lf 27421384845) (lf 27421384845)) (lf 32392960681) (lf 29146703) (lf 17343762993)) (node (lf 29173826201) (lf 24878338713) (lf 11967697433) (lf 17078482491)) (node (lf 30241275537) (lf 8471207455) (lf 118501) (lf 34560393921)) (node (lf 6486041818646664) (lf 59871429) (lf 32407670473) (lf 219445))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f89605583c02a4b38fb5442d10a07c960b3ce8f85581cd4a3715603045816d57fc80221655fb1aa854d57dc2ce07c55f3035811205955ef51281ed3e0d0a63e0550f268950d57ace9a32a8d15579c3420f955e32108b1220d55df00a92ce3dd55b722b95b641055db36e95d74b89049574d2b20f955cf194854d548c056548903d572c13603c818d571cd1650e816d520d48211655c320a8859551d26e3de511738a91161e552832cb95464944ff34ec8ff1445d28244555bf22b95bb3d695b7446905956ccdbe39695af48c90f154dd53638a55ab34695a72cb954243555a30cc866a14d53574d58fb9567c83a566d35a34555973fc911a3ed559319b958f1b9958b08d8f8a1e255873f9845955fc4ca55f558336385aa36f557f2ee8ca225494e236f557b51f8dbd55dcbca363839236f95734b983e155bd0e23ef556b0f8800e0f54f433d090c22e155673b995632a48aed557c94a32895254dcc88e345512f4dc912d556c6d616255573c38af1554c79649c83d1553c6e64de554b0f98b2e551cfb6550d11a42c553f2988af154ec16a001816d3d9c6e616a87913cccf660f98f323f05537523911554cd11a4454f3f3cf805554bced62a68aed4c4c10e09a931205b552b4b98dbd4ded37a15a54330e986e615a943209a55272e18d164dc90c1546d51a0f8552344c8f3d547c3e22e18fb244c90c1546cfc23d3c0563cc8f4d545d24605c5513265950f2998af1542ce5a48c9019541c986267887d540d0063ec54ff26389a621f54fb49c83e553dcc7234954f32a7893553bc2fa52b54eb3328c722c054e7186835e10454e344093ea34554df03c94d9534d4d2536c51a26a8195535d47e37354d32348af1533c8d634c54cb35a8df5531cb7e37254c3486883152fc51610354bb07a8f233c88f7952dcefa34c54b34aa8ac952bc51a264819152ac8622d58801529c62e08454a34b08dcd0ffcb960ff45871c98585527cf1a310949b42c8b2d525ccda34b54933bc8f9f3588df530ecf9e44c909130dcc3a2bf8c35523d11a435548b3c38aed521d0f2401d13240153972ff9395520cfda3ec4fab3cc8fa941fcf1a41f89e551fcf3a442547b29a8e4951dc32a263819151cc7924b08dbd51bc82a218546b50481e9519cc764a84f973cc8f95518c51634c545f13883aa10153334cc8789516cdce4ee8acd515d41a34654530ea83fd513c1c636381ea372944b3e090a644154473038c262c054430ca943f143819550ecf6642990e550dc98e0c8942550ccfa250bd0fe402542b263832a509c13e06454233cc8f65507d0ea345541b43e90d9505cfda3d554134cd8f71503c866243886d502cc0a3088b01501cec2373540330884114ffcd164fed3ea40953f704f81894fccace34693ef42793eb43890dd4f9c13e33989354f8cc063078b014f7c9f23ae8ace2748dcd3f9cf2a3f94fdb44c8fd944dcf3a44d53db3b086ee1e453d73a88d3e37353d31ac8ece1ee53cf062893234953cb29093c737389e64f0d0f6446907d4efcace37293bb43e90994edd1164ecd11a43d53af106846d154cd6615453ab3ae8d194e9cd1a43acf3a43a539b44c90f1217d39a21753a32178b3a21a539f1aa85514e6c86a2ce88014e5cc162c0539327c8eba3538dcd4e3c22e48d8f754d4cc7629b93514e2c6ba1f253872788dcd4e0cd82379537f2b3902a428d0a642850fb43f90f94dec7924cbd32e4014f8b4a08f894ddcfda4dcd132434536f0e381ca4dac3de4d9c1ee481d2063ef53631f789762f5935f2118d1a4d6d0464d5d0fe43653531b28d66392534f2a68ae54d2cc023068b014d1cbfa3048b014d0c99a1fd88614cfc512103533b30386df2008861114c6de10584514cdd1323e753333e7932f44c90194cacd963018df14c9c66e1e2932314d901e4c7d11a3fc531b22c88014c5c16e2428f5644c906d4c4cf9e44c8f554c3c16249188414c2c15e23b81714c1c31a09353032eb840d4bfcaca499816d4bec5d601e83e54bdc3e649c87954bcd1d24bbc00245d52eb37292e73ef92e343891014b7c4c247e4fcb4468fc94b6c0c64b5c1724b4c02a3d692cf4468f154aed2ba35192cb00091d14b1c3b210352c349b90f94afc3ae10152bb35191754adc04a00c83dd4accfc24abd0a641352ab3ce90a94a9d23e05b52a3331929f3b28d1d4a6d0e23d852973e2911a4255293281893e211528f3008cce4a2c4e634952873f29283446901d49fc19a07d527b0f992771e492733ee926f43f902149ac16e2b392673d890e242752633cc90a2497cac22398acd496c2ca1758795495cef62bc52530f580360f9524f05b924620e524b05b9247411924343f8f5d48fcf5e48ed0fe3ee52374468f8948cd13244b4fd33ca8fd148bcfd248ad0e23e452273de90fe42652230bb8151487c846486d09a485d0fe4114b8b34c8b8a34a52131b18449483cc8e112520b41292074388f7d480c0f211251ff12d91fb34688ea34251f712791f332c8d15) (ReplayFast.packedGroup 6 0x3d790fe3ee90460f9802621157d7006801e5f4c3e64ac88455f3cc4234653774dd84593d2d0e23d280554ccd33209a57cb0ed8bb1414d0522cb4f273c980295f1c89a34657c300b81695efc8425758dc95eeccc62c04f7b3de90fe3d797755edcbbe204896e21057b35198b015ebcc7651857ab03d824d582cf0254350ab42a960a07d57a71ff88d95e8cb4a2c0579f2e38b015e6c6be29b824d5e5ce762b0579326e818d5e3c1c207c578b3588b595e1c3e201488415e0ca1e2b8577f043816d5dec3e2010977705b8892057577301083e13efd09e42a90e240c8fbe3e183e201281f15dbc16e00f81f15dad34a34c576717c83aa15d512b40c91295d8ca6231d88d9492c04e00f924a2104ae72bb97062b9575f3c18d315d6cfb60f9575700683e55d4c30a08355130c695110a0c73a0a0574f40987915d2d34a5d1c512100574335a8b59437d0de345573f3d790fe41188355cec6ae090573725c8abd5cccbe25524ff743f8ff55cbcf96449572b2878ae55c9c72a09f532f15a932e1e1565f181965d5c8c6ea1648789297cc5a29780d20b080665c7c95e1f5971b56f81715c5cf024d18d314eccc864ec57133b182da5c3cd1a22a8171488c18a48881955c2ced23358d215c1c8b621f57034d284fe10456f73b58e715bcc84600e8831545d51621056e720c89da36e546326a94615aec4e6418ccce22ecd2222e8d2d243d14e00091a91ddd17e16391661dd890e17685aa1758b02453916e45791421f98d460ec96ea200913e44e85823608ba636891923a496ba01680aa45a8bde27e895e41856e357588455aec87245c87e6103847a13f84e6454915631880d604496f221896e245a490f45b88722439171597cd9e37c55db4ac83d9243caf6163913a462918233295da450890e45385ba168915a4578d9e37c8dea16089ea2888a1e35983b645a917a463915628e89563ad926a5b9913d243caf646095da4508cca1f9858e5bf915e164915a5ae913e243847a13f84e6454915631880d604496f23478c963598df62888a1e59756f3260898a597d16a45e8a3a56e490f33296ba44f8d2234b8c3e24e890e260898a45a917a28e89ee0b696f22ea8d9610091920d78e9e4548ace035965d5bccdea2ec8d660eb918e4558eb649a56bb26496b71458d2d576c58e17485a645396fe4574777459917e16380022c0877646685d217685a646a91e65bf91b91ddcb02200858e1dd85aa175800247291ba46a88720ec91ce5ba91961608d822e98da247b8e9257691c602a898221855db35187f22f789fa257807e418d5da21147770008b021fc858e47291e621c91ce33296f246580ca5bd91aa5bf91ba1dd859246d47775bd91aa163877637a8df61528d9627a8a22287835e47b91c647591ae2578a3a0b68e9e31896b51ddd6f646a858e34d8d6647a8c5a29496ba37c82120838d9601680aa0a291ee4718e8625788ae416906244690e23d6912205c877638a56bb27a8a2228791c65ae91d55bfcd9e5bec3b216056f716385ba16891b646e8d9e37c8dea27a8a222878d6647191d647a96bb25782da3ad96b95bcd1ca21c91ce163899234b8d1e145850a46a837232585ba46d8d661524f2b38a88ae3ca91215bbc846550cb2e55090415bac09e52f56e72648d2e347850a32555bb257806622b95ba05956e32578bde27e80665b8816549ac49a04482da01992695b8d246211522b446905a22b516747080024594f633d8867e296922a08d566f203966d45fd1da000917d402c56a116900a43f8fe15b7c2de08156c34998171403c56a2e196c24034c3b0ac8c3a2b2539b210801220c419f0678235430cb86372939a430512f396912e34256db48281f15b5d0fe4268acd5b4c3e24ac88415b3cec237256cb0f8904f3f090a641396c720f888621056c343890c54b8ccba39650df43792e237253f33138a464fc53ef4fb8acd59ad66a242559b56688411e3c67a1e356bf129867a1e556bb2918c5a5add65e2b356b313e94e5061c4e206156af266898221f56ab4d583e55a9ccb247d96a32c28d11061c136061526f402926e1e052874a184315a7c6e20e0848e0f492721e0569b55181f15a5c3e648181f55a4ca4a2b3568f26489aa21f568b0b587955a1cdca2c38dc15a0cbe235285ca373567f38a9532425567b58681ed1c1c70609a5677044816d59cc2be2938ac159bc116019890a210966b41b913240f53b31ae844942ccb2e37390534ec90b13cecf3a414566714d8b2e3fe90b743890b5598c1f605c92434908f7958dd63607d565f427965b22b8f2b3ca90614b3c02a4b39041595d0063dc56531ca857d4a5d29608d4c3b30e8269593d0962b3564b1b88781591c98a268887d590d41209a563f07c963b00b826958dd20a21156331ac87c958bc1420a04ff33fc853558ad5461e556270ca850e064562337192e60f7561f1ad87c9586c5364c78f75585c29619b87953c6d20a07d4f173c68f1600a56135758841412d0e24125607)) (q (ReplayFast.packedGroup 6 0x51c424729a8245680cc4e3a8905967fceee39259e719f99e5649d92605c4f9b2968f9967ed42205759f721195d637359f328085de07d59ef356906d674c1aa27f98de3df956e41287e227f8bce67483e1602c9a260259eb1fd9879602c51260259e72968235602cc6e60259e30e981ce1b98f362de8569677cc6e13f9769676c7d22048bce20f52a70f8803e4a959d7508816d49cd2721e159d32e0883d673c9de20f59cb3c890fa4e159c719486d61f059c3144976966fcb7234357e3017829e04397e207959bb0438f3d532c61253259b704380d205859b327f8b6566bc6c209059ab03884b631599a748a90d6668cd1a344cb5e344599f1888c2660d4fd73d18fd55cbd72e08d593f27b993d666d06a4478e29665d01e1e059930cd988a3ed83d1661d9860f9598f11e8e765da598b3b184ca5b059874e98fc5660c8464d68d0d65fca3e34f907d3e6cd3e19f8f9965ec31e18396333be9631634d2060f84fcf634906d3c7cf1e3f359773c98f9208d597328f8d3e593575f304975d096d0aa2b2425709682563cf4fbf17484c23ef596f278996b00c81e9659c36635b8c6a2d6596326d80a6062595f0358c565c6595b4a693ea42b50bf35890bd5f0d7c205c57030d89701655c06665159532b3909a3c890fa6528b624e1594f0d893b14e1d38607d594b07d89e237059471f48b65516c9f2516594313083e164fcace4868b65429c5ae42959371af9935516c9ce276945964ec51a5d7593729b8e4964ccbc6427909a41290fa20c8b7a372592f3b089f227589e22b393ba50157430d9974164ad23e0f859274918b65648c9e64418dc5647c1a263c98c53e6d0723e682355d6cf165d6591b31f85062e2591731299130d49075643c32a3c28af149ece9a1bd9279642d8f207a59073f183d5640c30608158ff37398fb4b983e563dcc5e41d58f341f8f7563bca0263158eb3338d25639c37a101572f5cb8e29638c47a2e258df02081f558dc0861769635636c99a4e59465635c60a10358d34128845633cf5e05b58cb0f98b2234658c706881f5630c0be3c558bf2698ae962ec6263c28df162dc2ce03184b259858b33bf89a214498af31d976962ad26605858a721195d650158a3290964f41f964d627c5d6501589b3aa8dcd625c8a26155893090823e1b38101623cd86372588b03883363c5588702a886530ac9ae3c08c2a34758830d48c62615587f0a7816d61ec9ae4e5885961dccc6399587329a86ce092586f145934a61acef634c58672cb8fd610c5863163985f3af8dcd2d9c8462d98835616cc32029886d615cf2e41d57bf4e589b621857130358c6248a56971b08239530c4e633383ae11a549b08f823a1b28a7144ccbe243b511b0b684be05c50ef17590ed444cf1e3d4510f17484c20b5969543fc4c20f950ef4be92e650150e33c9906d433cf2207d50cb001800e431c8ae41d50bf3ba8df542ec65208d50af1329711429c3920f8508f1ab8239422c8122ef94c22b350832048d8e5ef503b43b90392bed1122be4f6f4438f6d40cd0324204b2f40c8b2d41cd03241c505f40c905d3d1d0323d149e742989e5242d0a624248af42988ad3cbd0a63cb4b874388b85419d0e24194f274388f2541ad0fe41a4f3743f8f353c7d0fe3c750874469499415d1324154f3f44c8f3d2e1d0c62e150834338b8541ed0ca2e14b2f42f8b2d41dd0ba2cb4afb42b8af9279d08a279507342389e541bd086279506b42089e5242d076242506741c8909417d07a242505741b890922bd06622b4f5341788ad3d1d06a22b48774158875015cf520154f373d1805500acf3600a4f2f3cb80293c7cf1e00a533f144933d50cc1ce50c4fbf01a8fbd492c032492526b25c92694fcc9624fc557f3af957d4dbc06a4db53c328093c15a7c5a25a756a712796a54f6c2b24f653cf26493cd496cec249652fb12f92f94cecafe4ce55a316e95a1114c482114582313d98215ffc32a5ff545317c94515d8c9a25d8575318397515c9c2f25c956ff18096fd5aecc025ae54ef04e94ed50ac4ea50a53433059341614c6b608e583f28e8c4642dc9e62cb90b642153c335385ce60f93c2373584f28e8c4660b44574ed8e29105c416115524349081f5577d5de07d584b1cc82755b0d6c22b35847490816d60bc9e622b982e42058433198e2960fcd4e06b89e560ed046211583713d836210458333ce884545cd1ce000917160ad82a341548f0d39679513c5b6513505b22b8d1a523905960bd0fe417582b43992ae21158271ad80f611258230d786aa11257a328d88d94cfd34a4cf8f0e1048d2e34c8ba25e856d742d8b2d411d6d6411581f4ee8ab90ffc3fe104581b4258ac5605c38e16c83e1543cf0e54358131ce827d046c11a05a580f06c8235602cf0e5da58073138d19600cf0634b57ff3c389ba2ba57fb3e090e55fdca622ba57f315f8baa15d57ef03b81955fac4de5f9c3ae103545313794515f8d24205857df03481715f6cd865474fbb5f58166) (ReplayFast.packedGroup 6 0xc98a1e0835b273b69b2572aceda1ce87c605d827524bc27e09d892e2a85ca71b8839e116548b591948955cd5723725ca32f78845727cbc671a5c9b3c19919725c38a724cbce0f85c8f03d9c8b29b82495c3d29a4fa970d47cc49647c5c3b1469c39099c266240825d721c87a45c5c831af824171fc622027831e0815c7b2048841623ce8a6235c770e184960f85c732df83dd719ccda7195c6f25180962105c6b0248a1221059430e599415dbcf82508976d719c4ee3c386413cdcf360985c634d18f023798b423475bc71d49bc55a8d6a23455c5f37a8b426da5c5b32a8e8a34555eb3a68caa57a416b32a84ca3a6816a3da90ea57ad6a257a4c3b3a786f630e5c573b49c5333588b9713cd1634688fe30f97a22ae5c4b21e89862175c4728e87e648a5c432bf8b8e22e9c3f3258d215e7c6425e78d2d70ed68e34a5c37176985d6e9caee6e98ae158fcac242690923c8933658f5c3325389ee2909736427904a4198b5e2105c2f3ae89e22758dce4ee9ac970ac31603a818d709ccb62a09055708cd3e3aa907e4f190f6707cb623705c1b25980ca4465c1713c8cda11a4f373cd8fa1704c1f227281e158ec03258e5c0f1bc8cba1165c0b0b381e227295f5701cf4243c8dc5700c8160e8812e3cf4d130b48ec666284ca6cb88aa42793ea34499593efcec63ef9b2d6ffc73639c5bfb27781f54fcceae4fc52eb4ba83d56fdc9da3734a4b29280d25b05bf33319bd9093c30a0935bef39d8e496fac2d207d5be74278acd6f8c95e03581716f7c4f60d783fd44dce5a44d8fed291c9662915bdb3998e721c88e096f5d34a14496463c38cca34b42830c082816f4c2b603381696f3ca6608f5bcb2818ac94fed3fa1e55bc73b78e716f0ce923705bbf0eb8bb16eecd4e17094056edc94620d88fa05b4e471c88ece1a68e021ef8e4239183260c28c8229d5bb304297756d3c6b26d34f9f3bb8f9d6ebcc221899491675d9d63fa52ff0478a864bf5bab353859e373411b0ab81196e8c2d26e85ba70c68a796e8c08e05b54b731a94b54a2ccda4a25b9f2b89b9b24a8d1d6e5c4fe6da5b4b0b68ec26d25b933a793a96e3ca3e6dd53ab2a08ac9383c4d24ea47171c5872e3835a4335b9a416e2c85a6e1c922347578b3049789067c2b60675b8329587d23d45b7f3a88d19291ca462b35b7b4268f5e0b49b0a05c5b772a08e822ae5b732488d25093c6b60935b6f31a8efa6dacd322458d216d9ca823a38ac96d8cee61f15b5f29082c66b25b5b3a88d423735b5727494056d4c1c61b982696c3c1920c181054eac71a4eb4e5f33a874e6c3455f401855d2cccb3211a4ad70ed874a11c427309c8ad63978aa92ccc4721c68421190cd2a2cc8d2d109c4421f08e4219084252facbea4ea5b4f35b8e49600c51a6005b3f2589b3d6d2ca3a2b35b4706283120415b431ce8e716cfcfc23f190a243a8ace2288d196ceceb617482d65af5b372a282a62b05b332a48ae96cbc2d62b3541f5078fc56cac32a5595b271cd87c56c8c40610485f20f15b1f101841218083c56c6cc6a3ba8d1d6c5c5fe08145870ed85856c4c51a6a95b0f13884716c2c8922298acd6c1c3621125b034ac83dd6bfcefe29a8ae96bec94232c8d0d6bdc89222788456bccc7a2e257930ca97916bbcebe17687916bac51a6b9cf0e2e25ae355b83dd4afc4e24af5adf3bb8af13b2ceca34b5adb238883d6b5cfc23f190a251f93dd11dc47211d84d210852c717c92c56b4cee233188ba34b899221f5acf2eb8b921015acb27c8eba2b35a071259a056b1c6be1ae81056b0c7ee038835200a5abf3168d3a4215abb2e98de5632d56e4fa98c96adc72a09d551f329838a5475ab32f684ae6abc33a4945aab26a851a31b975d6a9cc763be8b896a8c73633884716a7d20a0795a9b3df81e56a5c5ce52355570e483dd26bc9ae55542832a682814d3cee64d3577301890e6436942248e97720595a9328d823d6a3cf22079539f0da939d6a2c4865b05a87144934a22e5a832e78d1d69fd40a3658df169ecf064d18df22e68d2169dcbe621155bf56f816169cc6b64c15a6f3729a6b5069371699c4c601e83462f68f3111bc73611b577b0188f6a3f19779698d4225f05a5f3d7923a696c3e22c583d1695c3de2c98dc511bccd611b5a5312a83e5693c60a0d7939d67ed9fa3f05a4b3238e495eed3465c588ba31b97b952fd34a52f5a471948795682d3466825a431b28e4968fce4a38f869a38356ab5aa8d1568ec9a25555a372bc8ae20c08aad3cccf3205c57ab1ad97a968cd21a2ae4def3678ded4ffd3fe1e55a2f31f928d68ac73a2a68e6e1ef86961af8e09689cc8a13d836260941a706985ce07d5a23102840e13d8379487d21e2af5a1f35393c5686cd3e4f1540318994013c6cf1a66c5a172949a01684cf0e1418c72683d39626b8d312b9c28a2b9522f48b8235682cf0237d475b3998e723808759681cbc20e28ca60f893564dcd3723425793146979158ad62a07d547336186f6))) (q (q (ReplayFast.packedGroup 6 0x616c0aa66749b726d9859790c72e7905d870bf9d857d2c87a4725f472bd883e69d88e220659f72f787de35199f57d0c9fa37395d65bc5f3f01b9c797cec9f23a999997cdc80a0e496d17cccd7e37a5f2f37c8de61848d7d7cac70a15a57cb36797c97c9c5d21239a593b2ccd23b25c1f7078dcd3b3c72e3b384f61ee5b974d29b957c8cb0a2c6940563cd8f207d572f27289c65cb5f1f3069e557c6c2be49f5f172f88d463715f1328385b67bf5f0f27c96cd7c2c5126db59cb2b399ca4265f073a98a454a7cc6a4a75f033b49a7d7bfce8e3628dc16d2c9f26d25efb2868ae16d2c9666d25ef730c89b67955ef30eb84ce1015eef06b85ce6425eeb21c9171007c07e2548ca22ef880a345959e439801e50893097b9cbd620e5e0f3da90ea3d792162ef9e0d7b8c2da2b157233ae972151ecc863bb9479609c5066095edf0cf84be4b556e31f68a062fd96e178bde2e3df5edb3fa84597b5c2de09e5ed30a28ae95cccd4a5cc5eb37ac8f7d7b3c5c607d56e35b89dfd5c8c5ce0b4972156bcdca56b8e557b2ccd23b886415e0cf025e05ec749995397b0c79640990224a68ff614d800a00593097acd56e4be572301d9eb1542d72236486ea542425b28282597afcf267aecffa14d5eb724290796fccee26fc581b3c598197acca0e069944a370582731f98251ebdeae3478d261eb88d308e88d20905eaf23588ce08f5eab2f88d4a34b8d2639d8c3e4149681741c6227415ea73328cce331814e2a882797a6ca267a65ea31ad80f608e5e9f4e58f0e0c98a1a2bc88c22339a827395a936a48f517a6c20a083862202d5b7318880aa1048b4a6dc94a97a5c97e3c28a1637d8aee2d3891e2165e9318a8a220835e8f16e9e8b0f48b6a0f95e872bf8c725c0836213f928a7a0c5fe0f18405794c34a7945e7f31c9e7b1368d2579dcc724a256ab0cf85ba01e8bc25aa5e7303184b24c25e6f51180aa75a5e6b31e9b69799c0c20478f163d68161798c20a083862e02d5e5f16e8be612f8f31775cafe7755e5b31a8eea34c5acf2bf950602985167958c7e231837a6b39cdd795c5163495e5319a8431793d4fe3c09ddd792c6d61165cd70c59cd56b7ca626b75e4718a9db974cd3e2541887a14386260299d3263597ea23282fa0548189790cd9a7525e3f14382fa1ca9d4624b46930ec86916aede3235f9ab978ed102412883d6d8c32a17d9e3676a857e0ef8da613a9b6178dc7261cb83be369858178cd3e2285885978bd04a2d952874a1879578accd21905e272b78a2d788d40a18b8411787c50a53a54f714294f5753c3127535e1b0279d81785c5163328f0234b58c30cb98c1784d9322b35e0f20e8b723455e0b1429c29781d2b220e5e0332884c23b18d1577ccbce202808a24f8ec2281939a41292ae4408fc277c5dff2fd8dc577ed31e06c5df73df8f8655b947e77ccdca71ccb6271c41b319b81b214d5def6b68845096c08624f825977ad2264ea5de73b79769778c80a2ef89424e65ddf31b85165da5ddb5419cdd775c7f65705dd31c98589773cde617e8db1212d5662a48cea2128935772d3e228595fd771cd9e75257675ab8d311c6c7265d9452f14b8b2614c469317c8575191c692106871a1914e03380864908cca7e0a1422b08a88a608c5dc32d1885976fc6723ac87954c6c86a4c6886576eca22028821175fc75275f5cbf72f878176dc49a1165db32a48db176bccbe3d05d030289d01396ce8e2a08e5976ac5f615d5da71249da302583e1767ca1e2bb5d9b049839a3cf5d970e385a215a474f1d39d7d764c0aa28894a5763cf025ae4e5f0ea8e5d762d5d63715d8704e8a9609e5d8328794a575fcd9a181857d75eced237c5d7739d9b69650cbc265054db3c38a2d533cf0e14694ce5365d733cf8f716adc2fa6ad5d6f29a989174cdc7e14380a6511886e28b862674c5b2326c80a6511850e75a887a6c85d6b73f887d61fc10e61f5b2325f80a650a947624994aa6c858d72bf80a606588ca03c88626b38bae6358379759ca6603d823d758ca1a0835d5f2a6827d756c2d22af55ff2bf887a20795fd755c21208183262895d5316385494add56e4ad54eb34b94ea6da5d4f03a9851752c5fa15f5d471898eda1f15d432a7828574fc2ee74ec0a20815d373ae8dcd74cca2a02993027375d2f0c4979974ac54615286c60dc5d270299341733c2ee7335d230bb8279747c36615346df2bf881e1b75d1b25f89222165d174f88b023c096466828b4e2d0987a6e195c1744ca1e3e75d0f02a8a1a0845d0b0d98549741c0aa0815d0328683220825cff2c087f651b5cc70ed9cc573ec36673dcd6a1525cf3408878173bd0e634558af14598ad73ac47a1905ce7286987940cc5f25be405740c8055738c2fa04d9849737d446736c0a62185cd72999cd303b823d733c74a09d5ccb01795f5731c74e3688589730ccc64d28bb172fd02655b9a5963ed6820d098f94bac5ca12b83324ba5cbb0c9820d72dc36a2d65cb362a8abd72bc62a) (ReplayFast.packedGroup 6 0xcd80822f283e63f08f827e9d8de0ae9fa30b39f0b4679df37359195490d2423e691396b6cc5e42157af2f79ada72854a32028bc620f4f9b06a8a0245f934a1fc83523e6919603180760b395dd3e6c1aa2809cd646780da0ae8f9a47a8ef65eb524328091722bf913a06a882a528919612c9241528c1aa28089a27359dde749919e3bd91c603682ba47a87e23e6525b5288785490c0c601d82ce490930943bc58e21f9f0a47491e61639df245f91d644e87f20d48d4627c8ec25ec91aa1298be243b989e465910243e96d64088c5e496879647a919e0a29f9b29b9cd15ecc9f235187f2163861617f91b646e81be14d8ffe40089e651f8a3e5019efe47a8bde47b91c626697b177cd1722bf9f9a47591de46a913a0cd9df2471899a4e59cfe0809dd57e6cafe163861647591de46d913a27c8ec27e552634418a420b292617c2d1d246691e67c292f744e92f646a84a67e652f72bf91d624391de3b092f57c2d13a7e79f0a7e6d17e7e691d57c2c1aa12c84822c0917e475919646c87f235189aa4a38c3e31d9f0a47a5f9f06a8a0245c8afe475882a4779cda58d919674991c57e6c3523b089f206a82d61e5902a4088f8243e81f67c880064a15f9706f834a3538ff270752f712983362f292f558dc2d606a87e224f8bc658d5cdb25398b55a6c7f678c56735a687954bdc2d602092f54a5cc327364a4f0368a4e066929659c5e8b0cd84a66ce80827a29025565d5967a35f9348295e17e3c94662d5f8b020819a5d65e8b55b9e895ecd34a5ec4d573168d564215f872ef808a1308392168883a4ac9569728c9fa1f79ca17e0c5ce06b96617dfd34664e55d302685c61f783422f995d27dec09a69d42230688d5e0d085c60f98fc23ed8f82279931e07d822214d57cf3ab97cd586d61a07d5f771ae920d7dcd45a4f15ebf0259a75495ca624955b9f39d87956b7ced6366860237c510f27d910d62aca3e38a53533ba93515cbc4f2715552f62a8ac9473c9ea0834f6327a9d86083887e1879cd646d919e19b8e126b791e9384d1d227289c626f89c227a913a38491967d994fe0c891e6082820e786805a163861e18191aa46d91ba0cf81b23fe90023fd8f2644a902202f80da03791ae4728f620a591a64738e2a30f952e47b86ea1e1847a130971647851cf39d8e862bb8a9a47b4f6353f969e46c84d6063813646986e61e28eb23a191e25ee91ed384c21a47489ca27089ea44e8e1203082c26798f924a69ebe46a807a3d884be3c991ce05c83360d1887a7d2893a223895e25a91ae45f8a7a5cb91c64788c7239d93966e75ebf44e80c247489ca0b099e63e38ff627189ea7af805a0038212163861606c91b57afd13a03091d227282c26798f924a69ebe4739f4a7dc8172223895e5cb91c63aa9d924795f730b0913a03091d211e84ca12c849a47891ae46c96464d2928a53a8c3e39d972d7afd1d244e88722379e724c291ca46b847a132849a47891b22688c7e4a3971679b91e627e91c53d8c9ea7dc913a03091d2272807a7af916612f82c23d893097afd1d227289c627089ea44e8326083858e18391b60cf9ebd7dcc67e1a291c246d9cbb1839cb97dbd13a01e894e0a2830a0b791664698eb612f811e2a1816e4999ee17dacd6a7d85f674748a0227e919a74091c53cacc4e3ac8f297d8c36a1535f5b0b39f5a4655f5f06a808202f887a03d91ce46b9e720cd8f5a3d78f163c889c26375f5b0ae82d60a8919e47591a603b91ca7619ee97d5c1aa6378f7648d808219d833608d89ce5775f5316385d217685be16991aa47991b646e96fe0d79cf62c05f4f3b184ca2b29f47240816d592c4825925c4f2529c4d7aac3427aa5acf30c9acd70cc80a70c563f070963d7cecbe67d15f372f39f357b7c07a7b756e302296e17a1cc1a7a158d730398d5797c34279756ab13296a9344c97a3444fbf0b58fbd652ca026525637284963551cce9251c538728093855eecf025ee50832f190813eec07e3ee58a728198a57c2ca3e7ce58fb17298f95cbca5a5cb5eef3539eed5ccc3425cc5df31759df1212c97e2125df72f29df55c3c96a5c3416b254816972ac2fa72a5c2f27c9c2d4bacbee4ba576f017976d292c2c62925b7b2599b794bfc94e4bf5ad31469ad1547cbc254758cb2f698c9678d42e678598b0b6998965ccea665c595f12e995d674c09a67458b701d98b5620c0e262057d702297d5432c01243250af25890ad67dc9fa67d5e973079e95785c9ba78546df21e86dd780c94a7804c3b2a28c3973fc87a73f5c5f3049c5d5f8c1c25f85a2b0ba9a29656c97a65659db01c99d959bc94659b557716c95754dbc5ae4db4ecf17c8ecd766c1ce766587f017987d581c5ca5815c432e69c41623cbba6235bc72a69bc5706c07a7064beb25b8be965fc9f265f5e5b3069f0974bcc127965c1703b9d2d6f7c13e7055aff1829bdd5e2cc6a5e2574330897416bac31a6bf534f0c0934d11bc4ee11b599f26e9ae9653c4f6653597b1469979)) (q (ReplayFast.packedGroup 6 0x4798d462809e2647187fe2f788da28d93c5789c0a64c69e2606544473f49f5631f858e45c8afe0d88c1a477844646591d244e9fde186862e46d919a06f82ce01d9fe2471894627f87e278bde2e07d5fe32bf899a1fd95c23778b597f7d13a47484464658afe477858e45c91e67eb919a18585fe46d91ba3538d8e7f591c6202807e27e8bc61f89d8a20f5fd72669e6d7ebd1e644e91d22bf91de45c81d606a82ce01d8a0207d8f7e3e1904a51f9fae7f591c67f6c7e25285fd73068afe31f899a1fd95c267788da2b68a2d7ebcc1a0d88c7e22f88ca6778b5a118ce7634d9c1d111cafe477882a306836231f84fe163917226a80f27499dde795844647191d239d913a118919a06a96364799e4e3b491d647b8a820b58259118c09e0628462488563727e87e2021963652891d64129cd63df98b64675c6b2f1894671a5f5745c88724725df303082c24c25b036c0883d62dc2ba49f4fd33f491ad4bdcec64bd588732889fe250880a02695990f5cca236383920f58fb23f18f4243a88e263956ab3128352599564b2808ebe12d8c4a351964a47e568b25293fd569cebe3518bd256991f94bdc2d627d894a1e5902a40890a23fd9b2e274853547fcca21f88942202808a56750ef25496a93f4d0ee163917221f91e212d91d244e92f6479988645f87f231283523f4966646d861a18791aa4669fce06a80827d591fe5d6919e3b180c677c91d5599c7f206f8d5e5994fd30d48c4a12d858e2f68b0e46a861a18b91b646681be14d8ffa3fd8fd2408843203180da465919e73591d63b19689621c4b616391722bf882a47798b662191aa0cd9fae466861e18191b646e81be0e483d63f08fb63f192ae4c790ea14d9e0227191d677891c67f4c7f62659e317ebc33612d80820f98fc23f1942243a9e024759f564679cd646582ce79c5f570cd80da0ae9f8a2709f55621d8b612d858e186862e46d919a06f834a6218afe47784b67ed91c61f8894202199b273790423b18f1647580da7eb5fb71fd9355737cca227f8942021880a56658b72bf91de12d858e2f08bbe46a91c6186862e1fd91b646681be0d29356621d19625480c60b3807662d89c24b553572679cdd4bdd17244e91d23af92f645f87f231283523518bd256991fd4bdcebe45c887e44e91d212d858e2bf882a4778bba62191aa0cd92f64669fb646589524d592f97edcca212d9fb6475894a78093fe7f3828a0b28c524679f9a47a5fa729b823d4bdd13a46a83364748a024bd81aa0209df67e958877f489ea28089fa46691c61fd8c266215fd32bf91de2ee858e7e591b617991ba3638dca440904a4fa9de263991c624e89521fd9cde4655fcf0cd90da435923a3f283e600184314d5d3566395fcb4fa98e73288bba345564b5069c3543bd1ae163917243b887e639862e18786065925fc77cd9b9f3f089c24ab8839592d1d244e91aa46d91ba0db964a46580c601e9b9e3d69e720a282da0b091d64678a1e5825b9f06f83364c78f1627695a1592d34606f833612989aa592828a6e7917e2c087f235795a23fe956e7f083d23c9838203691b246784f23339eae3495fc3016808a0828a224715b9f06f83361298afe31b91de65d9e8e3f08fb64c795a234d89da2d68f2e23088ca036972f08f919d592d34606f83361299b9e45f8d5e5688ff6408878259286ea46c972e47b5b9f26a8afe31b91de65d969e7a391b255b84f24099b9e34c5977016808a73f91c54dfceb628f937e1e551a306a80820cd84a66378f7e55b83e60f48b6a46880da7d558e721f90ee1639172474919a44e81aa4d19fc247589a2639919612c80c601d82ce4c28f5a3d78f2207d89ea27f89c24718f16775835245f58e73c0913a06a858e735919e03682ba63991aa0cd80827d589c226f9975639d346639946227a89fe23189b64715fc34d1913a06a858e0b589f6736919626a98e646a84a60cd80826378f7e3c8956e40883e60f49b3a1e58b6a47a8e9e4779fbf51991ed639c9aa4d1913a06a858e186851646d834a639961a3578d5a4769acf74b91e9639c51626a913a01680864719cfe6b38afe2e898e57eac0da5775a830229a7543bd1e643b887e1639faa4749a8244e91aa12983367ee8afe45f87f23518be27ed9196031807a619975a31781be06d91ea46d919e29886ca0c382417eec336129917220a91de2f29fb6465807a4be8fc24ab942279c828a0b0919e299823e2329ce647187e227e94a17edc3367409cd6471919e1f8808a03681b65d65a834749faa21f90ee163861617f9a817ecc28a7b05a83268913a46d91ba4d281be0d28d4e14d8ffa3ff90023f4947e7ec8afe0de917e1fc9fb646584b20319e523cb8c3e317805a01f91ea4718ef62869a824c65fb7268809e0c8851610181962e888d67955fb34779e6e36391c627e8bc63715fab21f90ee16391d246692427ea913a46a81aa12980827c2c33645f87f22f8975a03180da7c25faf735919d7eaca022bf913a06a91aa47784a6) (ReplayFast.packedGroup 6 0x3fd919a46d81aa35785353eece7631f84be2538eb63a791ea47b8cc65198d225ab84da47191b22f989ee0488fb9407c34601e84be1e59026408901e4a6956e3fd953277c930a0f9919e02f80162c28b0e14d91b64d486c247a824a28d8e294ffc58e3f49f56111917246a91d22ce8ffe479913a465807a12f8afe322882a47793fe39d970a47889522f08eb23b191ea4758a623588e4a1b386c646797b246d570b2bf91de322913a46a919601e84be163934677e919a187860646d91ba0cf969e7a391b255b84da409970a1e086ea47b53ff2bf91de44e91aa465807a12f858e4ff8796478902677e929a55b919a4c2861e0069e8e46d4fff44e91aa465807a12f917280591da0d18be24be8ffe3f08ec23aa942247591ea77c930a46780be61c601744e91aa465807a12f91722bf882a4778bca3ff8ec23af8eaa47591e247a9dfa466a01a5d898721fd919e47180c2805601b02f88ca73991c6805c80a25189fa5455dfb2bf91de44e91aa07599d202b956b4d091c52cedf5645c8fd211191aa44e91d216380f255a8b3a4768b020d1a01647884c22f692f639d8ec63ac8e9a47591ea47b9cd62698c8e2988d9646788da1ff93e27408a164668de60208d3635983e646d9dfa3ed52f72f684c20d1858e1e592f640991b655b861e0f98082466601703c917231f850a26a93465c58d262e291d63338e763ba91b247a848e28f879640a90a249789f627b919a47180a24884b3b55a8fd27d580f245c844646a913a474858e2bf8c8a20a91de37891e21308bc24ff8e763b18eb247591ea2698a623588e4a23686c61f38b3a1fd91b665d91c60cf89422029e067a353ff2bf91de2f08ca213091fe4ff91c624e894a1fd9e324754de32bf91de322917214289aa4d19d2e5c58d3265d91ea4758e763788a3e77591c61f8893e64f556b3f49f5603c917211191aa44e91d216391e680091e21308ebe2fb8796409902255b93ea43e956a80591de2bf91da3519ffe3739f6647560172fb8ebe7808b7e4759f66372600347980f244e91d2163917231f850a26aa0024768b021fc8d462f88b8a39d9ffe804d1d67d99cd63bd8dce46791ea43da00f06da00b296907d7ffc9f237391063e090a24978a362758a42637919e7ff9199800c9aa479a002801ce763b08eaa34c91d647a8b3a5d860034798afe4778bca26a913a474858e45ca0024759f662b691c6202808a1f8963620f919a41283224408196707820234f925647a4adb2bf93961fd9a0e5708ada23660032bf91de47991d216391722ac89f27fd919a7fe9106428925e28d8a424679fff0c1823d7fec9f21639f0e7078d8e35391ba17a91b57fdcafe47789aa479913a4749172075963628b91c64e59dd57fcc16e0f988fa2ca88397ecd19a0ae919d7b0d1d60b591995ecc0c20cf8f314bdc33e1308796409902255b93ea3fd83e64b7800a2c685353ffc07a12f8796409929a55b930a00692f9111df563f4858e45c844647897b247691d244e8ffe466862e18585fe47991b646e8d463af8bd206f835614d900251f9baa27a89f227e91d64719f6602a919608284ca7ec4fff1fc858e06a8ffe465895213282ce01d962a479861a46d83563579ec24bd92d63ac9b5347580be03091ea61c919d58acebe28096293ffc1aa1fc858e03c84fa7bc91e6186860246d91ba0d58d5e14d8ffa3ff8ff64128faa4089b52471894227f80867fbcbd62115b53029899e065818a0a2810a7fb8e763b18eb247591ea28582fe2988ae24698a7e6d45fef1e5878a12786e646c9fe704d91a57bcc1aa2bd91de3518ebe2808bd270d910643d90fa3e0931e4089ef2471894202199f57bcc4fa03c8c0e029899e065828a07d8796003849e14d91b246d835e7bc57b311191e27d58fd216391722bf882a47791d244e97b2466862e18585fe47991b646e8ebe2ee81be3538d8e560957e44090f6465904a4c79fb614d91c6009800e250880a20e57b32bf91de3288362322858e4e6919625484ca0b380765ec91e61868c2246d9fe639d8ec63ac91d647a8d622988e4a2d686ce1fd919e47180c22ef880a27f95157f9c4ca2bf91de007879647190261fd929a2d6930a34d801a7b0539b06a8afe4779fb647189422ef880a27f80864e6904a3df81f662d82d64679cd64755e272ca85355eccebe2ee93fd111df563f4858e13f8c7e11191da2bd91de474913a789919a18b861617f91e646d91ba35181be0d597b214d91d64008ff6268947e408928e2e291b239d8ede1b891ee1e18d8a12696867d99195789d13a47491da2bd91de31f84fe16381aa78991960b380767fa91e618691b6357835614d961a3fd89f640891d62689fe57fac2ce2bd91de28081f63df8f2241290227f9893a5ab9ca24715fe74a38b8a46c8e761268795789d1d244e81aa47687f22bd91de3008c7e13f858e26a80f25189e562e79e2618697163ba91b647591ea357835627d8a3e7f8c53641c9001789ce76474913a06a81d647687f2)))) (q (q (q (ReplayFast.packedGroup 6 0x75791ed7dbcc6e3c3851a6835f5f2f28d8e3df8f8655b947e29b8dc60cb8d3634f854e1ac91e9105cafe477917220a93424788ca21fd8bca0e48d8e0208a0206a95a607b828a07191a67b0919e0af82b647591962659ce251b91b22cf8b36125854e429951e1a386aa3ec88fa46f91ae3f684157b0c6ae2345ebb3e181ed293c2be2935a530cc9a517acc51277ed6ae6a956135848dc5759cd8e46e5c8b07d8a0e4755b072fb8f7e3e1956e5b5947e0f98cfa373560f4078a6e276960d4a4c42a0f9501f3638bca29b92e63714a6f0e48bca0f7455b35c854d111d172111887e15692f2194913a5e991b6185861e46a91e629b91ae6c191ea67f91da1fc8346723919e06d901e465807a759501f45c844621f855a4bc97a646d861646a861e479865244e8a6e46b9b0647a99fe4768be23518c8e16380f2407a0024788ebe7ff92924755b07194867e46780f6092823a28d8a660c191d67db919529bc65219d867a1299c8a46791ea4658a6e01e82420a282de0c391a64758ec227c92fd67fcd6e7d84b3b27c964d156c87e11197a646d8b3a21f8446194858e45c855a6c199fe46b9dfa46780f6092823a28d8a6629b828a47a91d245f8d52466913a47587f206a894e27d8eb65935dfb474917e46691aa44e87f20d180760689d6712f92d16c1c15602b86522bf99fe46b8c8a0da9f6235b8b3647a867e46780f6092844a08e88b611e828a75a91d246691aa44e91de67491c567fc65219d867a46791ea29b824a090828a474919a46a9f5e44e57a7194866e19c866a1ded19e47a9c8e46b455b2ce887e1118652186855a5e991ae0d7854e35c877a723919d1dec44619497a646b835e1538d362ce855a186858e45c82c2474917e46691e644e807628098ee5ec80c23df8f862c5929a51f930a1de8dcd5e9cb3a156861a21f8446194858e19d867a46791ea29b824a09080be0a291d245f919a479913a1fc835201d8a0206a95dd156c61a179887e111865216391722bf83661538d3635b91ea19e91ae7f791e247791ba15691e5483cbe26274b3b21f8446194858e45c91d2466919644e9c8a46b80f22ce917e37891aa0208346483919e19b867e5e982ba46d91ea47597b23238a624798d6667f520f44e87f206a9cd6092823a4758a3629b828a27d91ea35498f1378dc8a46b80f219484fa378919e19b867e46d91ea0d7920d378c65209288ce29b844a47a835e19c91b52cec87e1119c8a46b80f244e865216391722bf91de3229b0646a8b3a37891e213098ca67491d64719cd626987f646788da19f8a6247a4de3111887e72291ae1949b062ce91aa44e8de28005b0703c84fa6c15c8b194867619e919e72291e96c1cc8a6c15c8b03b9c89091c30e0915b570d182ce5698be27ac52d303092d277c5b530b381aa25389f65c28f7e6375a672f893fd632cbc206a82d627d9e025fe98dd5ecc7f206a8a0235195de089991d5e9c3461fc82ba02081aa27d9f1a2908f7e3e198f255b92aa2c3925e1de83e555fd29a4aa9f4d156cd8e55f45333df8ffa40981e207d878215689c614c575731f84fe30b89a23c08d315c2c07a12f929a55b970a4468b6a5d5570b01e84be4a6956e446801a0f4569f25180964a6956e4129ff15a2c9a2677567f2698c7e1428f022e255a706a8a0263753ff27c8ec24aa947e6d5925d4bdc94202299f53f4c9ee24f9a753d8cec65a2475f71c9dfd1a8c94a28f89f6136d67e2b344473f49f56136828a11191960b682c24759d664674447136828a7d591723f4844646a913a474858e2ce91da2c083461fc901e47986a247884c22f6875e4759cd6269919e06d82960ae91a64668f627409fc2471975a25097d51d7c4c20d1828a1638ec625282d6466861e7f091b663281be3579eb91a8c0f20a2876a31f850a26a93462e2818e5c58d263b491d63338aa20b582ca054827e466919e181823a1a8875d407d13a47491da1fc83462c080f20a28be240791e213095a630f8c4247a9fa646782ca0ae91d646692932698a6274097a5407cd461fc80f20a28c7e14289aa2e2819639da01201682d646680a24718fff24f99f52cec0f244e91aa45c8afe4778b3a4798fba47884c22f08ffe471894220287e247f9f863ac8ec646e91ea475860661c9fb13ffcafe20a93e226787f65709e322889ec13eecc8a2bf80f20a2850a26a9346063971653d8d324758ed20ac9fe633b4b3b2bf91de44e91aa45c8bca2ce91e21308ebe47f91c63ee91d67359d027ec4fbb3af8bca0b59e0246690da43e9ff92cecc8a03c850a26aa00626a828a065805a2bf91de46a8bca44e858e45c8b3a4759f662b691c602e87e25288202412925644091ea34f9c1d2cec05a0b5919a0289ffa47191021f8904a4a444db7d591723f4844646a913a474858e2ce91963ff91e64ff91da2c084da47889524bd8eb23b19b5269944db0d1807a12f858e31f93464078e763ee91d6268971634784da33191b247b86f25a7878246e902218185ee) (ReplayFast.packedGroup 6 0x41b92022909e9a0c2919d4f2c07a0cf956e3c99a5203091ae609919d480c9f2440906e7bf8a3e47b98da47a43d72bf882a4bc91e646d91ba55a91de0cf8d4e40789ea27c89fa47599ea471422745c9f560888446470862246a860e18a858e0c783d6480913a47991b647891da0cf8bda35292f21fc81be6ae919e4f291d67409f66471808a2509a76410931e41f8f1608985354f2ceba27c93c9480c3d608884467d591c20c7862246a860e18a858e26a851a0dd913a65d9aa64bc91ea45f91e646d83562f89aba467868a5998c3e3178b8a46b87a648059772c083d77d5822211191c218891aa17d860e18a858e2bf882a0f589a67579d024bc8c3647991b646e91de44e9f660cf8d4e65d901d757cafe4bc913a47991b646e91de55a9f660cf8d4e40743d72bf882a08891721119f56470831e18891aa17d860e18a858e800913a47892f247991b646e91de4759d662f2833e35383923288eba27c83d6701901e202805a75791c5800cafe44e92f246d91ba47791d60cf956a4798d4e27c901d55ac05a0229569088c2224665fff0ca89a63bf953d4a4c33602098de5778f7e55b92925b55ff34819c110fdca0228f8ea66724223111887e470858e44e92f20fd91e617e861218991ba46d91aa020833e10a91da1fc8d5e5d980ba47189fe2f99b020a29aba46782be08882b60a391d611e919646989a60659ce203c91b211f91ad6aec8d219486b61af966646b8c5e47a576747687f22c091b646a833e02081aa4f8976627a89f64758f0a26595124679aba46580ae030931a21b9fe62e788c630a91e17f9cbda13197596aec9963c293e22c0832a643953e2309ab95d9cd5e1fc833e02097664788bda6c0828a5aa9f1b46782b60a3822246591a61259ce246c56ab23486521ad96a96c0c1aa63c95de5868a3602f86520899fe55d9cf065ab991a46b97666c091960b482b6475919e28595116c0c28a5ab93e27df98022319eae2e7919e78c82be475576706a98f2577961a28d80be03686527f9442b46a808245c8afe477839210a91c61f889fe2f3880a6c0442b46a8afe477839220a808206a91721fd93e210a8fc23f18f8243a87a2478976627a89f67c695c15d9d1aa4778bc232893e202081ee63781c6469976646580ae0b49cfe7c6c9964755767020899e7389e3246c91d61259f1a252919e3459c165cbceae47a47a34d09aaa02b442b0f783d22f0847a4788f0631b97650fdd13a21f92f206a917211191c21638db6280842a46d8d4e0fd8b0247687f20d59ff246a863602097b20a287a247197ae410907e3c58a365cb47a316380825ec828a2f883567ff91960b482b6475919e29988d27ab97aa19487a21e99a0e46b966631291e17ffc1aa2808d4e0d580825ec9ffa360828a2f887f22679ffe467828e08891a611e872a738858a46c8b962e884967aa91e17ffc35670588d275391ea19491ae31796657fec28a2f887f27c599224408a363c9972f02f821e5cb5ff30d587f23538a0206a858e17c91ba1d797b20a29f5e47197ae410931e41f8f1614d80be087865208e919d5ecc3561fc8d4e28081aa58698f257786525ec8a3602f9fe7092919d7d7c28a7bb91e22f49f5e46582d20ad91d64678a6623497aa19496ab5aa91ad7d7c50e26798d57bbc28a14496ae63591960b482b6475919e3c39eae683475f28080760219196471850e26798d60a283120ca82fa46791d64698a420719eed0fdd2f210a91b63538a0236d913a06a9172111887e470858e2bf882a47783f646a8636020833e7f795a67d791c61f894a241292ae4408fc21d75fdf2f28f7e3e1956e51f9fb371c8dc57d7cafe47791aa2f2828a76280ae76b8dc67078d8271c8d8639d8fb647b931e1cb853616286520ef84ea1f05daf0a2910243d956e4c783de14d838a19491b22349ce2467828e4695d8b2bf91de2f293424789d5e0f98fb63f1931e51f85366d69c1e19491ea39d8eba32091d62658a6273f8b363925d5f11e84c612b919646b899e35dc0f206543f72bf91de46d8d4e28081aa16385f27598e1a0fd91c61f88bc676294a10fdcafe47785f27598db61639fb646583f607d8f8651f8dc67078bba39d91e231b85125ab97690fdc7f65118afe0a282d20ad91d646789962349eae73f86be0fd8d762d64e1b01d80864659fb6471442b4bc8a0244e81aa111887e470858e18285e246a91ba020841647687f235183462f89c5a3df8f763e1956e5b58f2641f947e0f98c3e02f842a28d8dce11e91ae39d8e1a1aa91ea392853a1125c5b0208a0206a95a607b828a0719ec2469919e0ad919673891b20e083de3f089e60878f2d105d1aa0208a0206a91722bf91de36383922f29f5e56981ee0a281c67b091a646784160ad91c646587e22029ce220f91b276b903d105d1aa28080822bf91de7d795a60a29ec246782be47581aa07b81c64698bca0e48d8e45c841602b9ce246c8cbe7db91e212590a65478fb23f188fa2388fda43a845a71686d6)) (q (ReplayFast.packedGroup 6 0x46d8c8a28a91c65249de21f891ea4128a3e67b4c8b50291d244e81aa38689f625287f67ed91960b4a01a07d91ae3e18c8a68983624aa919e2d68a42358972e4974f1b45c9f5646691da47587a2474913a06a89f62bf91de4788a2e47998ca4718f1a55f9de1632cafe45c9f564778bba474913a06a882a38689f625287f65119fb6570919622f82d20fda01a47a994e46b47a32bf882a7d5919a4769d5e46a98ca17185de4798f061e88c1228a94ca46d58cb7d591da45c919a7578afe20a98ca6aa87a24bc91de44e9cda46558cb45c919a75791aa2bf822247791d244e91e627d80822f298ca4e58b3e2cd91c61529fda46d904a4ab833e35391023f09fb178bcb3e2cd8549757df5631b91da08885124d29d5e6aa8f065d7899a2d4ca2a02c8df62d49401757d1da1449f564d29172088919a2bf882a44e8e1a75791d227d81aa47791e628b85ce4d491b6471a03a7f687e247a997e4105d5f7d5913a4748afe4778c6e45c919a47698ca6aa975e465899a736c2d23c691c5632d1727d5919a47489f644e81aa2bf91de47691e628b93524718f1a7f6957f1f882be0b4904265f956b467919670591e94d4d6ae77551db45c9f564708222466956a55f913a4d491d647891e64768b020b5894a3b191d206a89f644391aa50296fe46e85a60969b5247198ca465510f06a80822f683464435b5301d84ca78b81f5632cde248091b212793fa5a953537d59172466957e44e822247991da2c0935217485a646a96fe46e5353475919a47489f61fc81aa0b5934663291aa02083466378f7e4128fd247196ae4d49acf3ad8e9e694dfbe47a535347481aa27d82d66378f864aa80824979a522748a4247a9b02467935246d58cb47591d227d81aa0b5934663296ae4a5919601d894e73681f646b8f8631f84fe4aa976a39d8ed24ea91ed632d1d647489f606a82d64718a2a0969f0252fce9e47b529726a80a652f8ba22eb9e56231929555fd1727d5919a176913a55f91d647891da0b5894a2f491d2632964a6b5919646b90fe46a99773789ef155fdf5644e917246685da36d822247591da2c08ec20b58a0e28b91d206a825a4719396632919655f997646a58cb4748d461fc81aa28382d63b085da01d894e73697b27f998a246b91b647a919e1b19c8d55fc516029840e2eb931955ad1727d5919a47082222bf882a7e7957e46a85d263285d22bf91d247591de44e956a47982d627d9b5206a919607d89aa3df8f7655b931e75791b60cf97a67a3853611e8d5a6b35d5f27d82d62bf91de1748d6a152836a46b91a27a2935247a557f2bf882a7d5822245c9d5e4bc91e2475913a38691e60b589f625281aa73e91b616f81f64e68f7e3e1957e4655d5f4bc91d644e91e675785be7fddcfa46d5d5f38682d6757919606a89f62bf91de4d28c6e3c69cda47191ae1fd96ae21683626778dda2d65d5f2bf91de4d28c6e7ed89aa14594624719d2e39d87e224f9d5e47a5f9f2bf917246691c21769f9e7fd91aa632d1e247491d647798ca44e5ff745c9f5646685da2bf882a7fd91e23af91d228091de44e91963288bba80fc1aa5fe5fcb7f2909d7fdd19a17691e244e939a4745f9f45c9f56470919a1768afe20a9f9e7fd80ae4d091d247591de44e919647182da3c65ff77d5919a1768db67fd5f9f46691c280f91d27d585da36d913a4659fae7e791ad80fdf5636d91c246685da7fd603b35b9d0980dc08a27e8fcd4b6c35212e92d980cc32a14387c980bd2ce2d9602b2d9a027412906d808c30e29e5f4742894227d18ac5071c1c615a601f12e80c60d292d5806c07612e80c6598552f2538a86047952d507d41e0f84f1b27d81aa1f8808624f8f19805cbd624f807e132884624192164278f5e7d358a306d98a1804cbbe13091fd007c4ca007600741f90955d3c4ca241974d800c66a7e55fe73548a3e593425b24f808609681f623c9f9178bc9063df5d5f28f993d699c2d624f9e2d694c5d206a82d627d8a3e63799eb489925d43fc0820d190fd5fec2ce01d84ca25481f65fe8d1565dd5a66998f85599cd2e589cd1e1418c95584c9521288cb2048816e50e96a126cc0a626c9625138c09e1384907254929a4fa890654e52030eb9201506ced24ca53cb3b59a7d241c9065a8520302984e3138840d407d3e237d4d4b3668ed237a4bef3ae89f2373442f4c790863c5842e14d477b3ae89f2639941a70744472f289fa02589462029611089ca3e2ae422308884461639f56470862218a860e17d91aa089920244e901e47991b647891da4658bee0cf84c6352807a0f992f23ed8fc61fc81be4c79fe62cb853603180c231086521de501f2bf91e24bc91e646d91ba46591de0cf8d4e01e84c6407957627a89f227e8e763a891d647191ea0c9899654f52030899f560888446470862246a85f6183862a163913a0f5837647991b646e91da4658b020cf8be235292f21fc81be4f28ffa14d92020c989a23c39aba646919e1a091ad480d1e647589f2) (ReplayFast.packedGroup 6 0x6284a4f0a282c629347ab0d99d0602a944610487aa1504e3f0c79d3922cd1a62a19bc9007cafe0899f5608891723d8913a0078e763b18eb63a791e247a8c6e3048d6242f8dea27a8a2236091c624f88b246a808a4bc87e247791ee2d9880a2f38d4a4ab91ba16883927cd907a11e8c9a34848b324f8c1242f89ea31b913a2bf92f251887e246591de0b6807e2d992163d79e7246b836267788b25e2401f44e8afe7d5822245c801e46a946e471893e02291d227b87e24778b662f3a01241292ae478909e3f08c6e38f828a0b282da0ac919e46591a603b8fba08f9fa646b8a3647a84a60cd9b760f691ee0e49d7e46e4e3f3048aca49793aa29f8a8628d8a3e29091ee46991ea4678ed23588e3e0b78dea398827d51bd1727d5822200791aa2bf8a224f8820e0849352775828a01680a2478893a13092f247791962f09e0243990a25089f4626f9f4d007c01e0a282da081809e465401f4bc9d9247189ee24f8afe477913a51b91e20079de2465904a027909e0818aca0bb8a86469546f44e92f276491c61f889ee24f8afe4778c6e51b919601f993e2d98a3628f8a4248591ea4678f5e3588eea79c8e4a535c6ce46b546f44e9d9247187e227b9cfa46d809e14589aa0819d2e0c191ea4678d5a6284f633d88ec24794f632bf82260889172479913a3d891aa175946e28991c6083821224f8a060a280b60c1919e47487e229091de64c925d51bc5d67d5913a2bf882a089822245c87f647491de2f294d6465899e74f80a251b91a608193422cf8b360ac8306478854a4ff919e13091b640b9615535cbca27c85d625382da5c2909e440925e274989d3d8d13a4798afe089822245c8f62289820e084828a01691c624f91d21f891de2f1993e28f89d247a98a680e85c246d4f637d58afe20a822245c9e6e1fd80aa7f594464d5893a0818212478828a27a94d6477919646d8bba32884ca17097a63d854d72bfa03a0d991ea104847a4748a3e4779fca4974c2f30b97454b6cf0614687c9476d04a4409c1d386ca0e07d99ca3e189d25354c8b35c85451d7cc6e3058b59096d45a64c883257593dd089d1da7d5822245c919a089913a2c091d645f91d21fc89f606a825a1d791e638691aa020834632291b635792d9322d1d227d8c8a4f491ea28f8e8235498f247b85ae569de4246e4e1b39d91d647489f644e87f22c096fe46e957e47a93d246d8e1a357835616691e23a591ee69f8a2a74c919601d82d26c0557f39d8eae3a091e247b8fff3319a851d7ce7647481aa27d87f23a98e8e3ae91ea47b91e21a88cc663691966a191c601d894e0b491aa7af920a67c425b466913a47481aa47589f645f87f22c0875e4798ffe46d8d5e0d5825a46a80824b6c5c66c097660a282be471919e2f99ab9096d1d6474913a1fc81aa3ff91b62c096fe46e859a38691e2096828a0af82d246791965aa9d322f591c5096d6fe46e859a0d591d235781aa47589f61fc9b0209680764719d324654e1b2c08f063869a860de8ba25d24fff27d8c8a4f491ea28f8d52801925d1d7d19a47481aa27d87f2351875e46a80820d185de2f893c63738a362908a3e440919e47a8f261af80be092475f47487f24b691b61738ffe47194467d797b201680761d7919646e850e4b14fff0218ffd4b6d1d235181aa27d87f2322957e478894a65c98a247a919e1ac9c16723919646b80764b6557f47481aa27d87f24d2851255f91c624f825a65c85b647a91ba1a880b24b1557f4d291d27ac929647a91962539fe54f4cd663c6c6b21514e1b3c1850631f991a69e899a28a4c8b0a282be293dec246747a33c1934637a46a326a9b1110ac6ae150422745c919a476822247587a247886a246a91d244e89f6089842a17185ae46d91ba35a85464e79e4219486b21ab91ae47b91ea4678a823a58a4d10ac2267d5822246691aa44e91d23228eae3a591ea47b8d6279091ba10a832e0cf8e1715291b5322c22645c9f56466822246a91d244e81aa02089f62bf91de2f08ca22528c8a46d833e10a91ba79091ee38591ea3208ef2358993646782be77a98c5385ca822f08ca22528a3e3569b76427909a424956e4fa8ff648c9c7234185363858e55322cd6a151939e19486b246b91ea12b8c527f38d15089d1727d5919a46a91d244e81aa02089f62bf91de2f0894a47985de3ae822646d833e3539df62fb877a56984c676b9195089d1720889f5646691aa4798eba177913a02091d227d8afe4778bc2328894a10591ba78d857615f837e3608da65078dca11e910244193d22e190a247a88f208946a345c9f5647587a247691e22528afe20a919a08891de474913a32889f632286a24799cfa46d859a46e9e421c691ee46c8a8238691967ed9e3e47191a6778880a04c9669386ce9625282d204884a27b193a91a8d1d23ae85ce46d8366152854280e8d3619486aa1ab91ea46b919e31482be1a84c8b45c9f5646691da47587a208891d244e81aa27d8afe47791e220a8f1a5029cfa))) (q (q (ReplayFast.packedGroup 6 0x79947ab14a913a2c0917e22c919647487f224191c627b87aa0a282c6293919e46d88d21ad86be06f8d5e19491ae47a8c5e28f99991ead19644e91c601f91d227b894e45f87f22c087aa08180b65bf868e47896122f591b221184de412909e4ea91ee1cd9d451a3cb023c185126a196ba1f187ca2e68cc67a987661e8869a1a38d7d241c94e47487f27a49d920a2830a0bc91aa46791a60d1807a06d8a420308a8660648b347487f271f831e38f91aa08391c67f08fd227a9042412921654c909e43688b224191e23ab91ea4f49c1646d919e06f8d5e290906d241d3461a89ad247a8e8247b48b338f91c624f831e08389ea2f991d251b88b247891f246c9ce24698a860a68aba4678a3673448b34d189aa1a892da64e91ea1948c3e35498a914acb0244e91e6138919645f91d225387f227c8d4622c919e06d82c623e997239d8e8e3ae91ea14a91ed22cd1e60c288b27a648fb0b198a122cd1d20c29d067b091aa46d83462f885ca6ae452b4788cc66369a8602d9d55138c31e38f8a2608340177d580122c0913a089822245c88b245f91d21fc84e246582da00591e23b1852a47189ee805452b0b68ec61328906427894e4749d9228891aa083807a14a89be7b89f4623f90e65a8452b47492fe49791a629082de46740170b6917225391d21fc9f5608893460058e763ad8e9e47a91ee5198d9633198da5c188be37a88ba4718d6611e807e46d81be0d592d24b5919e03194d609240177d593460b6917225391d21fc8222388882247189ee01f91f6427929a412852a20d9bb646a88fa126816246c80165ae9fe63ba91e947dd1d227b8aca49794622a18a3629088be469919e0b7823d388c2da25391d21fc9d9228891aa083941a0d1807a12f91ee2a08e2226f89ca7b892d2427919e4a682de05b913304791a5388c2da25393aa4bf909e44c91a5138df5644e91d245f87f22c0822245c9dba47187fe24f89ee38891e23b18bd654b909e41293ea21191f602291b246a83ae50284e154bcec647489ee24f946e0a282ca081919e016809e03b884646a823e48584c222d90da713546f4748aca4978a8628f8a4246991ea46782ee7e64e230889dba47191d21fc9f5645c934626a8f1a46a808a3f4904241295324279ace26a934647489ee24f94620a282ca46780ee234823e7e9865228d91ea2ae8d526dd8a7e38891ee37e8d963b49875518d1d227b893e49793aa28f9a5144cd29a0b79df24674f1b7d589aa088809e14596ea2e883ae79588d648848b32c0913a4798ec245f91d21fc89f23518f1a465894e0b698a2467913246a88b2478a01647180aa303946144cc34644c48b30b691e63b091d21fc89f2351894e628919e300946201680aa4718a265eb820e41282de42788b1518c2da25382060b791a62a1811e2b2909e4a6953a11e849a10383ae46c4f1b47991d235189f21fc8ec251891aa0278f1a08191e20a2830625298a246754634748d4627c87f23b08be26279102441904a4289462471893e6a054634749d3e02891a608182b22a183062b08a424674f1b0278c020849296289452b12f80962f9929a5a7816e168812246e91b233397c90f5cd9675e401f4fa91f9004c2267d5822245c8afe00791c244e80120f591d24778f1a471893e1f889ee14a91aa0228bce2d9904a4ab909e3f094624789aaa46580b6081828a0c282f246791a62908a865cd546344e8eae3a591ea47b93d279091b646e833e47fc596555452b47489ee44e87e22bf91de71f9cfa46591b601f81be2d990423d891ae689919e0b1923606f8a42030980e41f852a3c54f1b0f582227d58a224f89352524972e47843d745c82227d58afe44e91d247783d6471893e1f889ee51891aa0228bce2d992164368f1a0a2820602d9aaa47891fe47c84ae46c91ae7389d4e469829a4674f1b44e91d21f8893e64f8f1a28f8a4255a546347489ee44e87e224f8afe4779c7e73e919646d807e06f8b664108f1a0b1919e6898fbb46b8f630d280c63c54f1b44e807e47489ee1f8893e64f87aa28f8a4247a919e305c6be23443d745c82227d591d244e9e927648a224f89e460a2830a0bc91aa0849352775919646791a601691e224e8a420308a8604784c62b19266059401345c82227d582262bf801e470913a479801239d8ea63ae91ea4788c8239892f227c91de46d8d4e06f83d675591c6289805a1f8820e7f6830a410919e290907d0f5d1b6479913a2bf9f560888c167f596ae34c91aa13b85ca0ef83d678d9da9398cd6e3c64013479913a47489f20049d56289805a083828a0c787aa465401347489f22bf91de44e8e3e46580120a282c6741919e3d891a9004ce3e46591d227c8afe477913a00491aa01e87aa398919e3d8dec223491b619486b61729f9646b4e6301e894e29080c249796c254b909e12491a64a691b2058810a61247ab0c282f246791a6030952d004ce3e465894e47489f244e9d0661687aa0c282f246b91b646791a60318d4e54b8012) (ReplayFast.packedGroup 6 0x46e85b229b9dfe0cb833e105cd36385419b45c82227d5801220a878e00991c6477913a016819a466841602d91d246587e225184424798a1e3089cfa0838f9e46d830e47a81be5e98d5a4678e12296a029110c94644e91d21f8880a0168bc627e9fda410904a44084424788ca23af84ca56644430168c6e268844217085aa46d91ba742a03a34d91ea3aa8dba3608d8616091ee0fa9de5110d1d211091b606f8d4e3d88dce46b8e765a24443742a03a34d989a47a441745c9f56088801220a878e4778026066919a471913a027832246a820e28791e647484164788ebe804441745c82227d580121e3882a4778026471819a466809e46a8322473820e28791e644e9cd646791d20169fda410931e11091b6412910217589a631b9fba46b850a10544431758d4e0cf81b1105de2e0da8d321188549066d1c644e81d602e80b247487aa479890673e91e246d85be4e6402708880124778a4e47080264668326758402700991727d58222004882a1e391de29391c226587f678c91e644e805a07580ae6028c2647895c23288bba27a9196254844206685ce16d91b646e83661c6854246c86aa1ab84a204891ae4678d1650e9bd1066c95247481aa06691b63538415110d80a4788e763a88e8a47a91ee3208a622368e2203e836213d86ba10084423b387ba11783c5388c31a72044172548bba373910244193ea3e098e606984ba0ad91ae689919d066c36615086aa1ab91ae46782b680640277d58222004882a1e391de29391c226587f678c91e644e805a0ca8e3e0299cd67db919a46a919e47885de06691d27d9802639d8ea247a8c822988e6223691b602f817e0cf960e1f19e3646e402700482227d5882a1e389961fd9e3247991de29391c238f919a02991aa7d991d244e9cd6467819a1778bca016802646d8d4e0cf8dce7f79dae67c402700482227d5882a1e389961fd9e3247991de29391c238f919a02991aa7d991d244e9cd6467819a1778bca016841639891ba47a9e3634f8a5a15d8dce4f1837e44080266b84a4f45c82227d5801220a89961fd9e32479913a2938e224669ce67438a1a47891aa7758ca23af9e2e46590ee46d4e2329391727d5801220a878e26587f678c91e644e81d617680ae30995c227a8e224788ca22ee8ebe474a03e4654e2347985da0049f5647491964909fae46b4a4f0889f56004882a1e389961fd9e32479913a01680a20299cd646691aa46785de0ae819a29391e21308ebe4749f6667c962a77d86525e9832e2b6c54246d4a4f7d5878e028919a004882a735919e0ae89961fd9e3247980a646a85de44e8c6e61e89ea47491a246b80f21428ad91e3c82a0049f5608891724bc91de44e8a4e46681aa1e391c2388919601d91f247187e225199b241092164ab90da3f091f63c28fba46a8bce4b491e232884c67378d0e4298c3e46e9e4247b8e7e47a8a623589a3d4b4d2f245c82227d5801220a91de44e8a4e4668e22465807647c91c606a878e47087e225199b241091f63ee91aa2f38f0a4ab8fc231b89a2304975e347847a13b90a65698ced3eecc2273e98363ee91b547dd13a293919a01d91c625187e266c9216436904a4408f7e27f81aa4798a324b491aa17799f247d828a0ad91e2543919d4b4cbc660291e247d85ce16d91b646e9e2e3988366514983647a841246c91ae11e8c526be51f744e807607d988e0ad829e47b919e4698a664d351f344e81aa47787f626593a273f9e3227a944678b91e646a91b61778d4e0cf9d8a7f7828a67c4e23477913a293919a1e391c206a89a6735919e38891c61f889fe0218fd26aa91e2778904241292ae3ce8f7e3f091f246a91f617191b635a854a4e7832e46b80da00a51f707d828e4699ce246c849672551f3308850e51098c21044fd344e91c61f891e628c94a27ff904a47a8a5a34f906d388c9a60ca913a06a87f66c893a273f9e3246a89ea78b91e602085de46d8d4e0cf9d89293c206084828a0c382f60c889ea2878a1a46791a646591e647180c20478bc6202807e251930d1e3d13a47781aa1e391960b3807629391c61f889fe25199b241292163df8f5e07d9e727d491ad293d13a1fd89964d093a273f9e3247889ea2ed91e63288ebe17697f91e3d13a4779cd6467878e47189fe02187aa47989064789de24128f7e62d85d216f9ff646a4907735919e0ae89a644e8c6e793971646a847a22cc5d267447ab44e85da58d478f735919e0ae89a644e81aa1fd93424d59cfe78c91e246a9e2e47985d202084c246d97a658a468f06d92d114ac9d2629422712c878d005dc2640f401347582267d5822245c801244e8b0200591c214a917e22c919625387aa241868e0a282c6081919e02d88d255f86be47a468f465913a471807e47489ee39d894e45f87f22c08a4e08180b655f96fe47a868e4f491e246d81be80791ae13d9389293c94e474830a0bc919e4698a420308a860479cb1241d1d21fc9e92764828a0c282f246a919e469834601e81b6)) (q (ReplayFast.packedGroup 5 0x2508bd6211904a3df98b67e881f5036c68e47896fe46e85a62bf917e44e8a1624193ca47b8e9a1ba80da46582ce5d340db5bf91ba28593ca47b86ea16991d22bf913a06a8c0a7358de2029919e1e1931a0ae902a2e98bae3e58df21038eee13e91ea46b80da679468f5bf91ba16991d22bf913a06a917e1fc845e5d591c646b89fe0218352048919e7359f8e46541230ae9fa903dc0262bf917e7d5913a47487f2004822245c91e603d91aa0d185d604891e23af868e46682464bd91c51a3cbe21758d462809c364b990fd048cafe45f8be2175913a0d191d235187f22688122466824647189fa02297ae410904a4ab90864408fc230f8dce0f98e7663842474749d022869196083807a12f868e0c3919d048cbe217583464748d461fc81aa0208a026d59196735919e62d82ba6478f7e4a48a5a41296d646b91ea5eb8c3e1428ef668391c503dd1e60098afe45f9f5644e91d21fc801208891721ea91c61ff89fa04891e22508ebe293919a29b919601f84ca67d93621708b223128c4246d868e46b91ea46786c203d824529bc09e0c88205293c08617699f5048d1d227e80262bf917e7d5913a1fc801245c89a23008a4e4668f1a465807e25197ae4858f5e29b9df24678a660c3823e7ab80be4a3816604891b129bc4b212691ae68b91b1293c9a247489fa35187f206a808617697ae3e6904241291ae41f8f7e31f8a3607d9f5a23647ab47991d22bf917e44e9d0e46681aa1768a021ea91e22f48ebe59291ae29391960b39b51293c5da65d490730384ca127919648091b11ead1e617691d206a8c0e2bf8f9a4a591ae4658c7e13f80760b39a0e7fa97b23bd865232291b51e3ca1e08382120c880b5118c35e0eb8401117cc0628589963c08df22e68ba630a88c678c44433108ea247e40270098b010e7cc424b7419b269832a533413316e83e5009c0127d5822245c878e016913a4778026471819a470813202c80b60c99cae083980a47989ea4789de241091d246587e20e791b606f8d4e3d8907e46b9a2613d919e29691ea3bf93890e7d13a3989d0a7b091ea34da00e467413347791c6202913a016832a735919e47484424798f0a72b9aaa46680ba47889fe1439cfa32889422ef9de21f191b640f904a4ab8f7e0e791a60a3927e16691ba790871a47b91b22a38132415439f738872a1ce91b246e91ee0e78d9241e4443735919e44e91d206d91c6477805a36d9f667f68fd241292ae02791023f091aa6d89d66) (ReplayFast.packedGroup 0 0x36d6fe46e8afe45f913a47487f206a85a61a391e203691c627f8086)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,58825734),(5,3036780859402798009358),(7,7660630745980902960),(9,60398598),(10,7748586372967960581),(21,285826914830808545920290823),(54,603138003783773752492569094),(61,33340031494),(70,2510507408734537130508),(72,109103444839723190916236709893),(76,2731993910986771023880),(90,600784606602895449922572),(97,3158476914537339016),(102,4349648304557335176),(103,2621097097837985145356),(105,2584727012410162155525),(108,2842890548417970321925),(113,2861373215735851531801),(136,54096390),(137,2953789297324352356369),(138,5118802500814910484),(140,25543122015),(145,279023367346729946925864324101),(147,7753847979455116),(149,3810966484601246846983),(150,41615207868760738637934849324249120),(153,5154901804017529878),(156,34552512161),(160,17553716231822),(231,1739013713099554983543337),(245,4602449121161097400),(253,302803822229169185774121480),(255,8140258002946184),(261,12666426124294),(265,317525520959403379320046307488),(266,13287602604189),(267,264449003126300628909345012191237),(272,3396456974464551525936),(273,293118359361354310323556881),(276,5442639394818509838),(277,6795940443234285628),(279,4494080566986379960),(280,2143990124992356244137),(283,8988602226529422),(285,4294230510780894350),(310,310076377491834306671179808),(312,8741143393153681),(330,150042660252867337562951544840),(331,5551992493200139284),(332,268847309595939930808695375800328),(340,8918782569441956),(342,8883534847634084),(343,7442131871171365910),(353,8671255685328559),(400,9023792652591280),(401,25953132205),(420,15900153048745),(424,8918238590501521),(439,8178676495389320),(449,2639579694374940584974),(453,33739341495),(454,25952083625),(467,17556934844057),(470,620176561048878416668482718),(471,4404008434314610852),(477,2365532889945403861561),(478,293108886958695086196289584),(483,8776397424251033),(488,8777846453797560),(491,2227128264822798762141),(530,1206282447905888495803529),(535,7614145455557768),(541,103849036),(555,7731983205702862860),(556,487189051700085537124869),(558,9023792653376176),(564,27563999389),(574,310033700588708769637343749),(578,7732053711886519310),(579,86056),(587,17484861751455),(619,4349401671833846432),(620,7930322283209358),(621,8494304109613713),(633,7732264681755412500),(657,3248937204706226487313),(658,605359164982005951898120),(659,605580760274202473542149),(663,591228760616045592715783),(667,15486622708369),(693,4295567034541751950),(694,12944000706566),(697,9022690990070817),(702,103074916),(715,7768294580437682212),(716,4294229547231038606),(718,310057487827568040512339988),(724,162568085924067293864322939564176),(729,5912352759505782792),(737,7660278695564446758),(738,9023792384680112),(762,6633563740333969968),(763,3470171717243490314808),(773,17413592924317),(778,8777502049813193),(779,4494077950133882020),(781,17074703667368),(782,1173118747067010526222),(802,8883534847635637),(836,273704535308155529600442888),(850,4602449328527732919),(853,3848401605307843766820),(861,3754219804140053128),(891,4494186189630304439),(896,17557473556667),(899,8387168560831118),(901,16792291403782),(902,158749377099190763941047576584),(904,17416284373661),(911,13838567158417),(913,2356526112970369757337),(918,3525620212121938992702),(919,4600967384137015950),(920,17416814162101),(946,4602589858643418800),(965,7514399192344694789),(967,5424728965244784645),(968,215833),(969,7658514380420550661),(970,302780293316855050294032396),(971,7730571974458478597),(972,251834877173442669734795272),(973,227608970807041817992237063),(974,221001),(975,7442412104758857735),(976,7444105913450662950),(977,7768012002721826828),(978,7658584886872641543),(979,7730642480910569479),(980,7569853619117525004),(984,3847372986333872263173),(985,2953789156585925263391),(987,199447),(990,5064758480649591816),(992,219929),(994,164637),(997,219933),(999,4566419705262616760),(1002,219935),(1007,273709257674638605408285191),(1010,213805),(1011,280962766403303050109265928),(1013,5426140196489168908),(1014,211759),(1017,217903),(1020,6795513755935721492),(1021,215861),(1023,4620674625762067113),(1025,211767),(1026,285826526601979193049230350),(1027,285826914830810199761898518),(1031,9024343210300088),(1036,16936046259881),(1038,203591),(1041,5931247387407327264),(1042,217929),(1043,5353941589681277960),(1044,6795517060925655076),(1045,7443823335734807566),(1046,310019635234829234078769164),(1047,7768082508905483278),(1048,4620181426077524143),(1049,7659996117848591374),(1050,7588149493679556628),(1051,7642192689208002580),(1052,7768293478774376468),(1053,7714251384909236260),(1055,7516091899641628692),(1056,310057367761178934491484167),(1057,7516093001304934436),(1058,158730029563836830923931795463),(1059,13287194442380),(1064,220001),(1065,2731995248130349347336),(1066,6362182751183185928),(1067,1740341662182936347419144),(1068,310057488026149737167089700),(1069,280981766784132993541752852),(1070,5122745349512112140),(1071,4566420324141609144),(1072,310057506508922745335083046),(1073,280981766784132442712197132),(1074,548792513250258677142021),(1075,7587161849827960840),(1079,310057506563177115818160176),(1080,280906061057376106308440069),(1082,221041),(1086,215929),(1087,1398864597025120432960005),(1090,6794528315410754568),(1091,1044063913148030398981),(1092,261563174012450556599078917),(1093,310076377491656525620469792),(1094,2510507409901959256072),(1098,221053),(1099,310085840762074610718506032),(1100,10868284988934),(1101,5462875091240533054),(1113,98368),(1116,105550),(1119,116836),(1142,5931249039899930680),(1151,2731995248131020441608),(1153,152345),(1154,168729),(1155,3470171716417914700329),(1156,4565958796604950668),(1157,215881),(1158,181065),(1159,251915508686079083263574024),(1160,1922178554185996638344),(1161,181017),(1162,7515810423589079052),(1163,5425575041057433612),(1164,211839),(1165,213789),(1166,215849),(1167,152337),(1169,168721),(1170,491939214681329079427591),(1171,251835034368034866154707976),(1172,5335924988247820295),(1173,4566137747500276384),(1174,310057487953526715782819888),(1175,6345578553125412384),(1176,3479520519846299992605),(1177,181009),(1178,605359237320802375049735),(1179,5604769189309997088),(1180,5354784432046764080),(1181,5354784432045711392),(1182,157492093951120099933065068040),(1184,280981766783286364615231495),(1185,309995626003514925958316044),(1186,4349789523488366249),(1190,217873),(1191,4602589859455027920),(1192,4602589859186593488),(1193,128939457112802717273765974023),(1194,221025),(1195,219977),(1196,168745),(1197,7659782395030154759),(1198,31779429),(1199,4187480092786631304),(1200,193345),(1201,4187481331619418760),(1202,43013),(1203,5929132123510280197),(1205,193749695430679195779338245),(1208,3525638437625740688431),(1209,193321),(1210,605581067504686619447846),(1211,43015),(1212,84),(1214,2732301528775636558341),(1215,605359164944826568024584),(1216,4187481744070496904),(1217,7931627958254220),(1218,4902699262808430600),(1219,251872877917614544046790664),(1220,227656416121065303080964103),(1221,266408322059974804597120008),(1222,8178471409126536),(1223,213813),(1224,5786707439404730388),(1225,310033404971407022527363604),(1226,4620675175520768696),(1227,310042849704513708018912278),(1228,309929512908924833442311182),(1229,211743),(1230,4168658450887824008),(1231,4349400844108649096),(1232,8495198001007752),(1233,65397481),(1234,63296169),(1236,4349648580915075785),(1237,7226635519611537),(1238,189257),(1239,310019635234688496053542920),(1240,310019635180645644117221896),(1241,5353376433711884296),(1242,251872655979099283275655176),(1243,960817896864532932615),(1244,6633810031208864304),(1245,6651187597990972430),(1246,310042849704372900868931606),(1247,302690337643277990389375008),(1248,9024343214502007),(1249,910435661740432600474857992),(1251,5065285146319005708),(1252,3470171611070956073013),(1253,63296201),(1257,7768717137037795376),(1259,4294124750164023950),(1260,4565713330634049676),(1261,195449),(1262,193377),(1263,310057506400589307761946656),(1264,1182775028445374081561),(1265,310057487953669036908245012),(1266,4602448433022857385),(1267,2227092235953155414152),(1268,17419498516661),(1269,3470243950759386327608),(1270,2953662211371562982943),(1271,910775607419480597409591328),(1272,65393353),(1273,4169151307780284049),(1274,217969),(1275,6651823327786606624),(1276,1154960797490736291872),(1277,3754290173148731528),(1278,6651821124459978784),(1279,2036457859049457369509920),(1280,4493655736595073160),(1281,3470171716624073130552),(1282,65393321),(1283,8177645567445128),(1284,147225),(1285,155409),(1287,310019653681149442156416008),(1288,219921),(1289,3754290173152666248),(1290,7930734601642632),(1291,215863),(1292,285793765346669534864219143),(1293,4060534947812024968),(1294,189201),(1295,3753797108889884808),(1297,61182633),(1298,193305),(1299,310057377255047183787110932),(1301,6795939617525768240),(1302,605580814739955005026336),(1303,4185791242926367368),(1305,4602589858649448653),(1306,5173232449557376020),(1308,307639636314825222206275615),(1309,4060536116175248520),(1310,2338007311306917501597),(1311,221049),(1312,5354150905308269582),(1313,193335),(1314,8494925408731808),(1315,143845663695329755905643784200),(1316,4566419705260245688),(1317,4620181422991040687),(1318,7895342456584844),(1319,3848402028348575090724),(1321,17140185117320),(1322,4186672849397303944),(1323,4348766490179476616),(1324,7768716035642925088),(1325,4566138230281437872),(1326,7587161849827961876),(1327,17472086639110),(1328,8495331405288078),(1329,3470297993336305250343),(1330,4620462900788691637),(1332,620110189122212555151975048),(1334,9059458460517016),(1335,4348696123184063112),(1336,6795939617794203696),(1337,4493760465078669960),(1338,4620181422991040685),(1339,8493684550869640),(1340,4602059821961264782),(1341,4349859895051377297),(1342,5786284950984869896),(1343,59089553),(1344,159529),(1345,54891153),(1346,310085766794388419978750496),(1348,4619617373121774237),(1349,251872877917615645572470792),(1350,251787653508614109378646023),(1351,558283343968589993234952),(1352,5929202629962371079),(1353,310043293292613951051816998),(1354,5354788287868358712),(1356,213885),(1357,6651825255158429756),(1358,4902734447180520453),(1359,4620603155493788320),(1360,5930825932470519844),(1361,164633),(1362,280981766783286364615231496),(1363,310042849596250843059863062),(1364,309792518055551795949748232),(1366,33065618495),(1367,310043293184491963171758118),(1368,4620673524237967008),(1369,4601602975016518304),(1371,217897),(1372,310057506400270169133042696),(1373,1182775451409721610760),(1374,7768717688138944568),(1376,3470297994161077125687),(1377,7659993914521963534),(1378,309920068175959094151358476),(1379,158679074887572219353646770188),(1380,158679074850660646438974007308),(1381,2851879733067373627400),(1382,310019653681432569763618824),(1383,310019653681150613347393544),(1384,5552520601974100500),(1386,310033848523619277302947876),(1387,310085877799959558629142584),(1388,310085868522473957501729848),(1389,5930543354754664460),(1390,261563146270277676228417543),(1391,261563174012450281319045128),(1393,310019653681148890246814728),(1394,1922160539858894929553),(1395,32796657725),(1396,477772205552724107874841),(1397,193353),(1398,5930399588364601352),(1399,213092582331489901412880389),(1400,5912282390761606152),(1401,2731995177830997578248),(1402,3396492720958733058608),(1403,6794528314470443016),(1404,1285222941904262830231559),(1405,2584131728224009331208),(1406,16793503881892),(1407,8178677569396425),(1408,2510201128773486907399),(1409,6777679271065315881),(1410,4494080153461538973),(1412,1182630806805719032328),(1413,2953787185642344562205),(1414,280886912814082275051579400),(1415,4618489270292005021),(1416,293118359379472677101651976),(1417,620162283124639485637264049),(1418,150064363990516983309923526664),(1419,7825181082730655),(1420,4566135544174960800),(1422,5155429569598853639),(1423,158691301390120982736768086535),(1424,5065357577051450382),(1425,63292113),(1427,310033700660872262009765908),(1428,16930943626911),(1429,159513),(1430,7659925611664934924),(1431,4620462901057121945),(1432,213149250945457119270541320),(1433,1211254459227811495385281),(1435,1016447734887924113927),(1436,309901178673857531306322952),(1437,2510200037989232676871),(1438,280886912814082274111268872),(1439,4494080566986365585),(1440,6777925767828367913),(1441,6777925770113495096),(1443,63283857),(1444,3248936218924258967581),(1445,12461486979724),(1446,4493657939922752198),(1448,6633810031208079408),(1449,3396510735357242540591),(1451,63283913),(1452,4493760464674955912),(1453,4620181838529385105),(1454,9023791706758825),(1455,2953789297323547054624),(1456,309943929508495936385718280),(1457,5912387943475219464),(1458,251872850247500086917745672),(1459,3470171786992817308216),(1460,251872877917616197482073096),(1461,7660208189380790308),(1462,5929837186955619336),(1463,12665765573256),(1464,293118359253091859967267333),(1465,466259115690037368132252766790),(1466,4349645482219877009),(1467,280981766783991704686970888),(1468,5912387943877871623),(1469,4602449465562217662),(1470,16936043900585),(1471,33480863401),(1472,8495195175080584),(1475,2008188386131820746383880),(1476,3847968836088042117649),(1477,8777501778485424),(1478,261563174012451382844725256),(1479,261605785991437573769402376),(1480,572496795980309989696005),(1481,15281675910809),(1482,4620462418813862041),(1484,572404290457849563206152),(1486,15144236433565),(1487,4921032525206816776),(1488,8777157233961641),(1492,14869358525081),(1493,8777500296829609),(1494,251778208775648232380305413),(1495,4494080911121416880),(1496,8918237785196684),(1498,9023792378634409),(1499,2026708321015829448892935),(1500,1743513905996241618343943),(1501,4902628894064253960),(1502,2031578207408094451868167),(1503,2510200036958306308103),(1504,4494080154270802073),(1505,406760508910031272519326240775),(1506,8918789694785700),(1507,2584131409916199178247),(1508,8494921497779340),(1509,6350117337394360352),(1510,8915759577250444),(1511,9024205374464176),(1512,8317833030211677),(1514,7754675301728413),(1515,1550054056954029037357064),(1516,293037792358806517733919749),(1517,3027305285787882622983),(1518,4602449120215538352),(1519,8493272914797192),(1520,4902734447180519431),(1521,3396510735563400448560),(1522,4493975083393052335),(1523,3396456692370695823408),(1524,251872877917545828737894408),(1525,491939214681880987441669),(1526,157511465458991792473604639752),(1527,2510201058404745880072),(1528,813098983560189319175),(1529,4187480712204341896),(1530,4187481331753374344),(1531,3754219802394436232),(1532,31054196919),(1533,4620603156299094688),(1535,8494925409780369),(1536,4494081048963023505),(1537,3396511158397562821168),(1538,8495200686408361),(1540,17553313579167),(1541,2732301528089382621191),(1543,6795938516131950672),(1544,8316799010820748),(1545,8493547115595933),(1546,310019653754053664451102728),(1547,280981655869234529226991628),(1548,7767870990354515976),(1549,4187410963008672392),(1550,309977032263077481730293768),(1551,143874753851762310978888288276),(1552,3507191623044367153197),(1553,5064864033765858312),(1554,13286389137038),(1555,143874739647607138739234547724),(1556,13286120700556),(1557,280981766783284986459983877),(1558,8071059772625561),(1559,3470171717243487945272),(1560,3471324814877325832257),(1561,280981766783286639494187020),(1562,4566138505566462128),(1563,4566138504622461585),(1564,17416272034444),(1567,4902734447048401415),(1568,548755564872836819456005),(1569,310019598323080328283968025),(1570,3847535643688858292229),(1571,6777890585070841912),(1572,8916791845796496),(1573,143852978945761827717418848261),(1574,3470243950965544747576),(1575,3470171716624073130537),(1576,310033700588708769638136325),(1577,293108803839661402872901640),(1579,4620604253930869393),(1580,8918237785195177),(1581,2584131728224546983941),(1582,4494256557569180329),(1583,4619617787452932241),(1585,2584132431912392471048),(1587,7568865426583854088),(1588,5065709010605591560),(1589,1092788818963593597108369),(1590,8989433317399241),(1591,2584131410534808692741),(1593,3396511017659940249136),(1594,4349789526575636655),(1595,2584726907063205376520),(1596,280906061057377482312001544),(1597,3949859120135091018276),(1598,605580814880895022420488),(1599,310057487953526095423490056),(1600,12665496085128),(1601,7749854388518407204),(1602,280906061057377482312002580),(1603,4493516859911537297),(1604,3949696709073528969733),(1605,3949696884995389413893),(1606,4620181354271048365),(1607,280906061057377482313052680),(1608,293118359379615619526717460),(1609,249455026278316018478880776),(1610,4921593822529735688),(1611,572367325511893311832085),(1612,1668178143445970214750264),(1615,309972309896489058968813576),(1616,2732157378405203185671),(1617,3027124613211500089864),(1618,910435661740925181684101640),(1619,8917408848106124),(1620,81279678656998740651653558448648),(1621,1549887801964288046014983),(1622,3921972408545689477640),(1623,534477406657416930533896),(1624,4348554216923798668),(1625,4566138230278285993),(1626,2584131409915392561671),(1627,1323343337993405722792455),(1630,8918233483915921),(1631,7516410553063213076),(1632,273737693546801011876716552),(1633,310019635234405368446863368),(1634,534523740078238725314568),(1635,8495679431574065),(1636,186496214516599340449927173),(1637,7496281032805605408),(1638,310076377491658109527029780),(1639,8495682533294737),(1640,6633810030940168240),(1641,310019635216814835569287180),(1642,310019588901373847858862597),(1643,15142623723677),(1644,3027124507313844531720),(1645,1285222941340211217698823),(1646,3810514998256086552583),(1647,3396240343666985569840),(1648,9023792378643113),(1649,9020485778046525),(1650,81279681074850379880911907861000),(1651,3027142627609068186120),(1652,487189051383426188325381),(1653,5461180800974461960),(1654,3027124613211096371719),(1656,1989067469517928365821959),(1657,2621692453423137695756),(1658,5066556258952191520),(1660,2584726906032412174344),(1661,1182774922410551701512),(1662,5351967408485046280),(1663,17416812849837),(1664,302803905365864600466120716),(1665,1182630877038236160520),(1666,8777708608008376),(1667,9023792383103664),(1668,8495200685359789),(1669,302803905365618309861498892),(1670,310076423536460699762978836),(1671,310057377056890866605517332),(1672,2143936398662870322312),(1674,2365785302423132257949),(1676,5931247387676815440),(1677,2365766830287281560769),(1678,4349401671834895008),(1680,4620603913155996317),(1681,5771266174190903328),(1682,4620604461699922093),(1683,16793503881897),(1685,466181711353094228530839178248),(1686,5335819435131554824),(1687,4921488269413469192),(1688,7730995013169190919),(1689,127742771953613737917591857160),(1690,6795939617794202160),(1691,310057506563177115817373744),(1692,7931627954322060),(1693,3027088584069941842440),(1695,4620675175520759977),(1697,9023792646292137),(1698,158691291908349885140483446792),(1699,7587160199620208648),(1700,1984872495524958296115212),(1701,150071693315435848086740019208),(1702,7641203395148654600),(1703,5929835536747866120),(1704,4601812496397716622),(1705,4566138158742602416),(1706,8777500833710737),(1707,2731995177830325703175),(1708,5336244741047865863),(1709,13287462609550),(1710,130173496549610459678947209645061),(1711,3848402203651551299620),(1712,7749750278102978565),(1713,17413458721421),(1714,3248810681704734040096),(1717,1403660912721627543793696),(1718,3848402027729688484388),(1719,4602448501742333609),(1721,4349789457050862256),(1722,8917137871700637),(1723,2953662774322321702937),(1724,4620604257018667181),(1725,5912387943475190280),(1727,8140877150376584),(1728,73632879375722138939120129412101),(1729,348154259926114205705020131336),(1730,6345578552585633805),(1731,984136972928787825629832),(1733,12598389060232),(1734,4566420324947708624),(1735,2300807082154645604488),(1736,8107894491140753),(1737,4602445816169324192),(1738,4601602975016518289),(1739,3248936219200211419673),(1740,4620673524774837920),(1741,3248937275075510418969),(1742,5769012244070552089),(1743,1403725476325885929087008),(1744,4620674970303431327),(1745,984137279315607793507464),(1746,6345332261578375697),(1747,4620603913156002485),(1750,3470243950759386312757),(1751,3248810681703793179153),(1752,2291547506568350216849),(1753,3248919049570229460512),(1754,9023792384941744),(1755,4566138230281175728),(1756,298905574392199966944233869977),(1758,1984576264924146413347336),(1759,3396456974465089183792),(1760,3875764806697569499660),(1761,4620181701090451143),(1762,1211152911851205116662468),(1763,3248919190307719127119),(1764,3248918204525750026784),(1765,9023792378370729),(1766,4620181701094383823),(1767,2741218129651882560520),(1768,2510507408733730251278),(1769,2365730801627701549249),(1770,3470297993334291197493),(1771,8918788080763561),(1772,4904953057638359560),(1774,3470171293929362981429),(1775,4439931887864602281),(1776,3470279979901613277752),(1777,4602343568848547487),(1779,15489438923404),(1780,2510200037851393171982),(1781,8495338125886121),(1782,4620675383698242753),(1783,8493682137844881),(1784,2510146874473474695688),(1785,7642615245808115744),(1786,2584294667051152187912),(1787,8918445423949953),(1788,4602555019082710209),(1789,3470297993334291204664),(1790,2584132432808967680520),(1791,4620674970303431343),(1792,7443576009893875719),(1793,293118359488125254244003878),(1794,2584077685028480885256),(1795,2787749812204392434702),(1796,5047026106874735624),(1797,17413592922769),(1798,4903334578806333957),(1799,6777925769845583928),(1800,302803812915831054704865300),(1801,3811544110498599177230),(1802,4060570131916726926),(1803,572450462383572646903829),(1804,127742800343261127398140419080),(1805,3470171717243487945241),(1806,9023792654418577),(1807,1211254459227811494322348),(1808,4620569486311645356),(1809,3848095254706265299468),(1810,7614076332614280),(1812,4620674625896276143),(1813,4602449121154261167),(1814,12213191628191225864267480044914032288992261),(1815,2365677498611401584816),(1816,2301059675029875568848),(1817,4349542751847416495),(1818,3027449399736993853969),(1819,3027142627196751335953),(1820,5336455984718301192),(1821,2732157412969892024327),(1822,3027143155581748252679),(1823,25948402321),(1825,105038),(1826,1324330832254502997856262),(1828,2731976178269396683784),(1829,2731976178269398258184),(1830,4494080564704674477),(1831,3027449399805713330705),(1832,5912986972229505544),(1833,2787443567430671031822),(1834,4602445816164852361),(1835,33479295641),(1837,4403832721832503981),(1838,15490923981465),(1839,244510542315445444679319560),(1840,4602343567901938342),(1841,34286169775),(1842,2584131728224009331207),(1843,6450787381486222),(1845,30252808849),(1848,25949978257),(1849,8494922585442457),(1850,9023792652591153),(1851,7714673941777784880),(1852,7568338626843533344),(1853,17141933894308),(1854,17141933894313),(1855,8178607775388296),(1856,30251758225),(1857,13838563229849),(1859,15488908350105),(1860,4566419705262600345),(1861,4494080498269786808),(1862,4313619509018464964),(1863,16798337559209),(1864,15277104636558),(1865,4349541376515986065),(1866,8918444340767400),(1867,8918789694791856),(1869,3470171717243490316344),(1871,13837352645265),(1872,17551299526286),(1873,4602445816974627488),(1874,17144217959607),(1875,25949452945),(1876,32796657721),(1877,8739494125712008),(1878,3248377667293301191185),(1881,12523216358918),(1882,8178607775650440),(1883,8917135443180176),(1884,5064511501507235847),(1885,8495682662785153),(1887,17556934835865),(1888,17141393076872),(1889,30253334161),(1891,4494080566986366633),(1892,33472991897),(1893,2861373321701285440519),(1894,7442413276349861895),(1895,4620462418810716313),(1896,2731994192667906165777),(1897,2731994192667771948049),(1898,13288408435865),(1900,8706375643143862),(1901,2787442230217296847374),(1902,17138175783569),(1903,2953734831915555643424),(1904,4277590986877670086),(1905,17142204693687),(1906,8776813102866121),(1907,1211273050298179783852729),(1908,16930943360678),(1909,4187412546786532041),(1910,13839241400977),(1911,4620181216832082577),(1915,5912387943743653896),(1918,4566138158338900656),(1919,3470171787816239132713),(1921,5353941039387805704),(1922,4349400841417204366),(1923,1290388680700659825139720),(1924,158749372376950664990727106592),(1925,2300969285896401408657),(1926,17141393076881),(1927,4620181422991039121),(1928,8773026003890824),(1929,2842891815949663496724),(1930,4620674625494425264),(1931,31332855989),(1932,8776398502464708),(1933,4475676524474887848),(1934,6795093469902178312),(1935,4493479815674150545),(1936,34290893495),(1937,17138178142865),(1938,5447076130529758222),(1939,4494080429547410065),(1940,2768959456728229091333),(1941,4349860170331935377),(1942,8918238322590377),(1943,244581479359746851941390344),(1944,8775778942661264),(1946,4620604257152622765),(1947,8106726933222041),(1949,2227020072878889327273),(1950,4349860170331938477),(1951,4349859895051378349),(1952,1097713738462387944632968),(1953,2226965290738262553224),(1956,17138178146457),(1957,2300752865171190673568),(1958,4475465899540820624),(1959,2227001917742629880473),(1960,14113442185373),(1962,298920095668573417560519764521),(1963,31863423133),(1965,285826914831655864733551630),(1966,7749291435472988168),(1967,3027088584069941842449),(1968,14113444282525),(1970,4602166818323137200),(1971,2584131304981692426248),(1972,9022690991120417),(1973,15277105689230),(1974,7714037110050409486),(1975,193749852534566081358206981),(1977,3027305214248893319176),(1978,105549),(1979,1140224621349136733843974),(1981,8495820637033105),(1982,4619617787453739673),(1983,3470279979761624182839),(1985,3248883020773209686033),(1986,74133094997316989890079795496094725),(1987,3470171786992816521784),(1988,6777890585471905305),(1989,3470171786785450127401),(1990,32118322043931106352849368268738400262),(1991,4349860169929282193),(1992,3470171470127310078520),(1993,2731939867377985401352),(1994,2861537315647276207126),(1995,2365731647704051855553),(1996,2365731647704051839156),(1998,1551944848220758147862534),(1999,3027143155581748261383),(2000,310057487953422194937196551),(2002,54302726),(2003,436413083997991954136527020552),(2005,54106118),(2007,38448112320006363094689164779181050885),(2008,16798337559213),(2009,15481375601158),(2010,17141934942893),(2011,4349542751443190417),(2012,81279710122172805035777870282772),(2013,4564868905703917708),(2014,3027088584069941842457),(2015,8777501774021265),(2016,150003917837760449039013517320),(2017,273704378167923394224083461),(2018,251778208775648233591674885),(2020,5065605660815952904),(2025,17413584272012),(2029,8071335730827921),(2032,4491225247980456965),(2033,96448055981484560794668777055736328),(2036,8776675663123142),(2039,1328103103003101998893064),(2040,280906061057377760418482196),(2041,310076238942778228783202324),(2043,3027305214799589443592),(2044,5353270881535929352),(2046,20142940274558476999211100735937711109),(2047,8917137065607825),(2048,310057367761354306595609093),(2049,6363170395034781716),(2050,3848402026628029364756),(2055,273595652697182890684059653),(2056,8881953364329113),(2057,5930824830807214100),(2059,249455026278315192233234437),(2060,4619615790287639185),(2061,150071707519880096713799903237),(2062,17416811801257)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38580,get4 s38580 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38580 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2478aed3f4c2c23f451fb042893547dc0725b451f31659519474c2c60349515473c9623ab9805468c89a668417b3b78a9233491322bb817a24d51333b79e2943fc32e2d650ef3b99b3132eccba43050cf30f8b5941ed04a4ab91023f08dca0f88e7673a4fd303497c13eed4fe04f89353e6d68e6004f1b13183e118fc496547446f334929d0f1cafe0f18db23369eca244891a0f18db21cd863e11b4ecf0e58bce5768e1139bccda1904e132f39c7918fce6e1ee863e1084de34aa9f05377c9722d94d932ef9c79312c2be5a44c1f2a78cea1d58e71236c4b26f8486312f98d257d436f26093962184177004800245082d645d8afe4609c8620a8c1e30b8176461894a3b18ca205f818244f9fb645383962f084c2507418304584ca05b417f27d82d63d78f6a3c892aa07d89d66cb417700480024508c1e30b87f645d89f60b58afe4609c8620a8c6e14f93425ab8176312914e02b83960db8e763ad8d32463847a060817e5e29fa60cb91460f49206631436f2bf8002460914e0e58c1e30b88160b5917636481ca070915e45288da0db4d9327d9c1230c8f8624094b1312d6ae31b87f627d8afe00091822059fb65d0913e456811606b81f63df8f724a69c2605b919211e8ed25da41775ab934231b8c1e30b8afe000918220582d645d88ee253913e7ed914e0e58c3207281c2457914a236836e39d8e9e34c919206081761d48275236cdde374857e160874a0ef436f5ab8c6e1fd89f60b5875e312915a0db81ae03c81f62368f8628d92aa4974c4b0cb836a17b915215184a6194955130cdd727044c2f2bf8002016805e73f899e44f4c270e58bce0f74c2324189d62739a65241c93e27d925e64f909a27790cd1a3d96a07d442f004800210b9166176914110bcdb6004868e28b80027218afe459917a460914245d8ec20b58906461853e10b9169241c2d627c8ec22528bba64b93fe3868f8665a468f000917221c916d14fd3964d4442f24f8bc601b840b64b8e19088d9326cb421f0d290e1048c6aa15040f7353833e7f740db0c39609031c7925519c11030d59e2709599009cc3202a8409004c0127d5822245c80262bf913a03691c245f91d21fc80f646a83460489cae1ea919a1a380ba06a808247187fe2f989fe03191e22509f7a41092ae4218f1641f991630f80be28d91ae69c88da46789a60309195031d1d227f808206a8f0a0d187f22fe89a2646819a46b919625180c64b39f79048cafe45f913a0d191d21fc91e63518be204891e2087919a0c98206083805a27a8a1a47187fe02d89425eb89a673590424ab919e421991606d8c3e46ba03603c97a1087cbe24748d460d187f206a80821778a026c199f20a29ffa360821e46d9aba7c6421f47481aa02099f2177811e716919e46e828e15f872a46941232bf917e4798be24748d4644e83461fc8f0e268991a46b837206c91b606f85ca04891c627e808a5eb842e41041232688f0e64691ae4748afe44e9e9e2ff919a0209f0a11e847e22e8cce46c40f70098afe45c82227d5801203691c245f913a47487f203d9cae5bf919a46e81aa04891e214f91c627f80862f5894221190424ab87aa41f991628d91ae05a91b60d5859a3c59b0202f821e69c919d1ead1d23548d5e47a87a34f491b514fcc0a3c2899628593ca37c8ba678c88c268d41233028f0a2bf89a211797564cf851262c9a8602c9c427cc8ba280c87a214f8c2d03dcafe45f913a47487f24798d4603d91c62f789fa048919a0c99d5671f805a46597ae41092ae1ea91e264591ae05a91b606f835641f8f1628d80c25ea919d1eacf0e26899c26468c3e64491ad048d1d247991c627e917e2f78d4644e87f207581aa0218a325eb8122410904a4ab91e24c7907e44099162508a3646b816a35e91b60d585ce14d9b5a42199f619491ea30f9bed03dcafe45f91d2351913a1fc9d0e03d919a46581aa01d87aa4788bd223391ae05a91b61739f5e5ec48cf0d480c631298551ead13a03d919601d91d228081aa26587f23c3851262c9eee6a1991a7108ba246b85820d480c646e85b6577468f3c28afe2658a163018df22e9931a78c80ae230990d091c32a14087c906cc54a15086b235c416b1aa835e15041233c389a24cf99c202c88ce0ca9a39047c31a7b040f7265832a14398d5036c0262bf9f5644e8012088917245f91d21fc80f603691aa0d1811e46682461e3411f2bf917e44e834647487f206a8082174811e4718be627f816a4659cd6048919e47898b648190fd05ac5d2020894612f82ce5f592d5048d13a735967e467812246b411f1748afe44e808247481aa45f83461fc8a16301845e47884c22f690fe5d68fc23ed80be3e09422047919e7358a6608f91960a282ea254913254e411f4c791d21fc98b627181b242191b631091ea3bb8d6637d40db2bf917e44e91d21fc80da4669d0e2879e1a76091c64f2820e465805a47b828a0c382f6251919e46981b6030811e058816a3d691e23c597560d491ad) (ReplayFast.packedGroup 6 0x4e458cf2908abd5edc59a69b4ab704588162548ca227b97b667e966e4858ab66335a7b27d8a8607082a607989d62af5a732a1812a41559333ae9931568c12a07082a630c524b4929521565c9fe251816e3d78f2248581f62778b65493c33256595a1076d03e49381da3cf59e31b999e273c5a6f0e981ca30c58d30729c012fccbf213198d26e783e1554cbbe0e584c25545a6b0e59c915ecd34a2bf976a34984023b783aa33b49db2f19c063d089da5ec5a530709a51698c0be22f9ed24c351db34f91d9694dd7207b4f1b0e58f19476c9423a891da36458c332d98c12b9d8e605b8e762b956e720396e5690ccd64a45a3f28097de512980d5f6cbca32d97d963bc2b663b58470ad984663b5a375088f4e076816d5dbc9523af84ca0b3976e639596b5f782ba65a5a2f25480625075a271d4827d5b9c94612f91f5533c9fe01b81c20a794ce3dc903e07989de66c4b8727e8b863d0910240f96e567ec06603058e317698e13cdc2be2a1812a07082163cd557735395754ffc0620b696aa4ff8fc567bc2ca290925d677d20a63159cf27f9c7a47d903e3cf81da49259c72f2997560ecca2030545b175990e0f8440b176840914ad83a516852966ecd860e295715e8d09a3c889fe01b9bfa5e8549713b949565dd68a0f8576f5db90e55e3c06a5e35943174806a072838e218578f0f88fc23e0978e65059730129c1160ec9ee51698395e1c0725e18f5e05b804601091f55e1c072485923a5e1596f27b80723b08bf65169f4221189d2411595301c8bf21308ec625b80c2014941d61dca122f18812727920a61d54333639431652c2ce01b88122f385d26508fc25aa594327f8f824ab99ce07d593b0e589761328bbe204955355489c247d59370af8a426b2593370b8e19638ca0264c8f7e3e1904a638593328081f64e189de78e440b3b082d6102592f070829e70454632f29461644cca612880c1643c9fa3f08fc64ab98e351f9bf620f58d70199c7a4919519634c4c625d91f551ec38a76946cf1b39479088c5da3b082215cfc48e725489f27f87d2019895e2278f7e5cf9c11632ccda1398641630cd863d058b734f8ea67d058ab3139b7d626c1ca36381ee2788dc561ecbbe3278e8a03041634858f5e4128f7e06880d20ad8162079573f00f804e5cf977561dc06649281f160ac7d227e8ebe55a581b3a98dcd603cd3e626580729494d55e8c9fe01b97a15fecec25d957df0ae98c55f5c1f24899b2d5f1c2be63157b340f883d5e9cca612593715d9c7d225597655e8d09e426904a3c888365e3c04e704577f06b81ed5d9ca3a0b5993d5d3ca52356974b313867254d99a1554c07255457470b4896601789f605f9b7a5d1977552cd02a4458f8252c56571ba856a5959c095b4c4c625a8bc20e5806a0b385d2650939a3f089ca3e094225b481e1514c4c60e58bc251483e14e6c06a4e683e1481c06a0f892064e857473c8803e702574344090f64a68fe654c97761168e2a0a299c55cdc06a044849264a9ba15cbca0265454bb28e8a024fb99ca70b94b95c2cbba0e584c601894615c1d87e50e93715b4c03e5dd56cb224803e67e56ab0e584be0f8569f280902a4088f8243e994a65b9c1d5a4ca6a69054bb426803252e568b3f08fc63e0947e4e1566b2ee8c9e69a988d592cbba32794e26234e6f13c8e6d551c9fa55153f70bd952d392c4f24fd489f019929a227964929dca76392564b4a6904a5dd804620d56372f3933d505c39612f806204497765059c0d58bc0d65f0489f22797c141eccda3619079583cec227c992e7dc560b0e1848e0f844d31348471576c06604382ae49355c327e87d23138ea234f8b6f60a8b6e36e557b35385ca0f8941e3f18b6e55e556b2ef9569569cace427904a4fa88322dc9371566c4c21f48bbe3af89fa175956b55a8832412921644090da55fcdca2db937155acb722de9a6d555c59e37155532fc881278199413e2c2da0e58bc201884ca3e283e1551cbc601c85d64cf553b32993714fbca3a6b2489722688964fb99a154bc74a58b551f0b097dd546c2aa5df551722a99a1506d09e42693ea43e9419543c1ae7b354d735681ae41b54cf01781c266e54b327881f54a9c2ce01783962f2886212f92a5528c1c20a381e551bcb72507546355c8b6e50754534b48fc222a9a61510cbba132839601885d6650941e3f18b6e51f90af42b89c655c541b2ee84c217593722db9f0d4feca064eada3271e520325f920278c50cf34d90cd4e9cc6a6da416300f81614e8c2a65e3539f33689824e59e7d4e6d76e3f0538b5db91054d4d3463e6534f19e91154cfc39620496c94bdccea6ff50ef53f832a43b52df3508e29468c0722fc895a20483960f88fc23f192ae43a91a220e52db4fe8d1942bc5d636f4f8b5de8fc243a942242b422b1e58f8a08a52d325a93a65de52cf12d90594a5c2d601a84c26cf99414a4c9ba3b78641397c13e397528f2629c65474c95e474527f29f8ab9490cf6a78390ea5f15203)) (q (ReplayFast.packedGroup 6 0x1cd913e01789665cb47374d2968e0299c4a26d89222d19e5515bc06e5fe44670fe8002450930e11992f2000918a45e918645996464d285da0b3856e4648cd244c8ede4a7847a13f8d1e463915230f8a5234f8eaa4d3456f0b385da01780023a48d865a78736457875e4568366179856d1d7c5da28081ae35381f65129bc11cdc05e0e981ca595456f4d2854a1508b42194928a1e5849a455446700091424c39176000918a45e9186459913e28096464d285da761851644c914a46481c20a886f63a48d865a7878a19484666f0910643c8f8240181f207a805a00d81ae15a915a45783661798411119cd363539d1e45643fb00091424c383fa119805e4bc89660b489f628e918a4619e5a4638ea634f8a465cb909616385ce54c915a0d9854205a86526109151119c0024c392f227d8a3a462918644f9e5a5a3934a144918e7b28ea634f919236184667078dba16385ce2f1915a45a83660298411119d1922ac910643c90a248c9b36452813a0be9ce224b827a45586d629f92e10fec002450930e4bc918a45e91860fe8a023c39e5a591928e4d285120179b6a190918e44c915653a8c3e2d08b4a3268a5234f91920e881124548e7a1219742707858e173854a45643fb2bf913e45e918626385160ca8f0e6c8864228c892a2bb42330f0800215b84660fe800221c916e2ac8a2e450930e4bc918a283805e205894e04581562378002461853e45a8bc671a903e4129c263df909e4649a7a3b8914a6a1873a3268cd659b814e08c446715b88720f0800245b84760fed18a000887245b91424c388de10b9176017881604588de0008afe4619166591934a31b85da0b39a6e45787362da8bc630c916a0709d6a14f914a11983fa0fa8576160875236944672bf9a0e3498ade3b78ad209e827e1198ced1cdc002017881617681160b39a6e4578c6e4d2964628088de2bf873645a87f675a886213983f20fe83ea455875e1608cbe0e88d363609c05218c5da280805e0009a0e3498ef63b78c9a46391926038d8644190f23d08f82215c04a70247370b385da017881625198e2663987515bc8de0f0800215b8ab245094d2000930e4bc8afe237882a21c800227d918a44f916e46185167ed89aa4d2916a77794b624f806e2f18e763b8918e4648a3e2a093a915bc8de21c83c20008afe20a914215b9176000930e462913e45e916e46191662699d261769dde45a8ef601b8bc6735918e68f914515bc8de21f847745e980a46143c300088564119c8645c914e4c3914221892ee45d82d2000914e0e580622bf89f6462916e46185de2f28a3a2599736672939a0fd915639d8e8e11e84aa4638cda464915231a8d2a1cd86461ae891224684761ee92f615b83c1218c00245091760e58062000918a45b91661778a022f284be4a982ce21896ca5aa530f2bf91814bbc00245d83960188002462917a45b91861778a022f2928e455849204483e23f08fc63e0942251f989a64b9776457914a0a2872a2a5827d411c8560008afe21c88de04590462ac894e4bb8a2e462914e460914245b918610b89f201885de20583962f282d214f9aba5cd83f64e6916a4649156463847a12a930e3b88cd645480be22e8b3e7dd50472378872215815602b80022bf882a4bb918a453917a460914245b918617788160e58bca28096464d0916a251994a71b91f6459903e11e84923c398c219091563359191215c00221594ae7219172453904645d80022bf918a460914245b9186459839601a97fa0b5916a6b8929312384a64a4504700091760008afe462913e460914246189f2177851a0e58bca01a968e7b291923618e8e37295724418f825f193a2451914a7539ce241154af2158ab200088de4bb94ae534c42e46254af2ac8a2e23788720008afe462914e44f9182450916e46189f217788160e58bca01a853e568916a02e914a24f82fa73891f65379047455847e454485700091760008afe4119c8645c914e462913e45e9182450916e46185de76183962f28a0201a914a070885645982a207c8f7e55b904a0f899da12384a645a9293455939e45448574628afe4608bca2639142177928e0ca851a3c3915644c8642464892a24c8d8652294ae28c885668494b6454918e11f8e7a55c50470008afe21c9046462914e44f917a460914245b918645985de20583962f28a0201a9cd645197de3df8f7255b98c20f8919211e848e4a48cd64555047000913e45e916e46189a67db832a3c38a3202e94d1395ca8232a8e552ceceba2ce4d9327b904636450ab42a9b2d4fec4ca2ef8ab53ebc5c23538bba58349070b59a662738905210c9ee2fd88425759bb93dbc94e5804c272f19c790d6ca862af41d327c8bca3b085d6205839624f996e384990e51690820ac903e4128c2612991026ee989e0d689d23eb93fa3db89020748f3d6b8c5d23b099c54dfc6724df524b12f83962f3924a3845ad316790816b3ca864c55acb2a19c316aeca8232d8d867ad5a83335814d4e4c5ca) (ReplayFast.packedGroup 6 0x47985d62bf91de2f2802247196ae21e91ca28688b22b791ee3698d863a48b7a271947236f91a644082f62a5827a4a69bb12dec5d62f28dca55c90fa0df839240891ba55687912b7ca1a5ab939621e8ede2a48cd22bb92ee7be48b31758bca0a282aa4698a962bb827a39d8ef63b7814247a91ee46c8d3e361952a26d486300091e619091661758afe4778bca2ac89f2218919a06a80820b59c8a2b78f8647b947e36196cd218c00221e91ca4798642459879a46589f23b08a3a1758afe4778bca00891c65ab93961fa80a22de82ca0ac88b246791a6002813a21893c674891ea34d8d4e24791b652a86ca1534b7b000887a47291e619091661e6919627c8ec228e85d62bf91de2f28ade47b8d867c391064288ac229f8a8a4698b3704e9d212b7c00221e91ca4798642459879a4658ec228e85d600891c65ab9396334929e53d91ea46b8d3e19e8c66129911522ccec21758bca0a282b2469813a74881922a7847a13c91ee66e91b11e6c9f2032807a12f94dd190c0022bf91de4798bca00891c65ab93960f2887a47287ea1e68642465851a7b294b647b91ea3618a5234f88b24759f660f0992206a919922cc00247a8ab22188a7206a81b606f919a46791b60c79739190c0022bf91de2f28022471887a47287ea032807a19091d64a39a1246c91ae26d83363ed8f1606a81b606f919a46791b62869751190c07a000887a47280ca2bf91de2f2802247187ea2598a3a27c864222c93be47b479b47985de1e6919922cd6ae4e58ee23349eca347847a30f97191e6d1e60f2858e16c91ba1d9de3676a857e0ef8da61d7cee25254643000887a4728a3a2598ab201e80ca2bf91de2f2802247196ae4e587ea0a282ae0b191a6467846e1908ee23be892e29c879a090464321e91ca52591b226d8fc250888ae1d78c3e6e6827911bc58e17291b60a5ce621ab8a7209040230f280022bf91de20b808a2b789920088c120a5916611991d63c09d8639b91a646c848e05e919a0a888b105ecf022648afe209878e0c88a1e181817a2bb8db224a9c61119c992000887a47287ea2bf91de27b8a3a2558b66412909e109993e3a78eb647b846e47a44270a282b2469813a09e8a7e2a794be2ae42970088c122b7899202280022bf91de2f3887a47287ea1469f7e3c1949674b94ea30f91b247a91ae0e28a520cd80e211f83da3f088ae3cb895606a91d672b9199008cade264882e0f2800210991d60089166146832a3c383c21908a3224a9489008c0022b784264759d8646991e627e89920228afe4778bce21e91ca1fa85d61199af665196c62228b822de8022708992247a8d363538c6a3bd91b639b969246c919e123829672583d23f0832e3e590ba153402300889e2588446700091e6175842647589fa2b789920228afe4778bce41292ae4408fc260391ea3bd8e6e5cf91b10f0c322761899221e8afe1468f0e4a39b6244c864224a89325ff948a51d979208083c21f187ca29e86961d9442700091e627e8ade022882e0f28afe477887a4728956119904a3df8b3646680ba06a842667c91660a994ee4694b3700091e627e808a21e91ca2558466412910220b8ab22898ade2bf91de2f38b3645985d64119bba7c3828a46d9d6617a820d2cdcab200091e62648afe477851a1389eca18391ee46d8d4e2cd4adf21e882e1fe83ca00091ca1fa8afe47780b646580ca2578ade304911a475934e46681aa27f93a60cd833e46b95d646d534f00091960f2878e2879cae1879e6245991b60a281be7b7511b000887a472895e032808a1fa89ee28e8912410921648a8f5e30f911a4d391660a282d2466862a0814adf0009196022887a47287ea2bf91de479856e4ab8fc22b791d654791664a3947a46c919a1778cd5547c00246587ea022856e4858f5e412910227e895e2f384be17594d2547980e0a2919e75b91e951ed1960f2882e02d8bce4a39d5646c858e51e4adf000887a4728afe47791961fa808a479856e4858f5e4128f7e25780ca0f2882e02d911a4598ade46681aa0b499f12b7c00247989fa20b9d56163860e2b7833e46d55d731c95d5580c51a7df818e30f80be48a55d735a9cb5411c5d62fd9045568c95e27f96610f4cf2e3f083d1537ca3a25982da3b096c14efcd863a393bd2b7c07e4e989e22b74b5b1f8832e0088b5a34da035534c95e01f80ca64954af2789759512c95678453a701f87e2032895e00a8f3a651534f05c993e11e9d754bbd29e80852a739d847a4e951772949c21411cec214a4f433218b59377c48e1bc8791335cbce257947a4ac99b12cdcd863a38db92b7c96627c89125b892ae3f09c7126dc38a12483e1244c7e2377486327c8ea6686456f27e856d1d7c10a24c9cea059456f2578b65119c7e22fd884508cc23244e442728e8a021f4895608843fb31c9b950f0cf0e31a9b6e6ba9ac62cf8b36109810508cc0020f082327219172450916e0fe84662ac8a2e45d80024c38a3a462918645982d63b085da15b916a))) (q (q (ReplayFast.packedGroup 6 0x3a184824454a7b29489f63ad82d6666888e59348fb1869cf9041c9921458c1a21e809e18b9e227a182062d2830604193cd1cdc00206a919a02788f9119c2220879166000802246a887a47287ea2bf91de465873646681aa01d82ce11991d65918f0263291b212688b24718a16745858e186860246d91ba1b883fa46b8f6219a999522cc7ea27f94d1119c21e4598002465873646682ce01d81aa21e91ca032822200891aa30687ea28e896627d84665ab8a7a5b0971a30f88b129ec21e459800212684b246c939e46b446700087fa11991c51cdc0024658222087916600891aa306887a4729d9218b87fa4719cfa46d81be11991d65918f022879e6237d90be0c38b4229e8d1e24a9781119c95e01f87ea0008afe4778a3a0b689ee64f93a63ad832e5e291e9088c21e459800200891aa21e91ca1fa8afe47791e608891d659184667d9873646681aa176891245d91e9244cc6a61b473700091e6087916608891d6591802246a8466145913247b8e927d98afe4778a6e027858e1859e8646da00246b4467000822247591e6087916600891aa306887a47287ea2bf91de46580ca119919a06a807628085da0b381f65778f860cb947e1cd89d2294888a70791ea4a996611cdca0217681f63dd92362bf91de63c9c2234d8d4e47a91b631a8ef6153969219482364674467000887a472919603282224759646479821e459802246a88621198a1a7438ade02a858e17f861647b9e8608291ba46d8e9246b828a0c386ea06f866a562919d119cc1a0008afe47787fa47184661cd486328d8a5229591ea467830e624473727e93a60cb87ea01f856e41080ca2188643433907d119c0ca30680022bf91de27581b606f886246791b60d98616659854247a86c231991ad088c002479821e459802246a8c1a21e91ca1fa8afe4778ab228e8ec227c864246587364718a262558222119919a016820a084828a16394491cdc0024798642465899200891aa1458ab20879166306887a47287ea029873628b9e8646b88fa24491ea31a8ddf79593ce24c9b0d244c9f23b08a3a34f8c6619e999923ec00206d81be46791b61859901190c9f2000887a4728a3a087916600891aa30687ea2bf91de03289666d2909e425904a5968c3e19091c65ab928a46c849a537800a41f8d3635391b60d9854a01d8616466464301f8911087c00200891aa306887a47287ea1449e5a47a8a5208791e61908d3e47596463c391326708d2e53a91ee30f8b4a2d0892a46b8e7a6e989ea23e999a06a81b606f919a46791b6188842923ec6521a1854e46d48631fa807e25795b615b421f000887a472802246a9e5a47a8a521448c1a1fa86263c19cfa6da91b62d28b4231c81be356841237d91ae01689ea038821d190cab2000887a472802246a9e5a47a8a521fa8afe47791e634f8ea627c83ca71f919a28b81aa1cd997e4719042255808665143cb00091e627c8ab21fa919625988fa467838a466830a03d9e990e2c1aa0b4964d03dc30a7414023000887a47287ea2bf91de00891c64e596ae03d864245983ca218919a06a80821748dde4758f0239b91b20e2848e787999246b4ddf1909166000886246685d202081aa0f2802247196ae4e5887a47287ea27d82d607d8f763c8988a40891ae31c94f64e788b233491b237791ed218c3ca190916603d800200891c65ab939621e91ca74080a276e8a22475858e181861e712886e0828a3a46e91b62488b460a283060bb81be53d88b246791a646b80de1a0958d0f2c64245980f6000802247196ae4e583ca21e91ca46580ca01e84be218919a02b81aa0b385d22e091d6285886e2178da72d1892230a4b8325989f6598486303d800200891c65ab93962bf8a2221891d63c08ade745860636c8b7b3799c622d39d19218c64245984be01e800221e91ca03280f600891c65ab93961fa8a3a0b69c1a2598f5a4a6971a4098c3e21888b25b0879627286527b7988a46d9f6a46b48b339d8e9e3478cd247b486316385ba42f91b647a8d6a319854a0da91ad190c0f6000802247196ae4e5887a47287ea2bf91de3c1949646c838a19091961469f7e7918f9a74b94ea2d28b422d1919a24891ea46b81aa020885a2948336038847e27a8f260f494d61638e15190c0022bf91de00891c65ab939603d8f0652591b20e2887a47287ea032807a124864246681aa10591d62859a1274591ae16383360f4441706a807a03287ea0008a3a25982d227d81724b596623d6832e0cf858e105907d190c07a03287ea0009e9272b8a220a2830a47594ca467896646d81b60cf92d503dc00200891c65ab939621e91ca1fa8afe47791e62f2864245985d621891d603d91967619f6674091a646682a206a808207d8f763e1988a51f91ae603850a31c986a47a40f700091e61909166175887a47287ea2bf91de032807a12f88b246681aa28082ce67c96625778f8603d888a0cb833641c91b670891ae34d854e1b191e922cc64245984be01e800221891d6) (ReplayFast.packedGroup 6 0xa58c124c3913a1f48bce27b8072255836e1478cd224c91927488e9e45282b264f451f008913a4c3829630482222648332459887a45b8a3a4538bce27b8072255836e2bf882e20987d231a893664f813a0ac91490dbca7e24a8c6a4ea433308889920a58c12008851a7df8f9a2d1892224c833245e9cae51d9e3202e4333008822226482963c18c1214694ea4549d2e4638f9a24c892224a9f7e2d18b422d2914e147916a791885a0db914227a805a20c8ade45681ae171868635683325864adf184854920cc28a0a9827a452451f0088222264851a7b291920a59d2e4638e8221e916e2948c123e68932453930e44e88121f48bce01c895620e993e410828a5804223008914e0a58c1221e916e4c38afe44f8832459851e45e964626d916a2859d162b780ae0884adf2de8afe2b7860636c4b7b2858f025918c122de49b712f913a018839620b88121f4994a2578bce20e91424ab878e3f0858e768451f20c9166008913e453887a45b930e44e851e45a994a26d9141147c02244f883245982da21e916e2598a3a45384be44e80620a58c124c396ae1478cda4e791520358c6a5b089c25c68c3e3198d1e3ba918d31ace763ad8d1e31a918d147d13e304915650591923b48cd234b8d1e31c851d26dc2da2598a3a12f806220487d22f389ee49291d248795da042914629f9ed64524833008913e4538296304887a45b930e44e89b645e964672b928e45080ae45581da45a8a16088d40e3698869076c49204480620e588121f4895e2f389fe08881da20c49b70a58f06008914e44e913e0188c1221e916e2ac896626d914202b82d227d8cba45a96ae525915604484926e88f5e3c8950e456861235a854a2d29b8652a4cbb450930e20b99da28a904a5328f7e543915926dc2963c180224538c1221e916e4c3862a0f0916a5ab8a2237d8b422d39b890f0d13e259913a018882e27b99da02d92160818f5e0a2830a0bc914666d91490a5c02221e8cf22bf82320a589920f0890e30685160279e8625c89b62d28ddd26dde821044973264887a04f9b0e392484316385c21048366456445727c8a3a2ac882e20487d22f189562898832082904a0a29be50f0c3c2459829626480224628cf208c887a45b930e44e83961758bca115917a740916a55189fa676807211e848e44c915641e9191115c0224c3918a2f283c245985d644e83960a5899221e916e2ac8ec227c884245a939625c803a115919236189b643091563268e6e13c8f1231a8d25115c02244e887a45b918a0f09166210916a4e589f23b08a3a4c38bca17582962648cd253d929e454918e34f980e19e8c6611549b73618cb925cc0220f0916644e887a45b918a210916a4a4939627c8ec24c38bca17583960a589920f895723f18d8651f91926038cd24a7918d210d30e2f285d620487d2551807225598a662d84a62108d36463915245686c67d843c30a58992008918a33c823221e916e4c3913a71f831e146914e0f09eca2f2917a138919227c858e17d8d863a3915e372910243c904a48c99da45a80a253b8192452813e2a2870e4b891550a5c0224628cf208c930e44e913e0a5916626d917a59189722438c1a3358de245a8a1a7438ade02a858e17f9192082915e3618e920a282f60e986ea4de81ce4524de321e916e01989fa2f1895e651903e4858fda3d798d645282f62a5827a0428142059915603583a2703915246484fe3b794e9335cc1a12684b24559e76454497300889b645e8296459913e4628cf208c887a45b930e44e839601884be1758bca25c95463f1916a51f8ade4648d863a490ad26dc296459802244f918a33c823221e916e4c3913a25982da27c9b4a427929a55b904a25c890e655916a5ab80aa7a1915212c962d25cc0621758bca5aa4297008913e4628cf208c887a45b930e44e82963068512796918e294897245a87d226d917a591928e3c394ea455976a45481121218c3e03595b926dca523a9876525cc512306887a5ab9b711d9c9662ac882e01987d27a6828a64f4297008913e4628cf208c887a45b930e44e914e018829645e96464a38f0e0c99156124846645a9396286948a24a891e7708d1d119c82e27e963602d858e7554297008930e462914e2f2913e33c823221e916e44e8a3a25989f2119916a4e596ae0a587664ef91923349eca4a7847a4638de25de47675ab9396453918a2bf858e16c8766457429721e916e2598ab24c38bca018828a0ab82c645291460a587b6455811212489b63f0942205980be035823a1ad91511edc142612429716385ca0a59159119d18a27c913e21e916e2598a3a2ac930e4538bca44e80620e58afe20b87d267680b67a692ae755828a3f0858e17d87b64879da64ef8dae29f91564bd9191088c08e1f48cd5087c2da25c9045008c87a00091ca1fa802246a8c1a08791660888466145899274b91ea2948736041919a23e91b616f86723568a7a4758f0276191325c58e6e78791a647b8c3e46c91ae385c2a2)) (q (ReplayFast.packedGroup 6 0x21c916e0749aaa44f913a45380620458afe20a930e205894e111823245080ae0b489f669b9342457916a7908bce7cf80164644233074862a08c44472ac802245c887214c916e45381d23c19aaa3048afe20a858e08c914202b85c64d0915a28a94c908cc532008917221c916e0749aaa44f913a4538062045930e08c916a288853d08cd13e20b80b615c8205074c02245c887214c916e44e930e2058c6e33c8232462844645981d245e96461b4916a27e852a2f1890e306876e02785167778a6e2449f1e2108ede17f918e32691924578d3e36183a6701476f14c913a14a890e306918a4c3802245c887245b8cf208c81d245e86d245a8bc627e9646111916631b913e0458946019888640f904a4858fda4408f5e1db980e4638ef65da8d1e11e84e632698d605b814e59b914a0a28a7e09e476f045887245b964631b858e16a85c2457915a0d997b211e84e605b91561db83a232f845914ac532462802245c887245b8cf208c81d245e86d245a89fa591913a11191664c388160e58bca175807214a913e0c88826452812a24888ea2768d86464892a45584f2690492b01c839612386ee5209a69248c0721758bca0e5881647d8e1211e848e40f91566309a4246448271758bca21c916e20997da516919239d8eaa2a697f6463482711e84a61239152572915514ac5d627e96e5074c53244e8446459918a33c823200891724c38ab23b081d22438c1a209916a2898bc6248893e44f809e145820a08488420a282ee17f852a452915e00b8a8650c492314c918a4c3802245c8cf208c913a074890e209916a2f189f211191663b0894e0b6806614a888616385c2412915a427a03a4978a3e46348272bf8825221c06630941d314c913a111916633c8232075918a008917221c916e4c38b062bf888644f89aa074916a4e5889b0289d69074c07207448871758bca4ff444714c8cf208c802245c887245b913a4c38afe111980a71f847620288275ab9e6d202d13e045916a7a6806615cc28a0c282f24519aca452444714c918a33c8232008917221c916e44e930e2058afe45383962f2844615c833245e9f6e6d8916a457807227e8d8e16c89d90ccd18a2ac89f2138858e17d860e457915a363833115cc87245b8c6e3268cb670e8ee24644447008917221c853245b914e4628cf208c930e44f857245e8326193858e17d860e457915a3638d4e111916a1b4ca1a14f464f081820e28680b515cc02245c887214c916e44e914e44f8062045930e4628bca0e58cf208c881631b8ab225389f26ae91923b8857219386d24e596ae34c847a64a8f6d1b4d16a02d9e9a71e9d560bc903e17d914a3cf81ce457464f2ac853244f8cf208c802245c887245b828a0ab82c67a6914a45193965ab873a1eb9a8209d45733b8914e4628afe16385b2172915e4569e3678b9daa0ef84ee7144533008800200444db6d18191107c93e48743fb1ce9d450dbc9462028bce02583921689fc6768435b3fc8dc50cccd4e70142973638b85088cd5a493417b2a39055057c5960f741072908359008c87a008916e0a5817a23e915a0889166057913e2648106145914274b81ae16f918e2948672356833245e8f02761971644c83fa632914a30f91924548e16455433329489f60b58eb629e889a22184d9057c22245980220a5817a23e915a304887a45b930e44e8afe0cc917a5918f0233583fa6329152455866a03581120db916a7648a164509d160b3805e06b85be180815e45783c74a685310dbc1120e8881201987d225781663d58f5e3f69216703994620e919227a8b5e6b79ca645743330889166008829605e88fa4568c1221e916e44e833245a96ae7648cd645085be5d18e9e31a8cd2464433308891660b6802221e916e2598a3a05e930e44e80661f489ee651993e4858e763d783fa2369151088c29605e88fa304802221e916e3c1851279686260fe9b6a4639c5e4548b4a2d08a52500840237d805a0f189ea790871a15c9192381915610787ba1f1864e0a286d20c6831245e913e2598e820359a8905ec296008930e44e914e0e582222648332459836e45e8f027618e6e45291561bb8126123817a45a9d0245085d201a81c20a89c1230c8f7e2dc958505ec3324598022453822226482960db917a3c08e6e455848e761914a44e930e0e5882e2f3817a450851f17482a25e3436f0cc9166008913a4c3914e0e5836e45085d201a82d6147916a4a488263348cda46491563a786f21e4902640a8fe63e09c0e00f9c11209c0220cc9166453851e45a92920db91420b589f644e806a174887a45b8a3a08889920a58c1253d8c6a45488264639b3a19e8c6652c48273049b19147c022453913a0db914201a8332459887a45b930e14797663348e9e464436f008887a45b8a3a0cc916608889920a58c120db916a0288a2276e9c4a082858e181861e248828a0c182ee457915a53d8c6a451914a1b9915219d80e606e95890dbc02221e916e28e83324598222264914e) (ReplayFast.packedGroup 6 0x8919a06a8a0217780821f88e8a3a891ee47a8a9211b859e46594fe76190ee6ba91a628d919e0a380de6479f8a1118d360cd91b646b86b27d8459f0208002032859e0a2829e60491a511bc002125846e46c47e302085de2808bc20009a0646c846e1f8946111bca0206a800211e84c612b919646b94fe0ca9d8604f9d4e191818e469919e46f80be0a38a56085938e0884023000887245c91aa0ea91d647980164788bc21fa88822bf846e39d8e8a3a891ee47a8a92292897a53f9f6674090ee6ba91c630d87fa28d919e0228846485802125ec3261fa8002465864e01e80ca17d860e46e897a46d4a4b2a484c6125919646c9b6236b92f511bc00246a83aa47591e600591e21fa8afe11b8a4a6d89f6674091ba47185b255a4a4b0c98002465864e01e85f618391ba55d91b511bc00221c917246a83aa47591e600591e22f087ea2208afe11e84c612b849646591ae46c94366d89f667409d4e01691ba75991c630d87fa46785b2372853243e80210eac00221c917247980164788bc23ae846e46685de0ea80820a282a62df446f28e8002005887245c91e24798eba27c8ab22f087ea2de846e46584e2163860e46d81be687446f28e8002005887245c91e23ae89f22ac888201e80ca5b08a4a0a282ae467846e2dfd1a668187b646c4b7b00091e63ae89f22ac84c612b849646591ae46c831e04f84e2753984a183919e46991b60a68d4e62840c301b8bbe030492b1f489292ddc07227b8e112dcc7d266c4b6f0b48ace5c3909d2d9c4ba4164b5f23b87632398269106c47210687612d6c33e53e96152d4c2da7d34b4b0d88f412d1ca5231399a52d0c96a2948c4e5c64b3f18494ca2cf9cf529ed22a41090d666f8839276ca52313905925ec39206f83d124cd05a34680064d69af524ac96228e8bbe27b95a522cc9ee0229a322d943d30cf85960f4474f13088b22dd874d071c6e6071492325e84a2345943a059405707283a63638055244da7242449030c69d6d024c0920b4993d096c28a09648b31308bba3af94e22ee8ebe17594c61d3489b1279539210c9f253748270b396611f8cb762df90dd1dfc95a566476f3af896250693ed1d3cebe17594611b4ca5234f8c4e60b459f13185de59845733a2964914fcd3e3a893c5008c9fa1f880de06d9b82008a02d14ccbba27e8846412910227488a22db425b163825914ac0ca01d896228e87ea66c88b264f904233e9229111cd4e17398f10efcd4e16793c50eac1aa1778082386436f022993d088c1aa17798dd074c64248a402330f8b59005cafe008917221c853245b930e44e8c6e20581d23048016459822223e915a0db917a5918f025c59e4e5d58d1e11e84e644f915233b811619a83aa45085be01782ce69b9596457916a2859add0eadd927608a1e798805a6b7828a0bd915e4528592678436f14c802245c887245b81d208888fa456913a0059166304930e2058ab20db914216f81ae0b589f605d916a28a893e01b97a23089a663ad89ce4638abe42f89021809a6e457436f14c802245c887245b81d208888fa456913a00591663048c6e4c38afe18b9d9245a89ee0db913e26a809e1459dde7c796ea74b97020818e763b48c9a33b918e454828a46483aa19e8a82542915d0dbdd9245a893e20581160b6806611191920ef847a139836e05b91564578f5632f8fda72943bf3b482da045881621c916e0ef9c5622e915e4558c9a0e986e212699d6116444770990926e443bf0b6887245b8ed21d39d7e22e91564528c9a1269acd0dbdd9245a8066045893e205847a139816e4558f5632f9a72709914a75f9191088c53244e801645981d2304802245c887245b930e2058c6e2bf914e0e5836e26a822245085d201a844645e8f027359716347914613c82ba45583be33b812e30c9a6e070915e4528d9a1d48589111c5320059166008917221c916e453822245085d2074844605d9169088c02245c887214c916e0db89aa44e914e00591660748c1231b930e11d916a01c844645e8a1e1e39cd60c897161879146495847a142915a06e918e088915111dcafe2264447008917221c853245b836e26a913a453801645981d23048c6e4c380722f389ee24f9c7a41292ae4278fc21119a6a11e8d3274b8ed24639b8e46444472f3807224f9c7a412909e304858e16e85a2456915e35a8d4a15291920cb9b921df8ecd0dbc02245c887214c916e44e914e0059166074930e205913e045806212f844645a80b665289460db91424578606084820627a828a49244473048afe5ab9d6a14f83fb28880ad005c1d2304802245c887214c916e44e8c6e4c38cf26aa8f0644f8116005980a144862611d99c226688b622f916a0198b520fe823270c91460c2823d0fec28a0b1823e45142332a18a8245291920bc83f9005c532008917221c916e0749aaa44f8f063048afe44e882a4c3881631b914e0e5801645e964672b975e347914202b84ee4d0814e33b916a0a089465339149005c5320089172)))) (q (q (q (ReplayFast.packedGroup 6 0x3ab852a65791ea47191ae3588335024c002074919a4658076032802208a88fa46d801647887ea2208092475836e0e491e90dbcc4e2948b4635688ae12e84a244991ae46c8e2a191866246f409300081d24668076008822a23e91b6189940a00591e21fa8a3a27d82d20e280926578d3635691c646b91ea0cdd8366eb884e2d241d3000802208a88fa46d81be502801647887ea2209d9272b9c7e47187fa47591962ef807e27b93a62118a3a032832e074904108ac022000801621c91724788afe479822a0db8e763a28eba47b91d62a483360f2d4fe0ca9b2228c8aed0cdc002008801647891e60db8ea247a83be46d8eba475822a4668a0222091960cd890203280767e082b6467436f00091e608a919a28081aa00591e22ee80221fa836e16786d247a83be46d93c228d8a3a29591d6388919d0efc60a398436f00091e608a919a28081aa008801647887ea220919603280761b491ea0cd836e4758393240919e03f82b6295994e65791ad0dbca3a0b496c10cdc002465919a0088016478888212e84a246b91b265386ba1c680fe67f9d6624091b64758d4e5c8422b00091e6008801647887ea220862271f919608a8ea23ae91ea4758e620c9886274391b6081820e47181be353805a0cd422b000802271f9196032862200591e24798bba1fa822a0169d5603d985a46791ae2958c562d9422b000802271f9196032862200591e24798bba1fa888208a9a1647a8e6246d81be353822e47583262189d0e08391c60cdc9ea809856d08bca3a0f2422b000802271f919618880164788bba1fa84ba12891ae46c985a05a871a47191b646e89fa14c81be0ef4023000801621c917247887ea46a8bc2008822e45984c20db896a2568962224919647191d67409d8646691a606a808217482a25d683360cf91ae46d9f6a19486c61b0869e47a919e46f8eb208582290dbc002005887245c91e246a822e45984c20088bc20db919a06a8082174846e46583d239d8ec63ac8e9a47591ea47b9d8635891a60a899d247193e22858de63608d9a46e8392429950207143d3000801647883d200688aa66143d3000801647887ea5d689da0cd833e0f4471728e82d627d90a911bc5d202081aa000801647884c21fa80ca0b3975a2d09ede0cd83d347a91b611b91ad0dbc87245c822e459802200091aa00591e20f4836e39d8ec63a691d647b8a1e53f8322558436f1308bc21fa80020db91d67408322471878e7f0858e18191ba0e4946e7e1436f1fa800228e836e002808a7f091c60a283060bb9dba46791a6163860618791ba46d86e619b8006562436f000836e4718a220289dba082858e18783060bb91b64678b5a469436f00089ee0db884648684250f4c22e459802200091aa00591e21fa919603283d21c58ec63ac874d1c5c00200591e246a802246583d2032822e45984c22f087ea27687161d3d1ea4758a1e4d393e23e743d31fa8002181861e46e91b60e481be0f44717000801647880ca1fa91aa08b91661308bc227691ea01e802228e82da66299aa27291ae7b791b611bc6c67da422f0088002005887245c91e22bf822e24e896a256896246591c647593e22858f0a0ca841755992027a583ab2d39dcd08bc022000801621c917247891aa2f087ea0ea919a0208416465822e167846e47a8c4e2948b4629e8eae39f91c647591ee28595066ca446f000846d167c00203880de46b9d4e467422f02081aa1fa800212b849646b91b27538646738919e46f91a60a38a56037821608b8f925968f26313833e47a91b618493d1105c87245c800246a83aa466808200880164788bc21fa84c60328416475859e47a8b462d08e7e0a2829e47b91a62a49811167c0ca000801647884c611bd19a02081aa1fa8d6211b975a0cb833e2b791b511bc58e17187a10eac022000801647891aa2f087ea18a9cae47583aa3ab8e9647a91ee4f49e4246d91ba06f833e0e483d24659e460c791c67f089ee21192b247f43d3131807a03283d10eac00221c91720089cae4758a3a18a801647891aa2f087ea0ea9196791831e4719fc227b884622c921643697a646c84ea1ed91a62a29b2647b43ab0009cae4758a3a18a801647887ea131807a03289da41691ea30f8c563588ef24f491ae46d86ba06f833e390975a4b585960a291ba1c587bd008c002005887245c91e246a8bc21fa91e600891663af84c2175877e47183aa25a8962224888a46591d67619f6674091a646682a206a80824f098f2577962a46d8d360cb95cd0eac00200591e20ea919a28080821d343ab000887245c801647883aa475877e47185d61308ebe2f087ea2209d02465886201e80ca66a874e68091ae27291ea5d6833e46d86c667f43ab3af800227c879a5068a3a1db84264654023000887245c91e600591e246a8bc21fa802225a895a2588892222919647191d67d99d0246681aa177808211b853e5d691ea0cd833e46b91b61ae99fd008c00221c9172479801647891aa2f087ea0ea91d6) (ReplayFast.packedGroup 6 0x3ab918e3588b4a4548c5603584ba29e43930198bbe2048d92644828a0ab91560d2c7b6452419f0308622005801a461913e25a913a4c3918a0678e763a28ea23ae9192463917a743832645a89fa01999464858f5e07683921f2834a1ae9be2454439313784f645595f2454434b1f287c61af873a451829245241db11e84ba1f286ba454419f006930e00591864628bba030862244f896a44e819e45e9d0e45a89fa204806665199124129156440871a570915e4639baa80e9159067c01a4c38016461918a2ee80c244f896a44e89f228e876645a9d0603d985a0a2914645480d231584ba2259059030c016006918644f896a21c9172220913a4c3914e2f08396018819e0d2914202b80c239d828245e81da45a897e4f88a16217940e24787ce2d58b4e2b88aee6e98df628d8a6a0a287b265780fe4ec9151076c39621c917220481da533915645283021ed428313189f60b48e964e6919216b9e4245740c3006913a018801646184c64c38bc225a887245c88820e2917a3c280c245a897e4f88a1621794ca247915a2bb85c60a29451030cbc213180620e2917a0e5896a21c917220481da03094ce4558c9e45281420a091910e2c96a28e89f62db434b067801a44f913a45380620059186131930e2f0896a18a9cae45e8a3a0f0916a28893e27a494920a2830a0bc918e4fc91464528c4e27080d204395bd067c01a44f913a21c917245380620059186131930e0e58bc225a918a0678e8a3a88eba464918e45e8a920d2914228085de4cf939a45a82b625f9aea451434b462913e453806221c9172119832645a897e2869565067c01a44e80620059186131930e0e58bc225a957a456819e163860e5c28a02450419f006930e00591862f0913a0e5957a4568e624638c4e29498aa34f90da435923a54c83da38a832e1948541006cafe00091de000801a037df4a00440932b189be2b240232809c35006c0020058afe22088721fa91724788022006893a25a895a258888e224888a46591c6475873651180a67409d866c8919a46991660a8809247a80de47988fa2858eee35891b67128f9e379891e1808db22b883d229a91ae46784b6794866a48b40df0a880164788bba3af836e51393c246e91b6179a039024cafe6c89166740919a76191a60a880a600591e23ac809247988fa28591b671285be35686722498e2a445912611e8f9606499e611b40932ee836e176853d006c022000801621c91724788092459819e465838a479801a47a8392466834a39d8ec63a691d647b94fe2a480de1018a362958aea11bc31646740df358800203880de46b86ce4674407000887245c9d8646988fa46d873600591e21fa88820f491ae12d8c563f59e510f4c2a216f8d62502836213e8b4a1b387fa46780a6285866e08d84063799ade3e3837e36091ba50b81c50d2c87245c8002008838a47988fa46d8092459839246685be00691ea358819e465801647883d228d8a3a29588a622891d64679d860c586ce469824246b82a219484b60d292850f4c87245c8002008838a47988fa46d8092459839246685be00691ea358940a06791961cd801647887ea2208afe66a91ae0d884fa2d287fa02995061049b1e180813e46e818a06480be03a828a467866e56286d61ba86e647b9d424694393000838a479801a47a8d62008940a0679196024916600591e21fa88827649e1a1fe91d62d28a3a3b199aa46b401b00080220e291e623e91b6502819e4658736024916600591e21fa8c4e2948eb2356867266a974a38a8f2a46b847a447801a0d88ff614d858e16f841202791990e2c022000819e4658736024916600591e21fa8bba3af836e0e291ea0e491b60d98d6e15386c61b291ae4678a5666a43931fa80021708d4e4f1a00228e8a5646b91d646780ea61c438b000819e465836e00591e202491663af8bba00887361fa8d3e3138a5266a91ae0d8853e666858e17086522b6436f7d989f2475419f0249166008800200591e21fa80ca132836e47988fa50291b606f838a47a8d620e49d9246680760b385be8078b8205c966246b91d63d689be1b39236467866e067439306f800200591e213280ca1fa888247187fa01f8b4a46b8c560d28f1e794438b3ac8b450dbc092459800200591e213280ca00887ea2ee9a1647a836e46681aa28085da01d88250dbc0164788ebe2ee84ca07491b61708d4e60a91c602a822a4759d0e28685fe08291ba0c382f6560919e46990fa408961508aca3a0b68fad074c61680e4093008887245c87ea220800208a88fa50291b606f81d24668092167833647187fa02189fe66ca02e41092160cb834a46b9d4e4678a561909b810cdc50e189940a029950660d940252a8926136409321c917200081d2466802208a88fa46d81be00591e21fa888246580ca01d80920cd91d60e48e7622091ea3138a523568e7e3d491ee485906a2a48b7227a9ba625f91c50cdc09200081d2466919601d802208a8626502801647887ea28e82d2)) (q (ReplayFast.packedGroup 6 0x45240ff005801a461913a030916621c917245384c24c3913e5b4806245080fe39d8ebe3b18eb23a6918a45e918e46489b62878a9245a897e4f88ae22bb8f9e29a828a0bd858e1878606451914a456915e19b810e67840ff006887245c914e005918644e80c2459930e44f96d2450806225a84c2510918a03f917a26d8a1e45a93e2050914a0aa951a5148f6a16390ea3e799a2313918d050d14e2a582f609e864e050858e681915503fc01a005918644e80c2459930e25a944246280622f08a3a0b6995a3e2909e16385ba2b3915a2708d6a657854a0da9151030c87245c8882005801a461913a4c380c203f9c7e450825639d834a189833623e916a456806e25689fe2dc81ae4128f7e0ea9d8680c914a07081e607b828e166914645786be790918e39f91910eac016006918645e8a2a3ab9bae463434b39d9c7e00680164618afe4628e8a3ae919245e8a920f24257006887245c80c203f9c7e450850e2208016461913a4c3834a189833623e916a45687d201b895a27f8b7206b904a3df825645e9d860ca8f0a45287ca07081e60a391461af980646342572568bbe21c917228e82550d2c01a03080fe71f914244e8016461930e2bf918a2ee834a6c8916a1f4806e2568b7214c93c2412915a44083be570918d0d2c01a4c38016461918a2ee887245c80c203f9c7e450850e44e917a28b8a3a258825645a80a6511940e1f38b564f084121829159095c06e0d240ff030887245c8016006918644e930e2bf914e0e580fe39d825611b94fe761832a72b83aa452914245581c201a8126136916a28593e210544db204895a5488b7111bc87245c80c203f825639d801a44e930e453839600591862f0888245e89623ab8e9646391923589e42457840645089f616b846e452920612b915275386ba3218a7511bc13a0be8a9e09e4467006915e45085ae44e81ca45e89f601a930e45a8a2a2dd8b3e412915a3df977d101c01a790915e358913a4c3839618a831e7918e4608193d245a916272a915a2dd8522452859640f81ce1be855d095ce76006930e00591864538bc244e918a3a28ea23ae9192463917a43b8a9253f9d860ca8a6a2bb914a45189ea095914228c806a177828e6318f7e55b9c76455813e2129429095ca92006918a453913a00591864c38afe6d89d024578dae45a85b236392f6204807218f915503fc01a44e930e21c9172453839600591862f080c203f825645e9d860ca9cae4529142070806a0ea915668197a6049858e4348f3e7a5881245a43ab3c29cae0ca8afe04f942a02e8a164f89e9621283aa48042570e58bc221c9172095914201a89f6101846645282a648193f216385c646393d2456446704e9ce26ad915645785ae681440727d806a25884ae12591524559d4e738914645281a2312828e0709a8e426434b27d8d924ea82a629f914a04e8831095c96228e83962f0862a0c79e46083820645a89ea01688122dd8d924ea903e48590da5e99156738825645240ff21c9172006914e030913a00591864c3918a03f9d860ca914a0d2914201a8a0217781c2681915604f942a02e884a464966a62384ae44191523e09d4e07b81a2451434b006914e03f918a030913a00591864c38afe6d89d02457916a16c89fa01c895a42040ff006918a0308016461913a4c3917a28e896203f914201a85de681972e45582a6067dce245240ff006918a45e89f244e930e0e580164618bc2030887245c831e138860e17d915a457939236391024ba904a4fa915267697a6140916a45595060289425030c882006913a00591864c3913e25a80c20679142017834a03f918a502862623e915a078917a11b916a02c87d227f8b7260d92160589152040914631580d60c69a91078c1ae39d801a44e805e00591864c382d23ab8e9646391923589e4237a915e36081ca0e9859a0788f72401856615a85221b591620f0c69a38040ff0d2801a44f913a067914201780c2005918625a88822808ea23ae918e45e83be240915a45180fe0ad80d26539f8212e91510d2c01a0679142030913e005918644e930e0f0917a0d2918a1898f0a101846e45a8bbe119446f3c28626502887245c888225f8a166eb8df66e98b4e2479e31119c05e25a87d220489fe2dc9242567816261f8c9a32791464529a2a464440700683c245e930e44e8016461887245c913e030819e450834a4628f0a189940a2208afe12e84a2454915660d871a02c897e2859bae62e9db26e9434b25a887245c8bba0d291560e8811232984a25c1937245290d22a583023f69e4a09f434b280805e1c6915e0728d8e16d8dca4418f82704992e0a283490f0c01a44f913a067914201780c2005918625a930e28e89f60b48ace427909a4a68f220f0918a23e915a06b81e600f81ca5dd915e0f4c4a21c691550f0c2d228e896a2ee972e0e2858e17384ba0e4d15a05a9151067c0c2005801a461913e25a887245c888244e930e067940a7649cae45a87fa45e87d22ef806628e8392) (ReplayFast.packedGroup 6 0x71955e345941e36090d216385ae69c915e5949149071c4ae12591524559d4e1919ce245191623cd9149064c01a4c3913a0059186030916e03f9c8625283962f08816328828a064913e067916a79193e24508c2e0a982be45291467389ec2455915a12585c6507419f2528bc22058ca201c8b7660e903e1259a720679155064c28a13182d267e91427a4916903fdc8625283962f08816328918a03f814244f8332450806a062c5de64c4143045806213195c503fd18a721894a0e58bc22058ca203f913e0cc914201a85de0af941e45184ae753915103fc28a721894a0e58bc201884c60b1957a4519ec245640c3006913a00591864c3887245c80c245980fe074913e0508e763af8ec63ac8e9a462917a463919250288fa78694fe7618d622a4915a450914a16f82a2070818a064916a2858aee6b78de60c5915e36091460e986e6071866e49b41932568361062c01a21c9172074913e005918644e80c245981423b1917a761914a03f8ebe4629e1a45081c20a888fa45685be3a691922a48eb24638d625028e764c3849e33d8d0233f8772455836233a8e5e45a8fba4578a1620183a64e0900d050c01a074913e03f913a030916621c917200591864c3814245e9d86452819245082a2070834a462940a23e915a16f818a0da8b6a2d88bbe45a8a16553915e1808f9e4638c4e2948d5a115436b062801a4c3801646180fe074913e44e887245c814245e819245080c24599d8645282a2070834a46288fa45685be0da81ae5028416256888e222916a285940e2d58b4e0f19c1207a803627183ca115c6724454417062801a4c3801646180fe074913e44e887245c814245e819245080c24599d8645282a2070834a46288fa45685be0da81ae502836245a8a165038b562d383c670481ea00d89be271974a0f2d18e3bb8f9e3798602360954e45743c73df8f224fa9022226879245586e6517915d0d8c06e2dc920a704418b006930e005918603f81d244f913a21c9172050917a06491420309166761914a0a881c20d2918a23e915a16f836a06b940a53f847a12784b6455915204f836270a818a517914602f915e29595910dac05a0299c1245a8f7e256904a2dc434b006887245c81d244f814245e9d86452913a4c3801646180fe064914207080c245982a22ee8a02176834a59a91920da81ea2789c3644090fa4fa90222268f664558e5e457436b2ee8f7e3e193ea51f957d0d2c0fe006930e44e80c24598016461887245c81d244f814245e81924509d8645282a22ee833645a94460298a0253f847a12784b6455915204f836270a945e451915e068944d0cdc81201b98e1064dd027868a6e45a918a16386161f48bc6256915a3539f41050c0fe006913a030916600591864c38a3a258814245082d627d8ace4268f22064918a23e915a06b85be1a341930b589622ee85da52e4143005801a461896228e81d244f80fe44e930e027814218b9d92529820645a89ea0a287d2422414300681d244f80fe0278016461896228e913a030916621c91724c3918a2ee89f2115916a541944606483363eb81410cdc28a0ac8206452858e04e9d2215c8a9e464419300681d244f80fe0278016461896228e80c2459887245c930e11e849e12d9156454813e0d88192104828a1858fae45641d303f801a44e80c2459887245c8016461896a13281d239d8ebe3b18eb23a6918a45e918e464940a23e8a92456822a45082ce01781ae16f889e45a897e2858ae26b78a6a45791463f4866e0f1422b502862e74441d3006913a03091660059186132896a4c3822a45082ce01781d24a693ea5458171074c01a074917a4c38016461913a030916608a9142017833646284ca0b380fe23e915a16f889e45a8a165028f7e4099c0a76f81ca463915e1808f9d0cdc2ce1328bba176970e3df91024e1422b00681d245e913a03091660059186132896a03f930e08a918a50288fa18b8a1e3e7915a5d3918d08ac4ca08a916a2869d0e02a820a163861617f830e0bd915a457914645283a636386e6073866e4cb422b2ee84ca25a887245c881260a806661e924264485aa464951a455915e2a493f645241d3006913a03091660059186132930e28e82da24a916a074914201789f634441d300680c245982da0059186132896a03f930e764918a2ee822a27c814345693f2074918d03fc01a44e80c2459887245c8016461930e4538bc20e584c203f814239d8ebe3b18e9a462917a46494fe7618a924528336095c322767414345384c20e58bc221c9172050917a761914a0958337450806a17481c20a89ff20f84257453814245e84c2740916a55191a2462858e1e341432f08a3a258814245089f63ef4143095918a2588a3a1308bc2050916a0289dba288858e1878606082915a457828a0c182ee451914a19b81ba1b992da22a9589050c96228e84c22f0887245c807227b892a4ea82b205042572588a3a2f0887245c85d6506876e27c92962ae82b2450814329f8b36))) (ReplayFast.packedGroup 6 0x143006814244f80c245b914e03f918a005918644e805645984c2721887a4c38ec6064916a26793e211d91421748175050c01a030916e45380fe462930e00591862f0913a01591667218ca2050917a08c916a64e994a163819f1e39141050cec60b6814103fc016006918644e805645984c24c383962f080c245b9c863288ebe1759a2e44f80fe7359146064916a740914201a82ba67141932f0881601c894260e40ff006913a4c3839600591862f0805645984c217580c245b9c863288ebe68b913e205887a45e842e2529952557877a45a8d8e353899e11d915e45685ea78b405700680c245b913a2bf887a20a9c8600591864c380fe39d8192015862623e915a0679fb61439c7e45a91420ea806e2ef894227f9f3e06b9cd60ca903e41291461f18f7e0a5419f0648056189940a00680c245b913a7218016461930e44f8116254819e45e9cae08c914245a80b20178bbe27f9f3e60d92164548f5e12e816e0599bd20a280be6f39145067c01a06480c245b805623e915a189940a03f8016461930e44e9c863288eae078918e4509bae76489ea45a8bbe019819e2ad405706480fe00680c245b8afe21e882a00591864628ea23ae918e45e805644f9fb671f8a327ff405700680c245b801646180fe3a8918e3ae917a2988e2245181920ef915a4c38bba44e9c862058ca2045895207191420178056173915e0f49845071c016006918644e80c245b9c86254811603f8ea24638eba45e8a6238891464c38bba0648e762058ca21888326743820e076820645a89ea016966e2218a7e4859a623d7994e05980ce454419300680c245b930e44e9c862058016461914e2f0839606481c644f828272b8232269832a450916a02e806a25089fe07491f63b385c60cb915a35a8add0a0c01a071913e064930e0059186030916e4538bc203f8e7644e9c8645e894a3ab8e9646391923208d621019c167909142451915e11989f6068936e1fd93e243f41c7064801a44e930e030916e453839600591862f09c862058116254806213181c645e9cae08c91426739169071c01a030916e453801646184c644e80627218952064930e0e58bc203f8e763ab82822ad918e450916a358862a288901d064c01a44e930e030916e453839600591862f080fe39d9c862058ca22bf918a3a28ea23ae9192463917a3208a626d38e2245691461728d4e06e819244f9ffe269832a27a8aea7018a9a363914a457812a6d8914201a9a51064c01a44e930e0e580164618bc2030916e7218816328887a045895201884c63c68bf26118fc23f1916a450942224290ea2868a7e2b940ff00680c245b8016461930e44e9c863288afe21e882a03f819218988fa45681c67ed850e71f916a450806e2ef894227f9f3e06b903e4128f7e0cc9cd60ca8f0a45187c60a5c29652891490a5dce21ca82950ccc81645e9a724529ce278f829745598d245741c700680fe030916e06488fa4568626502930e44e9c862058016461913e25481c645e9cae450805e08c916a02c98364548bbe12e983908cc01a2bf80c245b887a20a9fd1071c952045881632881c6450805e0b497b64579e421c691924558a821289315071c9522058ca2764916a2ef806627b983a067d66e11e8231064c0fe00680c245b930e44e9c8620580164618ca22bf887a20a918a2ee81927ed9c7e45a8a32450806e25089fe60e9f3e40f904a485909e4368d06067917a7ff918e4768c5216385ce0e4419f69c993645291467389d4e455848a4544193006930e00591864628bba03f80c245b913a7218816328913e0458952064819e450805e015915e17c871a45583a212898e654990d23608fda792857d067c9522ee881618883267438206083916a01689ea60e991212e9156454871a05a915e6b49159064c016006918644e80c245b9c8644f8952045930e4628bba03f8816328917a064819e450805e64c805616385ce457915a1c6836605a9156150915224886ae0339145067d17a44f89524628816328880a74180f60bc914645289126d741930a282d24509d067a640ff00680c245b930e44e9c8620580164618ca24538bc20e580fe45e819272b9142067913e26981c60ca916a02e9886074c47a12b819603c9151071c01a2bf80c245b887a20a9699067c06a04589521319a2e68d9ced064c01a030916e45380fe45e913a4c3839600591862f09c86328918a064814244f9cd60679146450806a1778a0265d968a631847a12b83de3e191520cb947e03c9f764f5918d050c9520504193006918a030916e45380fe45e913a4c3839600591862f09c862058ca20a2819273591460679142177828e28090c24528d8636391924578a9a689419f006918a030916e45380fe45e913a4c3839600591862f09c862058ca22bf9d026d8916a45789420a54193453913e1319a2e16385de193914103fc01a44e930e0e580164618bc2030916e7218816328894a03f8192050913e067916a79193e24508c2e)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(4,105478),(5,63294037),(6,60074501),(8,3470171717243487158809),(9,4348554766685128857),(21,60129877),(36,6345578553393061920),(48,60074573),(49,309887011610437719389645832),(54,4494080153461537433),(55,38918),(61,13838563228313),(63,30767622697),(65,1663169257320938660183581),(71,15489447586461),(72,13287602608804),(80,30779949653),(87,2731993559142109825032),(88,795889542987404732025540615),(90,13287602608809),(93,1177985124623703674749496),(94,3811544355620836097550),(95,1290388391836963898929672),(96,1285527368316625306783751),(98,293094636740389193201496584),(103,4493515481216462852),(108,8741418271074980),(135,1117778408811731886600),(136,2584727014610395214341),(138,8918788083110553),(139,600540184608509110131137029),(140,17141944652373),(145,4619615790287641233),(149,4620462418810712721),(150,60138137049546982299277887899996742),(205,310057377254942872050872839),(214,293118359379472953996757012),(219,9980587846150),(226,310019598214993796426637832),(240,17557474344123),(254,8775847798448265),(258,1117904932640416608776),(262,315013127044818278305236597902),(263,251915508686079014544097288),(265,852062646010237975215227398),(267,8072642070392953),(273,292995319253523567900633096),(308,4294230509303975054),(327,251858646109673054164234759),(359,13282340772357),(403,7929150694306448),(436,302803905077387933709772812),(453,309943864800672108664596488),(461,11633075431941),(471,4602167024481567407),(472,2639346352650039602190),(486,1117778409086609793541),(490,8774196235913734),(528,572302545452345153820680),(533,1323047774735544688578567),(536,2078939038705297693190),(563,281005378615699953162653701),(566,2510146875641705800200),(574,33480338089),(577,81257381186615743928240642992136),(580,3257835331238051200519),(588,81269787258999218959707901288453),(604,2226567845871985435272),(630,310076349749237563490590732),(718,293108886850432773276057620),(724,852369304683578035422896648),(727,5154973345019608598),(736,120286065339610207400501712904),(775,9024755793223327),(780,205848472182796662942994439),(914,4348802638637504648),(917,3525638437902636859983),(987,2510507373548148101127),(1012,2510201059575124468231),(1139,6633704477285456432),(1148,128915273920287008759765012487),(1150,8389164252630031),(1183,6348923199449772112),(1203,158730053240232567848334285324),(1204,158730053239961505449264554503),(1206,310019635234405988536705056),(1207,3507191623390115952693),(1219,60083204),(1235,308792032287955836710011803653),(1236,17143558668945),(1247,302690337643277989851717664),(1250,1781145263906607897780743),(1254,128958913336625323263094170119),(1256,2584294667051958800391),(1278,273704535181737805805260807),(1317,4620181422991049391),(1323,145090843196220175446229127173),(1333,3912964786461082675737),(1347,2584132431707442786824),(1350,2510200636192143446023),(1355,7825180143206559),(1364,273704424410990058619818503),(1365,3470171787818390548021),(1381,127713715176997458035454778376),(1384,105411423165605878556336068616),(1410,2731993911192795222023),(1411,293108803840084441582301216),(1499,293094627354675434748125703),(1505,251872877917123065575121415),(1512,3257384372656855331335),(1521,2584294669048180126216),(1525,158691291908350519215097392136),(1539,3470243950138762756664),(1542,3470243950965547118648),(1553,292962188378044291120110600),(1587,3248377667018020634653),(1595,2584726907062801670664),(1611,2584077366651143852039),(1612,293094636740389195214762504),(1616,960818249670997582343),(1626,1323075805457453561423879),(1628,2584077367201841287175),(1629,158749376987986755012123439624),(1655,3036077661718276485640),(1659,3248936218924930597405),(1662,158730062684839432523444396551),(1692,3811237653449337748999)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5919d0e471895e72890425c4922a46b8c3e13f8d25009c6162599b4a210909e12684b241291b246b9ca20eb835e00991c5056c19e0009eea33280e24d2801a45f91e635191961fc9bd605a851247591ae2598a3a08b971239d904234b9ca226091c5038c0e2037c00203740e3074817206a81d6056801a067917e1fc80027ba91aa470834602085d206d91e603891d653f9d8677291a647180ba0a889fe07895de130848e02f91e239291b1038c0027ba801a45f815a05c81aa46a808206d91e607491c217483461fc82d627d910e57791e203888925a3934646b871639d9e1d06dc3461fc80023518be20db81b622988aa42d41d305c81aa056801a067917e1fc800200491aa7d28346020859e3cb802a06d91e618493d21ea91ea3168a5241d911241c8bb62f9893a27a95fe47141b70d187f20008d462f8836e074417305c815a006917e000801246a919a4709f4a08891e22f684c206d91e61879dba1e391c647589ee3b1839506dc4c23118bda0d187f23518ebe06d893a56a4223000801a06780127d2887a47091aa056917e1fc968e33281b6479861e4d19dba1e391c6475808a2f989ee2558a3a211904a42784262b38e761dd8d2e11e81e106dc34600080121fc8be2175836e08e91d674091c602281e2088847a12384a606d91b246b919e04f9c2908ecbe2351801228e989e3b0910244196d6428888e1098acd05cc15a006917e1fc800200491aa4669f4a0d1860e0c7859e38f820608391c601689ea2f981724788c4625688464108f16278908505cc60e000819e004801a65e8cca4d484e206c8d72667837210f8545056c01a067917e000817206a801246a91967d2834602080ca0d891d609091e2591823a05691c247984be1749dca07891c5090c0ca0d187f225a8bda3119112274985508ec002020801a0049f4a067917e0d1836247580ca21e8cca3c3964605691e618493d24d19665056c0820d181aa1fc85de2f8815a5d64173006819e45f800200491aa465919a21e9f4a01e8802032823a47084be09091e61878336471881e3018a22083885a0a2893a260897e05c91e2475836a3d64337000919603291aa1fc882e25780b64d3821247589ea70692467af424312f801a000801221e880201e819e45f83467d288de1fc8d462f885d60cd879a55291c64758c462079ce6478423b000919600680127d280ca46a807a45f834646687f21838056475896628e823a47987aa4f491ea316822a44491c606d8a225d4919d08ec00200680127d28a3a183917e46a83461fc8db635189f206c90e20dc81b61aa919e151830a35c823a090843a38d87c90f2d47e4ae920d0f1c9fe69d43bf3518bed071cc8e07143ab3519b6642690fa7c443a73ad9fe50e8c9fe7fb439725b87f228e8c4624c43933ae96110dac0ca3119c450d9ccce79e43631fc81aa032802a27d896628e8f462c690e1088c34635187f20748892229a035056ca0206a85de0d18d461fc807a11e836605682223df8f865b5947e0d843673c99856440836330f8dce39d8b890d2cefa6464337175834627e87f200084be4be81e23f088764ab903a7ce433328e90e10c1c08625698326b042970d785490a0c0861fb81aa27f8a523548fcd096ca4280199ed08cc9fa5eb41e31fb83462f9808a08c89ca27181e108cc3460228be60f98fc24ab87ee0769af652b422b1fb83462f9808a25589ee5bb41e355288aa5d641db552888e5f441d362590e1071c35e03c84fa484419f0068b01064c97e78c417711c846a1cf8421050c6aa09140ff1858a6d030c6160278411015c326183864d006d2f2005c016006930e44e9186030916e721805645980fe050817646288fa08c915a45a8bbe250819244f9e1a735914245182ba27f9f3e16f806e6774193006913a030916e7218016461814205d918a08c916a250930e2ef80fe23e915a01591662058ca204584ca01999fa3ac918e08a91420b385be565417705080fe006913a01591664c380c245b9c8620580164618ca22bf887a20a8bba3af817644f9fb6735916a45189fa06491420ae8335064ca6e163861617f915a4578d4e0e98d8e7014177005801a461913a01591663af930e2ee814203f80c245b9c862058ca221e8afe25484ca67e916a265944679b9dd645089ea176976d050c0fe006913a0159166030916e4c39c8620580164618ca245e894a3b1814223e915a05d916a06489ee44f819e45081ae16f806e241419f18b809e08183060bb9146452891267b417700680fe030916e05088fa456917a015916621e9d9245085be05d419301993f9050c016006918644e8056459917a3b180c245b9c8625280fe4c388162bf887a20a918a2ee842e27c814244f9fb6027916a28982120968209050cbba3b1894a2058ca213282da67e98e645a90e643690d202a90a243e9a726d793de452914616396dd03fc01a44e8056459930e030916e7218816005918645380fe462814245e823245a8942554858e174819d) (ReplayFast.packedGroup 6 0x5ef9d0271286de47891d627a8bb660f400f000801a46a800600291c621c91722c0881e4bc917e357835606f87ea220880200391e24e596ae1b795fe27a802a0289ce646591d6032833100ac002001800a471887245c801a2c091aa00391e25ab93961b78cca20792f245f8d5e06f87ea220880246680ae17181b64799e324d491d610991c1003d2f2001801a45f8d5e0d581be1fa80020908bda31191966158b2e1678fc604c91c1001c00600091b5002c7da21c9172000808a00a800a003807e021919646692f20069c7e45f822a2c091c235781e24788cca4d285165a381727958d2e4798c3e39d85c22f790b1078d2f2006917e357800200a807e465808a021919a71f91c208a800e01687da2568bd631196d6432910228e91d67608a6e61891e500ac08a1f6887245c888200092f2006917e06f8b020d58d5e0789196032895e3c58f2600a90423fe840610b9ca247891d64798cca4d29bd65918f02470877634b853613f866a46b41e34bc801a45f8d5e0d5887245c8b0206f808a1f68002078919a71f91c208a833e4788cca4d2968e05c9e564798c3e2f783fd0cfcc462f583fd08ac09e27a836e52991e5078d2f2006917e357835621c91722c081be02287da00089fe0f991e2332934a5a39e5630f83fe2f791e610f8172470408b00081e202291a9078c7da20b800221c91aa4bc801a0cf917e06f8af635781e246580ca2578f1600a904210b841672891d6466934e47941e300087da00692f245f8be606f8d5e62091ae21c91722c0833e06d91e610f91c216e81e211e84c212391e246c8cca5a393460d98d2e30f8f0208a91d510fc87245c801a2c0917e1f68002167835200a8406478443b3118bda2cb990510bca3a27b90710f9c0861fa83560f9442727d8a3a0b598f10f9cd5e0f9441727f83c620d8afa40d8819104cc7a6e543ff1fb83fd101cc462f58b2d0ffd6d661588a641b43e72568c462f595420e843d3181820d0e9c6724b7439713c89710c5c3162ba436b35098190d4ccca4d443473378a9e6d04337172973104cc33e13081310c1c6aa15142973ba8c950a0c50a34b423b1428c7a349422f7ba881e02a81d1088cdda0a541d322096ae4ce41ab1ca873a36a419f25f9339056c81e5ab8a2221640e358c8c89030cd822ec402717b8ded001d2ca03780e2006819e45f87f200088827ba8802009873601d91c6030805a00180864669c7e03f861608491c24758a2605c8a3a2558c0a5ac91e246b8c462f58ec64b340c306780027ba80e20068882200802601d91c61cd917e1fc80c2479861a05691c205c91e22f5895a06a919a27f82820c191ea46b86c60d7855106ac01a067917e0009eea0388882200802601d91c61fc873603091e605691c205c91e22f58c0a03f809e47596b227b8ec60e584b646b4173302968e1458cca7858d2e4758eea28e89ee25591ea35483a641a909a109415b03880020679eea03091e6186801a22088020098076471873645f87f21679c7e05a87aa4f4919a46b91ea27f835229490e1030c19e0009eea038801a22088020098076471873645f87f23518bde62091ae0d784fa05691c203091e22568ebe67d8a4e163919a02783fd030c15a47084fa0d7836e5a3934a3328d2634b80c231e8e7646691ea1768a524f1415b182816901dc81e77640270678002038801a45f87f246580ca009919a06a807605691e225a8c4607491e65bf91ba05c91c20b384ca169966226f971905cc0e200081d2479861a006917e05691e2311919625a8026466807606a80ca1fc93d205c91ea2c58a5244441d3006917e000815a4788c46465896a009919a01d81aa03280e21fc8d462808bd21b488ce61591ea46b832e1b18542163860a47082ce1329661056c0020679eea465801a009919a01d81aa0328882038934a332815a18696fe07491ba47085a60b3822e5688b8247191d625f9dc9056c0e24d280027ba91960068026466807606a80ca45f87f24798d46280815a47082ce17698f25778a3a2228a520d491d659891ea46b964611e8ef653a415b0009196009919a01d80e21828159009c0020679eea4658882038801a45f87f21858026016800a01f8206471828a2079d92743933a47991d624e89823518a3a2ce91e1009c0e218580020679eea46580ca220801a45f87f20099d92471895e08891e23118bd605c91c2132823a4758a1e218820e0a2971908ec95e28e89ee662417300080e2006917e05a87aa05c91ad088dd924718c0a185888245f8cca07491c208b82224758a1e5918f026828d2e3478d6613f8c95088c95e0b68a3a27b971e0888b0a211422f11e849a12c91b211891ad088ca3a410904a5c49c4642791ae30f8ace39d9b95074c16a1448f064f49c3d009c0e2185800246580ca006917e4798d4600991e225a8bd205c91ae0d7854215286c635c417331187f2645988227588ad009c0020679eea47980e218591960328882006917e1fc934a332815a47080264758862)) (q (ReplayFast.packedGroup 6 0x2378bda25a8a724738eae43589da0e297122be80be000890209389250fecc0620786de0fe885910acc062c18cca3c189825898405043c4c612f849223791662478f062609495026c8fa243883201887e620b8be625780b602680021878af60818212227828a27a8a3a29e921e412921629f909e3d78ace04384c612f88de45993d22488416077ce82242410f5f09776034810e24996de224409b2578be620c80621f9809a27f904248592ae0588f5e3f089262bf842a2268d9e160837e0ed891e1248112278889605983da07788a62c9907d10ac832018838e65085ae0f791660cb84292bfc832018861217b916622684be2a64af7187878d20acaf620a4afb29580d248a4aef0b38f7a7024ae727c83692b7c95e7284adb1b085412aeceee29a830e5ca431729a83152adc5ba1f64a9f03482c25c64a9b0e385a26964a7b27b9a7529dcd464834a4f01a85d20b5829a4899c11292c48e17589f24f692c248340cb34e8ea231095360324a471778d3a3a8801d0bfc2fe2244a0f0b68eb629149e30199675274c2da25e41770ed8175272c7424eb42f70bd889126dc0722fd960925ec112126816d0bbc2ee22449733689bc5061c186224496f2a688910bcc2f222449330ed83a124ac4c601882ae3db40030009141249c0024514923000918d247c00245549130009161242c00246449070009159240c00245448fb000913d237c00246148cf000918922cc00245b48a30009169227c00245e489b000915d225c386769413704d88930009149222c30a1db488713997e5217ca1201b85da21781b5220c62a3b6932921dc98a3c39af121cca923659bd9219c9622134863072806e28297d5008c4ca17682ce280938a008479b19b83423578799217d20a0cf484f3518be23ae8bee3118496515484b2f985ba0d097d1210c4ee6a847730ab87710e0c4920e0483713296a120cc00244e482b0009181209c1264dd8d09206c9660b684ca34690e642894226c297c1205c0720e183420f648132648cd2204473701c8735204c13a53c480b2f8834205792e658147fb01b95e11fdc38e47c47f32688f022bc47ef33084591fac3867c947e319f8e291f6ca5606e866e7f841d329481d11f4c95a5bc47cf25796f1193c0723ed904219347bf2f589425bc45c31708bde60347b70d384551ecc1ba80247ab01c81b51e8cd46617479b06e85351e5cd5e28e87e60b581ca06b99091dfc33a63d477b3178e291a1cd4628f8ea6317868638a46730e686711ddcd4636f414705189351dcca8a024476f141961d1d9c1ca01785b607c438316c8382696474f38d8a711cfc5de4e847370e18f3d1c5c9f654346d325380924998f6d1b3cec60b6894e2a1809242790924a6933658e81811a7d29a045818232a803a419468f25484ca3af92da1e58b224c8467307289fe3cf903e578415f0e3815d097c12a0708216097429b27d9b2d041c9ee0a6893e041456f2a3856d0a5cd260a58d2d19ac2a26bb46632839d35193c63e0f7401f01a801d190cc026ef463f014803620f46032f787de5bc45bf3b099ee489859f176833d15ccbd23a28dcd15bc2a21bd8269159cd4e55545530a68551157c9f2633455327c810514fc3861249a5e3db453327b893e578452b13295e913ec34206b936d13dce9632b96a1136c116019816d134ccca2648935007cbda37398fe4408b2200744af0298c0e4c6447716b8bda01a9c7511bd3765a8417b32a817911ac9921468d2d119c4c249e446330096b5115cd3a6b6444712994fa5af444333384ee22e443f354949d10bc9f66fa44272649801105cd966fc44074e5898234b43ff27c82da2539efe4ee9b650f9c9a26b943d71e4902640a93ea3ea8b5e5a843c7252849632c83a50e7cbda3ac839d0efca4203682be67a43a73ae94e22fb43a31c984d10dbc2a658f43632808445058c05e05840970259e5d067c81e06743571f783a1026c09a0f1433f0689969060c95206043332f898f9090c9fe574422f0ab92fd08ac96a657421f0058775078c7d210b41d33aa83a506fcbd20ef41b71f78231069ce963954173025821d04cc05e64b40df2649e1d036c9f65f140cb2f48441022cbfa785408726e9e09020c992392407f2fe83d501eca1e036407729a8e2100ac01645f400300080dd003cd8a1c395b1002cbd231090524f5400703c85027dd4003000888221c9172001800a47192f2006880245f87ea06f8b02357881e003944601d9196032802a016819e4ce81d221991d624e91e227a984d00ac00221c9172220801a200800600291c62c0800e01d9196032944620792f245f835606f87ea3c58f7600a91e208b96ae46695fe0d889ea4759bd678c91c247982ce069402b000887245c88820068802001800a4718b02003807646580ca20792f245f8d5e0d581be1fa8c4625a98564448bd228e91e606491d5003c002001800a471887245c801a2c0881e4bc917e357835606f87ea220880246a800e016808201e919a4659506) (ReplayFast.packedGroup 6 0x27b800276e88a1056c90e20c81921e388a2147800104ec7e62c18e763a68eb23b18df237a890a248889e27a8d362a48042263831624189260d08ab5049c496311838604e815a2ea857e1b5872a1cb8892242812632b845a3fb90ea4dc8d0e3a58e8a256889e2338192228415b16085763688d9e1b581aa24288ce2248e8a32b882504ec5fa17885f62338906000806a0cd40df22c87e620c8cca26480de2e38b922e593462ff858216288ce228858e35189fa04e916614685e21e7890634a834230f9086193413b20c807216387e612381f607680020d085ea24140df33288b205188a205c916603788ce367815a2eb8582181800227f8139056c8b233281462288172459815a07c413b20c807204e87ea201904d05cc83201c842611a81722338e763c38002177889e25599f507cc14622881f223380df27e80dd07cccca05188a207d800207c965d07dc83201c89fe04e41f320c80721f98e763c08eea227892228e89ee2558c5a04e88460009042412860648a909e083828a6c2415b20c81462288072332838622c87e627a815a0008172459848e03788ce1818a1e2278956211884a4ab89063f09a5a0f6821e0cb8dda15240df123883201c87e61758d4626d81da3f1833a51f89023738e76037417310985f611a8f0e138415b27a8832228807233281d604e8a320d49165051c992332881e1b795fe01680a227a800204e916610994da11a413b20c85d21fa8fc23e090a204e82d60a88146227413b264883270481f607089d62249d8604e881222789362428a7e3a78ac1026c7e62c18bb62c38bda2f98be223788a22338cca264842620781921b7809a57f9166227805a00089ea28e82d617498f206b8906056889a17b8d9e5f2804215f891e24886d61fa848e3ad9275056c5d20b5899233281ca07c8f7e3e1956e4aa87ea2a6891e11e93e634b8a7e5e541477618891025c09606c414315081420dc40e32f88f7e3e1956e51f9a55025c37235c8305023c2e622440433599d29009cb06200882a00988b223e890e2338b064bc87e63518832018809622880b625789fa2b7904241292ae4408fc2038889e28e8172010971245988de2408506056890605186aa124891e023832e2c8854e7118d7202f8c7a112408f1418cca2f890866af8c3e2488efa34a9b6a2468b9624c8842226808e242415b0188be208040e3233883201892f22288ade4ab8fc2412910227e8be203891660568906080c342172815e58183de225889a360837e774891d056c8ce4bc883222880e245980622b792ae3f090421f98be22c1814611e84c612a88de24088761aa892235c9abe0cb854d051d2f223388a227e883235187e62f88b06605889a1789d5606c80020cb85de07640e30188ade4ab8fc24858f5e412910227e895e1f98be217584be3f4980e21297866ab892624889060a2890229a99ad025c8fa243883201888ce4bc8d461f98be202588de31184c625a833624180e2227814645985d63af954a34692d20ce97720a282c224080be5a58925051c83201888ce0cd89064bc8d462f88b0604380021778a02552832e0ce81b224085e21aa889a153838e35c939a01d82b6249410f2869cb9038c96a31188ce4bc8d461f98b0627c8eba206838a56a9166000832e18381b1025c81e24388ce2c18bfe26095fe1b789ea02b8a1a08081fa02585d6172916624181b20dc86aa14180e1025d2f22278a3a23e896633288ce351890e2f8815a4598096226810e3608baa3689f1615d890a441872a3a390a21dc8891043c58615f872e1ca8aaa0514097233890e2f892f2351896628e815a4598cca20c806215580960438bb236283ba1d78909056c2da583410f0e380624bc88ce2f88b062029f162419102441956e42883de6d2832e06c9165025c5562338d8236a9f16440910655b90a20e09b4a247875e459408f16c9efd010c7d62598a067af92164368c461318be9009c82a009890e23e88b224180420008832026834223e8062023889e72b8a1e06492f24599e6222887e635785ba12f828a257954a22a8095026cbb62f68be6237815a228408f4bc8d5e1f980622598342026808e16385ba16591662268d9e160857e161837e1ca891e0f688920448fc20ab94225dd409b4bc847a13184be237916633293463c1810e34888a230f954229e408f259954a30f8c4631688aa31888de2488f322408cca4d18eea0b68d221419165010c906171808e0268242228819222789660b4824e3df929a55b9ba2696804220c424f1c592f1064c81e0644243241895e09092f1026c34211e84c612f84aa23791662408cca4d18f06348840634b8c7a228893a26289221f58be62278d5628290427af402720a88b223e890e4bc87e620c806202688a2301810e0fe897e227824e24e898228e916623782da3118bda3b1971a08a92d22a7838a20680be24085a2249800227a889a1b0824a009874e597424f2278c06043883201888b24bc87e618493d22488c5a294842a))) (q (q (ReplayFast.packedGroup 6 0x21d40a20c87d62c180da026808620192f23b58d962a4895e01980ba03088de5788c1e13292162248f5e54640db257883201981565bf8cca2628f023478d2e30f847a13984fe0408c964bc889a2478902044839a035816656e8f5628d8a563f68926114824a1a98911021c83250280860268a923658bb20eb92f2030c95e01987d6237891e3118bd613280ba4d896f23ac904248589222be8f5e249897a2ae82ce00040bb27a89fe4f2862e000409b257883201987d64bc88de2428c462f584ca3a68d1a4d790d627a89fe2be8002249862e0c3820d021c156502882e3268b9a0218002287862e7988df20c38eee20c88de24989221328a5d021c95e20c80661f592f223789fe3118bd61329981020ca1216d81ed009c82a0098b0620c890e20088b24bc809a020889a0e3808623780ba22880ea036889e76181927408892233800201a80c245984c23af8171030cc461f980c2049ca56294892601d8921030c832243800201a88ce2808d46226838e2c180c218d8126249828e647412775380761ab837215640c301a88ce2808d462c180c23f08fb6279908606b81230cb81b224140eb16b85a216c80024599e4623340db2588a3a261881e20c80ea2338c0603686de57f80a227a80023ef916618484fa24140eb2588a3a21381be3ae89f224791064f990a249f40db2588a3a2618c4620c838e1f98c0676e86de57f800201689ea0728fbe45980c23f08f8222b9c1207b80da02f828a06b89264238905030dab20f789020cb8342048890502ec90e20c838e1f9807225680ba2278a7a410904a48592ae44090da3f080c26ac83e20f781be24084c20cb83422339166241861204840c31f9858e16885b2165916623389064f4892247383ce10f40bb20b890e20c838e03092ae3f080ba16385ae16c80021e388cd02ec07220b9c766ac83e20f7891e240847a130832e0d0813e459890651d86aa02e860e15040c32568832243807220b87e61f49ca20d589c6233800272b878e2bd91661638906130834210e408724388324bc8082226838e2c1880222c809a332808624783ba04988a201c80ea0d49346459848e16886e26968fc23ec92ae40181462279d8622481ce766856a20180c1051c7e62558a7903ac126228899233287e620c88ce35185b203a890214289fa0518f3a51f96f277f8dce2558d823628e76227890a2e28a9231e89226f6980e459414723389fa16c883201c838e2c18f863f189b60f791660cb8342753890624981b2183800207281a207b41272ff814503acc620ce847e4a040872648cca20c889a0e388b21f98b0620084f20218902318833a03788ce35185b22cb8fc60f7805a01a839600040df2c193460a5408713c813e2648cca22688320219d8673889ca22791662448a3a16886da03793460d98d2e08e8c3e39d8922354865a38a912a40b878a0a282ca06380ea24940df16887e62338d4627c8ec2627815a440890a41280de00c804e072883e00088a220780a25ef408713c813e2648cca22687e620c889202188ce35185b205d91663839d4e244892629581aa076999e3498b920498aaa4f941db2c18c3e31e892235c866638a91225b5832e0d095fa24141ab13c813e2648cca39d846a2e28b9631e88422488e7a242417723385b207384f226486e6037890a0568e763aa8b8a31e8921056c8ce35184f22648cca1f98b06049836634b823a30f8ede2488d7222789f2603813b2948d461f9910243d95325b581d238a832e5738905049c9922e48bfe4f988a22a49f42255889d037c5b23628e9276594861dd408713c813e2648cca0d4934634b8f023b48aaa1348bae1069bdd020c8322438b0620088b24bc809a037891e339813e73183b604988de26484f26f7847205d8ad61c9916604e858202188ce4d186062ec8366207843602e8081021c89224288323518e9217580860008a0201a81c20a8910a37340871758d4626487e617a89060d080862278aaa27c84d22e49ea9021dd0202188a224989fa1f6413b13c899204f8ce62e38ba65e783664f9827210d818d049dcc624283b620c8126233813a0009cce224815a16385d615d8726459415b3a28d461f98832056889e74088a22569f41056ce8a28e89f206f8a8a258981d04ecd460ed8a02177857244090fa55b90226ac890213583a211c8ad645986d622484c219a41270ed8d9e160858a16385fa17b86061d291662418002224834201a82a211940df20c890e2c1880222c92f202687e603788de3118496049916606a88ce367813a056858106ac49631188320e187e61758ebe219889e761889206a800274088a201c895a27e935d06ac5d601a81730a8997504ec90e1258c4620c809a1f9813a056c58e17b860624180020d08d5e01a954904ecbaa2e5883224387e602681264598496311838615f86d604e815a2249d861d4889e2428a3a2588cae13d846e439802e00f92ae29e8a4e2289d3e000415b056889e28e82b22588d1a43990a22b3829a) (ReplayFast.packedGroup 6 0x21403f441803e3e0859e249408723385da2268daa0728a9247e8aed01fc6422ec891e0ec8112126889a0728aed00fc2ce1769102441929a3e095f604c876600f88922268a960ba952e5dd849a24740234bc88ce35188fa1f9883225a8bd20089166021808a241860a01f408b06b85ce4f083626488e763a2829e360890a0d18891021c1264bc407f2338bd223e896a31192f235187e62c1816a06c8902040832e03584ba431986628d8a561949306249405302080aa00080a623e805a4bc87e620c944628e89660b4805257f8982237822a240807e2338bd23ae840a64c93c2459858e05a890501fc2d227d96fe22681ca01f8906186835e05a854245986523b184ca1699671014c08202a800202988fa0b492f227d8a3a2ac805a1f99446207885228b96fe226807e241861a01488de33280860fc83ea1528dd22ec4087332861a0378222101405325992f228e8ab21f9805208a84ca240816a4594083511881e2c1819e4ce931a227893a2618916246898223e88de014847a13284a2459891e4b183ae6a897ea2ec8dd636a405331192f228e89ea1f988320149d925bf800222682d2017971a08a80d2240892601f8906186835e2b6407f357859a06b98f1014cc464bc8a3a27a87e620c88ce28b8bd23ae905a20680d245980f6249404722c802620a80824bc89ee25587d620c808645980462338d462f786023b0904a7d0910216385aa0308899011c086459883227b96fe2268046163862e18680021e58905011d6fe2268086459883228e89562ac882e011800228a82d6169886239d8e9e69f8909011d40a021916620c89ee28e89561f58046410904a485909e3d78052081828a2b38e763b18eb623789221048089014c05a02788fa0b6971228389d22b38902248891e39d8ec61339e6a23740475bf889a5028086459883227b8a3a25587d65bc8b0e2c58bd62378cca026890616487da24980ea23e80660b695e22018046014804e036807e039890a3a786ea2b3926a426891e50b86423608569039d40a2c18d963b49cc237a9f320fa989238e9b6901fc1fa0b7807e2248c3a24240db45980ea23e82da20c80665bf889a16489ee08188860b7891e22486ee126926a30e93124df8e762428a7e2488d961d6409b2f588de2c2940a021916620c89ee28e89561f5809a3d68f6a71192aa03689025c480e623e892603ac09e64040db13f94e60d7809e15088fa1b18a0e248409b502895602284fe539835e016809e10088fa0eb89d2247408b332890202288fa2648516037408b01982da236408720c89ee28e89561f58b06021800271f862223e808a241816a240971241096f21808bb62f588ce23793d21448f063259b69022c086000862220c89ee28e89562ac87d620b8d5e02288ce289860208390420c2907e06e8925022cd5e021800271f88fa188883227b8a3a25587d62c1940a022906e06e89260c2809a2378c462f596f24109712711890202f9851026c5123c19b6a1f2876e1af8c95022c8321f5904a5bc8b0a2f5965a23780d20358f06249888a240408720c89ee28e895601b8086233940a5bf889a072808a2418d5e16681ae0789eb9022c95628e89ee02188ce189883201b87d62c1816a4f489022488c96354808a410835623785123c19b69022cc6228e8ab241f971271181a223e80be2498312526408720c87d63518bde180904241f81a206b892624186ae182816a15089020cb8c62421408322788b21f5802620a883202192f223389fa2f7808a410904a3df910202691666f588de25680da188860a17c8002241889a01b81ca06b8081036c8ce3518c46421832e2c181b2241834e24080da36e9baa36096fa22640db39d8ea224880761ae89260918afa23e409b2338d462c1809a0368d7a03a80c222685aa37387a23718e763a488de360890a332898a4d28a924a88e2e39940eb351858e179861637387a2226800239d88de0728cca2629cca11888f9036cd4603a858e37387a23718e763a488de360890a332898a4d28a924a88eca3998c3e31e83ee38c9086240854e03640eb35180c222685aa37387a23718e763a488de360890a332898a4d28a924a88e6630f8c7a38c90862408546036c34e24140c30ec85823608da236e80bb3a48909026d5322338b0635c89223169abe074980e0cb9d52241408b2338bde27e88321f58b061f496f21f388de24e888e23e8cca6f584624598e763bd8d72248813a603858e1768a6e00040874bc80865bf940a20c87d620b8b06459889a6f59cae1898f0a2378002311895a2f5806e27f83564109532022850e80c865202e89222948d5210f8e2a0cb809a2e8840102ec65220c81ca4f486ba241890235781ae166948d026cf0a2488e7e21c8909022d2163d7904a00088de20c88fa02c81625fa8926247807604484a232489220598a5253580be03589066088901021c086026808a23e409b5bf88324bc88fa22688de7619e1a256889200082a2073806e16989fe5b68355)) (q (ReplayFast.packedGroup 6 0x3e192aa2af8ace29f88f22a08e763cf890a0e68d960878ce2247404701180b2143814e05c814a0358aa102cc04618981fa0358aa205c814e26780a650f840e2328bae4d5404707684de07e4043228893e010891e07d80b25fa404301b880e04b8671001d2f200a80162c0889e004887e45c813a00188a2203893e27b815e23380425bf940a18b889a081805a027853223e904a48581164278f5e43680c245981e22378bd609680460ba97ce02f82c6248979a249425b11e81fa12881da24741fb75181f1078cf065ae8ffe0538aa205c40c3004887e45c82da2d482fa3db9b92237891e11e9c5624240434bc88a227b802a1f7917224f813a0058b02004890e2f9807269d904a48592ae42790da078916601088fa0b684be0ba40433f0890e0058b0200a801207e892209689020ce84a60309252241858e010425b21f917203c9fa624999ee39d8ec623789aa02641fb0058b0200a887e45c8d520e79b8e1df88de24289024d18ed226a8cc60a041e300a88a21f7917224f8012243807227b9a764ab8fc2412909e2f9887e18a820602d81f624781e22488d526e3877e24289020358eda14087c5078cbe64f486a224188de1258815057c8a227b802a36d8d461808bde289904a082820e440858e06f8dce50188de3a9916624886221a880b5001d2f200a80162c0889e04e801245c81e2226825a243815e249800645982ca0c088fa028820a27a8a222338ec24988a75001c012243838e005887e7a488ce16c81fa24183760b9868a19786822488912240813e1918006053814907ec02a2439e922338be2005887e45c860e081820e07e809606c805a21488fa0cb83720f7894e0b19ad60d288dd0b9c5b200a8be227c8d460d081ba0d685363629002242947e06f8ae623798da248415f243889a00a801221f9172234815e4599e927b086be1ad88ce241892224089f22f885b20da93b61a1415f226815e2338a2208280a223e82da0c0415f1da865236d8d4627c8be23b083ca29d8fc643d953205786ca1b089222408a3e1de415f226890618c8342081805a057425b4bc80162c0802a227813a078889a21f9172741944676480aa45988ce0818ec235189f216a8616241825a24983060bb82e6247890a2a883fe05c813623e425b67b81ba19b909a0968ff6789430711e9eae0bc88fa26797ed0bcc49a12c84ca2478902237899a0d942e716a89f23b0887e45c82ee2478102054814a29f813623e894e0b682e62b289264aa88d240b9a450bbc5aa27c8ec200a801221f917204b86e20e682ee409902a4088fe642890fa11699ee06f8c9a23a89262379eae0bc88fe02482da23e42f32679e550bbc7921e182ca080c6522348925078c1e224380aa6c541e300a889e07881920808da273197f2233858a247858e17d85ea27c8be20df916624183ca123834264141e300491722428aa207c81e205c86d603a9166042891e0538cc20e1848e07e80a211686060828fee23389ea0f2413b4bc80162c0802a00491720a282f204e82ee459892623e8a4225383062428a823a78ac64279092412869e48c88de0c488a20c5889a0cd890e12f80621b443375bf80aa0ec85fe23385825fc808a36086d62478cc2396431700a83022439d922338d4616a83fd0c4c06620385310c1d1724bc82ee23e894e04e89260bc91660a280162c0802a00482e62338d96080889a0be891e3388302243940a76483ae2088bb10c0c4be0188a9a48f8f6d0bec02a12682ea2289d922438062168853d0bac94e019880e136924614c42e700a801221f917227c8ec267b909e426909641290fa54c860222882ea16a82e606488990bacec227c802a3518a427c881be23798da1f889210b9c58e16a97f222642e325b82f605442df4d189aa519429b17897f1059cd9625b96f6054816633882fe053429725485290a1c2fe25b817109fcb062c089ba4d28cc63b78d2d09ecbd22548d0509dc14a059819e2a8427317c83b215e425301a87de2038be627f873640f9ded093c29e5908131091d482696424306b83424da423b3d39ed908ac1c20db826a2759469088c3b25ba421f6d08891080dd7e22441fb74f889107ddce222441f324b8891078d72622441db1cc8891074c74222441ab0b88891067c30222441931d4889105dc72a224417309e8891059c28622441630948aad056c2522a9415309f8891052c27622441471d1889104fc71e224413b0b78891049c25205441130948149040c75622440eb1d28891039c2fa22440df1299aad036c2ea22440d71ce8891034c97222440c316e95e5026c50a6bc408b4d28885021d422059816e02f828a08f408313783ae2cc407f2f985d212f9785014cd461f7807227e8dce440956e412863e696404725d816500fc33a11140271459961008c82a00988b20118b06228881e511883220092f2020805a02980aa23e8002014889e25f819221688ce27a8d4600888de3329bd645985da01f8d8200f96866f08e762428406368847a) (ReplayFast.packedGroup 6 0x58b02004887e23e804200080c203a80c624281020b840c70bd807e03680c622640eb11e84be12c84ca2438902237934a31f89a263a40db1ba807e00a80ea2338d4636285aa036902243e9bc21dd89ea27e8be208288a202a890d03aca1e082820e016858e18b80da243902655b8a99036c7921e182c208040c700a83b603a80e65fc858a233858e17a85fe360890624383422f884be49492e61dd40c30bd917200488fa045802a21f891e053849a05281721b58a7e25b890a330807e03088ce031889a03689ea28688a22f7966d036c02a082820e016858e17f890e034c38609140c70e68d8a44d8459030c2f6287820a0f4820e016889a163862e0e68246243407f3a48e9a3a188ce23789222878a621fc404345c80124bc88fa04580060058b0200a805e0b3804223385da01f891e126817e22680c23a48ebe03140c3045805e0b3849a05f889a58480c2031c8de2428cc6034407f17692f2280802a35182ce004805e00180162c0887e45c807e2269cc60ed80ea242858a3a48d822e38dc244091064a6904a3e081b616788a224980da2999eae08f82f202f930901fc5da4bc8a0200a8d460b3801201780060058b0221f91721d98f7e3e1929a412947e06081b623788a22688cce4e5807e3738dc22f88d8a243890a3b796b901fce763aa8d1e31d8921010d2f223e82ce004805e07580060058b0221f917204e80c639d825a24780e622681ca7048f7e4a681822379346010807e228425b04e82ce004805e45c811600a849a05f889a5bf890e0e187ea3f08fb25088fda05b88ea11686d61bc8166242417f072839a1b89c1230c8f7e23d9585031c13a0b38012017817e24281661b58102064891e226849a07280c505fc13a0b38012017887e45c80c224780e622681ca1ba9c123df8f22408929a1e4818212f88de763890d039cd9e0ed80ea16240c30b3805e045849a1bc8cc21e4902640a8fe63e08856116407f28589a23c08cce5ae8c2a02b88c621b40430b38012017802a21f9172203894627f95e201f92162438f5e5ae897a24740074bc80162c0801221f9172227800600089f601091660b580e6233813a03088fa253805e06a817e3db89d2060847a12c891e23789024d18c7e0bc9c56228890a5e89b9106ac0162c0802a004887e45c8e763b18e9e3ad88de24289224d18cc663688ba228847a0ba40c34bc80162c080060008042459889e03988ce04e89f6004887e45c825203089260cf922667b40c306a80c1094c0162c08ec63a78eb6237890a0b7892104ec5d2169890e03bd6fe22640c30b589f600a887e45c80ee2349fa608f86522488a363548eb6497909a425953238a8c5e2c7890241a86c203040e70b589f600a801221f917216f8d461768ec224980e623e81aa03b88d27e9823e194892228d925e426909643e95327c88e29039cec217682d600a801221f9172253805e102817e67d8bb62f48f6e22888de02cc2f212c8c7e240404300180024bc802a0058b02227801221f917201088ce07880b224781f607688fa045894e01782d204e847a039890e2f884aa13183f624088de2488c7e6a986ba3be88b622f844a1ee9a4a14e8375039c2d245c894e27d802a004887e1c6889a0ea87662428f8651f81be2378ee25ae40b34bc80162c08006000804223381e228b889e004887e011890e02c805a017806e23e88a2039850e511899e06588ca21b41e316385b6078889902cd2f20058b0200a889e001800201088ce011890e45c801204b89f621f80b223e82d20e488de04e8486240808e24983be39d8e8e087cffe242408f0239ea104ec2d245c894e004887e3db98463d789263c8808e7b0842e030c1ae24140b34bc80162c0802a2278006000804223380462438d4627d917203980b2237894a2f48eba32c83be0e989261229d4e24040b314389f60058b0221f917226a86a24d289223a983be2499eae2349ec275387ae670837a2e887a6100404700a8d4627d801221f9172177806a2f883860f180b223788fa1a889223a98dce0ef9102249956e7539a5a11f8901010c00600092f20058b022278042243804624780c2242813a07ec89a07cc5fa078c1765fc413b45c8cc2004838604b806a00a887e07285ae1c2825202c824622888fa125847e26788de7268901030d17200492f20058b020018002010890e011891e04b806a00a889e27d887e3659e4222683ba07285ae09488a24f880b223e80e603082be24988d27b086522418d5e06b834259e40c316b81ca0e1806a7048c323df880655b8bb211d8cc623740b301a82d214f4047227801221f917207d81da23e8046249808e23486961af81f23828d963b68ce239a40470b4894e01a89f629081a2011890a2a09d5a4268f221c581e624181ca0a68899011c2d27318d963b68ce22268e720728a7e079922675640434bc802a0058b02227800600089f6004887e45c96fe502862622681ca01080460a2808e039892623e8a420688116253805e0798f72)))) (q (q (q (ReplayFast.packedGroup 6 0x39d8efe3c389222378c4232a857244090f64fa931e54c827a02388fa24981f6296891e38a8496122868a243890224180a66bf409b5118bfe24388de131849604b403700088ce07880c6242819e00d87c605d81da226891e36281ca0e6810a7ca403700088ce07880c6242803618285e2243889a0e3806a36281ca03881ed00dc00223381e2031890a067890600d817602687c224386522f8834201a853659e92b63fe4037233889a18d8d8a072810a04891063e081ee00d805e7ca812f23e81f6247412315c8dc22378e7a62c8921042d0124058f8251f81ee15c805a01788de06688f9030c9962c08f0a28593e254f8af22309e322e99f2d014c07e000803211e80c6242819e00a801221f9172203806e1f789fe03088ce3c281f222681ca014904a77b87be5788bb623788ee1108f4a0e6891d014c0e63df912207b858e16685ae1f187ca241890e04f86527b089120148925030c07e00089fe00a87de004806e20b887e06780e6031890a45c8db635181e206d8a32410904a41f910228d857268e88dd01fc03211e80c6242819e00a801221f917272b88ce35180422288bde27e8056412910201f889a05d85f65fc407f36285663718dba241858e39d8e7a1f286b2248405700a81b61ea80662439c7e23e404311e9d0274188fa24384aa13189022378c7e0f94033031890a067802a004917201086d605d81da04f889a247891204b8cc20e6845a3fa8fe24ab942e015800272b88ce362807e030856200c852206d890604388a101fc02a16385b2081890e01680aa06d88a1015c0421b5801205d889a076891e0e680c62429172330812e1168fea508819e21f81ca01588ce01f812223e858e16685ae0178906243823a7b0816a23889266f48901015c1e20304043031890a00a801221f8276015889a0a697f2026890617d85fa2438002233804201a8a020cc814e39e8e8a24888de31d84ee0f940570318276042819e00480562338f0a72b807e000814e072812216385ae1f184de243412321f819e72b8002039807e23e80120178f0a04881ee70489ea27f82b622881375448925048c87e0679cae00080e601f88fa004805e3c291723df8f764a6931e02389260ad930a05b80ce24e8952240991a237408f067802a047808e23489062408652357834e14d40e706b81a2021c9067b08925015c19e05480c609d890a00a801221f8d463628086015804a00d839a0e3891e24381f603988fa0008a0204891063e098ee07b80db24981ae0478905021c5b616c80022439c7e039814d015c0c62428d8a00a8d4609d810a0678152004887e036891e07d88fa01580020728a020219106048c5723718dc22378bb639d8441021c012017887e45c8f823d398ee23889262998085015c8fa00a80e624380562418062045cbe23629a5a3f1880a51f89ea27e87762288e7639e899654f8921039c4de188820e2b487c5036c10a031890a004917211380c205381ca0108002035dc7e24340c706780d625b8151030ccc2362870a402409b05d869101fc87e7358926010890e71f8002068850e45c801207d891e04b819e00a96fe3c2809a189889a242a0321f1870a0e68cc2194813e11689123f88fde3fd95320148906166852214b4053189802a4f4816a24889023548a5a37f8c5e389404345c801207d891e04b887e735892600a83860108002068806a01488ce026890a01f85ae07e409b035816501fccc209186d61c29dc6226405301a838604b819e00a8d4628081e22f883e23f08fc63e0947e07b8dce7c581ca2268176054896e2428cc23948245010c38600a801672b9d0223388a22f787aa01c92ae3f09a5a0f68816163812100bc0064bc80162c0802a004887e01089a60bf9cd624980da242809a00b8002740807e22880e6030890e01488ce2878af60f48906226866e0e380c5014cbde1758051030c0fe030866e24140e711e80e6247848e120890e240809e35d402f0bf809a21f9cd624989a600a801245c802e11e80e6247848e120849e243890223780f259f819623380a621788a1039c47a04d814a06381d203c890210884a612d890e53088dd026c6d61bc814a04d891d00bc1020ae802a004887e45c802e19b867e19d89062488902071890e039879239d8e9a02688dd039c06a409902a55b8f8265c9a5900bc1020ae802a00b8782226902640a956e3e0833e28088ce03996fe247890e01a87e9040c5da04e88cd00bc2ba06885a60728782409902a3f98f823e5833e70489be016803600b806a08d890e02f81861fb891d036d2f2001887e0109cd624982fe00a801245c896e0a1815204281361b58192051891e22689120e6865604080da00082ba169878205f902640a806a3f98f82243845a114833e32c890228088de5d588cd036c0da031410311e848e127890e09f88dd036c9a639d82562ba88ce2988eaa24840c774088a200a80c224385a201c927269640c374088a200a9e1a29b88ce1638d462f789fa496404300192f2) (ReplayFast.packedGroup 6 0x1af9c1609288fa02f894e5f8400b4bc80162c0802a001801221f9172233801e2278a8627c800a00081c20a9807e228804624185ce06b81ea3e192aa51f803206f890e2378042144899a6a98ac228f892101fc9f2203806e24f87de2f78532487904a2759a99011c01e0028a2e4bc80162c0807e23e80462439446029850e12b860a4c04047002800223392f200a80162c0801e22789f23518006004887e0118be201a873e177891e3e184ea51f866237388de39d9396418407f4bc802a0058b02007889e001800a00082a6233801221f9172253805e01f890e0118be2177818a24783f623784ee77e892101fc00605581120028002004805e23392f20058b02007889e27c887e45c860a05a8902010822e12e8486237891e3338081010ce763ae8e8e08788dd002c00645c92f20058b02007889e2a188ce21f8042002890618384e223e82ae2538056249855e427929a01f944602a816a5fa890224780ce121811901fc00645c92f20058b02007889e2a18042002890618384e223e82ae233894e21f8056249855e427929a004890e025806224a8f6e237847a77e40570c29ec1010d2f20058b02007889e2338006004887e45c88a224f8056057904a0c2909e0418925002c52623392f200a80162c0801e22789f23518006004887e45c800a2ca89ce2778b12010890e1728032440910643d956e428931e494853611e865201d88fa0c780a226788d2065892603c868224040772a182ae2538abd010ca864bc80162c0812a71f9446741862202a88fa0a297ea688894e2af891e0ec909222693360738705002c8ce4bc802a007889e27c8d4600191720029c7e03d88fa249894e29081ba8018551002c5264bc802a0058b02007889e2338006004887e45c890e0dd8be2172834200c910244190f64a6956e428925211e800a2489dfa237894a24a855223e9c16249400b54c89f235186861ec800a240892660988dd00cc5ca4bc802a2f889f235181be3738ae62378e8e24898da242401f23392f20058b0200a801245c800604a887e00789ea2708a0227e80022288326082820e01f9d027418042016858e17d890623e890e2268be207398160e387f63f081162389422242816e3b9829204d401f23392f20058b0200a801221f917200780020c9803227789d601f890606e892629988d208f80765ea865202f8922240834e317808641080562288a1a01089ae03288dd021c3264bc802a3518fca42184322f78042228407f0c988ce4bc802a005860e04381b208188a22f78056410807e3bf86b21f283f205080b501fd2f200581b20cb88ce00a892235c80961159a4e240403300780020c992f200a8d460058b02004887e00c89962869d060438042082820e2438906016858e2f883420cc925239d8fb6544953e4c78926248868a14d403300780020c992f200a8d46005801221f917222887fe1f78bde015904240f907e28d8032249811e01d97aa24189221ed890100cca364cd9172004880e0c992f20058b02001812a21f821a29689223bf8032237894205e890a0148912085807e02181ce22685f61cb97f101fc6fa1bf807e22683b624740870049172001812a21f826609b829229f98be23e407f1b586fa76a889900ccefe268991a1a880fa5d8401f4bc802a001801221f9172070803601f89260a3801e228806e1f79a9e08c401f21f803600c92f20058b020078bfe237407f00d92f200a8d46735811e0c68a6623497aa23e890619489020179a9500dd2f206880d900cc01200181c24bc802a21f917200c88a201b81b64128f7e07b81e6173828a0a3808500cc01200181c24bc80162c0802a45c812a21f899600d801e2378442646891e049890200c890e26c8ffe23e890a0a7805e2a3871259081e500ccbe201a85de11f93666ab401f004800607092f20058b0200a91722f48032242801e3a8892201d8926014891201f889a368872e4bc802a0a697f209c858a241858e243837e01a824101fc28e07085b600b81ea504825d014c7220f0402f1b586fa0f08911007c03224292f200a8bd200480060708d4621f801e22685b637391063e081ea04c828e23e9cd6249401f4bc802a35180162c0801245c872e7318da25fc8272247858e243802e00740334bc802a2f4801200181c235180162c091722a38e8a32a8032226805224787261c6829a5fc890e241858e01a95ee5a0405300192f200a8d463a291722a38bd232a80322268e4e058803621f89960058b02004871200b80522488a622ba828a0ca88fa0179611014ccaa3a28bd2310805100dd2f200a8d460058b02001801245c8e763bf8ee63c38922381890a2378c422a38bd232a80322268036247871200b805344b8a463609032243403739d87260ed97f2162858e1e98d8219295ae37f891100cc5b6003402f001844e12584a2049890e26c88f9001c01221f91724bc801600a8b02001802e459819e031890a00c847a01f8002039805222880c22338d4628081e20268036)) (q (ReplayFast.packedGroup 6 0x21a97be247812628888ca23380263518a4a243402f00192f20058b020029166014801245c812a0aa802e3d593363f6803601188ea239895209a88de01280663339db6247403700388a200b8f6a4aa803e2278a1a3d7923a00291664bc80162c0802a0048e7600d88de3af84ca23393e2764965e018890d00dce7600388a200b8f6a4aa803e2278a1a21f89963d7923a00291664bc80162c0802a00180124e580362488eaa3a188ce2429d925ee965e243847a018c89a0188a99011c02e3da90ea00291664bc80162c0802a001917201188fe2a3890a20d88de3318065011c02e3da90ea3d59336001800a45982aa4bc80162c0805200a801245c812a09a804e073905e2268c9a01988de0a596a6011406721f800e228802e3da92aa00f889e265929a409800600291660aa92f20058b02014939600d8922089890231f82f230a8d261e488ce13f8057175890d00fc00600291660aa92f245c8a86007894e024402f001800a45982aa00388a24bc80162c08052004917204a887e00b889e2a1801e2538092424933600f88de4e5963a02c816d014c6e61bb86f622680472478043731890900fc94e2a192f20aa809242793ea00a82965a986ce242891e1b99cc6226402f001800a45982aa00388a24bc80162c0802a004917204a887e2658a1a00b88ce351803e243944674380aa163861617f886e082890622688c2231830e07386e60bc892619b81ba1e0902a4088faa3fd826a14d8a7e2a38b162b8890a1a38ede237403f00b88ce21f800e2288996001800a45982aa4bc80162c0802a004917204a8be201884be175818205b88de23a939600d89223aa803e2408c7e0d9891e1bb80d100dc99629898da3bd81627be402f001800a45982aa00388a24bc80162c0802a004887e45c9d92243806212f8182237807a1178926163861e1818906226866e1b9838e72f400f0029166001800e23e802e0aa803500bd17200388fa2518012019802e22792f200a87de20380162c0800621f8f563d7921608c95e27b9883a23389ea2378bb62f98f02597890e5ae889a766891d003c02e227882e00291664bc80162c0802a001801221f917226980463fe910201088ce35189fa2f78056250800e23792ae3f080762438072175960a6038dce247892239d805101dd2f200a8d4629b8516163827e02e8dcd015d2f200a8bde27e8d4626987de0058b02015890e03f8a6e241858e17087a27d089222378e7662b405727e86024ab8fc22f78072175960a67d87a2603891e39d88de248805313c8c762e2404700b889e45c801220392f200a904a011805223389fa18040530c892f200a87de2879e1a082890e0168be620e4047412956e00b889e0c8800a45992f20058b0200a8006004887e45c8942237800e2338a1e786967e083890e240858e2f980dd003c94223788e623a83224bc802a1f78d462f782321ea805a2438206145858e17f827e226890a3a4800d00dc02e227800a45992f20058b020049172001812a21f894600d404328792f200a9cd60c89e1a249820e2438af6163879a2414037019816e00cc97a03a891d00bd2f200a87de45c8012203800a45980162c080062a182b224f89ee0078092427909241293365bc85321808be658e88ce24386e603b401f001800a45982b24bc887e3b088ce09481aa23e400b4bc802a001801221f9172002802e22887de007800272b862a227803641292ae427810600c89260a282ae01588d208188fa24186be1ad809e3578922240890e2f9877d00dd2f227b893e00a87de0c496f223e8be6035403300b88a24bc800a007800272b889e27b917224f80062a1887e0418abe2498a3e0c28c16248401f4bc802a00b88a21f79172004880e001887e07089fe01b801e227803601088fa73589260a381e63df8f864129dee1ef8b0e2f988de41c890e62c8a5a248401f00b88a2004806e4bc89fe00a87de00191722a180320a9801e2ed841d010c29e2519f92079402f00292f20058b020049172001812a21f93e2010889e3c29cae26580c228580020ca81c223e80462308ae229f81627908d964ca889a379858e184824e00b8d7d011ca164f89e3221b8ba662e80ad010c00a4f892f20058b02001801221f91722a180320009e467a4862a7648a2223e828a084890e253805a010890a014965e01181ce226405339d8f061b484c623740475978df22268b9a1c3931211e84c622e88dd010ca2222040330018ab205691722a1800a4bc80162c0802a004812a21f81c20a9801e00c909642495324cd923209a82620108ef201d89121a68052011890a2378712110891d01dc6fa1c0889a7908909011c6d6014864a2428dfa1c381a62268d8275240431b5892235480422378eae3108e2a387865218e8dfa1928911010cf0611084162478712242403300780060a992f227d91722a1800a0058b0221f8abe497807624e894a23e88de60086a233181de248401f4bc89f6001801221f917228d89d628f8a422488926) (ReplayFast.packedGroup 4 0xa917204a802623f83d6130849e12d890e247890251180a64af832e0d789063579325009c2a2070826a4cc8fa219b867e19d8f2224189222409c12071806a243401f0029166001800e00082a24bc80162c08102014801245c812a2a189f60078229003c0064bc80162c0800a459805200a801245c812a00388a200b88fa740889e2a182b20078026237894a024909e42493ea4cd96a609a891e01381ce05e804222640274bc80162c0800e228802e23e9d02227801e001800a45982b245c8a86014801204a939600d803e00988ea02490924aa933640b826a1e481ce163889a76e88ce1758222243403f21f899e028847a34988d62318c7e065922221b890207f84a6022890d009c03600388a24e592f200a80162c0802e23e9d02227801e001800a45982b221f899e028802624784f23498c3e23588c631d8c7e065886e248890207f8a2228f8d5219e808a2338056445402700d800600291664bc80162c0800e228802e23e9d0222782b245c8a86014801204a887e113812600f890e7bd88d6009403f4bc802a0e1845a3fa8fe23ea923a58e9a5a16385d676e88cd00dc00e22893964bc802a0058b0200b88fa740889e21f899e028800a45980062e78cce))) (q (q (ReplayFast.packedGroup 3 0x4a6803261f4027007889e0029166001800e00082a24bc80162c0810200481c2014917204a887e2679cd62498026237939600b8f723c89336408856e2428cc6519892219f87823b7847a22e402f267833e70489ea016806a21b886a24388c62e79ef5009c87e007889e7358926267800a459800600380020a892f20058b020408012070805245c812a0098e763af8e9a3ac88ce24289224f88d962858a623798ae23598a7e241826a19b8fa63e893363c8901a704878200e8cf63409065009d2f2003800221f801e2279cd624981a2002916600182a20058b0204080120708052) (ReplayFast.packedGroup 2 0x21e8022006917d000c01245c800604a887e4bc801600a8b020029166014800e00081c20a8801e227802e23e802673588a2249880e27f806e06881e63df8f7241293361d887f900bc01e227800a459800600380020a892f20058b020408012070805245c812a21f805e04c824e3df88e6)) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z61:=zl 1 0 [3,5,9,17,33] (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z517:=zu 10 0 [11,14,2] (by decide)
  have Z518:=zu 10 0 [11,14,26] (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z529:=zu 10 0 [14,2,26] (by decide)
  have Z535:=zl 10 0 [11,8,14,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  intro h43 h73 h117 h121
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u66 := (R u73 (R u65 (zu 0 1 [1,8] (by decide)) 65) 73)
  have u67 := (R u73 (R u65 (zu 0 1 [2,8] (by decide)) 65) 73)
  have u9 := (R u73 (m.sepC 8 (by decide)) 73)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u106 := (R u105 (R u73 (zu 40 1 [41,8] (by decide)) 73) 105)
  have u107 := (R u105 (R u73 (zu 40 1 [42,8] (by decide)) 73) 105)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u5 := (R u73 (m.shareC 4 0 8 1 (by decide)) 73)
  have u69 := (R u73 (m.shareC 4 1 8 1 (by decide)) 73)
  have u17 := (R u73 (m.shareC 8 1 16 0 (by decide)) 73)
  have u81 := (R u73 (m.shareC 8 1 16 1 (by decide)) 73)
  have u45 := (R u73 (m.shareC 8 1 44 0 (by decide)) 73)
  have u109 := (R u73 (m.shareC 8 1 44 1 (by decide)) 73)
  have u53 := (R u73 (m.shareC 8 1 52 0 (by decide)) 73)
  have u57 := (R u73 (m.shareC 8 1 56 0 (by decide)) 73)
  have u74 := (R u105 (R u73 (R u65 (zu 8 1 [9,0,40] (by decide)) 65) 73) 105)
  have u75 := (R u105 (R u73 (R u65 (zu 8 1 [10,0,40] (by decide)) 65) 73) 105)
  have u77 := (R u105 (R u73 (R u65 (zu 8 1 [12,0,40] (by decide)) 65) 73) 105)
  have u89 := (R u105 (R u73 (R u65 (zu 8 1 [0,24,40] (by decide)) 65) 73) 105)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk49 := C4Bank424224421x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s38580 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 25 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,(zl 19 1 [18,17,23,27,51] (by decide)),(R (R (R (zl 33 1 [32,37,41,49,1] (by decide)) u66 66) u97 97) u106 106),(zu 51 1 [50,55,19] (by decide))⟩,⟨⟨(R (R Z296 u66 66) u69 69),(zb 59 3 (by decide)),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(zu 23 1 [21,31,7] (by decide)),bk37.2.2.1.1,(zu 55 0 [63,39,23] (by decide))⟩,⟨(zu 11 1 [3,27,43] (by decide)),(zu 27 1 [26,19,59] (by decide)),(zu 43 0 [41,59,11] (by decide)),(zu 60 1 [61,62,28] (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zu 30 0 [28,14,62] (by decide)),(R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u117 117) u121 121),(zu 63 1 [59,55,47] (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1,(zb 35 1 (by decide)),bk1.2.2.1.2.1,bk1.2.2.1.2.1⟩,(zl 21 1 [20,23,17,29,53] (by decide)),(zl 35 0 [34,39,43,51,3] (by decide)),(zu 53 0 [55,49,61] (by decide))⟩,⟨⟨Z346,(R (R (R (m.outerC [1,11,42] (by decide)) u43 43) u66 66) u107 107),Z346,Z346⟩,(R (R (zl 25 1 [24,27,29,17,9] (by decide)) u74 74) u89 89),(zu 39 0 [38,35,55] (by decide)),(zu 57 0 [59,61,25] (by decide))⟩,⟨(R (R (zl 13 1 [12,15,9,29,45] (by decide)) u74 74) u77 77),(zu 28 1 [30,20,60] (by decide)),(zu 45 0 [47,41,13] (by decide)),(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨(zu 17 0 [19,25,49] (by decide)),(zu 30 1 [28,22,14] (by decide)),bk113.1.2.2.2.1,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z155,(zb 41 2 (by decide)),Z155,Z155⟩,(zu 23 0 [22,21,31] (by decide)),(m.sepC 37 (by decide)),(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z396,(R (R (R (m.outerC [1,42,50] (by decide)) u43 43) u66 66) u107 107),Z396,Z396⟩,(R (R (zl 26 1 [27,24,18,10,58] (by decide)) u75 75) u89 89),(zu 39 1 [38,35,55] (by decide)),(m.sepC 58 (by decide))⟩,⟨(R (zl 14 1 [15,10,6,30,46] (by decide)) u75 75),(zu 29 0 [25,21,13] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zu 63 0 [62,61,47] (by decide))⟩,⟨(zu 18 0 [19,22,26] (by decide)),(zl 31 0 [30,29,27,23,15] (by decide)),bk49.2.1.1.2.2,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z258,(zb 50 0 (by decide)),Z258,Z258⟩,(zu 23 0 [19,31,55] (by decide)),bk101.1.1.1.2,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z517,(R (R (R (m.outerC [2,31,42] (by decide)) u43 43) u67 67) u107 107),Z517,Z517⟩,(zu 27 0 [25,31,59] (by decide)),bk41.1.1.2.2.1,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 29 1 [25,21,13] (by decide)),(zl 47 0 [46,45,43,63,15] (by decide)),(zu 63 0 [59,47,31] (by decide))⟩,⟨(R (R (zl 18 1 [19,16,26,2,50] (by decide)) u67 67) u81 81),(zl 31 1 [30,29,23,15,63] (by decide)),(zu 51 0 [50,55,19] (by decide)),(zb 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1,(zb 26 4 (by decide)),bk1.1.1.2.2.1,bk1.1.1.2.2.1⟩,(zl 19 1 [17,23,27,3,51] (by decide)),(zu 34 0 [35,50,2] (by decide)),(zu 51 1 [49,55,59] (by decide))⟩,⟨⟨Z306,(m.conC 1 (by decide)),Z306,Z306⟩,(zu 23 1 [19,31,55] (by decide)),bk101.2.2.2.1,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨(R (R (zl 11 1 [10,9,3,27,43] (by decide)) u74 74) u75 75),(zu 27 1 [25,31,59] (by decide)),(zu 43 0 [35,59,11] (by decide)),(m.sepC 61 (by decide))⟩,⟨(zu 15 1 [13,7,31] (by decide)),(zu 30 0 [22,14,62] (by decide)),bk49.1.2.1.1,(zl 63 1 [62,61,59,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.2.2,(zb 35 5 (by decide)),bk1.2.1.2.2.2,bk1.2.1.2.2.2⟩,(zl 22 0 [23,20,18,30,6] (by decide)),(zu 35 1 [39,43,3] (by decide)),(zu 53 0 [55,61,21] (by decide))⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R (m.outerC [1,21,42] (by decide)) u43 43) u66 66) u107 107),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (zl 25 1 [27,29,17,9,57] (by decide)) u74 74),(zu 39 0 [38,55,7] (by decide)),(zu 57 0 [61,49,41] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.sepC 29 (by decide)),(zu 45 0 [41,37,61] (by decide)),(zu 62 0 [63,58,30] (by decide))⟩,⟨(zu 17 0 [21,1,49] (by decide)),(zu 30 1 [26,14,62] (by decide)),bk113.1.2.2.2.2,(zb 2 5 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 47 0 (by decide)),Z159,Z159⟩,(zu 23 0 [22,19,7] (by decide)),bk37.1.2.2.1,(R (zl 53 1 [52,55,49,61,37] (by decide)) u117 117)⟩,⟨⟨Z404,(R (R (R (m.outerC [1,42,62] (by decide)) u43 43) u66 66) u107 107),Z404,Z404⟩,(zu 27 0 [26,25,31] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zu 58 0 [62,50,26] (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 29 1 [28,31,21] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zu 63 0 [62,59,31] (by decide))⟩,⟨(zu 18 0 [19,26,50] (by decide)),(zl 31 0 [30,27,23,15,63] (by decide)),bk113.2.2.2.1,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Z262,(zb 55 0 (by decide)),Z262,Z262⟩,(zu 23 1 [22,21,31] (by decide)),bk101.1.2.2.2.2,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R (R Z535 u9 9) u43 43),(R (R (R (R (m.outerC [2,41,42] (by decide)) u43 43) u67 67) u106 106) u107 107),(R (R Z535 u9 9) u43 43),(R (R Z535 u9 9) u43 43)⟩,(zu 27 0 [31,19,11] (by decide)),bk41.1.2.2.1.1,(zu 59 1 [58,57,43] (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zl 29 1 [28,25,21,13,61] (by decide)),(zu 47 1 [46,43,63] (by decide)),(zu 63 1 [62,59,55] (by decide))⟩,⟨(zl 19 0 [18,17,23,27,3] (by decide)),(zu 33 0 [35,37,41] (by decide)),(zu 51 0 [49,55,59] (by decide)),(zb 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2,(zb 31 2 (by decide)),bk1.1.2.2.1.2,bk1.1.2.2.1.2⟩,(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R (R (R (zl 34 1 [35,32,38,42,2] (by decide)) u67 67) u97 97) u107 107),(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨Z310,(zb 61 3 (by decide)),Z310,Z310⟩,(zu 24 0 [25,26,28] (by decide)),bk101.2.1.2.1,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨(zu 13 0 [15,29,45] (by decide)),(zu 27 1 [31,19,11] (by decide)),(zu 43 1 [35,59,11] (by decide)),(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zu 30 1 [31,28,62] (by decide)),bk49.1.2.2.1,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 37 3 (by decide)),Z147,Z147⟩,(zu 22 1 [20,6,54] (by decide)),(zl 35 1 [34,33,39,51,3] (by decide)),(zu 53 0 [49,37,21] (by decide))⟩,⟨⟨Z375,(R (R (R (m.outerC [1,28,42] (by decide)) u43 43) u66 66) u107 107),Z375,Z375⟩,(zl 26 0 [27,24,30,18,58] (by decide)),(zu 39 0 [37,47,55] (by decide)),(zu 57 1 [59,61,49] (by decide))⟩,⟨(zl 14 0 [15,12,10,6,46] (by decide)),(zu 29 0 [28,25,61] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zu 62 1 [60,58,30] (by decide))⟩,⟨(zu 17 1 [19,21,49] (by decide)),(zl 30 1 [31,28,26,14,62] (by decide)),bk49.2.2.2.2.2,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨Z185,(zb 47 4 (by decide)),Z185,Z185⟩,(zu 23 0 [22,7,55] (by decide)),bk37.1.2.2.2.1,(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨Z472,(R (m.outerC [2,13,50] (by decide)) u67 67),Z472,Z472⟩,(zu 27 0 [26,31,19] (by decide)),(zu 39 1 [37,47,55] (by decide)),(zu 58 1 [62,50,26] (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 29 1 [28,21,13] (by decide)),(R (R (zl 46 1 [47,44,42,38,62] (by decide)) u107 107) u109 109),(zu 63 0 [61,59,55] (by decide))⟩,⟨(zu 18 0 [22,2,50] (by decide)),(zu 31 1 [29,27,23] (by decide)),bk113.2.1.2.1,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z266,(m.conC 9 (by decide)),Z266,Z266⟩,(zu 23 1 [22,19,7] (by decide)),bk37.2.2.1.2.2,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z586,(R (R (R (m.outerC [2,42,55] (by decide)) u43 43) u67 67) u107 107),Z586,Z586⟩,(zu 27 1 [26,25,31] (by decide)),bk41.1.2.2.2.1,(zu 59 1 [63,43,27] (by decide))⟩,⟨(zu 15 1 [14,13,7] (by decide)),(zu 30 0 [31,26,22] (by decide)),(zl 47 1 [46,45,43,39,63] (by decide)),(zu 63 1 [62,55,31] (by decide))⟩,⟨(zl 19 0 [18,23,27,3,51] (by decide)),(zu 33 0 [35,41,1] (by decide)),(zu 51 0 [49,59,19] (by decide)),(zb 22 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.2.1.1,(m.conC 11 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,(zl 21 0 [23,17,29,5,53] (by decide)),(zl 35 0 [34,33,39,43,51] (by decide)),(zu 51 1 [55,35,19] (by decide))⟩,⟨⟨Z320,(m.conC 6 (by decide)),Z320,Z320⟩,(zl 25 0 [24,27,29,9,57] (by decide)),bk101.2.2.1.2.1,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨(zl 13 0 [12,15,9,29,45] (by decide)),(zl 27 1 [26,25,31,19,59] (by decide)),(R (R (zl 43 1 [42,41,35,59,11] (by decide)) u106 106) u107 107),(zu 61 1 [60,53,29] (by decide))⟩,⟨(zu 17 0 [19,21,25] (by decide)),(zu 30 1 [31,22,14] (by decide)),bk113.1.1.2.2.2,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 38 3 (by decide)),Z151,Z151⟩,(zl 22 1 [23,18,30,6,54] (by decide)),bk37.1.1.1.1,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨Z379,(R (R (R (m.outerC [1,38,42] (by decide)) u43 43) u66 66) u107 107),Z379,Z379⟩,(zu 26 1 [30,18,58] (by decide)),(zu 39 0 [35,47,7] (by decide)),(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u106 106) u121 121)⟩,⟨(zu 14 1 [15,30,46] (by decide)),(zu 29 0 [31,25,61] (by decide)),(R (R (zl 45 1 [44,47,41,37,61] (by decide)) u106 106) u109 109),(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨(R (R (zl 17 1 [16,19,21,1,49] (by decide)) u66 66) u81 81),(zu 31 0 [30,23,63] (by decide)),bk49.2.1.2.2.1,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(zb 49 1 (by decide)),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(zu 23 0 [21,31,7] (by decide)),bk101.1.1.2.2.2,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z476,(R (R (R (m.outerC [2,22,42] (by decide)) u43 43) u67 67) u107 107),Z476,Z476⟩,(zu 27 0 [26,19,59] (by decide)),(zu 39 1 [35,47,7] (by decide)),(R (R (zl 58 1 [56,62,50,42,26] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zu 29 1 [31,25,61] (by decide)),(m.sepC 47 (by decide)),(zu 63 0 [61,55,31] (by decide))⟩,⟨(zu 18 1 [19,26,50] (by decide)),(zu 31 1 [27,23,15] (by decide)),(zl 50 1 [51,54,58,34,18] (by decide)),(zb 19 0 (by decide))⟩⟩,⟨⟨⟨Z289,(zb 59 0 (by decide)),Z289,Z289⟩,(zu 23 1 [22,7,55] (by decide)),bk37.2.1.1.2,(m.sepC 55 (by decide))⟩,⟨(zl 11 0 [10,15,3,27,43] (by decide)),(zu 27 1 [26,31,19] (by decide)),(zu 43 0 [41,47,59] (by decide)),(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zu 30 0 [31,22,62] (by decide)),(zl 47 1 [45,43,39,63,15] (by decide)),(zu 63 1 [61,59,31] (by decide))⟩,⟨(zu 19 1 [17,23,3] (by decide)),(zu 33 0 [41,49,1] (by decide)),(zu 51 0 [55,35,19] (by decide)),(zb 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2,(zb 26 0 (by decide)),bk1.1.1.2.2.2,bk1.1.1.2.2.2⟩,(zl 19 1 [18,17,23,3,51] (by decide)),(m.sepC 34 (by decide)),(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨(R (R Z298 u66 66) u69 69),(zb 59 4 (by decide)),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(zu 23 1 [21,31,55] (by decide)),bk37.2.2.1.2.1,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨(R (R (zl 11 1 [10,9,15,3,27] (by decide)) u74 74) u75 75),(zu 27 1 [26,11,59] (by decide)),(zu 43 0 [47,35,59] (by decide)),(R (R (R (zl 60 1 [61,62,56,52,44] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zu 30 0 [26,22,14] (by decide)),(m.sepC 49 (by decide)),(zu 63 1 [59,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2,(zb 35 2 (by decide)),bk1.2.2.1.2.2,bk1.2.2.1.2.2⟩,(zl 21 1 [20,23,17,5,53] (by decide)),(zl 35 0 [33,39,43,51,3] (by decide)),(zu 53 0 [55,49,37] (by decide))⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R (m.outerC [1,13,42] (by decide)) u43 43) u66 66) u107 107),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R (zl 25 1 [24,27,29,9,57] (by decide)) u74 74) u89 89),(zu 39 0 [38,35,7] (by decide)),(zu 57 0 [59,49,41] (by decide))⟩,⟨(R (zl 13 1 [12,15,5,29,45] (by decide)) u77 77),(R (R (zl 28 1 [29,30,24,20,12] (by decide)) u77 77) u89 89),(zu 45 0 [47,37,61] (by decide)),(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨(zu 17 0 [19,1,49] (by decide)),(zu 30 1 [28,14,62] (by decide)),bk113.1.2.2.1,(zb 2 2 (by decide))⟩⟩,⟨⟨⟨Z156,(zb 41 3 (by decide)),Z156,Z156⟩,(zu 23 0 [22,21,7] (by decide)),bk37.1.1.2.2.2,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z400,(R (R (R (m.outerC [1,42,55] (by decide)) u43 43) u66 66) u107 107),Z400,Z400⟩,(R (zl 26 1 [27,30,18,10,58] (by decide)) u75 75),(zu 39 1 [38,35,7] (by decide)),(zu 58 0 [59,62,50] (by decide))⟩,⟨(R (R (zl 14 1 [12,10,6,30,46] (by decide)) u75 75) u77 77),(zu 29 0 [25,21,61] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zu 63 0 [62,61,31] (by decide))⟩,⟨(zu 18 0 [19,22,2] (by decide)),(zl 31 0 [30,29,27,23,63] (by decide)),(zl 50 0 [51,54,58,34,18] (by decide)),(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z259,(zb 50 3 (by decide)),Z259,Z259⟩,(zu 23 0 [19,7,55] (by decide)),bk101.1.1.2.1,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z518,(R (R (R (m.outerC [2,35,42] (by decide)) u43 43) u67 67) u107 107),Z518,Z518⟩,(zu 27 0 [25,19,11] (by decide)),bk41.1.2.1.1,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 29 1 [25,21,61] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zu 63 0 [55,47,31] (by decide))⟩,⟨(R (R (zl 18 1 [16,22,26,2,50] (by decide)) u67 67) u81 81),(zl 31 1 [30,27,23,15,63] (by decide)),(zu 51 0 [50,59,35] (by decide)),(zb 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.1,(zb 26 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,(zu 20 0 [21,22,28] (by decide)),(zu 34 0 [38,50,2] (by decide)),(zu 51 1 [49,55,35] (by decide))⟩,⟨⟨Z307,(zb 61 1 (by decide)),Z307,Z307⟩,(zu 23 1 [19,7,55] (by decide)),bk101.2.2.2.2.1,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨(zu 12 0 [13,14,28] (by decide)),(zu 27 1 [25,19,11] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zu 61 0 [60,53,29] (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 30 1 [31,28,26] (by decide)),bk49.1.1.2.2.2,(zb 1 1 (by decide))⟩⟩,⟨⟨⟨Z113,(zb 36 2 (by decide)),Z113,Z113⟩,(zl 22 0 [23,20,18,6,54] (by decide)),(zu 35 1 [43,51,3] (by decide)),(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨Z353,(R (R (R (m.outerC [1,22,42] (by decide)) u43 43) u66 66) u107 107),Z353,Z353⟩,(m.sepC 26 (by decide)),(zu 39 0 [37,35,47] (by decide)),(zu 57 0 [61,49,25] (by decide))⟩,⟨(zu 14 0 [15,10,46] (by decide)),(zu 29 0 [28,31,13] (by decide)),(zu 45 0 [41,37,13] (by decide)),(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨(zu 17 0 [25,1,49] (by decide)),(zu 30 1 [22,14,62] (by decide)),bk113.1.1.1.2,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 47 1 (by decide)),Z160,Z160⟩,(zu 23 0 [22,19,55] (by decide)),bk37.1.1.1.2,(R (zl 53 1 [52,49,61,37,21] (by decide)) u117 117)⟩,⟨⟨Z405,(R (R (R (m.outerC [2,7,42] (by decide)) u43 43) u67 67) u107 107),Z405,Z405⟩,(zu 27 0 [26,25,19] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zu 58 1 [59,62,50] (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 29 1 [28,31,13] (by decide)),(zu 46 1 [47,38,14] (by decide)),(zu 63 0 [62,55,47] (by decide))⟩,⟨(zu 18 0 [19,2,50] (by decide)),(zl 31 0 [29,27,23,15,63] (by decide)),bk113.2.2.1.2.2,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Z263,(zb 55 1 (by decide)),Z263,Z263⟩,(zu 23 1 [22,21,7] (by decide)),bk101.2.1.1.1,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z565,(R (R (R (m.outerC [2,42,47] (by decide)) u43 43) u67 67) u107 107),Z565,Z565⟩,(zu 27 0 [31,19,59] (by decide)),bk41.1.2.2.1.2,(zu 59 1 [58,43,27] (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(m.sepC 30 (by decide)),(zu 47 1 [46,63,15] (by decide)),(zu 63 1 [62,59,47] (by decide))⟩,⟨(zl 19 0 [18,17,23,27,51] (by decide)),(zu 33 0 [35,37,49] (by decide)),(zu 51 0 [49,55,35] (by decide)),(zb 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.1.2.2,(zb 31 3 (by decide)),bk1.1.1.1.2.2,bk1.1.1.1.2.2⟩,(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(R (R (R (zl 34 1 [35,32,42,50,2] (by decide)) u67 67) u97 97) u107 107),(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨Z317,(zb 61 4 (by decide)),Z317,Z317⟩,(m.sepC 25 (by decide)),bk101.2.1.2.2.1,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨(zu 13 0 [5,29,45] (by decide)),(zu 27 1 [31,19,59] (by decide)),(R (R (zl 43 1 [42,41,47,35,59] (by decide)) u106 106) u107 107),(zl 61 0 [60,57,53,45,29] (by decide))⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zu 30 1 [31,26,22] (by decide)),bk49.2.1.1.1,(zb 1 3 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 37 4 (by decide)),Z148,Z148⟩,(zu 22 1 [30,6,54] (by decide)),(zl 35 1 [34,33,43,51,3] (by decide)),(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z376,(R (R (R (m.outerC [1,31,42] (by decide)) u43 43) u66 66) u107 107),Z376,Z376⟩,(zl 26 0 [27,24,18,10,58] (by decide)),(zu 39 0 [37,47,7] (by decide)),(zu 57 1 [59,61,25] (by decide))⟩,⟨(zl 14 0 [15,12,10,30,46] (by decide)),(zu 29 0 [28,13,61] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨(zu 17 1 [19,25,49] (by decide)),(zl 30 1 [28,26,22,14,62] (by decide)),bk49.2.2.2.1,(zb 7 4 (by decide))⟩⟩,⟨⟨⟨Z186,(m.conC 10 (by decide)),Z186,Z186⟩,(zu 23 0 [21,19,31] (by decide)),bk37.1.2.2.2.2,(zu 54 0 [55,50,22] (by decide))⟩,⟨⟨Z473,(R (R (R (m.outerC [2,14,42] (by decide)) u43 43) u67 67) u107 107),Z473,Z473⟩,(zu 27 0 [26,31,11] (by decide)),(zu 39 1 [37,47,7] (by decide)),(R (R (zl 58 1 [59,56,62,50,42] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 0 [14,11,47] (by decide)),(zu 29 1 [28,13,61] (by decide)),(R (R (zl 46 1 [47,44,42,38,14] (by decide)) u107 107) u109 109),(zu 63 0 [61,59,47] (by decide))⟩,⟨(zu 18 0 [26,2,50] (by decide)),(zu 31 1 [29,27,63] (by decide)),bk113.2.2.1.2.1,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z267,(zb 55 4 (by decide)),Z267,Z267⟩,(zu 23 1 [22,19,55] (by decide)),bk37.2.2.2.1,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z587,(R (R (R (m.outerC [2,42,59] (by decide)) u43 43) u67 67) u107 107),Z587,Z587⟩,(zu 27 1 [26,25,19] (by decide)),(zl 41 0 [43,45,33,57,9] (by decide)),(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zl 47 1 [46,45,43,63,15] (by decide)),(zu 63 1 [62,47,31] (by decide))⟩,⟨(zl 19 0 [17,23,27,3,51] (by decide)),(zu 33 0 [37,41,49] (by decide)),(zu 51 0 [49,35,19] (by decide)),(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.2.1.2,(zb 34 1 (by decide)),bk1.2.2.2.1.2,bk1.2.2.2.1.2⟩,(zu 21 1 [20,5,53] (by decide)),(zl 35 0 [34,33,39,43,3] (by decide)),(zl 51 1 [50,55,59,35,19] (by decide))⟩,⟨⟨Z334,(zb 62 5 (by decide)),Z334,Z334⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(m.sepC 57 (by decide))⟩,⟨(zl 13 0 [15,9,5,29,45] (by decide)),(zl 27 1 [26,25,19,11,59] (by decide)),(m.sepC 45 (by decide)),(zu 61 1 [63,57,45] (by decide))⟩,⟨(zu 17 0 [19,21,1] (by decide)),(zu 30 1 [31,22,62] (by decide)),bk113.1.2.1.1,(zb 1 5 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 38 4 (by decide)),Z152,Z152⟩,(zl 22 1 [20,18,30,6,54] (by decide)),(R (R (R u37 (R (R (zl 36 0 [37,38,32,44,52,4] (by decide)) u5 5) u33 33) 37) u45 45) u53 53),(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨Z385,(R (R (R (R (m.outerC [1,41,42] (by decide)) u43 43) u66 66) u106 106) u107 107),Z385,Z385⟩,(R (R (zl 26 1 [27,24,30,18,10] (by decide)) u75 75) u89 89),(zu 39 0 [35,55,7] (by decide)),(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u106 106) u121 121)⟩,⟨(R (R (zl 14 1 [15,12,10,6,30] (by decide)) u75 75) u77 77),(zu 29 0 [31,21,13] (by decide)),(R (R (zl 45 1 [44,47,41,37,13] (by decide)) u106 106) u109 109),(m.sepC 63 (by decide))⟩,⟨(R (R (zl 17 1 [16,19,25,1,49] (by decide)) u66 66) u81 81),(zu 31 0 [29,27,23] (by decide)),bk49.2.1.2.1,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(zb 49 3 (by decide)),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(zu 23 0 [21,31,55] (by decide)),bk101.1.2.1.1,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z477,(R (R (R (m.outerC [2,25,42] (by decide)) u43 43) u67 67) u107 107),Z477,Z477⟩,(zu 27 0 [26,11,59] (by decide)),(zu 39 1 [35,55,7] (by decide)),(m.sepC 59 (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 29 1 [31,21,13] (by decide)),(zu 47 0 [46,63,15] (by decide)),(zu 63 0 [61,47,31] (by decide))⟩,⟨(zu 18 1 [22,26,50] (by decide)),(zu 31 1 [27,15,63] (by decide)),(m.sepC 51 (by decide)),(zb 19 1 (by decide))⟩⟩,⟨⟨⟨Z293,(zb 59 1 (by decide)),Z293,Z293⟩,(zu 23 1 [21,19,31] (by decide)),bk37.2.1.2.1,(zu 55 0 [54,63,23] (by decide))⟩,⟨(zl 11 0 [9,15,3,27,43] (by decide)),(zu 27 1 [26,31,11] (by decide)),(zu 43 0 [41,47,11] (by decide)),(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zu 30 0 [31,14,62] (by decide)),bk49.1.1.1.1,(zu 63 1 [61,55,47] (by decide))⟩,⟨(zu 19 1 [17,27,3] (by decide)),(zu 33 1 [35,37,49] (by decide)),(zu 51 0 [59,35,19] (by decide)),(zb 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1,(zb 26 2 (by decide)),bk1.1.2.1.1,bk1.1.2.1.1⟩,(zl 19 1 [18,17,27,3,51] (by decide)),(zu 34 0 [35,38,50] (by decide)),(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨Z300,(zb 59 5 (by decide)),Z300,Z300⟩,(zu 23 1 [21,7,55] (by decide)),(zl 38 0 [39,34,46,54,6] (by decide)),(zl 55 0 [54,53,51,63,23] (by decide))⟩,⟨(R (R (zl 11 1 [10,9,15,3,43] (by decide)) u74 74) u75 75),(zu 27 1 [25,31,19] (by decide)),(zu 43 0 [47,35,11] (by decide)),(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zu 30 0 [26,22,62] (by decide)),bk49.1.2.1.2.1,(zu 63 1 [59,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1,(zb 35 3 (by decide)),bk1.2.1.2.1,bk1.2.1.2.1⟩,(zl 21 1 [23,17,29,5,53] (by decide)),(zu 35 1 [34,43,3] (by decide)),(zu 53 0 [55,49,21] (by decide))⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R (m.outerC [1,14,42] (by decide)) u43 43) u66 66) u107 107),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R (zl 25 1 [24,27,17,9,57] (by decide)) u74 74) u89 89),(zu 39 0 [38,47,55] (by decide)),(zu 57 0 [59,49,25] (by decide))⟩,⟨(R (R (zl 13 1 [12,9,5,29,45] (by decide)) u74 74) u77 77),(R (R (zl 28 1 [29,30,24,12,60] (by decide)) u77 77) u89 89),(zu 45 0 [47,37,13] (by decide)),(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨(zu 17 0 [21,25,1] (by decide)),(zu 30 1 [26,22,14] (by decide)),bk113.1.2.1.2,(zb 2 3 (by decide))⟩⟩,⟨⟨⟨Z157,(zb 41 4 (by decide)),Z157,Z157⟩,(zu 23 0 [22,21,55] (by decide)),bk37.1.2.1.1,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z402,(R (R (R (m.outerC [1,42,59] (by decide)) u43 43) u66 66) u107 107),Z402,Z402⟩,(R (R (zl 26 1 [24,30,18,10,58] (by decide)) u75 75) u89 89),(zu 39 1 [38,47,55] (by decide)),(zu 58 0 [59,62,26] (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 29 0 [25,13,61] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zu 63 0 [62,59,55] (by decide))⟩,⟨(zu 18 0 [19,22,50] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),bk113.2.2.2.2.1,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z260,(zb 50 4 (by decide)),Z260,Z260⟩,(zu 23 0 [31,7,55] (by decide)),bk101.1.1.2.2.1,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z520,(R (R (R (m.outerC [2,37,42] (by decide)) u43 43) u67 67) u107 107),Z520,Z520⟩,(zu 27 0 [25,19,59] (by decide)),bk41.1.2.1.2.1,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 29 1 [25,13,61] (by decide)),(zl 47 0 [46,43,39,63,15] (by decide)),(zu 63 1 [62,61,55] (by decide))⟩,⟨(m.sepC 19 (by decide)),(zl 31 1 [29,27,23,15,63] (by decide)),(zu 51 0 [50,59,19] (by decide)),(zb 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1,(zb 31 0 (by decide)),bk1.1.2.1.2.1,bk1.1.2.1.2.1⟩,(zu 20 1 [21,22,28] (by decide)),(R (R (zl 34 0 [32,38,42,50,2] (by decide)) u33 33) u43 43),(zu 51 1 [49,55,19] (by decide))⟩,⟨⟨Z308,(m.conC 7 (by decide)),Z308,Z308⟩,(zu 23 1 [31,7,55] (by decide)),bk101.2.2.2.2.2,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨(m.sepC 13 (by decide)),(zu 27 1 [25,19,59] (by decide)),(zu 43 1 [47,35,11] (by decide)),(zu 61 0 [63,53,45] (by decide))⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 30 1 [31,28,22] (by decide)),bk49.1.2.2.2.2,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 37 1 (by decide)),Z141,Z141⟩,(zl 22 0 [23,18,30,6,54] (by decide)),(zl 35 1 [34,33,39,43,51] (by decide)),(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨Z367,(R (R (R (m.outerC [1,25,42] (by decide)) u43 43) u66 66) u107 107),Z367,Z367⟩,(zu 26 0 [24,30,10] (by decide)),(zu 39 0 [37,35,55] (by decide)),(zu 57 0 [61,41,25] (by decide))⟩,⟨(zu 14 0 [15,6,46] (by decide)),(zu 29 0 [28,31,61] (by decide)),(zu 45 0 [41,61,13] (by decide)),(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨(R (zl 17 0 [16,21,25,1,49] (by decide)) u17 17),(zl 30 1 [31,28,26,22,14] (by decide)),(zl 49 1 [51,53,57,33,17] (by decide)),(zb 7 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 47 2 (by decide)),Z161,Z161⟩,(zu 23 0 [22,31,7] (by decide)),bk37.1.1.2.1,(m.sepC 54 (by decide))⟩,⟨⟨Z470,(R (R (R (m.outerC [2,11,42] (by decide)) u43 43) u67 67) u107 107),Z470,Z470⟩,(zu 27 0 [26,25,11] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zu 58 1 [59,62,26] (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 29 1 [28,31,61] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zu 63 0 [62,55,31] (by decide))⟩,⟨(zu 18 0 [22,26,2] (by decide)),(zu 31 1 [30,29,63] (by decide)),bk113.2.1.2.2.2,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z264,(zb 55 2 (by decide)),Z264,Z264⟩,(zu 23 1 [22,21,55] (by decide)),(zl 37 1 [39,33,45,53,5] (by decide)),(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z571,(R (R (R (m.outerC [2,42,49] (by decide)) u43 43) u67 67) u107 107),Z571,Z571⟩,(zu 27 0 [31,11,59] (by decide)),bk41.1.1.1.2.2,(zu 59 1 [57,63,43] (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 30 0 [31,28,26] (by decide)),(zu 47 1 [45,43,63] (by decide)),(zu 63 1 [62,59,31] (by decide))⟩,⟨(zl 19 0 [18,17,23,3,51] (by decide)),(zu 33 0 [35,37,1] (by decide)),(zu 51 0 [49,55,19] (by decide)),(zb 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z61,(zb 31 4 (by decide)),Z61,Z61⟩,(zu 21 0 [23,5,53] (by decide)),(R (R (R (zl 34 1 [32,38,42,50,2] (by decide)) u67 67) u97 97) u107 107),(zu 51 1 [55,59,35] (by decide))⟩,⟨⟨Z318,(zb 61 5 (by decide)),Z318,Z318⟩,(zu 25 0 [29,17,57] (by decide)),bk101.2.1.2.2.2,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨(zl 13 0 [12,15,9,5,29] (by decide)),(zu 27 1 [31,11,59] (by decide)),(R (R (zl 43 1 [42,41,47,35,11] (by decide)) u106 106) u107 107),(zl 61 0 [63,57,53,45,29] (by decide))⟩,⟨(zu 15 1 [7,31,47] (by decide)),(zu 30 1 [31,26,14] (by decide)),bk49.1.1.2.2.1,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z149,(zb 37 5 (by decide)),Z149,Z149⟩,(zl 22 1 [23,20,18,6,54] (by decide)),(zl 35 1 [34,39,43,51,3] (by decide)),(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨Z377,(R (R (R (m.outerC [1,35,42] (by decide)) u43 43) u66 66) u107 107),Z377,Z377⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(zu 39 0 [37,55,7] (by decide)),(zu 57 1 [59,49,25] (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zl 62 1 [63,60,58,54,30] (by decide))⟩,⟨(zu 17 1 [21,25,49] (by decide)),(m.sepC 31 (by decide)),bk49.2.2.1.2.2,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨Z187,(zb 47 5 (by decide)),Z187,Z187⟩,(zu 23 0 [21,19,7] (by decide)),bk37.2.1.1.1,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z474,(R (R (R (m.outerC [2,19,42] (by decide)) u43 43) u67 67) u107 107),Z474,Z474⟩,(zu 27 0 [26,31,59] (by decide)),(zu 39 1 [37,55,7] (by decide)),(R (R (zl 58 1 [59,56,62,42,26] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 29 1 [31,25,21] (by decide)),(R (R (zl 46 1 [47,44,42,62,14] (by decide)) u107 107) u109 109),(zu 63 0 [61,59,31] (by decide))⟩,⟨(zu 18 1 [19,22,26] (by decide)),(zu 31 1 [29,23,15] (by decide)),bk113.2.2.1.1,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z287,(zb 55 5 (by decide)),Z287,Z287⟩,(zu 23 1 [22,31,7] (by decide)),bk37.2.2.2.2.1,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z588,(R (R (R (m.outerC [2,42,61] (by decide)) u43 43) u67 67) u107 107),Z588,Z588⟩,(zu 27 1 [26,25,11] (by decide)),(m.sepC 43 (by decide)),(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(zu 30 0 [31,26,62] (by decide)),(zl 47 1 [46,45,39,63,15] (by decide)),(zu 63 1 [61,59,55] (by decide))⟩,⟨(zu 19 1 [18,23,3] (by decide)),(zu 33 0 [37,41,1] (by decide)),(zu 51 0 [55,59,35] (by decide)),(zb 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.2.2.1,(zb 34 2 (by decide)),bk1.2.2.2.2.1,bk1.2.2.2.2.1⟩,(zu 21 1 [23,17,5] (by decide)),(zl 35 0 [34,33,39,51,3] (by decide)),(zl 51 1 [49,55,59,35,19] (by decide))⟩,⟨⟨Z335,(R (R (R (R (m.outerC [1,2,42] (by decide)) u43 43) u66 66) u67 67) u107 107),Z335,Z335⟩,(zu 25 1 [27,17,57] (by decide)),(m.sepC 39 (by decide)),(zu 57 0 [59,61,49] (by decide))⟩,⟨(R (R (zl 13 1 [12,15,9,5,29] (by decide)) u74 74) u77 77),(zu 28 0 [29,30,12] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zu 61 1 [57,53,45] (by decide))⟩,⟨(zu 17 0 [19,21,49] (by decide)),(zu 30 1 [31,14,62] (by decide)),bk113.1.1.2.2.1,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z153,(zb 38 5 (by decide)),Z153,Z153⟩,(m.sepC 23 (by decide)),bk101.1.1.1.1,(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨Z387,(R (R (R (m.outerC [1,42,47] (by decide)) u43 43) u66 66) u107 107),Z387,Z387⟩,(R (zl 26 1 [27,24,30,18,58] (by decide)) u89 89),(zu 39 0 [47,55,7] (by decide)),(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u106 106) u121 121)⟩,⟨(R (R (zl 14 1 [15,12,10,6,46] (by decide)) u75 75) u77 77),(zu 29 0 [31,21,61] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u106 106) u109 109),(zu 63 0 [62,61,59] (by decide))⟩,⟨(R (R (zl 17 1 [16,21,25,1,49] (by decide)) u66 66) u81 81),(zu 31 0 [29,23,63] (by decide)),bk49.2.2.1.2.1,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(zb 49 4 (by decide)),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(zu 23 0 [21,7,55] (by decide)),bk101.1.2.1.2,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z478,(R (R (R (m.outerC [2,26,42] (by decide)) u43 43) u67 67) u107 107),Z478,Z478⟩,(zu 27 0 [25,31,19] (by decide)),(zu 39 1 [47,55,7] (by decide)),(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 29 1 [31,21,61] (by decide)),(zl 47 0 [46,45,43,39,63] (by decide)),(zu 63 0 [59,55,47] (by decide))⟩,⟨(R (R (zl 18 1 [19,16,22,26,2] (by decide)) u67 67) u81 81),(zl 31 1 [30,29,27,23,63] (by decide)),(zu 51 0 [50,55,59] (by decide)),(zb 19 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(zb 59 2 (by decide)),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(zu 23 1 [21,19,7] (by decide)),bk37.2.1.2.2.1,(zu 55 0 [53,63,23] (by decide))⟩,⟨(zu 11 1 [15,3,43] (by decide)),(zu 27 1 [26,31,59] (by decide)),(zu 43 0 [41,35,59] (by decide)),(m.sepC 60 (by decide))⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zu 30 0 [28,26,14] (by decide)),(R (R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u53 53) u57 57),(zu 63 1 [61,55,31] (by decide))⟩,⟨(zu 19 1 [23,27,3] (by decide)),(R (R (R (zl 33 1 [32,35,37,41,1] (by decide)) u66 66) u97 97) u106 106),(zu 51 1 [50,55,59] (by decide)),(zb 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1,(zb 26 3 (by decide)),bk1.1.1.2.1,bk1.1.1.2.1⟩,(zl 19 1 [18,23,27,3,51] (by decide)),(zu 34 0 [35,38,2] (by decide)),(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Z305,(m.conC 0 (by decide)),Z305,Z305⟩,(zu 23 1 [19,31,7] (by decide)),bk101.2.2.1.2.2,(zl 55 0 [54,53,51,39,23] (by decide))⟩,⟨(R (R (zl 11 1 [10,9,15,27,43] (by decide)) u74 74) u75 75),(zu 27 1 [25,31,11] (by decide)),(zu 43 0 [47,59,11] (by decide)),(R (R (R (zl 60 1 [62,56,52,44,28] (by decide)) u109 109) u117 117) u121 121)⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zu 30 0 [26,14,62] (by decide)),bk49.1.2.1.2.2,(zu 63 1 [55,47,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.2.1,(zb 35 4 (by decide)),bk1.2.1.2.2.1,bk1.2.1.2.2.1⟩,(m.sepC 22 (by decide)),(zu 35 1 [33,43,3] (by decide)),(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R (m.outerC [1,19,42] (by decide)) u43 43) u66 66) u107 107),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R (zl 25 1 [24,29,17,9,57] (by decide)) u74 74) u89 89),(zu 39 0 [38,47,7] (by decide)),(zu 57 0 [59,41,25] (by decide))⟩,⟨(R (zl 13 1 [15,9,5,29,45] (by decide)) u74 74),(R (R (zl 28 1 [30,24,20,12,60] (by decide)) u77 77) u89 89),(zu 45 0 [47,61,13] (by decide)),(m.sepC 62 (by decide))⟩,⟨(zu 17 0 [21,25,49] (by decide)),(zu 30 1 [26,22,62] (by decide)),bk113.2.1.1.1,(zb 2 4 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 41 5 (by decide)),Z158,Z158⟩,(zu 23 0 [22,19,31] (by decide)),bk37.1.2.1.2,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨Z403,(R (R (R (m.outerC [1,42,61] (by decide)) u43 43) u66 66) u107 107),Z403,Z403⟩,(m.sepC 27 (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 58 0 [59,50,26] (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 29 1 [28,31,25] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zu 63 0 [62,59,47] (by decide))⟩,⟨(zu 18 0 [19,26,2] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),bk113.2.2.2.2.2,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨Z261,(zb 50 5 (by decide)),Z261,Z261⟩,(zu 23 1 [22,21,19] (by decide)),bk101.1.2.2.2.1,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z529,(R (R (R (m.outerC [2,38,42] (by decide)) u43 43) u67 67) u107 107),Z529,Z529⟩,(zu 27 0 [25,11,59] (by decide)),bk41.1.2.1.2.2,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 29 1 [21,13,61] (by decide)),(zl 47 0 [45,43,39,63,15] (by decide)),(zu 63 1 [62,61,31] (by decide))⟩,⟨(zu 19 0 [17,23,27] (by decide)),(m.sepC 33 (by decide)),(zu 51 0 [50,35,19] (by decide)),(zb 21 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2,(zb 31 1 (by decide)),bk1.1.2.1.2.2,bk1.1.2.1.2.2⟩,(R (R (R (zl 20 1 [21,22,16,4,52] (by decide)) u69 69) u81 81) u117 117),(zu 34 1 [35,38,50] (by decide)),(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z309,(zb 61 2 (by decide)),Z309,Z309⟩,(zl 23 1 [22,21,19,31,7] (by decide)),bk101.2.1.1.2,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨(zu 13 0 [15,5,45] (by decide)),(zu 27 1 [25,11,59] (by decide)),(zu 43 1 [47,59,11] (by decide)),(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zu 30 1 [31,28,14] (by decide)),bk49.1.2.2.2.1,(zb 1 2 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 37 2 (by decide)),Z146,Z146⟩,(zu 22 1 [20,18,30] (by decide)),(zl 35 1 [34,33,39,43,3] (by decide)),(zu 53 0 [49,61,21] (by decide))⟩,⟨⟨Z374,(R (R (R (m.outerC [1,26,42] (by decide)) u43 43) u66 66) u107 107),Z374,Z374⟩,(zl 26 0 [27,24,30,18,10] (by decide)),(zu 39 0 [37,35,7] (by decide)),(zu 57 0 [49,41,25] (by decide))⟩,⟨(zl 14 0 [15,12,10,6,30] (by decide)),(zu 29 0 [28,25,13] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zu 62 1 [63,46,30] (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(zl 30 1 [31,28,26,22,62] (by decide)),bk49.2.2.2.2.1,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨Z184,(zb 47 3 (by decide)),Z184,Z184⟩,(zu 23 0 [22,31,55] (by decide)),bk37.1.1.2.2.1,(zu 54 0 [55,50,62] (by decide))⟩,⟨⟨Z471,(R (R (R (m.outerC [2,13,42] (by decide)) u43 43) u67 67) u107 107),Z471,Z471⟩,(zu 27 0 [26,25,59] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zu 58 1 [59,50,26] (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zu 29 1 [28,25,21] (by decide)),(zu 46 1 [38,62,14] (by decide)),(zu 63 0 [62,47,31] (by decide))⟩,⟨(zu 18 0 [22,26,50] (by decide)),(zu 31 1 [30,27,63] (by decide)),bk113.2.1.2.2.1,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z265,(zb 55 3 (by decide)),Z265,Z265⟩,(zu 23 1 [22,19,31] (by decide)),(m.sepC 38 (by decide)),(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z577,(R (R (R (m.outerC [2,42,50] (by decide)) u43 43) u67 67) u107 107),Z577,Z577⟩,(zu 27 0 [19,11,59] (by decide)),bk41.1.1.2.1,(zu 59 1 [57,43,27] (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 30 0 [31,28,22] (by decide)),(zu 47 1 [43,63,15] (by decide)),(zu 63 1 [62,55,47] (by decide))⟩,⟨(zl 19 0 [18,17,27,3,51] (by decide)),(zu 33 0 [35,41,49] (by decide)),(zu 51 0 [49,59,35] (by decide)),(zb 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.2.2.2,(zb 31 5 (by decide)),bk1.2.2.2.2.2,bk1.2.2.2.2.2⟩,(zu 21 0 [29,5,53] (by decide)),(m.sepC 35 (by decide)),(zu 51 1 [55,59,19] (by decide))⟩,⟨⟨Z319,(zb 62 0 (by decide)),Z319,Z319⟩,(zl 25 0 [24,27,29,17,9] (by decide)),bk101.2.2.1.1,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨(zl 13 0 [12,15,9,5,45] (by decide)),(zu 27 1 [19,11,59] (by decide)),(R (R (zl 43 1 [42,41,47,59,11] (by decide)) u106 106) u107 107),(zu 61 1 [60,57,53] (by decide))⟩,⟨(m.sepC 17 (by decide)),(zu 30 1 [31,26,62] (by decide)),(zl 49 0 [51,53,57,33,17] (by decide)),(zb 1 4 (by decide))⟩⟩,⟨⟨⟨Z150,(zb 38 0 (by decide)),Z150,Z150⟩,(zl 22 1 [23,20,30,6,54] (by decide)),(zl 35 1 [33,39,43,51,3] (by decide)),(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨Z378,(R (R (R (m.outerC [1,37,42] (by decide)) u43 43) u66 66) u107 107),Z378,Z378⟩,(zu 26 1 [27,18,58] (by decide)),(zu 39 0 [35,47,55] (by decide)),(zu 57 1 [61,49,25] (by decide))⟩,⟨(zl 14 0 [12,10,6,30,46] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨(R (R (zl 17 1 [16,19,21,25,1] (by decide)) u66 66) u81 81),(zu 31 0 [30,27,15] (by decide)),bk49.2.1.2.2.2,(zb 10 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(zb 48 1 (by decide)),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(zu 23 0 [21,19,55] (by decide)),(zl 37 0 [39,33,45,53,5] (by decide)),(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z475,(R (R (R (m.outerC [2,21,42] (by decide)) u43 43) u67 67) u107 107),Z475,Z475⟩,(zu 27 0 [26,19,11] (by decide)),(zu 39 1 [35,47,55] (by decide)),(R (R (zl 58 1 [59,56,50,42,26] (by decide)) u107 107) u121 121)⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 29 1 [31,25,13] (by decide)),(R (R (zl 46 1 [44,42,38,62,14] (by decide)) u107 107) u109 109),(zu 63 0 [61,55,47] (by decide))⟩,⟨(zu 18 1 [19,22,50] (by decide)),(zu 31 1 [29,23,63] (by decide)),bk113.2.1.1.2,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z288,(m.conC 2 (by decide)),Z288,Z288⟩,(zu 23 1 [22,31,55] (by decide)),bk37.2.2.2.2.2,(R (zl 54 1 [52,50,62,38,22] (by decide)) u117 117)⟩,⟨⟨Z589,(R (R (R (m.outerC [2,42,62] (by decide)) u43 43) u67 67) u107 107),Z589,Z589⟩,(zu 27 1 [26,25,59] (by decide)),(zu 43 0 [41,47,35] (by decide)),(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 30 0 [31,22,14] (by decide)),(zl 47 1 [46,43,39,63,15] (by decide)),(zu 63 1 [61,59,47] (by decide))⟩,⟨(zu 19 1 [17,23,27] (by decide)),(zu 33 0 [37,49,1] (by decide)),(zu 51 0 [55,59,19] (by decide)),(zb 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.2.1.1,(zb 35 0 (by decide)),bk1.2.2.1.1,bk1.2.2.1.1⟩,(zu 21 1 [17,29,53] (by decide)),(zl 35 0 [34,33,43,51,3] (by decide)),(m.sepC 53 (by decide))⟩,⟨⟨Z336,(R (R (R (m.outerC [1,7,42] (by decide)) u43 43) u66 66) u107 107),Z336,Z336⟩,(zu 25 1 [29,17,57] (by decide)),(zu 39 0 [38,35,47] (by decide)),(zu 57 0 [59,61,41] (by decide))⟩,⟨(R (R (zl 13 1 [12,15,9,5,45] (by decide)) u74 74) u77 77),(zu 28 1 [29,20,60] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨(zu 17 0 [19,25,1] (by decide)),(zu 30 1 [28,26,22] (by decide)),bk113.1.1.2.1,(zb 2 0 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 41 1 (by decide)),Z154,Z154⟩,(zu 23 0 [22,21,19] (by decide)),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨Z391,(R (R (R (m.outerC [1,42,49] (by decide)) u43 43) u66 66) u107 107),Z391,Z391⟩,(R (R (zl 26 1 [27,24,30,10,58] (by decide)) u75 75) u89 89),(zu 39 1 [38,35,47] (by decide)),(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u106 106) u121 121)⟩,⟨(R (R (zl 14 1 [15,12,10,30,46] (by decide)) u75 75) u77 77),(zu 29 0 [31,13,61] (by decide)),(m.sepC 46 (by decide)),(zu 63 0 [62,61,55] (by decide))⟩,⟨(m.sepC 18 (by decide)),(zu 31 0 [27,23,15] (by decide)),bk49.2.2.1.1,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z247,(zb 49 5 (by decide)),Z247,Z247⟩,(zu 23 0 [19,31,7] (by decide)),bk101.1.2.2.1,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨Z479,(R (R (R (m.outerC [2,28,42] (by decide)) u43 43) u67 67) u107 107),Z479,Z479⟩,(zu 27 0 [25,31,11] (by decide)),bk41.1.1.2.2.2,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨(zu 15 0 [13,11,47] (by decide)),(zu 29 1 [31,13,61] (by decide)),(zl 47 0 [46,45,43,39,15] (by decide)),(zu 63 0 [59,55,31] (by decide))⟩,⟨(R (R (zl 18 1 [19,16,22,2,50] (by decide)) u67 67) u81 81),(zl 31 1 [30,29,27,15,63] (by decide)),(zu 51 0 [50,55,35] (by decide)),(zb 19 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(m.conC 8 (by decide)),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(zu 23 1 [21,19,55] (by decide)),bk37.2.1.2.2.2,(zu 55 0 [51,63,23] (by decide))⟩,⟨(zu 11 1 [15,27,43] (by decide)),(zu 27 1 [26,19,11] (by decide)),(zu 43 0 [41,35,11] (by decide)),(zu 60 0 [61,62,28] (by decide))⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zu 30 0 [28,22,14] (by decide)),bk113.1.1.1.1,(zu 63 1 [61,47,31] (by decide))⟩,⟨(zl 19 1 [18,17,23,27,3] (by decide)),(R (R (R (zl 33 1 [32,35,41,49,1] (by decide)) u66 66) u97 97) u106 106),(zu 51 1 [50,55,35] (by decide)),(zb 25 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
