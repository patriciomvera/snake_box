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
private def s49708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 57349) (lf 57349)) (lf 89462576903014139050622984) (lf 140200551833759) (lf 16443580645)) (node (node (lf 112161729937549) (lf 3359031) (lf 112161729937549) (lf 112161729937549)) (lf 35737416622121) (lf 99135754527527676485877768) (lf 1941613)) (node (node (lf 84628054252196339615170568) (lf 3375481) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 135252279746726) (lf 62127843434513) (lf 68727597867061)) (node (lf 106113677910173) (lf 68723839311925) (lf 139103322218701) (lf 139104664527069))) (node (node (node (lf 1543626759) (lf 3490055) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 141300197744829) (lf 7449927751)) (node (node (lf 113811198828687) (lf 3408201) (lf 113811198828687) (lf 113811198828687)) (lf 97318524526761) (lf 6241787981) (lf 132507057627309)) (node (node (lf 85837127663781805736280076) (lf 3473791) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524816023605) (lf 123709085556937) (lf 66528440279095)) (node (lf 123708011454617) (lf 139100906021021) (lf 69825364353055) (lf 140204578889919))) (node (node (node (lf 40133315338245) (lf 3391773) (lf 40133315338245) (lf 40133315338245)) (lf 97318390243469) (lf 1613893) (lf 1908841)) (node (node (lf 88520417992841) (lf 3359063) (lf 88520417992841) (lf 88520417992841)) (lf 106114751733905) (lf 13758931085) (lf 61029808201775)) (node (node (lf 86441664369572614550798358) (lf 13422362628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297257) (lf 778311) (lf 113643749955258445950943288)) (node (lf 55528894275589) (lf 69823350956091) (lf 106390194929469984315408416) (lf 70927023743041))) (node (node (node (lf 15944059559941) (lf 3391789) (lf 15944059559941) (lf 15944059559941)) (lf 97318524477583) (lf 4899528711) (lf 66527500509225)) (node (node (lf 1243022086335799300) (lf 3457381) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 134153036538020) (lf 14966989007) (lf 62129856716849)) (node (node (lf 53328528793625) (lf 11677319174) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433495704) (lf 66526963769369) (lf 9445854496202495295672)) (node (lf 30239724199943) (lf 106115691405487) (lf 23757373540) (lf 141304358969585)))) (node (node (node (node (lf 4630585349) (lf 3424517) (lf 4630585349) (lf 4630585349)) (lf 89464347826477860678582280) (lf 35738356228145) (lf 15906676933)) (node (node (lf 25839664226311) (lf 3506487) (lf 25839664226311) (lf 25839664226311)) (lf 62126769446959) (lf 8560262142083443769540) (lf 68727060930637)) (node (node (lf 119307817394313) (lf 3473785) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558581) (lf 62128917192781) (lf 139104933028021)) (node (lf 123705863954585) (lf 33538661785629) (lf 138553499295948) (lf 9445872513899808129212))) (node (node (node (lf 4764917767) (lf 3440913) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 106115557171377) (lf 108203214782563847118569510)) (node (node (lf 113261375897743) (lf 3539273) (lf 113261375897743) (lf 113261375897743)) (lf 106114751783081) (lf 7315497029) (lf 139104127393965)) (node (node (lf 103364831715468) (lf 49156) (lf 103364831715468) (lf 103364831715468)) (lf 35737953443865) (lf 123709085556881) (lf 7986798647)) (node (lf 8265006124671624773776) (lf 106115557073053) (lf 140202699514015) (lf 9445881521099734106302))) (node (node (node (lf 22541666230281) (lf 3359007) (lf 22541666230281) (lf 22541666230281)) (lf 6936768500368374268044) (lf 55530505150469) (lf 66527500755017)) (node (node (lf 114909770817673) (lf 3539287) (lf 114909770817673) (lf 114909770817673)) (lf 8855301943827497320592) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 104464343359630) (lf 15301640196) (lf 104464343359630) (lf 104464343359630)) (lf 136902151184565) (lf 581655) (lf 113643749955257345633878072)) (node (lf 125906229502117) (lf 35738356146207) (lf 141302345490593) (lf 70926889590849))) (node (node (node (lf 42333143965709) (lf 3522861) (lf 42333143965709) (lf 42333143965709)) (lf 131404458746023) (lf 56630151012359) (lf 136904835915977)) (node (node (lf 30238247673863) (lf 3424615) (lf 30238247673863) (lf 30238247673863)) (lf 65424767508519) (lf 16040714439) (lf 111225344864161882050265136)) (node (node (lf 18143888220177) (lf 12885426182) (lf 18143888220177) (lf 18143888220177)) (lf 138001528610987) (lf 136904298930329) (lf 17047716091)) (node (lf 10847144907794660253702) (lf 106115691372703) (lf 7315726437) (lf 141304358904001)))) (node (node (node (node (lf 2483200005) (lf 3490053) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 70922862469153) (lf 15369543845)) (node (node (lf 43433863553039) (lf 3440961) (lf 43433863553039) (lf 43433863553039)) (lf 62125695672361) (lf 8560262142083443769480) (lf 68726792429613)) (node (node (lf 118757994471560) (lf 3391869) (lf 118757994471560) (lf 118757994471560)) (lf 35737953558569) (lf 62127843385361) (lf 138555110105268)) (node (lf 88521223381137) (lf 106115557187765) (lf 6510338127) (lf 115457138711704186634747998))) (node (node (node (lf 13745036271623) (lf 3293461) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 106115288670369) (lf 15638257831)) (node (node (lf 44533509398537) (lf 3440973) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607919) (lf 7315496973) (lf 69826572574823)) (node (node (lf 990895282853224588) (lf 10603446276) (lf 990895282853224588) (lf 990895282853224588)) (lf 106115288719541) (lf 132505178546321) (lf 140204310323383)) (node (lf 29140078370853) (lf 139100905971885) (lf 139652943691934) (lf 70927023841401))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488437388) (lf 125358017413317) (lf 62129454227529)) (node (node (lf 7674638247921714299016) (lf 3408225) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 93089501971846011145191444) (lf 7449747535) (lf 140203773452495)) (node (node (lf 122058542669966) (lf 16912449540) (lf 122058542669966) (lf 122058542669966)) (lf 106115288604825) (lf 6510288969) (lf 136905775325369)) (node (lf 125356406571173) (lf 34638576148511) (lf 141302345441441) (lf 70926621089889))) (node (node (node (lf 42334217674757) (lf 3506479) (lf 42334217674757) (lf 42334217674757)) (lf 8781505959783715651726) (lf 15436677319) (lf 132506789388489)) (node (node (lf 2080563207) (lf 3375473) (lf 2080563207) (lf 2080563207)) (lf 93696104730989123407855638) (lf 16040714383) (lf 9445818464107210014928)) (node (node (lf 53328528777233) (lf 15033171974) (lf 53328528777233) (lf 53328528777233)) (lf 137451705688234) (lf 136354476007576) (lf 70926889558109)) (node (lf 127005875364007) (lf 140200686117023) (lf 7852630117) (lf 141304224751809)))) (node (node (node (node (lf 1006706695) (lf 3358983) (lf 1006706695) (lf 1006706695)) (lf 6789194545579406164104) (lf 96718788228421268288176160) (lf 7986815079)) (node (node (lf 43433863667727) (lf 3547567) (lf 43433863667727) (lf 43433863667727)) (lf 35737416572945) (lf 1695949) (lf 132507057823949)) (node (node (lf 32437673631771) (lf 3506557) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136297) (lf 114912858284177) (lf 69827109511271)) (node (lf 123705863938193) (lf 103916399665325) (lf 53332689936415) (lf 115457101795695841518534718))) (node (node (node (lf 40133852209159) (lf 3473689) (lf 40133852209159) (lf 40133852209159)) (lf 90673421238059478307602444) (lf 9445602264933595545760) (lf 16577781959)) (node (node (lf 82209907429036952849072140) (lf 3440975) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030833321) (lf 15906513101) (lf 69826572574767)) (node (node (lf 52229017165839) (lf 12080021508) (lf 52229017165839) (lf 52229017165839)) (lf 106115288719529) (lf 778329) (lf 139654554501302)) (node (lf 55528894308389) (lf 9298023808194401697948) (lf 106389051217826615441096736) (lf 70927023808625))) (node (node (node (lf 109961364504713) (lf 3424553) (lf 109961364504713) (lf 109961364504713)) (lf 91276186993368266130636814) (lf 5302198343) (lf 57731139051561)) (node (node (lf 15944596496389) (lf 3514795) (lf 15944596496389) (lf 15944596496389)) (lf 134702859460773) (lf 6375989263) (lf 1144045712428351662)) (node (node (lf 35736342749213) (lf 10469212166) (lf 35736342749213) (lf 35736342749213)) (lf 7084382990303170461848) (lf 5973286937) (lf 9445854497302812360920)) (node (lf 56628003282983) (lf 69823216672815) (lf 9445746397716005126304) (lf 141304359002361))) (node (node (node (lf 112711552868493) (lf 3424565) (lf 112711552868493) (lf 112711552868493)) (lf 26941189365801) (lf 99135754527527676485877828) (lf 128108474212521)) (node (node (lf 31338296188949) (lf 3482023) (lf 31338296188949) (lf 31338296188949)) (lf 135802505339063) (lf 62127843434569) (lf 9445818464106941382832)) (node (node (lf 53330676293657) (lf 16643981318) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026781) (lf 53332555702301) (lf 139105067245789)) (node (lf 126456052433063) (lf 105015911243935) (lf 7852564517) (lf 141303956250849))))) (node (node (node (node (node (lf 872488965) (lf 3375365) (lf 872488965) (lf 872488965)) (lf 89464347826477860678582308) (lf 140200551768223) (lf 15638241477)) (node (node (lf 112161730035853) (lf 3408183) (lf 112161730035853) (lf 112161730035853)) (lf 26941189333009) (lf 99135754527527676485861384) (lf 68727060930661)) (node (node (lf 84628054252200188107210760) (lf 3408249) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1107989974287311014) (lf 53331750395977) (lf 66528306044981)) (node (lf 123705863954589) (lf 35738221912093) (lf 123709890863261) (lf 9445872513900345131228))) (node (node (node (lf 2617368583) (lf 3522823) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034107016) (lf 141300197744825) (lf 7449927719)) (node (node (lf 95668115996815) (lf 3424585) (lf 95668115996815) (lf 95668115996815)) (lf 106114751783085) (lf 7315529805) (lf 139104127590605)) (node (node (lf 85837127663781805736230924) (lf 3506559) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 31339638497305) (lf 132505178579145) (lf 8121147447)) (node (lf 123708011454609) (lf 106115557138605) (lf 140202833862863) (lf 140204578824415))) (node (node (node (lf 22541666164741) (lf 3440925) (lf 22541666164741) (lf 22541666164741)) (lf 130304812884133) (lf 55530505183301) (lf 66528037642343)) (node (node (lf 97316511015049) (lf 3424599) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607913) (lf 15906611405) (lf 69826438094895)) (node (node (lf 86441664369572614550765582) (lf 13690830852) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297241) (lf 974943) (lf 113643749955258445950812216)) (node (lf 99517413531813) (lf 35738356211759) (lf 123710025212121) (lf 70927023611969))) (node (node (node (lf 24740152582149) (lf 3440941) (lf 24740152582149) (lf 24740152582149)) (lf 96218744414351) (lf 56629748359175) (lf 136905372803303)) (node (node (lf 17044108140551) (lf 3506533) (lf 17044108140551) (lf 17044108140551)) (lf 1098981675520925860) (lf 16040730831) (lf 70926083956785)) (node (node (lf 35736342749201) (lf 12080021510) (lf 35736342749201) (lf 35736342749201)) (lf 9150449853405299277976) (lf 66526426767385) (lf 2056315)) (node (lf 56628540203047) (lf 106115691405471) (lf 1892581) (lf 141304358969569)))) (node (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (lf 89464347826477860678565896) (lf 70922862583865) (lf 15906676901)) (node (node (lf 43431850270727) (lf 3522871) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688721) (lf 7969930299079227113608) (lf 68727060930605)) (node (node (lf 119309428072601) (lf 3506553) (lf 119309428072601) (lf 119309428072601)) (lf 31339772813353) (lf 53331750395921) (lf 136905641205941)) (node (lf 106113677910161) (lf 68723570810925) (lf 123160135041180) (lf 9335178535360133824700))) (node (node (node (lf 4765048839) (lf 3457297) (lf 4765048839) (lf 4765048839)) (lf 11678351531) (lf 106115557105825) (lf 16040927463)) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 5167947789) (lf 1135039063399366828)) (node (node (lf 120957017759884) (lf 9663807492) (lf 120957017759884) (lf 120957017759884)) (lf 66524816023593) (lf 132505178579089) (lf 140204444672231)) (node (lf 8265006124671624741008) (lf 139101174472877) (lf 139653010940110) (lf 9445881521099197104318))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486564) (lf 1459221259950268420) (lf 66527500754985)) (node (node (lf 114910844690577) (lf 3178845) (lf 114910844690577) (lf 114910844690577)) (lf 32439284441139) (lf 1695823) (lf 140203907735759)) (node (node (lf 122056529404046) (lf 15435874308) (lf 122056529404046) (lf 122056529404046)) (lf 101716973658265) (lf 974871) (lf 141303956299993)) (node (lf 98967590600869) (lf 69823350956079) (lf 141302345474265) (lf 70926889525345))) (node (node (node (lf 42334217707533) (lf 3359023) (lf 42334217707533) (lf 42334217707533)) (lf 131403384938639) (lf 6912794631) (lf 136904835915945)) (node (node (lf 1677910023) (lf 3457383) (lf 1677910023) (lf 1677910023)) (lf 65425170161703) (lf 13893165199) (lf 111225898279995991998988336)) (node (node (lf 35736342732825) (lf 13422362630) (lf 35736342732825) (lf 35736342732825)) (lf 104466222637226) (lf 136903761928345) (lf 16913490106)) (node (lf 100617059377319) (lf 140200686117047) (lf 7852597349) (lf 141304358772929)))) (node (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (lf 128104447402121) (lf 96716463925156082222497824) (lf 9003074085041038983332)) (node (node (lf 25840603750407) (lf 3473729) (lf 25840603750407) (lf 25840603750407)) (lf 35737416605713) (lf 8560262142083443753096) (lf 59930162339885)) (node (node (lf 118759605141657) (lf 3416479) (lf 118759605141657) (lf 118759605141657)) (lf 35737953558553) (lf 62128917192721) (lf 136355885383860)) (node (lf 106113677893785) (lf 106115557187757) (lf 8523620447) (lf 115457138711704186634616894))) (node (node (node (lf 22541129293831) (lf 3375385) (lf 22541129293831) (lf 22541129293831)) (lf 90673421238059478307651620) (lf 141300197695649) (lf 16577847527)) (node (node (lf 82208726765350394861289480) (lf 3457357) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132503030849681) (lf 100344827939109294114897932) (lf 62129856897103)) (node (node (lf 1302559) (lf 11274616836) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 132506252353681) (lf 139654621749478)) (node (lf 24741763391493) (lf 139100905971869) (lf 1843297) (lf 70927023841393))) (node (node (node (lf 110512261177481) (lf 3162407) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 15302459589) (lf 62129454227497)) (node (node (lf 7674638256168252850316) (lf 3440993) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 93091568025198314593337364) (lf 5436465167) (lf 140203773452463)) (node (node (lf 1318945) (lf 17046683652) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 8120967257) (lf 141303956283609)) (node (lf 1368103) (lf 69823216705591) (lf 9445746397716005191888) (lf 70926621089857))) (node (node (node (lf 42334217805837) (lf 3522863) (lf 42334217805837) (lf 42334217805837)) (lf 8781505959783715618958) (lf 15436726471) (lf 132506789388457)) (node (node (lf 3691241495) (lf 3408241) (lf 3691241495) (lf 3691241495)) (lf 93696104703966975552176150) (lf 8781650092566125265038) (lf 9445818464107210014896)) (node (node (lf 53330676293661) (lf 15301640198) (lf 53330676293661) (lf 53330676293661)) (lf 1548349) (lf 136354006106264) (lf 70926889361469)) (node (lf 100067236446375) (lf 105015911309487) (lf 7315693637) (lf 141304224686305)))) (node (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123428) (lf 96718788228421268019740704) (lf 7047274567)) (node (node (lf 96217938927759) (lf 3227973) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 1687756) (lf 132507057823917)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 132506252353743) (lf 8523817079)) (node (lf 123708011454621) (lf 139100906021045) (lf 8523604047) (lf 141304358953199))) (node (node (node (lf 40134925950983) (lf 3490073) (lf 40134925950983) (lf 40134925950983)) (lf 130303739125925) (lf 9445602264933595480224) (lf 16577781927)) (node (node (lf 82209907429036952849072136) (lf 3457359) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 14027432077) (lf 62129856700463)) (node (node (lf 52231030448159) (lf 12214255620) (lf 52231030448159) (lf 52231030448159)) (lf 106115288719513) (lf 729159) (lf 2039929)) (node (lf 55528088969221) (lf 1564735) (lf 106390194929471084095537184) (lf 70927023808609))) (node (node (node (lf 109962438246537) (lf 3457321) (lf 109962438246537) (lf 109962438246537)) (lf 91277957943850287122137102) (lf 56630151028807) (lf 66528037642313)) (node (node (lf 29139004497941) (lf 3539297) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524836) (lf 7449731087) (lf 1974385)) (node (node (lf 53328528793629) (lf 10603446278) (lf 53328528793629) (lf 53328528793629)) (lf 9150449853405433594024) (lf 8120901657) (lf 9445854497302812360888)) (node (lf 30239321546759) (lf 69823216672799) (lf 9445746397715736690848) (lf 141304359002353))) (node (node (node (lf 112711552966797) (lf 3473717) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 99135164195684672269221896) (lf 136905372803273)) (node (node (lf 84626873552489231146975240) (lf 3506545) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 135802505322663) (lf 44535523123217) (lf 9445818463007429755056)) (node (node (lf 53330676293649) (lf 16912449542) (lf 53330676293649) (lf 53330676293649)) (lf 33539064504349) (lf 68725987057693) (lf 141304224719085)) (node (lf 1384489) (lf 140200551866527) (lf 6778560549) (lf 141303956250817))))) (node (node (node (node (node (lf 1409359877) (lf 3391749) (lf 1409359877) (lf 1409359877)) (lf 89464347790445215167578120) (lf 9371806279240076607646) (lf 15638241445)) (node (node (lf 1171471) (lf 3424567) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 119310502125705) (lf 62129722662989)) (node (node (lf 84628054252200188107194376) (lf 3424633) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 135252682399910) (lf 62127843418185) (lf 68727329300533)) (node (lf 88521357598865) (lf 68723839311917) (lf 139103322218653) (lf 9445872513900345131196))) (node (node (node (lf 4764852231) (lf 3375377) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 106115691323553) (lf 7986798631)) (node (node (lf 113260302041231) (lf 3457353) (lf 113260302041231) (lf 113260302041231)) (lf 97318524526737) (lf 5436448781) (lf 139104127590573)) (node (node (lf 121508719763613) (lf 3539327) (lf 121508719763613) (lf 121508719763613)) (lf 66524279119913) (lf 114912724066449) (lf 8523800679)) (node (lf 8264866511433774596240) (lf 106115557138589) (lf 123710025097375) (lf 140204310388959))) (node (node (node (lf 40133852209157) (lf 3490077) (lf 40133852209157) (lf 40133852209157)) (lf 130303739076749) (lf 42336097181701) (lf 62129454243913)) (node (node (lf 97316510998665) (lf 3473751) (lf 97316510998665) (lf 97316510998665)) (lf 132503030800529) (lf 14832738445) (lf 140203907735783)) (node (node (lf 86441664369572064459407374) (lf 13825064964) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115288703145) (lf 778263) (lf 113643491687329514818043960)) (node (lf 125905692598437) (lf 35738356211743) (lf 123710025179345) (lf 70926889590897))) (node (node (node (lf 42332338626565) (lf 3457325) (lf 42332338626565) (lf 42332338626565)) (lf 131403384971431) (lf 6912860231) (lf 132506789404873)) (node (node (lf 30238650343447) (lf 3539301) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 14027448463) (lf 111225898279995991999184976)) (node (node (lf 53328528793617) (lf 12214255622) (lf 53328528793617) (lf 53328528793617)) (lf 67623924949035) (lf 136904298930377) (lf 69827377979451)) (node (lf 56628003266567) (lf 140200686117051) (lf 1884388) (lf 141304358969537)))) (node (node (node (node (lf 2483134469) (lf 3457285) (lf 2483134469) (lf 2483134469)) (lf 101716168335525) (lf 70922862567473) (lf 16443547845)) (node (node (lf 25840603766799) (lf 3375425) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605737) (lf 8560226109437932765320) (lf 62129722466349)) (node (node (lf 119309428007049) (lf 3539321) (lf 119309428007049) (lf 119309428007049)) (lf 31339772813337) (lf 62127843418129) (lf 139104664461493)) (node (lf 123705863954577) (lf 68723570810909) (lf 138553297830044) (lf 9445872510601273245884))) (node (node (node (lf 79187223900077411688054791) (lf 3490065) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12483657899) (lf 141300197728433) (lf 16577798375)) (node (node (lf 44532435656717) (lf 3293515) (lf 44532435656717) (lf 44532435656717)) (lf 132503030849705) (lf 7315628109) (lf 1135037413527748780)) (node (node (lf 120958896832669) (lf 10200743940) (lf 120958896832669) (lf 120958896832669)) (lf 66524816023577) (lf 132506252353737) (lf 140204444672183)) (node (lf 8265006124671490523280) (lf 139101174472861) (lf 123160269275294) (lf 9445881518900173848766))) (node (node (node (lf 40134926016521) (lf 3473695) (lf 40134926016521) (lf 40134926016521)) (lf 8707655931444491223180) (lf 125907840344261) (lf 57731273269289)) (node (node (lf 6493974569610265067656) (lf 3318163) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 64324987412517) (lf 5436465223) (lf 140203907735727)) (node (node (lf 122058542678175) (lf 16107044868) (lf 122058542678175) (lf 122058542678175)) (lf 136901614280873) (lf 12618104422856315682838) (lf 141303956299961)) (node (lf 125355869667493) (lf 69823350956063) (lf 123709890961569) (lf 70926889525313))) (node (node (node (lf 24740957888517) (lf 3440943) (lf 24740957888517) (lf 24740957888517)) (lf 8781505959783715651750) (lf 127007486189767) (lf 128108608430249)) (node (node (lf 3691192343) (lf 3506535) (lf 3691192343) (lf 3691192343)) (lf 93694038668630720082395158) (lf 16040845519) (lf 111225898279995991730552880)) (node (node (lf 53328528777241) (lf 13690830854) (lf 53328528777241) (lf 53328528777241)) (lf 137451705696443) (lf 136354476007624) (lf 17047707834)) (node (lf 127005338443943) (lf 106115691307167) (lf 7047258181) (lf 141304224751857)))) (node (node (node (node (lf 4630814725) (lf 3522821) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 96718788228421268288241712) (lf 1892455)) (node (node (lf 43432789794823) (lf 3506497) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446957) (lf 647245) (lf 68726792233005)) (node (node (lf 118759605084296) (lf 3441021) (lf 118759605084296) (lf 118759605084296)) (lf 66524816023607) (lf 123709085573321) (lf 138554908639412)) (node (lf 123705863938201) (lf 106115557187741) (lf 6510338079) (lf 115457138711704186097745982))) (node (node (node (lf 40133315338247) (lf 3408153) (lf 40133315338247) (lf 40133315338247)) (lf 90673421184014633310388236) (lf 7121298999747529801888) (lf 16040911047)) (node (node (lf 82209907356971112272592904) (lf 3490125) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751766697) (lf 14027432133) (lf 62129856897071)) (node (node (lf 18144022421519) (lf 11543085060) (lf 18144022421519) (lf 18144022421519)) (lf 101717107974297) (lf 8855446076609906933904) (lf 139654621749430)) (node (lf 55528357437477) (lf 139100905906333) (lf 53332287299617) (lf 70927023841377))) (node (node (node (lf 110512261243017) (lf 3375401) (lf 110512261243017) (lf 110512261243017)) (lf 26941189316623) (lf 15302492357) (lf 66527500738633)) (node (node (lf 7674638256168252850312) (lf 3473761) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 93091568007182266614972436) (lf 5302181903) (lf 131407143362735)) (node (node (lf 18144022470681) (lf 9663807494) (lf 18144022470681) (lf 18144022470681)) (lf 136902151184537) (lf 6510288921) (lf 136905641107641)) (node (lf 30239724216359) (lf 69823216705567) (lf 8302034753247350751392) (lf 70926620958785))) (node (node (node (lf 95118293082253) (lf 3375413) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959233624260750) (lf 1646665) (lf 136904835899593)) (node (node (lf 3691175943) (lf 3441009) (lf 3691175943) (lf 3691175943)) (lf 93696104730989123407757334) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 35736342700049) (lf 15435874310) (lf 35736342700049) (lf 35736342700049)) (lf 35738222026805) (lf 1810525) (lf 114852675792889672121417788)) (node (lf 126455515512999) (lf 105015911309471) (lf 7315693605) (lf 141304224686273)))) (node (node (node (node (lf 2617319431) (lf 3424519) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 96718788228420168508112928) (lf 7047274535)) (node (node (lf 113810124972175) (lf 3293509) (lf 113810124972175) (lf 113810124972175)) (lf 62125695639569) (lf 1679437) (lf 139104396091597)) (node (node (lf 15944730714125) (lf 3383707) (lf 15944730714125) (lf 15944730714125)) (lf 35737953542185) (lf 123709085573265) (lf 69827109511223)) (node (lf 106113677861009) (lf 103916399599773) (lf 6375989279) (lf 141304358953183))) (node (node (node (lf 13745036271621) (lf 3522841) (lf 13745036271621) (lf 13745036271621)) (lf 130304812884139) (lf 9445602264933327044768) (lf 15503777959)) (node (node (lf 82209907429036952849055752) (lf 3490127) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607917) (lf 14832738501) (lf 69826438291535)) (node (node (lf 52231030431759) (lf 12482723844) (lf 52231030431759) (lf 52231030431759)) (lf 136902151184567) (lf 974937) (lf 70926621122617)) (node (lf 29140078338053) (lf 35738356244535) (lf 106390194929471084095471648) (lf 70927023808577))) (node (node (node (lf 109962438312073) (lf 3506473) (lf 109962438312073) (lf 109962438312073)) (lf 91277957943849737030778894) (lf 43435608825863) (lf 66528037642281)) (node (node (lf 29138736029701) (lf 3309923) (lf 29138736029701) (lf 29138736029701)) (lf 134153036562613) (lf 100949364644900102929432590) (lf 70926084202577)) (node (node (lf 18144022437905) (lf 11274616838) (lf 18144022437905) (lf 18144022437905)) (lf 9150449853405433594008) (lf 66526963769417) (lf 9187586568371679461560)) (node (lf 56628540153895) (lf 69823216607263) (lf 9445746396616225063072) (lf 141304359002337))) (node (node (node (lf 94568470151309) (lf 3506485) (lf 94568470151309) (lf 94568470151309)) (lf 26941189365777) (lf 99135754491495030974873608) (lf 136905372803241)) (node (node (lf 84628054144109948558278664) (lf 3539313) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104465954168998) (lf 62128917192783) (lf 2007157)) (node (node (lf 88521357631641) (lf 17046683654) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977645) (lf 68725718491165) (lf 141304224719069)) (node (lf 31339370061863) (lf 105015642808479) (lf 107598678076773038304034852) (lf 141303956119745))))) (node (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 89464347826474012186542088) (lf 1581121) (lf 16443613413)) (node (node (lf 17043571204103) (lf 3473719) (lf 17043571204103) (lf 17043571204103)) (lf 35737416622097) (lf 119310502109321) (lf 62129722662957)) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (lf 1515577) (lf 44535388905489) (lf 139104933028069)) (node (lf 106113677910169) (lf 68723839311901) (lf 139103053652125) (lf 9445872513900345000124))) (node (node (node (lf 2617434119) (lf 3408145) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 141300197744801) (lf 6912794663)) (node (node (lf 113261375783055) (lf 3490121) (lf 113261375783055) (lf 113261375783055)) (lf 132503030849709) (lf 6241755205) (lf 130307497500845)) (node (node (lf 121508719730829) (lf 83564494372868) (lf 121508719730829) (lf 121508719730829)) (lf 66524279119897) (lf 132506252353741) (lf 8523800631)) (node (lf 8265006124671624773784) (lf 139101174472885) (lf 140202833862815) (lf 9445881521099734106334))) (node (node (node (lf 40134925950981) (lf 3522845) (lf 40134925950981) (lf 40134925950981)) (lf 130304812884109) (lf 55530236715013) (lf 62129454243881)) (node (node (lf 97317584773257) (lf 3490135) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607889) (lf 15906480269) (lf 132507192058063)) (node (node (lf 105014166282383) (lf 15033171972) (lf 105014166282383) (lf 105014166282383)) (lf 106115288703129) (lf 974919) (lf 113643749955258445145505848)) (node (lf 125906229469349) (lf 69823350956087) (lf 141302345490649) (lf 70926889590881))) (node (node (node (lf 24740957921293) (lf 3506477) (lf 24740957921293) (lf 24740957921293)) (lf 105015105904783) (lf 5302181895) (lf 132506789404841)) (node (node (lf 2080579607) (lf 3359079) (lf 2080579607) (lf 2080579607)) (lf 65425170178103) (lf 14966972615) (lf 111225898279995991999184944)) (node (node (lf 53330676293663) (lf 12482723846) (lf 53330676293663) (lf 53330676293663)) (lf 138001394393259) (lf 123709622395033) (lf 140204713140411)) (node (lf 56628540137479) (lf 106115691372719) (lf 1876069) (lf 141304358904033)))) (node (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (lf 92919941079177) (lf 70922862534705) (lf 16443547813)) (node (node (lf 43432789811215) (lf 3408193) (lf 43432789811215) (lf 43432789811215)) (lf 26941055115281) (lf 8560262138234951729288) (lf 68726792429645)) (node (node (lf 101165808427144) (lf 3187075) (lf 101165808427144) (lf 101165808427144)) (lf 66524279136309) (lf 53331750363153) (lf 138555110105316)) (node (lf 123708011454623) (lf 68723570745373) (lf 1826911) (lf 2089087))) (node (node (node (lf 1122313) (lf 3522833) (lf 1122313) (lf 1122313)) (lf 12483674283) (lf 141300197728417) (lf 15638257863)) (node (node (lf 44533509398541) (lf 3391821) (lf 44533509398541) (lf 44533509398541)) (lf 106114751783057) (lf 6241755149) (lf 1957999)) (node (node (lf 120958896808076) (lf 10469212164) (lf 120958896808076) (lf 120958896808076)) (lf 66524279021593) (lf 123709085524113) (lf 136905775440055)) (node (lf 1351717) (lf 103915996946589) (lf 139653010940062) (lf 2105473))) (node (node (node (lf 92919001391241) (lf 3490079) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 13691846853) (lf 66528037642341)) (node (node (lf 7674566190327676371080) (lf 3375457) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 64324987412501) (lf 6376005711) (lf 132507191861423)) (node (node (lf 999903581619609742) (lf 16643981316) (lf 999903581619609742) (lf 999903581619609742)) (lf 136901614280857) (lf 1777753) (lf 136905775456441)) (node (lf 125356406538405) (lf 34638576148527) (lf 141302345474209) (lf 70926889394241))) (node (node (node (lf 42333143932933) (lf 3457327) (lf 42333143932933) (lf 42333143932933)) (lf 8781442908838841073806) (lf 13826064583) (lf 136905372803301)) (node (node (lf 30238650327047) (lf 3539303) (lf 30238650327047) (lf 30238650327047)) (lf 93696104730989123407855654) (lf 14966972559) (lf 111225898279994892218925104)) (node (node (lf 35736342732817) (lf 13825064966) (lf 35736342732817) (lf 35736342732817)) (lf 137451571470506) (lf 123159866572952) (lf 2072701)) (node (lf 127005875314855) (lf 140200686117039) (lf 7047258149) (lf 141304224751841)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 101716705222793) (lf 96718788228421268288241696) (lf 7449944167)) (node (node (lf 43433863536647) (lf 3522881) (lf 43433863536647) (lf 43433863536647)) (lf 62125695672337) (lf 22146564172) (lf 139104396091621)) (node (node (lf 972878685320454280) (lf 3473789) (lf 972878685320454280) (lf 972878685320454280)) (lf 31339772715033) (lf 132505178595529) (lf 2023543)) (node (lf 106113677893777) (lf 139101174472891) (lf 69825498701903) (lf 115457138711701987074490430))) (node (node (node (lf 22541666164743) (lf 3424537) (lf 22541666164743) (lf 22541666164743)) (lf 90673421238057828838834188) (lf 9445602264933595545776) (lf 16040911015)) (node (node (lf 82209907429028706310520840) (lf 3359055) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318390276241) (lf 14832771277) (lf 69826572574799)) (node (node (lf 34636831121423) (lf 11677319172) (lf 34636831121423) (lf 34636831121423)) (lf 136901614297269) (lf 8855446076609772716176) (lf 136356019617974)) (node (lf 29139809902597) (lf 7084401006900703232156) (lf 106390194929471084095537232) (lf 70927023841345))) (node (node (node (lf 92369178460297) (lf 3408169) (lf 92369178460297) (lf 92369178460297)) (lf 61026184060967) (lf 1630279) (lf 66527500738601)) (node (node (lf 7674638256168252833928) (lf 3490145) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93091568025198314593222676) (lf 7449862223) (lf 140203773255855)) (node (node (lf 18144022470673) (lf 10200743942) (lf 18144022470673) (lf 18144022470673)) (lf 136901614182553) (lf 8120901705) (lf 141303956054201)) (node (lf 25841275035655) (lf 34638307647519) (lf 9445746397716005191840) (lf 70926084087873))) (node (node (node (lf 112710479126669) (lf 3391797) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 48933703852041) (lf 136904835899561)) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (lf 93696104730988573316399126) (lf 53331750412361) (lf 9445818464107209818288)) (node (node (lf 53328528744465) (lf 16107044870) (lf 53328528744465) (lf 53328528744465)) (lf 35738222026797) (lf 68725987057741) (lf 114852675792886373586534460)) (node (lf 126456052383911) (lf 140200551866551) (lf 7852564549) (lf 141304224555201)))) (node (node (node (node (lf 4764803079) (lf 3457287) (lf 4764803079) (lf 4764803079)) (lf 8560118005452542083208) (lf 106115691421873) (lf 7986864231)) (node (node (lf 113811198713999) (lf 3375433) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 5436448837) (lf 139104396091565)) (node (node (lf 51129505521685) (lf 3441023) (lf 51129505521685) (lf 51129505521685)) (lf 35737953542169) (lf 132505178595473) (lf 8121147495)) (node (lf 123705863905425) (lf 139100906021037) (lf 8523603999) (lf 141304358887615))) (node (node (node (lf 22541129293829) (lf 3375389) (lf 22541129293829) (lf 22541129293829)) (lf 130303739125901) (lf 9445602263833815416992) (lf 9076870068535266164902)) (node (node (lf 79724190736521) (lf 3539279) (lf 79724190736521) (lf 79724190736521)) (lf 132503030833297) (lf 15906480325) (lf 69826438291503)) (node (node (lf 86441664234464075638292494) (lf 12885426180) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 101717107875993) (lf 729111) (lf 113643749955258445950943320)) (node (lf 55528357404677) (lf 35738356244511) (lf 106390194929471083827036192) (lf 70927023743073))) (node (node (node (lf 1155085) (lf 3522857) (lf 1155085) (lf 1155085)) (lf 105015240155303) (lf 6912811079) (lf 62129453998121)) (node (node (lf 29139004465157) (lf 3391845) (lf 29139004465157) (lf 29139004465157)) (lf 134152768102564) (lf 14027448519) (lf 70926084202545)) (node (node (lf 35736342749209) (lf 11543085062) (lf 35736342749209) (lf 35736342749209)) (lf 9150418326558640242840) (lf 53332287234073) (lf 9445854497302006923448)) (node (lf 56627600613383) (lf 106115691405495) (lf 843877) (lf 141304359002305))) (node (node (node (lf 112160656195725) (lf 3522869) (lf 112160656195725) (lf 112160656195725)) (lf 62125695688749) (lf 99135754527523827993837576) (lf 132506789159081)) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 135252682408119) (lf 53331750412305) (lf 68727597867109)) (node (lf 88521357631633) (lf 35738221977629) (lf 1567320846489067596) (lf 141304224653501)) (node (lf 31339370061861) (lf 140200551833775) (lf 15906709733) (lf 141303419248833))))))
set_option maxRecDepth 524288 in
private def p49708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123c26f84928cef19ac33b85e4955b1f543a44aab8cee088a554c09f01a12a9e2e086ef154b235447bc8f911ed2a8e04f86d509e52a8633486750bc921be407886e90d724744354a9f833a0cec0874a9d902e249254dc7d50792106a54cc3a70fbe10da54aca950b7d2a5e06884f10de92a563a38a9394ee234a548c911151f244c4814a8d872608ba545ca8510912a2640b8846950f1bbc47ec81711f92a1648e890095032a042454a838916180c24842e387460b8a540c4910c06115253fc2f51026222253ec6710bc9298634e858714c129ee390874694f3225446bc8d911ad29de483890494eb033427280d694e7106c525ca4b110129c642589071185045e0cf811694df24744784a6d928a29ae24c8942930f261c42d4a698906299e3778a659146298e48388f494c30ecc384878c94bf199c33985e494bb198c33785e494b7148c226848c94b30b0c1104a578cda295622a848c84db08a41364a53923a2122528c02d016628de51b8818949f03cc1e28143083629364248a4b923a2232524c15d027d291e07983d70289291639586690ebd223e0b9837f082e0b5c4478a43922621da520c4b508a928fe05d8a3d89ba209451dc91d116d28e64248a37923a209251ac44500ca120c519c9a9016928c605a89a9090128be05984d3017928b631e82209457164427f8a298b7e26d405d4a2788b213ec23c4a17865600fc10549e1841626f420e47918e0617ac2f886ff0f22286c4f08a1f142e28964bd800112a1285e1d383b1142a260450b800112bd2786381898514361e442f585f90be21bf44f082e105ba070c1838a19143e0ddc50e829d142a0d1c1988a25125225544ab896500f2010c2ad872301da1d1c48588131076040c080815301b204a44ac4a25800224b449d80370ab6076c39182070e8e288e42d8a2191f2242250fc9770002253250ec29b06ed2866499800112b9278650c89e0943724e4000896293c3179c4f04a1985ba0d1450a8a17000225dc4c0895e942f25344c08934942b24fc00089688f231e444c24a13852602f4508c239141f209c506c91310c1280603189e3817a005c41389c3922620124dbc81b08ae263e460854c8f23270c00087030bd617e42f886ff0dfa179c2ef879112ea258c4bd8969074e26344db89e28f230004500896312f61a743c889710b021fcc293878d138a0ec41d986650cce257c4ac896b12ba0a344c780470656282e4318a059346082a3c8c0010b22154c3c885750b0e25640b985bb11a2234c403880b10c220dc482898f13fa0b744b28307066a1d1c4ab854b13fd1e462a9869d000228144ac83b3025a1e3416e81530fb60c1c3c8897d10161c6c504c9050e8d28162a985910d3a00040b987911016241450285bf11a2201c430898f0f1a0b743ed830712fa281e38d8746931f1a7400083730762257c036823904ee263a502c55313fa259427a84ff09ee25544b5866513ae25f438d8747060e0cac4ae82c500a6280e0f782208f23154c2c888d3123e16fc27a84d109ee25ac33289d712fa1c6c3cb879107821d8c4b3839b0f152806000897493ff036407f49fd862a27ee391874693f3105c4fbc9bb120927d618a872301ea27c63a389e78a9a24044efc91d1181270e2ef84950e0617ac2fc85f70dfe1bf42f389431296254449c869d1252119c4ef89c3127e279c499832b13e2251c2c8855313ea1c6c4a987db0f1a0dcc1d883b3126a24bc14689ad137a26c24fac7471202242440d880f1182216c2a689f3804e006c10349f18d3a270c49f832b0fe6149c3c689c50762199449a8941051a155c01d89ad13df11fc4f6c85d13d7236445349e7892a250c34e866713ce251c3f985271389279e24a89430d3a270c49f892908ce1cec2c889ed13ce054c0b9817b125e24ac1d980770261279e2a989eb13ce16fa4f6c5b30cce13d427f84f71256250416280530dea18d431b849104420d2c2b849eb8e2e1c8c49d89e983de0ccc18049e791ae204c44a88d310162414467881b118215343a380f101ea0c1c498893b05be0b740f782fd03860dcc1dd83fd126a106413d893693bf12544a1869d0aea16042c384b7128e24bc2c8855313be199c4db89cd13ae24fc49b895302e61c6c36183cb0b7627964cf879693bf24cc4ef893f074e26344f1c2bd13c3073417049df8aa605cc19585bb11a6202c42c8905135a1d1c14087170e361c8c49b895312760ffc4eec1f10609276e2de89d9902e236a4ebc6c513ab1f6c37849d384ee0a1c37a86c9126d274647c882a9083210448988d0939f0ecc49749cd8cce1b244e5c2ad0de9272643089c79226223a4e2c78d0f061bc41cd86c50ed9270e1d387f50f19270606c8104937f106c4dec8591377241c44849b9932616fa4dbc2c3131926d641588f911a926ce2dd84cf0b8126c60b9832b083926be448841c935b080c00e820a935702ec23e89a99146269e4838828934b20a44d1c90710b126864898840933f233c4cec91d123521964078864933716ec4ccc837120e234a4cbc18501512656241899391a6264648388a2931b0e9c3fa898c931f09ec149828d12c225544ae86c90a56199c37a498d8d3a1e3425b898b8df618ac37b4989914a261e47c8838930b132c24d498392da00044a14981852a0dde37784d10dcd08ce1bb8227046525fe14486bb0dd9) (q (ReplayFast.packedGroup 6 0x57c0738c5098bf0bd4576874698bb138c24d4c5b9132222a62cc19717d1315e4dc848098ab027c24d4c53855e0352628c103189f15344efc9df1065313600880150202312e4c4847e989308244f68480988f1f543a348a78412217446c88a7188b11fc621c49f090131062a68629118a30fe47c88ea987b0b1c37d4c3b87760bd261cc6bf0f2d2a9e3448577154d29965328480986f0a341c2841c986b15dc347880f0b8130ce15b8b2c98630f140798142947716fc26e8a3b119d30be2918517093530b60bd82990b7e29e420d4c2b94c6082a614c6bb12fe22062f486ea903701d409442ef86ea0b2c20a888d10362204176854b05dd27264e48238937b0f0c0ea8281040226f42094c279376040a612c20b130e04125f0c37f01b62f82611c51f0a56126a610ca7908392cfe0da81d504f22cfa60fc54b0e89205e40b887e983b1c8c60dc7470bd61d0a60ac6571829306655986e4982f09dc3774c158e060c943a44c0f8eee303c2db4c138c9e2e6a608c777181f2dac4684c0d97c60402405c80b106e040a605c16d0af616ea604c8c91115301e00c8023040d30161f582fe9807022c01a84dd090222dc600c91d113d2a264548a8902452b9e1d58250951f05c41c4806715ce08e246fca8f11bd2ffe40b88a897fb0b5c2fe887b11c323e44704bfb820a2fe605e89a7934e20da5f8c54501fd2be65f8810491671c0c4868744901f2354259880f1165270e00b89c3114121061788aeb106520fe420812282832be40a1412187a216540ad811901e6048441f814097ef0f0c2094bf58a36149c24d4aaf955e050a5f9c01902852fc64c4848297df0e9c21f4bed8142053a5f5c46108fd2fa603a80d697c30b5c5f080fe97cf1d14511820697cb0e9416e4be385ae2f86521883493df05641bf841c900f27bc1054805900e201400b4bdf94421202452c8f911492f7632b8bd6938f271c082491b9036246a464c54d102e2322409c81310760402486c90d02062f6e40b883c97b3021c05a49059016241439f4bd78e061d125eac08b01752f4e22a848897a30e8c170473d8e7a1bba5e7c98702052ea65d48102979b05d40814bcb8e36166c4f3874297930f1c17a4bc7814209ca5e2c745159204025e1c8d910752d262938b4897831bfc39f4bbf8f821adc3764bbd8516023405d4bbb88b2134c5dcc4810bda11ea5dbc017138620d25cec4b3173a22825dac73f144328844524bb38b46126a5d8c9ed04152ebe407883902052d660168b59113d2eb632884430a0a1a1437788f51016228c48284790a8e1d1a5d5c72714e52ea64c3820a974f1f041e68ba5968e106a5d1c6ed158602ea574cae904b52e862398488938f106c4ddc9bb106d24463bb8911083921de54788769223271c4884b9f8966209c5cec913115d2e6e37785fd16e623ca5ccc1b106fa0b5a531ca6310b12e5e0a98110972b11f4532ca650dd92e4e14f86430d66140459587409723288c104485b91f2216a5c7c80b10b22e36104800704052e2e049825a97132a943764b879036239c3144b858fd62e0e2d185da96bb18a45ae86e496bf13f43598b5e9703128c3764b7f87760c125bec1d306092dee3ff85dc96ef09dc0ee831116ed2de60ee8b77878a29ca5bac20b0bfa215c5b9c91311bd02be2c085dc815b02bc056841c96e302e400180ba96df1fbc2c285dc96db0b2c1ba82d105e22bac43a482d905a082c409885c96d7244c4884a6f94de22da40cc81900592da63778aa50b792d9e0438a39828628e405d4b6585ea292c20b4b6394461d02539ca7305e92af60f383c505ea2af40a14b61920e247a5afc6290dda2d7653788e696b72d441044b59923a20625abc20916ab18a45a9c855123a239a5a8c85d104300b44098820969f26a405e4b4d885e0b725a5c5211693160c2ee4b3f967e08025a3c797168b26744464b43878a0bd25a0c5190a4a126a59fc2f5167b2bac42a4b3b8a3a14a424d4ae390b22b8c11c4b398d361bd259bc347021d2cd63a385430b7d2cce0c58b1096631b1c597c69b0bc92cb61a681c304452cae48488f70dd92ca6163852b01ad045e1ab8116964f131c37d4b258e161d82591c6250e8d2c8603c84c8963f01e415b80d0963b0acc37c4b1b858a088258cc80b106d2c5e3fa86fa962b27642df4b138f5e16fa588c2c70a3e0352587c48d0c22115248dc91b0f2d2c3637e873e96171a842644b0986ae0452583c2b904392c1606780d7056602a210cc63104310c0e1f383029607237c2fe4b018d9e1be257fc7f115fb1c1c3b048498f5e1be241fc849123a20fa504c80b14112bee46785be95f3212457bc91d119d2bd6377886190c22bce48988f295e3154c2df4aef8ffe176a576c90115d724744404a7d8cca29f2574c86b10a92b9e50780b895cb21e4571c90710c52b86114836a95bf204c4274add8452092a066c0d50976033256dc81712192b660d1851d01a92b5e20d89f70e812b56239848c95a71a744eb484590262112568c2c50df52b3e15581eb043929365268416959b2acc3774acb8e8e2b2641d88d912152b1e33686790bc92b160d182c101ad2b0e41688d911f52b063658abf8d2e1bc255cc51d033e2ae255ec84b110b241c4424abb8a3a068c55cc09f01a92ade409882c956b23f43764ab394ee23d2558c86b10492abe529883289bf) (ReplayFast.packedGroup 6 0x204445c4913825604a41da8588921f29f4298848c920f04ac09483b30b1123fe0bd8299017923ae19588ea91f3202441148ef86520a6c0bc8c2491db0a6c10548eb942e288c55648e9860e088a472c99308f5238e3f6876091bb0a7c65348d98f5e1bba466c1530225231e0ee8208917f0e940944497919a125a44ec8cd113920c64668830913723fc44d4853921e214a44cc899117d17f644c85fc915b226445648c591b2231a26ec8d909b912ce46c84b290232364408462991f218a245ac8f91169203647c880c9177241c45d48b7920e22da40ac9071029202648388089187244c58148ab923a22aa40cc91d103118a64758628917f23bc31448bd91da18a245dc8e90c5117f647285fc9173238c2fe45e191ba17822a6c8c50a9922de461854c89bb22f426e48b591761372458c8b909b922b645f84dc915722dc26e44b3916a12ca411c8b10965125e4568496903b22ac24b402d904600b240ac81d0059005e40a80169007200c00b48119022005a404c809002d33fe1618cfe9a6f059469b46218e4a1882025c55900952af60778abc9a73038c69c499b81ce266a177c3bd05dd31e63988c78954f14245534a6f8a0229ba5c9c7d317252db61de8b6c975b155c5d64d218c923482656c5791959323e3338c8e937b0c444de4c29851230a254dc16715352a5e28f8a9693631f544d84a178532285a52bc5e314ad2e6618e8b98822f013c08b423384f608ca66fc1a31a8929fe0cf8a7e99a3149c66f4cb3868a334264ac1871965316615d8c58990b0d046424b338cce325255dc09d1665296e1578aba8ce319c452d4d65875204a2548ca910eed2ede5db81049ac70fb40a44d6198da17026afc9a7017522a61c68122902f205c4544d5d856a07141114af38e0e1d6a457c4b30dde2bcc4574cff94be29643ff82230df21bec31b8cfe91c323842fe4a7b861e29ea10cc2190445356e37a8cb50df135662ca85b89aaf00ac1044d5583b60c2c1044d5383b60c6410449fb863227ea6a8c3f10299353e06f81229a9b153c08a4d4b8ffe33926a4c6890ddd351e3fd86f89a8b1ffc29985d89a8716042ec4d4185fe18ec17e4d3f855234f60f682209a771ff42b285d69a7305740438103134e02d25fccbf9020534de28580870b2a02d425785b89a6b01a405e4d338da61eb2451cd31016e2166414890710b2228c1058015090534c6006800f041627b42414d2f8d061bba696c013001631ea695cbf91a1134a651b80b69a4f218411c4d25935202da53fc52f0ace175240fc8f9103e00b2526ca4d0285266e2aa85951336040a41dca7f1075348e5db8d0891bf237c2fe4d218aae1c7c22f8747144231aa68fc6970bc934764c48c429a37236441d81029a33164c2df4d179312120268ac72713c92036406801695eb01c43468af50471344e1b982389a232adc05e4d0f803202e2686c373025d342e04d814a975f1b142f2482b975e20aa41bc837120e20a46754d09820a14fc07d4d0795a61792682c69d0de1340e44b841a97b701ec09848db91b62f6c0824d0188a6132267fc60b0bc933f631685e499f714cc0694c4388c2310a67cc6a1151933de38386129887310c5f54cf5841200ac2404cf3810e02ea546c24d151a0942674cce9016928de51b802c99e307ac10d4cef841233b60118ceb817612940594ce9895611ea673c0bb0042040a672ca5f0df5338e19c8ce183d60bf266fc5810d3a132266ec583030617622ebc5db12de175a66dc7fb0df5213e42788d91245336642b820a99af00341054cd589821222669c3a5025d334615a8c86999f0d543fd8a5d0ebd33361f8814e9997297c161821a99930fa40a74cc78ce21222662c00b0209330e0bf814a9983241c451847a997f0e940964cbd8ece1e1265dc50f0b7132e6200814e90f3241c43c4cb7932631aa65ac7f50d5932ce1f4814c94970bd4525841499632a4c3a44c9186863242657c3c70612105a656c50302e6328a5cfcb9f017932ae3fc8ca994ba1bea573c6a515cd329e3eb817b0dde12c405e498f923a263a4cbc0d1132e035a652c7e10d9a1bca4b7c4b7093525164b780011289328e2de85390b8132862418c9f8a7611f264eca5f0572088a64dc7e30f5931ee63d80bc9933120c00f8478992f2d3c2404ad18a562b4264ac2ad0d92324e37984b90df13246397875e991f0b14646c2210c6e1be2645c9ed0409322616286f8990f070c10d4c858e5e320e0f7830099031f3c61a4c7f8e120b7a5b9c5fd16e6228263ec04f163531ee4d484829807244c45784b2946b141c0208a3488bb11746014c798d8a1eb43d383f70ed523062a688c10b75231e463854c93cb164c4f285be93bf15344ef8100933f30e44cf85b69027204c4444c778f762a1263ac17915ed31ce16280d498e305f40874bc78d9e2f1a637c0ff000a040a636c9b501792bde2a685bf11832bdc4604c5b85960bc261fc6cf0935249617a8629187e221a310c9250c461884604cc0905e9249654287970c4e249462d82f48283059c0a085be98d71204004847898d30d041804a718a9a29c40a14c6781b6048a632c2890835300625085be96c31efc542c54d0f2e2d844614a6f81220a2c26e8a6f0dd9012e073804b0a9a120460088c091cf18a43a38a8511cd318e240898902052d4e3148b53040d3186613841698a3))) (q (ReplayFast.packedGroup 6 0x3bfe1ef83eb0ed9382e3868e0a9d1f05bc7474efd89d21bc267bc66f19ed319e0b48c669df71f1437745c18aee170277cc7fd06a61d8277bc8d3105205dc75180bc9deb1b2c24d4ef38b2e1ed42db4ef189d21bd2777c6970fea3bb262ec6fb18ba1bca776c6fb09c61bca775c7eb0879315662a80d49dd30f140a14ee781aa06440414ea58dae0ffc7524ee58dee17fc37c4369849610ec3c28369045d3b8e36586f89dc31f643b387869dbf1c343c649bf937e08026a3c2c71a8d3b762848ed0997b1a5c65e4edb941a220a76cc0990b3a050a65cc5a719713b5e0af8ed581ce050a769c6af11553b4642e885f11ae23f42e084ad0ddd3b3e2d184f29d9b1f3c1948179186d3b2e2d185d89d930b1c0d187ff01a63b1e27886f89d8b16542dd4ec382f2170255acab510bd35660b08d589d830fbc21e4ebf962a03fa75ec21d04460ce40fc4ebb843a088c1a081f89d7319bc34b86fa9d6f1abc37a4eb5857e2fa2759c33f021d0c0e0f883029d6303fc4cc8ea29d5f0b1c7344ead8d421bd2755c6d504e53aa642e82069d4f163c2dc4ea5855609ca751c4a5095e1702750c1c504a12c5658a883c9d3f1fdc2c285d89d3b129425584829d371d9c3d44e998d3e262a4c3c987040d33ee0d18cfa9d2f1f4c196841a9d2b0b1c749c7ff13153a4604c859d09b93a3e1c3841c9d1b1fbc2ee486190c20dda745c7db0df109d61398275054608b2501c33914053a263f486c519261be428f849a9d0f18f4317821c829f02841f6814e9be70a146f94e85875a0eac0414e778aaa058473b4e83889201c40df80169d031a3c37f88c29cff26246354d9b9b361d1a73ec6390eb139ee3d788e68beb216c47b85f49cf30fa40a44e7781ce040a73ac6b503b22d5a739c355087d39c63298291036a26b2737c52b058e1a6466d4e6d8dfa230a735c5770f8e328a734c69d0fea262a733c3ef0da609ca732c0e701fd2dee0ee82068a5b14b45bd4e63835e230a730c6410415397e3ce8732999b169c6664e5d95c6080272dcb87113e310a64fc659193e392272cc23915cb2b9416b4e578aea04aa6e3c6471b8d349e69386e885c707241714e55851e325a729c2c314be324a728cd711c9f18d4378473d817a209c41788c311fa1cf2726c6770e561d7a725c7fb14ba1d7c31986f29c9319642414e478cb2310a63dc0410caa31ea722c3e90879390e1d4812e9c8302f44148991194138fe2cf81429c7b1ad43a38e3b95662e0271cc579115d38de14e803f0376194c4164e358d3e0eac1274cef806620bc42f8cee906f20dc7124e33841217bc1004e318d8a1be2717c577194538b61418cea9c57081c2fc87449627164c5894e298bee1d12713c7fb05860d4c64986330ebd38960758102941727642dd42358366282c11a4e2390b62294105801508fd388650682389a6300fc6988c969b331a846cc48599a62216405e4b359322229446989091669316e3938c5a9c3f24243a24e1d93b22b6c59a4e1b868a070c1714e198fa216fa70bc82f0a822c5270ac0bd17f220bc2a28b149c27344442e4e1197f2152464b4e0f9822328a706c6a90f192ebe52e8cab19261a645d74b1b94be2c6a6faca5d1be9382e1d9878c9c1307745ab4e0798561bb2702c52716f520b641680bc97b70ea45ed4d77932616da696c72f0eb92be60ba832d0ac634b40828af91072003c6bb4e038d22359a700c6a1139937fe06e8327020926564ca85b895570d4c5554dfd905202da6fdc7fd164937e63ff82bd0d3637de53e852d0df537d63fc87609be7191c0ec86b50412298c5c0cb810dcd33ee1638cfa9be327446754ad78e320f3456b4da79b4e02f26f7ca210e9137b62c0878c9a97149c6a54deb889a35c26a5c2c30d32352a6f4c6ed0c3e1d1a6f3c699057233926f2c2c319c9378e0438818964b0d245924de18dde185c3754ddf86a219e46ae4ddd838a184a5f4c19117d1376e6bc88570401374e6e9820a9bb3215c1024249849e182c1244dd7922e1dda6eac7d7053e35826e9ca8710bd37460ce834717df1fd45f74dcf930e08226e6c063036608d26e5c1c50439372604682830175371e0ec820499b719bc66d48db91b616fa6e2c6070df5370e3578b869b83071c38686970c2536fe035868d173d36f64e888f711b936ee0d7820091c71c1c4714d0f9a1e02f26dcc1c5193936de56d87449b6b061c6b14ae7838a2b9a6d9c181120d36c614d8208918f0c5c4634dad875a36b26d7c2c719b536b62c3878c9b572a4c5564da9934a08226d3c9a9184933664028cd89b4b1a8415e898a9b471a1c0df88b89b43068c3fe85dc9b3f06440874d9d953a20f26cdca2304152c2e2c38b0a9b331b2437a4d9784ee262a6cac04302092be6022832d15f1364e2918a7d15a536461a282208beb082c2fa86ee9b1f0eb41d287149b1b0d4c3fe875e9b1705d4031829317f52c2e03d8b0a9b131fdc29382c31b0f1a746724d85936a02d26c1c48314422ab26c0c32b155935fe096812b076a02026bec533058a1fcc37b4d7b8e321d1a6bcc071036620126bbc9d1017919ee29687f90cf61bc26bac28f040935ce0ae80ba9ae314b453e84889adf16146b6c3b5025d35ae1628a5f0fe61bea6b4c7d30ddd359e2fe88690471351603a83af04a1329e3e98748984b120c30d847a960719fc0298492923b) (q (ReplayFast.packedGroup 6 0x3f2e4a78fc98f7a254a7e3c153031206140be8947125624bc04589450932250c285857900d216f44da88fe9f8b01545844fc1928e164c4948019004200940428fc11f423ef47e18c5302a625040a58abf1262250c04a8f9c9f4324a438b87270e4a1c6c49d894b129e0cf417f830307d23e82629c9471f82164c49480851f7a3f0c0a9814b1262021c0b08093125624b449b805118a53f0e4948021004a2bdc46084d3094229b27e0c9290a9e15542a9892d129e0d54089819d030e24ac7dfc08712613ef64a3878f125200640108025010a16bc2d5849909c213b44a18abf12823edc7de854f0aaa154c496894f030e0d540894fbd8b2623144918fbb0a1614244958a1f03160b1c53e81490df20eec1f187f50f2624f43b289509f77263c4678af70b6e054c2ba85770af225444978fb9875a04b27dbc9290f5e1efc3dd8a1f129e29f46a386f912560ac47d9c089126d2afe2c985510a06263c44f8fb308f612043d787b50f7e110c3208951143e2afc4a44fb5925202244958503010a05241dd814b0b1e15444448019004200940118fb5127e3df41f4893312761c9c17a898f0632227c7d9894f09021efc3208d47143d3ed649480891256140c2a8888910ba0064010802500461f0c7d8893b1f66263c7d487250e3622944a5894f11aa178c6428cad0b6e2524499892f0aea1964140812b040a01d40da89349f67140c467889f0b6e129c23d4fb18e4e0bd41838311021e013c50c4fab9f5624a27d7c3bb1252286c2d283fd128a025c49b4fad93d6163c4948021004a251c2a888c51f52250c24c8fab928a16ac04b8403126d3ea62a88929003200942818c4308f618642218fa792963e962f189489f47235c04289290116021c4a289310932250c2838fa30296163c2d485a512a6251c3e1855102f616fa7d1c9290116251424c89430a0e021c4988089126e2adc46b89eb003200940a9818902fa251c4978551195a01a4621847b0f861f5c3ea87cf1a1e19042218953143e253c4a88277194a1a5c4a44db5810a24a47be892b0112021c49b8db512613df61a8804f033a043a50dc93b033e2cec4948021004a008c0428a1b021e035408883070a9e159c2b4894f0e460bd44438889114a23147be858f1432052c1558fa192623e660498936943724ec0cf8b3b12520064010802300a2013c4a0893306223df444f89eb15d6217417a87230e52253c4a585690bc6044c4a4834f0cb23e6450d4f7d92760c444a08929003200840128023010a3e6c30a87290c9a11c42f2892505ea1abc26d8887128a216c24c84f31b62250c2d18a1f18861ce42a785571efa253a7cdc92900320084011894b0bc625247cf854f1f36044a7cfc9290032391c5dd8a6c9f3b12644a24f9b9296178c4a486590aae14f44a782f5069e221c50d885b1f3306e41034f9793d62504494802f0bbe118c7c689490a9e15442ac85570a7214fc29e8947125a253c7c9893300b6077c59d819f1042044c042830706860d5449d893f1f2a0bd449288870d5e216c1048db104ee287c3fc8ee49f2b0eec1e2814912613e4e56f8357022e044c4958153031224c404388210286074c0f38f9187763e3e17e893a9f1b118c2404f8b8f7235ea7c4c1d7050a08227c3c625040d3e163ff851b0bb5333e2b58cce913b000401c847b090217b42258617113a17827c1c6cf1f01013627d804d090136c60ef8db099cf2f0c55b8ce69f030ac43ff8ee49eff3d0c09f4f7d94ba1fe43ac86070de13dee23286b31155220644086ec9ef3193c38d89f09eef00f45e64f7582ca03cc5384f738a2200d42404f718fa60c543a34f6f8c0e3bb27b6c2c30ff619dc3038c5c9ed726144a24f69830a04424e3c7bd065a0f2c4e34f678d6e1ee43764f638f821adc7b14f658d6e0a7c3e080b9105e23f47b1c881177d39960b08e649ec31f843668c929ebf126428c8a809ebb178c3168c931eb71ab43794cfd9dca33f437c4f5998461bda653c32d194d3c062ed8f010ba53046605838f0af630427abc31b0e46279c60e480b82be16fc0a088d30032202a7aac6170c3a3d4e40a88b09ea3019401e8bb69e9f1af42cb88aa96d305cc3eb8b689e9b18643a14f4b8a16019447f4f498aa6311a7a3c3e905f93d1607183c901263b5c7a1c81510953d062ce8ed69e7f159419e872d0ebd2fce00d8bf29e7b11ac07588189e772e1c48087449bd3191424088a51322242447a8de89e73164427b88ac9e6f11a40f2809710313cd61f787ac979f2f3c1004f3382fa044a798c3a303992a9e3e58aa682630e940984f2f8a96040a78ac17b1e293cb62bc80691ac13cae3628f209e531ed42e04f278a7a1d02792c50700d602f210cc2b503860862791ca9d10e5170628585c09e431e9c3d683e50ed53c7e52f82c317ea1ffc36386f89e3b019c05c4f1b82ee16fa78cc17d1d653c5e2568ca29e2b1f5420d4f138aba16fa788c09114553c3e3de87429e1b16444624f0b89f611ec26a80ba8f0f0f943ef83970ece10e43c287870342064c351858a9e1302146754f078aee3582098c18102613c1638087429dbf0e9c76f4afd8fde2bf2781c3cb13c928a6047859914512c5e0bb8b169e03066c2c64b17809202ea573c697162d272e36789ca849712ec24d407f8fee0a8c1d586a5038a2b9c12582290eda1e24262858500fd) (ReplayFast.packedGroup 6 0x24dc45588190b3a079c498893b031a414e04d9032a0a313ec49487f90fce253c4a986bd0b3619242ab845ca09f159c6b8484f909e1e5a825c499128a24a4233855b2096252c64190471262062c821904d126e153404b881e99071c5c391893b0672320a825c499128a119c160871f2096411c498818b019a021401688c9209b163c2cd814d07e2254a825c0531252250423486490e3e411c4989043126e025c3609049913200b2823c0950b3a3fe2822c55b067224ec24c8945125200ac0f089370e46410c498859d131e20cc81c8102a087062c04d8d6299f324dc7f781d7040e3e240d7894d041224dc13b8279126a01e467c5041958e40fe029848ca00324a40758153093240ec4a3817702f224ac49f809d0292052c6b183bb07d20fc427084ed09ce24dc49d895303c21c9c7de82f52002221c445846b08c2216c56d894b1282178c4a48455207a253c3dd8c1ca07b178c4a48669091a351c029894d1266194c7c4503b893224a407581530b4a052c0a680850142027427283bb126e24ac0ba8169127e24bc1f483e307e23a7c49d893d12a625440f087270eca0bd4443888b103e2a74230854112821e4c3d787b11e0215944a75029925238940a980eb128a126c233903912620ff481982fd013624ac0ba817702d224fc4a3892f0672160c499812d1fde10a4814503982a639dc0ae8155128e24ac49790378b0640d603b812aa0670ff40a45031925203ac2ad818f031a24fc495832d205f00c45e6502b893202844a1814902a2054c2c785a50b52251c4a987bb0e3623042508af69d5724a41fe902b08d6119c4a5894503e20284755502b9252156c1fe832f2052074c0f8894b0e3e40ac0a4815102a6163c816cc4f1c4940a649483fd060a1c5c81489530e62252c0ef902b04e61e940a8502b810a028440f8821128a153426b88bca0531c5c39d878f0e6618b431982730142251424d859b131e24043a387af0f72324c4a6502783a6027c4a2809b1262167449484670ab62614071832f03be076c4a5893b0bc6252481289530e36263c6288901127e1d1c3a282af0f721ec437e8703129a25444c68938a04b0ffc811c731060940867f7901d203f1d0429e8748a03b0c1c18c832b127624fc3988302a03714042868a6ca033077c7d34c378656106c20e83bb079a0efc1e4837312a624f449b836d06d61d9c1148951186e24d2809c6c514be18fa802c7d5127d3eee49b83fd12753dfe449885b1c6514de4e880ba8a6b14dc24c853495ff190c3278fa6892f125c2f043718a9e0dc44a38a6b8342044a1b8c2650aa6253a132c3551252291c4a3900502a6061c0c9819d126224bc49580f11f761654809854f0aa214ec08a8941005e0154550893304ca0eec2138143109a207c0ef81db1296324449d42659252054c07885951266405446788251542405c40f8f7f109a04640a1893d04ca24ec1ed83d712a624dc3f28761148a1794306860706e202ec13b829d194a25321b8c4f50a1629ac5d0426582a60bfc17e872d0e5e254c2f281f515fe25443b487b50af60db41b88ca3085e10ac13284f50a2633f44a6501783a6076c7c7501594a620640a181d303b63e42809c5951252143c4a0856b154204547e2802f126640448048467128a12644a1850b0af201a46c285b8a023165441288cf1a6e250c24c894509fe16fc2dc80bb0f5e15ec13b829d12a2253434e85230df5143e01a850ea00b291c49483550226043c2a7856b005e250423090111262401402d8db520021f941f8814d029210f42d482a9014d4046523894706aa044c2b58941201e24a4230810f005e153c0788fbb0b2a143c4958f7d1266403444f8819131e074c0ed87171aa9403e28184f714d940362408bb90c9a3e9a287c59501e21184287816520122094467889f1a6e12045dc8943129212644a2900b8bc63d544a5500981e2294c40c898f0286074c38b82eb1aab0c0449d4a4786aa06842b4811287cb1184078843d087e0fac1f783e5127624dc49e81e1103e2064426854d10aa291c3948119129624bc2f183a9074a252449a89390cb209e46aa4fbb925203c41aa80871b6a0254049892b1266251449b819d055e044c2a785690ad6251c4a085951f76254c803c7e51d813eee24c89430a0624a400c80251f42263c7dd889f0f7e1ed42408e47129a25443208eef12914016017900312a640047d080851f7a052a801c7e507e210f40618148a003251c49489530b263ff41f48ffb1fff03d449d4ffd829a052427785aa9ff724a41f483ed127624dc0f087271ff3207c2a64f1d852e3c727fbc06712693e966128483129619547d24ff58786078c12d4ff38d661bb27f8c1530836104c3ea837f128e06544974fef8cae192c7d34fed929606e47d24aef97ea2bba7f5c9490c8e3f3a7f4cb910e8d3f9e146893e9fcb16dc2df85750aee15e40a9817912a224bc7dc893e98d31c5c3948c6912753f8e599894c9fc30a141408279129a24fc49a8c230ff636927efc1d91fbb193410443b984a2093411483b89fb701ec3efc587025d0a8e1d882a307de1f7c1a384369fb30b1c7ac4fd7879a254a7eac70912a13f4e38489c49af7297c13b8293126a1a844e98cab19ca252c4a787e70c920cb42b18d7b12a53f4632886451f4d3f3e2f1894a9f9b13cc0a5851d126224ac04380f10059)))) (q (q (ReplayFast.packedGroup 6 0x2f0439f893912a21bf42fc82dd06e60ec41d98935125e01cc14a8238a1132bfc494846b118a242c45e87470d6a1ac4183893712a60ffc17e4b8b83a607ac0f7893712960a2435a8b8a9d2f074c2c7859d0b3e16542a18541128a254c4a38aed125a057c844893b03d607bc1a089371296253c14486b50c863a5c44c8896a1132bb4496830712520bd4444888b17862b6c07f8e25007200c44a0892b0a2a42144a78565069a1f8c49c85db01b60664497508595fe3dc2576c307067e0d5c49d894f05ea2bfc5768f70a0d3153c2aa85530aa224b4834894e99c30eec1e283c91276338449b4c558b2a1f54494801f003a006c00c802f007600cc01b8fef06562504495892d210a422449d8c55021e0644497908b07760bfc38b89f0a117059c3ea8143149a212c1b9837f14ee24e4556907d8dfa0b7262ac929007625046178037125a00cc49581670b2a006c00c802f066a042c49c8c55149a0df41bf89351d6a24ba62ac929007625046178a7d006624ac01783cd0792254c49b86cd20fa41bc62a5089805e421c4a381670b2a1f5400d801d003e420c49d8019022204540c88307067e0cd4497893312720dfc7f78a4d079a0f244a98937092e253483e8c2f2111125e0b385950faa0a6c4f788951122225c4628a771c3a1c7c60a84fd0a12125a844ca7d0d9a124c83786f50c121152843c567033e0442841c723062a421c7f78aff126625341628c2f211224c41e282f5111223142c7859f0b2a254c4a385670fce420a844c185022203542b3809d0136251c4a289370b2241aa843c3150e46421449881850222159c4a387d5188e27d461dc9010b1e2bac61d814ca10b0c5439183c505ea222444588c515b6163c2ce85950e8e25144a387af0a3a159c841c19f0bb531662f18949003e006c0179043126231644968265033a3df454f894f0222043c499893b0e46153c183834700763fbc49c89410e06159c3a28947121616544624c59a08624c415785e3003e006c0178039006e250449981ed0442280c10e830706a60d1449d894f12720744391855b18b2126c22a846d0a32123262cc499128a149403c859d158a31644648947125e20f406d8e64a10300bc0198031126624b483fc3511a7d41f615682b3126600cc49550778bca113456a507192520ac43f48c931ca6297453e8933129e250401d855320193eae2c885bf11aa2294467892908ce12544a18fab1256022c45a8f7b0d5e185c30f894d15ee006c5158f8d04ee250453e906e9f5741c44a985910b7e234c58c85b31252132c83b8085003202547e1907b12621c5c3948fab1276052417f8185060e389449650778b2216fc46a88a5119e24a423388b520ee185c30f89411f1a006c57b507b9252021404a893120f3100c0a850778b2224a42338495128622d47bd86af129a29f483ac2b320dd342e0a9816702f624c4685892aa0e31c942c8892908ce16fc7e18f4f119d41be24c89450b2224a42338c930f5e41bc37a84f5185e308c4a0892b0aa2022c01a817b0b7e235445288b5177212044a486171f9d41be3d78499128a164449484670d321a7426386a1098625242f28951126a0e148378f6112a641c449d80f5078e1c9c83a854f0aaa154449689411f8a24cc18881db051a292a83ac5911252119c45b8a8511a6134477985bf0af6054c839c12b125d41c62c8892903e21cbc1808305060e0d0c1dd83fd125a24c40758179012a2932837c7af0b6624a4203894f1002154c832893b20db07c481250658e4603d418a89e718351376494809708ce1ebc832894f0aa641ac49d81ef0c7e1c5c39889530d860f2c26e506b8e4603d41e181e1062a3022832c929012e119c3d787e1190a254c49d86c307961c9c26ec79709ba248a831c5e3129212644a281ed0c6e18f40f78929126e24ec1e1809701ea1644233906320ce2534832854f0aaa154449690699f8a2502833c7d70d7630a445588f0a0cb12644a28c930f5e1f844a986c30e4e2a12831c499128a13d480784fd09fe25044a6892b00a6123425f86f4a0c30c1c189831f127624e464285e520bf071c82ec70b05bd361e61187db1b0d416e7e8855f0901355659d8bff113e261430a85e51252118434c905b1aaa0acc16289371266025c0f2803b0c9a2e1c2a5802c9aab2294484889f0c2a24a42308cab20aa253c3d787ff0fce1c7c32485570e8e24fc3998b87060e0c540e98d54a0b71abc36086bd126e254c15987e70ded41565fa89290df6339437b8cab0c8224cc357894f03be414638f8b86881f414427d892901162fd430a85e508c2054c2079055113e264445588290d5e02ec82cc2771dc94156207815320a213ec494808b130a18542f2869908c2415413b8a3f0176185c3118825090214fc40c505597ea24a423086fb195619044a785570901103e0a9905109f624a40458bf5130a18542f2869908c214e42a2859d1262063c0c4893f125a103c8068481126618746728f3d04ee35ee41280ba881f2fd44948461113e22944c888191072242441481df179a02ec499840f1af511762ac8929007203ac23086b31fa213e4240889f114a3cdc41c893720aa24ac045845d1032163c2ce859b03a6079c49889531276100c182814d0e5a40c44a7505592523cdc49b9055010a136404a898f12621ca40c69057a06624ea82ac9291e6e) (q (ReplayFast.packedGroup 6 0x24dc4e689329233074c24d819f206e24bc4948cd112a220c42ba84c31d2a24fc3e489f5070e1ddc49d8919122a231453b87170e920c1c180483183a6067c24d8929106224fc7be8e05165224cc086901703b6075c49d83e7126d20c64a885e3129224a43e489f5127620c44a9871b13ce2f02418c19f0fce31e439885dd0b4e0c040868b048bc319543248fa681c31ebc4948557128a11640758039119223142a6883d12162294853894d0fe61f9c3ff895112a624fc1968f0f14761d1c0808c1b0e02192407088310bc1429e2ab845915fe13e42404a3b865a05ac08145d58bc6252c494846b0e3e23a44a2867309361a645688c2308e6428416286f50d5e428c4a08a3b0c921ebc39d80d501a6013c03b84c5125a15cc49780eb214e251c6a587e70baa24fc36c858f0b6227d482b50a78b22403c0b68af694771ebc0a985c9128e16447e1900f1475428e029867091d30b1461186730bc61cec24c88e908e213a427580531dca1bd406880d50d36182404185c9160606442b848e98932250c2f1894b0e3e24a42358c230ce6428485390a30d9e027c47484f30b1e263c07880eb01ea24c4496893b030a40ca851c5e31296308c30490411282192434b89510c0e19cc850871f125211ac162893703ca428c44f88a512122e1c3578ee50f5e1d1c39f83070e02424449c50a792520b1461186730dea1bec27886cb09da254c85590a701e203ac498892d215b06140a550ab8b26167c4a389310b92052a853c6731846428424c89430bc6252c38f892908d60b144c7889f11d224dc85186f50df61abc27886cb09da1ebc4a98a8507760f740a88930a147428449485e31296182c304904112821924621802f00720874111892d067e07e2474c901113e19cc61190a10932250c2f1894b0e3e24a416286cf13963b9430586090f5e41044a0864918861d1c01788e8a143153c2ab855b128224b402a849098cb1ebc3e48ce50d2e254253fc7d318c9173e1949061126517262e785c902a61ebc3f987e70ff21ffc4a88953129e24fc38d8a7f126206240c68183214224b4495892f107a2c64196855b070e2b6c4488f0f18361d1c74784170dfa1c044a48fef05260f0449c8933126a24f41cc81c705c129fe38d8153125203c42cf83cd2146250453f892b010e050c4258a5316322234853892d00620cb4854c55b1c49429e0a98195125e0e1c20b830706563c7449950a588ae119c279894494ff428c4a0892901e2054c53f8199125a24bc196855b070e105c5268895004a2312851c92901e2054c2308557116e212c0a18bf3010e24ac0cf892d065a3142850c7f90312253c818892ca13f12644a185e31292110c49480f10d8e427c37c8e890fce1f843ed893f128e253c4a8859502ce154428186550aee265284fc27705660b1415f8937126624d404981b503ae196440c8855040929562f1846d14a941c63dd87d10faa254c4a69071127d427649480311abe251c2c1812d02560dcc02f84bb016620a44e88b19112638942a7855b0bba253c3d787fd083a24fa6afc0310aaa13fc6af8e24a11f026c0bf8148a077057c81d89309f273894800815f126135c655085e50ff22fd46fa860d0c0e35c477e8ba087e70bf41dd83010e2e426441986150bca24a431181df03ca423c499893712a61ccc1fe83e707e619dc498893f127a167c7c9892d20c23b5c6288e7710a2153c4a38a9d15fa1e5c3db89509f2719dc30a85e51f262a143e187b7128e25442b48afc9f2719dc30a85e51252153c83489471f262bf4491895121371d943cc50999252294c40c81d30c4a079484782fd126e254c1dd83fd07ce24c449f859f0286263c76b81530a9e425e089892ca11f24a40e981e505fa0ffc49b4f7382a6067c0ca892b125e021c01a806914613c7602a8567022900a684a89290bc6252c235871f00522bfc4c788c9104a227c480908f126221cc49f8f7d1b6a24ac80d8f7312822b1c02a810f1aba054c0c989351e3a24ba84ac54f0aae0454849c0551281423e494846b0e3e00a457f898f0a9a23c484481d303d618a435a8936805324a4013853f0a8a03c44988f7911e224048448aff03a607ac0f78937129624a42ef86b50052252431489210a7e151407880eb126224b419f908f21261f4c3e8893f128e169c64a5093867e2bfc3a3873f0dfa424449c8321127e3df464a892b0b5229bc4a25091838e0b7a847c94b0e76254c39987b905fe422e1dd8c38a1132bfc39d830105fa0ff41f48401126e24fc4a987330d721f4c14485e30dce1cfc2f889489ef32bfc4ce8f7912a61ee46ab82fd07760ff43cb86b9126d355e0f581ef1aad3de620082ff05fa1cc40f58d57929624dc35a8b8690e7217c3e98aff125203c4439893306560a6c3a3890b118a2e2e00f8d5690e724a407887d315fe21cc1e683c919c2254c49b830703d640943a3894b121611ac4624873925203c443987d315fe2e2c7bc894b08d64224462862303ca242c54289370e8e254c1ff830705f93de64948873171621442f189491ef2254c8128731126e0c04049833f1dae24b27bcc92901e221443e98f792116250c24c894508ce1adc5424f79925203c43e98307067e3de449680251dad422e49480f110a221a4845802508c2050c76b894102a624b4846c055021d422e34287d315fe23147bc890b0642) (ReplayFast.packedGroup 6 0xf94450823d0476076c24d893b0d420c1449a83e71fcd0f964a789410aae24a401d82771846391c7cf8bb91286403c24c89450d42131c2618947099e24d4146893f2086068c66f8e0512622c142d88573021a0f9211ec94f0aae24a401d86c90bc6252445088a513d6242442e823b09361a8434e893512a206d45e082070f6240744a9423b84ee252424c809f128609cc1378443047624d4116828d07c224fa11dc94f0d02252434f823d0476254438782e10dfe24e40dc88c283ff1a0413b892904f224d4350869f1286126c4a88b3114ba29f44a789410dfe00ec2ab8443188622844f588c310ba07fc5e8c92903ae12644a182091f12081c13b8283050209e44a681af125624fc49a8c231662297453e894f1282155c621889f21a2178c4c589490d3e06e43878bd1127143464a585e50e3e370c7724b318df22cc477650cf925211844a0846b1296075c1048f8904ee0a0c4a6892b18464336363824794fa1be211fc929005e00cc01b803b125624b48438940828b126449b89290126075c40c881f04123e24103889f109a09dc1418279129a06bc49589351846068c865892f219a433c2c785a309da051437b81190d3e08fc49e8769048e0dba867c94312522bbc2ec854f0b1a310c34f8df7128143360d1849901a62a34277869f0b1a1762865c0751ac9432619e82fea18f0d4c3f2843ca18b0214494808b0112251449b83ed185b16a40a84c059252008457b85bf11aa22944a18fa91282315c4988019180a24fc861892b185a24cc02a810f218a05f44a6892f053e3cb2616c929218624ac0448937003202147e38113029240cc2b583bb1276253c18a8c2ca18b30bc53e849b022a29542b5894b0e3e253a861c185218301440874c578b7e2354452892900422bdc0428087012a024c4958945126e12644a190bf1f5224b44a08c5700a214644a6810f05661b3c53e819101a2295437a8b2f010542fe85c893f125203c42aa8fe52166234c00c8b191cee35ee19685cf129d315e24c892901e235ec00c8087012624ac49b8c571282014428c81150a9e15ac57b894f0e3e1c6c391894b12a624ec812863114a9315e2a88fd118ad42f627e850914d942ee4a3815302ca0584495892d0226099408780510ad942e649480f1180a24b42aa85bf15ee234c4678717163242ec0428019010e02547d080931cee24ac4a28953126e1b5c1f782af05fe09cc49d83170e5242e449950bb94a61c5c49480f12012050c0178031007200dc1dd892b128224cc17f82c1158e24ec11083d70e5224dc85cc1ed129542de3e887d7216b253c132893e9af724a40788c05127e42cc2a790690aa204544998941005e014414d90151af624aa859caf702821c5c1dd83c520ab0bfc49d4c0584ca0dc44a78af70e2e1c6c3918953180a24ea516c56f00a628b48205051925a054c497830706a60d0449f893b01da2f82810c37307020dfc4a887df125d3e5e1a089329d73178c4a5892903be07ec0878113005e153c75c892b00b60a642b58567129e251c7f7832b0e3e288e1048a23188d3ae601785e3129624a40ef8051128219347cb9021129e1c1c75c8205041206bc18e82df12713ae613b829b129a308c75c50218bc6252c4a0864d0a9e24a423581df0e760cac38f856d1b62082459d894d04ee0a0434b86f720aa24dc366890112a61ef43a34f979282153c017892908d6217442a89eb1f2e310c8078943128e12644a2856909a241444a74e4583f611842f085e71c8a242460a8bc112722544810893f13ea0cac49d8749066a1bf4858c2dd05be0ec40e65021868e0e9c21f82db05760732722c03b08c2178442d88a5103e11fc07880f50bf624c449d8205040e09dc183832b1c8a24fa5e0c6ff17821d2438b871b0e460c1c195895312760bfc1f5893e972315a44a785e312921bfc2b389411252118459d85e10a9e067c2ec87af215e24cc810803b172140862f189491252118404280211f3e052c44f88a51262263c48480930e3624dc8108952a15f24a40278f7d021e24fc19f8c4193ea24ea5c8c7af0ad2253c37f89290ace25042f0854f172224245e087490e360cac4a987eb127d2e4623085e110b6229440f847f01e203d42fd89311276081c64a8831865624fa061c945099e134426684951286134c061894f0a9e159c62089410bc224a459d87a312a2067c26485cb0b86426c4a585e3131620c474a894904ee0b1449f86ff12661f24195803b17221d2284dc9290e3e426c0e981e703be0074013893b12660cfc1f9509b917a18a4462892101e203d4498893b029a0fd420083bb127a426c4a94c4192821784494844108a6178c4a5871f1aaa2fac00d801d18811e8e0cf87f30d3a33442c085d90bba159c22985e30c06183437886fb0f060acc3d186d881872cec0cf85690ff21774261819f0ad2044c1a1893b06ae24cc132893f167624a40888cab03b603d401782770566030c40a89371f2a21b412d48319062253c2b487f914ba045c64889291266076c49d48318bc6252441886551fde25044998053210d20c60cf883118f3153c2ab8919822201444a048319252009c4a28495128633444a885e312921bfc26684cf1676067c48c88310d021a4474a8935127e0afc3e4898b0fce172c4a98113060e2f2a4f3c05f098e01e474a8935127e0e0c11c827b051a))) (q (q (ReplayFast.packedGroup 6 0x14c5d0894d1256153c2b2901b01164284862c94f0e3e153269dc52104ee2b1c7f3894d1b2224ac80d8d3a9b23178c02980d7098201e42468e870c7a36440e84d3b92560a7414b8933126a34ec0a990d3125a05a44978f918b0601ec0954d3b92560a744998ac709ba24e4145893703da24a48408499128a022c23382771a76063c0d0819b12620294496892f01c6167473380db12a61adc45a8839109a34240a18307061a3e4269dc929158e24ac8408499128a022c2338277209a434c49690c50a9e156c4a78d8d0ffa34ec1a9872b087a0fb42d850d386a243362b38112a09b16748268930a18b24a407590a1107215347128717060e0c34181893aa14324a44a28467092a126c07582771256229445a881f0c46227412b81d31296250449b85211fc224fc7f3894d0d6e254c80ece6707de029480ac5a702993f9e3ff80b09fc30a6414f82931266253470089349f7f09dc02f8499128601a4258806b125e24d40948d6f06e60ea44a8893f05320a1c14f8933126e25343678a5f17ea2cc437a87af0ff21a6c3bb894f0dfe25227ddc1770b713e66042814b09e624c43678f989f3f02146118f9f0b1e13cc36786cb126e254c0498593126206344a34f9f82a603ac45b898f11a620cc2dc8e25128e173c0d1893e818f00bc0a98107030a013c0cf89311266251c494859508c2031c804889f2019032627d850714d9031e49480c709a6251424c8943019224ac2858087128e38a60c489308193067c02889470a062502063c107125200bc0a98c6d1256067c0ce80c7019206144a3893f1262315c04a80930f5e1f543eb8945126e253c4a68a5d160131b60a98087011624c44a28189030e05f424c8947127e24bc4a182990af201a463685b89b6f24a405d882517a7405440c893103ae076c7dd90169783178c24c846d17a521ce49490c51f7d13761458297126e24d4212c1ed19650b267f7832b1e91032e4a78153158e088410f830105fa109438b83bb127e1f5406585e50e6218cc4a985930592295c2468499128a12fc439894d058a0ab4378892b126e13fc26e4873a17a1adc4f242c98b261f54180871709ea30bc68c894d11aa234c4ec887311ee29dc8448930819710942f181c50c221ccc24683ff019630bc1644b05822a043c0d0856c93e709dc1058209036a075c4f3c935054e24da2fdc277058e0afc49f8935065606d410544cb899621742ab8659125200ec23082771c8e2ee45f589430bf612644a289ad09f20134195894d160a24aa265c5570cb224a401d846104ee27ac7238f9f17722fac4a185fb0bee12644a284f9009a253449582c7056624fc49b832b03ae082c410885f0a9636da11ec2770bc62524494864114be297453e8933129e25042308557007627cc49a81cd13ce06d411e89510996250c42e885f093225144f58adb009a2f0449587c9160b0b1c49f49f394be24cc4948a7d128200ec52e894f0aae11843208277057a0a9c15f893f126e24ac19581d70112082442e885f13d6208456d8beb0a9638a24f3ca5f126624a453e8941007629744a7855708c2178c2298641129224d40e681b5047a250c24c89450996217442b89eb141a2ee45f5804d201e17cc495894719a201dc4f3892e899724a410289ad03ae407449b423d836a24a401d85570886310c34988a113d6230c42e86fd0e0626b449c823b860e0b7a058c5e3129224a44c586810162251424c86c7128633f437c864114be297453e8933129e25042ab803b0886310c45289eb1212217411d8953047a1a7c49a81cd036a22e437e870312720b7c1708307074e3f9c105423d8bc625244a88bc10f8e1f244a3893f0b463caa11dc933129208ec49a869f12a21ec45e0423b8e3624cc3408949046206d435681cd11721bf4381893905be0b8418383a70e8e1ef449f40b18476262c2f1894912522614350869d097e24d44a884cb016224ec582895313e61abc36486350c5618cc31b8937047a0c14180809712660eec183827903ae096c43689a31c6600bc01d848d128127ce5828953099602c449d898b130a1a744a886a1126a08ec2f18949125233f437c864114be297453e86311266253c4a08301036a1c6c37f87b10aae0c1c3a28bcb1212216c4f94b05899602c449d898b130a1a8449a823b0bc6252449487310d8a1be43208a5f14fa18c44998941204a0c1418081b5007624dc2008307012e075c498820701e22d42265c98b130a130c2c7859b0b2216744a9894712621b145d785d30bb21be40c48a7d0ae502c649480f51316261435089350476178c4a480b112a61b1437c864114be297453e8933129e25040da831903b600ec3918557040e0f9642d854c816324a407a898b130a1a744a886a1126a12fc26184c70476178c4a480b10df2297c52e8a7d1266253c4a083190dfe1ec42ab8bca81631c9c3c7892901ea132c35786c90c6a18ac49b81e107b202c42a78489128215442ac8947125a174c2ee81890b6102c64948097118a232445b8a8510e200b445887b70f6a096c01780b1127e251c13c892b158a24ca11ec929190a0c14180894f07760cfc850871b0f6224b40758a8483ff308c13b823b03fe19047f786f9129e1b2436389371fc2126a11dc92908ce11844a290cd128107fe61182771316178c4a4892903fe24dc3648cfd0df2297453e86311282) (ReplayFast.packedGroup 6 0x16740a3894d0a9e0ccc4a78aff0fa631022eac053158e0aac085852f093241dc0f68221060e08740d785e3129224a44a28467210e24b407581530332068c0c6892f127e24c404a859d028e253c2ad820d20ca24ec19989390e062f82106c7af0fa602c44a64147893225142ce8307158e41dc2b28c85069a1244249893b127218e426083c52042036c76b8a4d10961ebc43c87590dfa0b5a085c053158e051c08584990a4a41da085c929028e252c23585e5128e41a40298ac71286126c28c86eb1b0e042c04f80d101aa054c6e5892d01d617540e286110c16020c24989cb032e05fc2b8894d127e24c485e87d7217e2bdc1068c688bab24a46e5892d01d6014c4a3814712961bac24d85190216027c06a81531b0e11ac2f29069158e088c567830712761ca44c78833119e040c07f80190baa253c1a9834d127e24e455e80db126205fc49745d5a0d217544a690bd1c31372e0298947028e252c375849b0a32042c04f80d501a224a423585e520d22b1c0ce8185032224fc498808301e2071410e8223159e074c1ab893b034f420c4a7410b80a6251c0a3894b0dd6126c28c8ac7021603542758f5f161e08741118ebb03f20cfc2b8410b80a6251c0a3894b0dd6126c28c8ac7034e03442758f5f161e088c75d810b0ae1069e49b89291b9624c404980f102a6051c4a581e51b0e014c4a386eb08d617948348ac7034e24d40418191032e24b449f8f45079209ec5f9884d109621bc45b861f04b5069e0e28075043a088c0fc833f0672069a6e5c1531b0e014c4a3814712961bac24d8519128624a423585e520d22b1c04e818b030a05fc068893f125a24bc04180eb0af2071475d894f0faa1c7c4604d8780a6251c0a3894b0dd6126c28c85e5158e163c2c9859512a624c404e80d101aa05440bf84030802020c0fc8dca8dd7126c4a1892908d609dc16082c5056e0aac49f894d126a24dc85e87d70d1a1ad437588fb11ee235c4498d870b1e1654498809d029605440a981850776106c6bd892c9b0f41a449485bf1fca054c496810f06ae0cfc4a7906b1275051e0298ac7028e126c28c8a54828f178c4a48947125212644a28ebd0b22119c49f8147058a0aac4a68937217a025c833414789323af449f8929128a119c4a3859120d2014c5638147044207bc83181ed1276253c8358936828f126475e893f1252251423389470b22178c4a49069028e0d5c19f894f1276202e3ea9064828f0c1c24c8ebd127e24a44a28467128e164429285e3129241a40298ac7125a03ac0bc8147190a418c1a6893b043a24e40e881af163e01e404280d72042361c49881a71df20f142c3880a9b0f0d3449c8947125a05e41838499128a1644834817f013624bc828893701b61c141e180ff12a220cc58c898f11221c9c20b89530fae361c4a64ef9927e251c49681791262069c1e2812f076a202e52687cf12a1051e494892d01d612644a28467128e164429285e31292253c2b887d50922124c7ab86390c6a18f425f84c112761bd406b80d1060a25340a383bb217a202c4984ebd893614940298ac712520b047be8d91125a062c0758a2d098203440548c591a7e0c1c1a9894f208a412a516cf7d0582014c56384930ae20d4c5164c83958e0b042978d731906364424d4d738a5e014c56382c11a76126475e4d3ba0ee126a03fc92921a624b40758ac700fe24ac01889171a7625345fa87ff1bca0b0c37c80b1129617942358d4b1bf2182c4a1849b126a3c0427684f100d629440a590c49a7724ac48b892921a624b401880eb00fe406c6a888251a76320c4a5846b1e7a079c49d83392131354605d80b702d2017c497812b0252160c1d4894300d624d248bc9290112245c49b4d3b9256406c4948945209a119c04588ab1ef6206435b86bb1296074c4a9893705524072641cac70bc6252424c851508da29544a18bc1005e0154029854f0aca24b4495892900fe253c69d82c305522534342901b15fe320c41788fd0dde1ba43dc86af12a6168c2798d51014534ee07584991286178c4a48fe7129a1a1480d8aff190620bc47e86ef0f5e1ee43e2895312a2168c74f892f00d205a45fc8307064e10fc1d389389907137449885a5029a052c1f48085127602ec18d900089bb021c6b9407f9252434c49680eb158e09dc69d849b0a2a01fc2f18fe714aa2f044a4894d005e014c2a785651256253c26e8aff190624e438183270e8a242c5e18103090f0574800893080ff434c4968d3b0936145413b8ac70bca3af4495807f2036121a75ec51500a6296c56c84eb161e3af203fc5e521a624b469d849b0a2a09dc495807f090f25343ff8df91dca24d4367827d126d01fe49490d3125a24ac018894b08d6179469d849b0a2a09dc0758ac705160a5c49b8935038a3c0448b881f104201fc41c860d1df2153c24390a11aba163c183814f020643160ae89309df32e144a987250d6222f43218ef9129d245e4948085010e358c498407f92522b1c13b894b0bca24ac14b8935038a3c04145893721a624b4018846b1a76126c4a180eb103e3cf448b807f104a163c0a7893102ba02d47dfc4af1f7d3c060e981e704360ce449d407f8a2a42845c2848912a601fc27387251e0215343fe855b129d42862a78565218934ee563892901d612644a2852108ce413469d894b0bca41dc2268d4b005e)) (q (ReplayFast.packedGroup 6 0x840118025010a07dc496818504be25048618051060e04442a78bf283ef410c49f89290042008c01280851af607dc819814902962fcc49d83bb0806163c2a7853d0ab215544a982f51282251c445852f0b4a2a744a2849b09b61e5c3d787b70bba16044a841f7a08624fc6bd8929004200640118025010a054c0c689470aaa389441c8833107a216c45289d9177624ec1fe81510b1e263c38b830503ee07ac0f889411266252c30c87250e3e08246d88953129e09dc4a686cd154230bc3f086f897772bac821893f010a2eec0a883bb08060bd4620c72712a52eee2c7898f0e4e1ca439189531296253c2d485e3128a126c4a484d3177616fc4a087cf0fae2a84292895115a625320fbd043127e07dc49480210032008c012808504be24b46bd8bf302a606347128947107220cc80788a515d62ee480689491266178c0f5894b12761ca44c782f50b1e0eec0a84bf3a06605240a5893b0776100c2c789530e4e302212fd043127e02140c290330292052c49d83bb08063ebc7d6895311123ec20fbc08503ee25042ac8551125a251c0c2903302920eec50d41f78a9e07dc496818500a204420fbc10b0a9e15542ad8947129e14bc0c68aa1206605240a581f704be169431e80d319aa126a5d3c18b1cf123a64948d7b1f2500a6494833f005202140128db5127e032c495810b009e2504087811502a606140cf854f1262251c04a8093201e315c4a289370f8607ac7528952819724a40448087126e24c40f583fd05f900a619f892911d200bc08781150a9e2e9c5f9892b006a250478e8947005207bc1808639019500a619f892911d200bc0878115174e2fcc495803512823c744a3894f0a9e054c00f894b0bca1c7c014898f129a20944678a5f1b7224d46178d3b0932250c035850b1a1e39ac13b829312a22b9c49f4bf38216067c2b64ba7867e23a401781150a9e043c0a98929003e0994642856b0ad224fc2f28941128e00d4807892b030a24c485987af216e1f3c4a6895118460b1434b8ce491d30cfc49488e90a9e42541b89069022a044c4a7893f128e01540278153190a06244a0892b0bca24c40648ce116ce09dc14f8293129a24d45fa8b1f8d3632aa474c33f125223a44a78265190a24fc4a585e508d62c7c0e981eb005a205449b88c910da1c5c30f82ff0776096c143828904f624ac4a68935009e36e258fc929190a252c2358c6907e63fe2474c33f12521cec474845708d611844a5894103de015478e810f0196251a474c92911d2074c0f7802d12961c7c46448e9867e24a418082fd0e2e0eec4c788c9113e214401683f31296178c4a488e91262050c0a9810f00aa013c4a0892b159f03245dc48e9867e0c041f9894b0e62254c3168717116e247c4c7890111e2209417e83bb1ff642241fe83f5127e253449b893d0f7a31f4542879312561b0c12b8765128a254424c894319d6054c0bd816f128e24bc2c28d7e8ebb24a4085892b011601542b38f1d02220cfc1a88153031224ec49f893101ea167477446eb8bc625245dc90a709ea13ec807894d0dd624aa1fbc10b128217842ab892908c203ac01c8147128a126c1fb88390466229438d871f0902429c4a9894b09ea403c4a686eb928e0b143f380b08bab07b481243f79af6040c51d8153125e40dc0bc8946846720e441988a5131e133c24041479af624a401c85e10aae12647c98d1d1285042e4948ac700a6042c2979087125a03ac0a3849b14aa252c2f28d7308d624fc6bd8233129e156c474871f129a2bfc3e987471212242c5e188c51f26007431486b5126e0aac04f80d101aa06640c6808312620714567821d044624ec1e28e968467014c0859087125a2b1c2978147093629546b9893f1af617944a5892901d6159426f8f5f0c2213ac119893705562b3c10e80d5044624ec0e98153033206341a68729125e24c449c80db078a0bd44448bc315be03fc07d853917e508ce0858ac70a5e014c0a3849b14aa17942b284df0c123d7c274867b129a139c275860d0c22421c4968d73127e35ec4a5825305121ad475d82b7126a08cc1a0821f0ec21d743f1871705f6254c0a889310b3e057c5d342339252252c0f282531af603ac49d81f90e520f0c10f82f5069a221c575893910de22341be8ff50826006481d41479252014c0859087125a03ac2978ac70932251483b8147126e025c119894f0aca32142488493127618e431a84bf097a07846c6867b127e25346bd83c305121aec12d887110da2b7c4428f4105ea24c4393818d12a61f8c2ee4233828e24dc029810b0a5e2b1c24c90770bc625244a29087125a156c2ea82c1058a0adc49f894d126a35ec57f87d30d0e260447a88f314ee283460e8747194e24ec38b871b0bf207bc182895304660fdc49e45d580a6042c2978ac7093241dc2ea893f034636422eac499128a24a40a38937012e014c085852f158e41dc843892d01d635ec10685d502a606640c6892f126202a42ce83c9163e29341c189348bab14bc0298ac7093241dc1069087125a35ec2ad85e3129240dc06b892f098201e40b59041126a3a1c31e838304f60744110841d0666224449d8a771839051e029810b0a5e2b1c24c90770bc624a44a28467210e24b407582ab03da087411081af0baa320c81b80cd01ae24fc49780850136131c260807902d624c44e6849303a2) (ReplayFast.packedGroup 6 0x15943678f810b4a05444a7893f07760ff438f8d7b05ea24ea371c929129611ac2f2849b128603dc05f89410a9e13d4419885511d224fc4f986e3129a29f4593892b0a16251c2b28f810ffe253c49b8ee5058624cc7f7832f17a12c9e1638d470df22c463ff85708dc7215448080bf1282153c85e901b128e24ac2b2810b129e24cc38f832f15fe1d1c371820893e724044198929129611ac05f89410a9e1abc4f9894d217a406c4a3892b0aca042c4a789330e3e0cbc57f8b570dc61d1a4f9c49b09da13c42a788e9127e24a44a5846b128603ac05f89410d9e1b2c49b89530e4a27cc495850b0112251c01685651192253c2cf89312062052a4f9c94b0d96254c39280bf128229f4494846b0bca153c27a82c715ce254406189470b261ed42a68c53103d030e05f8941021624cc36589530e4a1b3c49b84ed09d21abc494846b0aca27cc4a7802d1fde226205fc54f125213d423a900f019211844a3892b1e02253405f892d0ae603ac01c8a5d0ff2030c49982c519ca02c437c894b0bca11c468e8699093613c427686cf0d9624dc4a9872513e620640168833119223a42cf893f1262068c48c49f3925213d47cc8093031a24c2418c4611cb5030e780894d14ba24a44968039019224ac807894708c211d427a81fb00ba132c06189450932250c62188a5107223a449f81a31621132e32686591f4d030e26989850ff224a407584f50186252c2f281df0d3239bc40c8cab127e215413b8d7b0411030e49480eb09ea178c0588d8712920b1c40c893f10aa35ec4f940bf9e022534064892b201e251c49484610a9e15a40cf894f0bc22c9c017804f12663eb44a284d3099e134405f87ff0fce1fcc2e585c7127e254c4a8832b172102fe2a7900f128e15a44a78f01129a2c9c01780c91256013c4998fad128a1344267849b0bc2067c494846109ea355426580b11296179438f81df0d323b94314854d018603c407a80bf126224ec65c90330db1132e163883109953eb62f08f01129a0324495900f128e24a423084991286310c44f88a513d6242442e8f451f5a0acc1638937127e0cac5e84fad8bc23c044a6892908c213d4058894b03be43427a2c7ff10623be2780c50509f229b2593d00f128e0324495819f08ea13d47808933058a297c06a8b2709d611ba780d00f128e0324495819f021e0c1c2b4894f0bc224a4230854f1e02251424d84d3099e13447a287ff0fce1fcc2e585c7127e254c4a88b919d7a426c0138b9112953d1626884d3125200ec8078947019224ac0cf810f060e178423084f51aaa132c05880d7129601e438f81df113224d45ab828d127e2a7c7ff802c899724a401d85e108c209dc15984cb126e25240eb85e30412252c42f871f11313556494803b0bc20324495900f128e13d44f58d5510ba252c2f180b10bf62522780c9290076067c08783070bc2118424c8943188622944f5890910ba3be45e8893705662ae277cc7af0fce3ba63a38ed78e36254a593d00f128e0324495819f021e0c1c2b4894f0bc224a4230854f09ea2c9c24c8943162224fc76387af0fce171c4a9871b0e8e24244528c4300363af42cf90ab013a24c2763c49912860324495892908c213d459482c5056624cc49b803b17a239164f68c4296533b1c06a4b118ffe0b1c7638b10964f403c4a380c91256067c08784f50936391449f87ff058e2c9c5944e45928a134424d83070bc2403c4a380c91256067c494846109ea39140788027003603d42a5893112760cd419f89391266350c3a3890910b618a47f682069a871ebc3de87c912a625442d38d429c8b251426784d3093617848078947019224ac0cf892908c213d475e89530fce39143e489510b021a742ec8ad113ae169c499894b126200ec38f81df208d39162f0892908c242bc49989f10e2e1c7c4a585e30d8a252431f81d31c893af638d87bd13e13a5e80789469b9732ac4a74d1d9296189c064892b03a624a4011802703ce24ec1f9833f06820ce46e5892c81c31564230803908ea33a427a900f0192251c4958d1d1886250c24c8945099e13e44a68d87129617940ef86250d3224cc1628ce5195603844a74d879b0e0b140588fe70ff2372e49f83f7129d361e07b893300ba075c49b82b3016217243fc80d5204e253a68ec0c91256403c4a384f51fa2178430e894d129e252c3fc85e3016225241628659126533a65dc8481129218747e74cd593a222946744c69977212048058948913b1254452889d116924660fb8559125200e423080eb0292052c48c895307e210042d38403127e24ec4a389371af605e40f08bbb9c4a206441949198296163c0a481f70ab224a401c846101d63fec49f8d7b1232169424d9037125e05ac71288391066207c4c787270c4a1c6c49d894b129e40cc6428abf926e075c49949198f1e163c2ac89290072251c2d5900f0f8605e458a88e883ef1564494803908c203ac04281f7029624dc04b89450932138427685a50b52250c4a38953157e3e847d4893f114a20e4474452f925207dc49b8097128a12644a18085030a05240a584e109da16942d4894712a614bc4a08fad1f6914be0c2892903ee24dc04b8945010a052c2d2894704be16a44a984e10b1e008400c8023004a042c861805112660c1c08880d50ad609dc4a78fef0e360f94104425f8a9e154448c41f79252))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c0888087129e24fc49d893902a6065472d8723078a24bc4a2849b130a0dfc2ce852103c2293469d89370f5e1f4c7f146eb92521d7407884611356250c24c89450b3a00a449d8ea51296178c4a48f73129e155c2f08723131e227c48090a717722fac375894d07e617dc4a9893f0f7a1cfa7b9c9290eba26ac4a18499128a3a944a5859d01e215a41ab811704ca044c495893f02a603246708b67050e0a7c49b8ef9929a3b5e3fc8b329d4b24a4078859d005224ec04a84610e52079c823881f0a9e155c426894f06ae0994089893f02a633840a149ab9252118423a875d01e2127424d89ab1292178c4a584711dae253c2ab85e10e3e310c44f8bff131e163c2cf89531d4a24ec72d81e7103220c404286af1f993a9649480f1067e42640428093010e24dc49581eb1d493b5e49480f10eba11842b48357022e044c49581531dae021c06484ab016a209440c909903ce24ea4d5c92901e21d7424c89430bbe110c4a58ed71df224ec4d58f73129e15a41ab81129ee724a423085570bc21c8c6218f45914a15324d5c4991286110c494875d0a72150c4d5830706ae0d2c4a789390bc21c0c6218a210e8926ae2cf89530a7212644a18ed7125203c43ae8461021e044c0278569017e24ac4a78fa5010e1784450889f13222dac40c882903c224dc4d58163127e1fac1548ec0935724a42308499128602d47df89aa9df324a4078833f005207bc180859f0e62254a76bc92901e21d742308153034206540cf893f125e24ac0348087019202d4412882914a6264423d8539028600a41e2893a9cb724a40cf892b010e068449f81530932250c18a8723078a261401581db03ce24cc4a58aed128203242ab85e11ee52bb624c8515158e015452a498581e20bd44438889103e2b7c2a081428ebb00bc00d801d00322c544968db7129e26144a08ac71e3a159c1838351067e0d2c088893f127624e40a98189032a1d743918931125e25141e2837f0932137c28a8a5505ea11544a5888b15d62af456d888d0a7242147f88417129a09dc6324985805e2c544968db7129e006400e801b003e00d42ab85e112562cec7be819f127e043c183833f12761c8c4c28945187624c41e282f515da222c4a68adb14be3be41628b28987702744fac5a5029526163918b3b130a40dc4978b431262350c4fa8c3b0e8d2d0e2ce83c502b229c23aec02f162a24b46db894f003a006c3ae8f1d0ace212c183833f0222221449d81890e462d0c4984b15807200c458a4db78ad22c226aac09720f624da5d9c92901d641b44a5846b0bca0ffc39690c905fe0c1449f83070682074c49980371aaa251c3f18bb3129a17ec42e88211b621eb483d86d7128936c62d385a3126202544a24bb38fc62fd452e86cd0de2326c34c8bb29aab24a401b80eb08d605e42aa8e25107220cc42d85fb129a297436687e10f5a163c4c78619041209dc1468ca51a3b1a6c49a4a9b8e5a0d0c17f49b99a3a24b449480f115360f241e683c5126e254c49d89b920da252c23589dd1aaa253c2a78d87868604526aacd1d125a24a4078816713ba42cc6a6c343129d347649481671af615542df88d3163239dc61bc037007200c44998b159282042c49549b982ce00bc4dc892d1af639dc2aa8b14937300bc54d83c5127624a40788167005224cc61b8051128211842a889b9201930de49480f115360f1449d8029126600bc0b3892b017620bc4e889d9112616fc61b853b129e0d0c6db4a9b925203c40b381430282294c29d855520d21544446892d1266250420d8a9b060e00bc0288db712552a6e0b3814314a6223420d8141060e35324f9c499128a166449480950aa6119c07889dd09fe403c4958941021629f44998fef0656315475e89f112a61c7c4a586c520ea24dc0eb82811536206444649dd8aa6059c57b81410e2e1c8c38f83bb079224ec4a589dd126d1b8e30b88b48dc329f461786f08bf7191c6d840c38186178c4a489430942126c07b80bf1282153c49484f514fa1b1c2fd89470ae2142c495810b164e24cc49f8d7b02f223a441c883d10b6276462986f903fe0acc71986dd83ae24da2fdc4f5017e2504061849b14fa295436385e31292250c07b854f0aca253c36e810b164e24cc49f8fef11d220e441e885b15b617ec7a280b08dbb178c4a480f7125213d4495805707e624fc6bd817511d220e441e89d115b61b74058820d0fce3b5c60d46dd84ee0ab47d98cea87e713d41618fe68187126c49480eb01ee02fc4a0854f09ea252c23580c303a6187401181df03ce0794499893b126e042c56383f312560c1c1a083392036253c2b8893f129a23a415686cf107a1be456d8ef8818724a44a5846b017e25042a786e30186253485e901b128e24ac2b2810b129e24cc38f8aff065e2e1c36e86e11fd1030e494894b0dc63cf4575846b0bca126c07580f70a9e27cc49580c3128e15c468e86cb12a61c942c9898e9a3b02fc4a0810b126629f44a184a1093603dc2a784f5164e24fc0bc88e9107a2c644ec889118a63b9437882bf0d2e32e649a8ecd12a1314e3d787e10b762e462c98952818702fc4a0810b126629f42f2894b125203ac07b854f09ea1594061894f164e3fbc197893f1f2620e441e885b15b608247a2905893e702142f2894b0936250c49480eb017e250427a850b0112021c4a389371262) (q (ReplayFast.packedGroup 6 0x212c44282f51ef200ac4999069116d092612485e48b2f1eec2cb87969f4b06c449a4f9986120c3c85a4f9386760bf2771c7d115fe42f42a985950b7e234c53b87470a8e1c8c38f90b91276252c19885e3127230544a44b1597ea06242b485da8f0f24a407a892d162a15647c98787126e024c0f08f99208e207c419889f128a15347d288e90b2a167c32085e11fa224fc4a38953129e25343fe82c317ea3b8a7c9c55912522c5407a87230e4e1ca44a78953129619dc2f189491af63ebc5dc889f1f323e4c49b4faf89ea3c04064894d12561f843628c889af7178c4a48559125222940708bb9103e13d478080c9012a2534495909f12891e1e496855912522c543c3894f0cee03d46bd88a501c23e94823881f1fa22514043894d1256308c15686cf1a8e1be449f87f920c231447d6c595128d35ee496855912522c543c3894f01ea20e44438f930a9a35ec081889f0276038417a4787925203d439185570f0e17844968b151f4a227c4528f929f4b24a462180e11286411c7ce4f9388ea24a407a883912123e4c4a787230aae1e1c2f0854d125a15cc2c785950636040c4a3874702a605743d785db167624aa7c9c8d510722bac49480f51f263e944968e770ab2040c4a3815302be055449f892f06a60aa43fe843f087a0e941ca83bb07de24e449e8c5b12a53e9633b892901ea1bac1328357128e24fc2ca9069201e059c4c790090b7e1ca404387d7129624ac4a681ed18f93e4e33b88d5125203d41838d7b0dd609944a3893f0b2a41a480781670612263c2df89390e2e1ebc3e78fd50eb535ee183867708ea24a407a892d1af63e4c2ac893f0bca0aa406089530e4e167c2a64f998126078440c40c187de07b43698d3f218e09cc06080589f270c1c18b830d1266417c49c4f7983b60c4417a4c5587fe2a6a4eec54f128e165449480f1005e006462a8933007600dc0198941125a24ac2b5894f1fde277449f8a9f12763dd6391831913e131564948019005e153c4a3859501e22c54496860f128215b4807835704ca043c49f8153216527762ca8c5513ba42f44a64ac18bc629f46178d3b0932250c494894b08d61ebc560894f1eea1a5c34d860912a224d426f848d0f9e15ac274893f125a3b946a382c3056203ac13b892b126624dc044817700d6077c5284f75985e29f42f18d3b1582253c3d78929129611ac37884e90d961b3c5418953126e153c2b585930f861c940f2892d127e03ac6d788c9125602240164ac18f5e1eec3e38953158225427b9c929006608fc49589470faa1f443e3893f129a25446178a7d058e2b9a782c7170e464152774c7af0fd63ba2641cd570e7624a407580f7162a3894782893f1d6e24c481c815d2176250c24d892b19062cec4a08573170a11842f08c4312a6227c38d859f131d3c164948b1501d62f341fb892a9d6f24a4075900107da0fc44a2893712a6119c82680971ff5317e3918c5e9d670e8c1d4893901b624ba6abc54f0ab6425a4e7c929005e00dc087892c842724a4499873b03ea0ff48198261029a0bfc04284ef01361ccc4a2892b0b4e1e740198947087a154c49f82990faa05ec515420f9e0a24ec75983070e763da449f83211272043c0898929005e013c02a856d125625040658461017e120444f88a51322242441489cf03a607bc10782110426355c4a585e505be25345c3860717ea3ada4e7c73b06020bf420083fd12a61ccc49b87bd0bc60a1c39f894901761bf437f816f05ba273c4a84f6987d2043c0898c9505fa01542b685c7042210f2782ceb3060e0c5418c831b127e24cc4968db5021e044c494802f00aa03d44a08461017e120444f8819131e07842c7893707da0532759c3071d4b1c5c38d872312a624ec20082fe93571e1c49881890e7626ac49484610aae17845f5804f1256032424088a51212227c7528eb30a961c8c014893a9d6724a423085570bc21e1c498873b13562fac027892b0192120444f88a512120624752898f0e8e009c07a893b1ef2253472d85a70b4a254c24d87bd0f6224fc6c489509cb7396c0a64ea59252163c2a28543029a052c3a3808510323a9449b81e11276396e64a84011cb53a961f684031cb73f2449f4beb8e761e1c49889ab0bc2155c494846117d60624088810f1d6602fc183834b1276120449c80f50e46227c452898f15d624242c78745029a1c0c1dd894905ea178c0f3894a97d71cec3c38931135617842ab892908c211d44a3856d201e04540888481060e0d440a99005166926ae23a8929005e1d7401a856d1ed224aa3c3c5e10aae24a423084750e7603c437589470ada1654807802912761c8c4c7889f120212040178115060e0d44623893e8c1f24a407886eb128e1654014893b20d2042c56380551256021c584894f0e4626ac00f898f1eea24041e283db07a20f5c49f8953127a24dc154908106a2088c2f2860f038e1e1c49c8951061e1f1c78249ab925203c437589470b2a00a449d8b09129e1c8c085892b010e2b1c83489ab09362fac4a5846b03ce3fe25f5c9430a16059402a8a550a2e253457f90b70b7e23544e88dbd177a24fc83f8936961301542b58b08935712644a284ff1252119c04381650b2a03c43919047131e153457b81e1113e22d449b86af20e11bae49480f10eba1bac4a0810b0ace2b1c78e805512563f141838351067e) (ReplayFast.packedGroup 6 0x119c230894b128a2bb44a0439d8e463d244a3802b03ce3efc4a589530bc61ef44a487030e81098e49f8307127224cc1ce8fe70e9a098c0ed81df03ae24ec4a589370686178c836894f1292254c7f787030e361ef45b1874e8e9b3f9c00d8033047e007c01d892b128e25040c8825f022235342b5894f0faa1d347f289ac8e9b251c0dc81b1129224d42f18075129604ac094871f076a27c42c485911f39098e49f8933073a3f9c183893904c621743a682091a9a04427f3c27705320a3414d892b126a25346118be89a9b132c7f789410ad6253a3a6c30702fa06447d989311256151c2a5808705322d6c5708fef1a9a24ea131c26302fa06447d989311256151c2a580871041098e4f5839d126624fc17c8307127204442a7874d1256099c4a0856b0ace253c1ad89471fde098c3ea8fe590be2b6c164c2c91f6b305438f8fa68e9b24cc49f830712720a643a6893b0686253c7f7874f10aa217c5758adb1f6a151c23082c91282159c4a3474d8a9e0c1c17280f506b631642b5846112810e76499893f060e24e4017810d020e1d344a0805112560a6465486411fde253c1a1893b01ea076c7f1839d15c231642358467129625142f18bc1129230bc329894c95c3076c07a8fef129e190442e8871111238cc10089490362178c49a894b0e5217ec30b8f79129a3fd41e3869b126e254c1538ca4873b076c07a853b0a7a208442e888904023de40d883bb07860ef449a8937127a0e745704fe3810a021c04580891262251449b814b02920fe420185a5127a254c4a387c305dd32a614c83070e9e217442a885f156e2bac47e8adb19523ed40ed81df03ae279c49d894b126e14f41a185e320da253c4a489530e061ef43a04fb59f3614fc29e8821010a021c0448931126e052481983bb1ef224ea7cdc30718ba3162654c45708d6119c012894b128a178c24c894912861154675816302f624c44a3904f0a2a16944a685db20361a1446c4c5d860e03c407a854b126224ec1a1894f05921d1c4a387bd1cb6169c4a94c59904202145f5c087011224c45f9893693cf076c0ef81d71276252c49b83430bc641b44a7894912a61ef460a474f935a08240dc90188e9b041c0178933127e0be4183893908ea1184265805b0e6a24ec1a1894f18f2099c4f5885d04c6074c01381d7060a24dc1fe83ff1262254c2cf8ebc84cf132c2308c43201a250c8079037128d098e1038209035e06e40d8827705020a6c4a48935126e253403a8c230d36034c126826304ce0c1239ac47500b624cc2658107005e24fc183893905ca076c1ad8735040e08240dc81b104ee0a6c4a48935129a178c611869b129632a407a87af0ff21f844a3895304be164c1e386208e6b076c07a846110ba21544f5882115d602147ca8f790e523e6a17cc30712721c5c4948fb305f224ec07a873513ce24fc5f3894f06ae1d343a8874f126604440ed802f00a2250423084cb17d6217442a882115d602147ca8f7897d7081c10481b9036209dc14d8949126a2534611869b0df52f9e39d835b0216013c5f5894093cf24ec38b8fb3060e09941a890cb129e1cdc499893518f2178c3168fef03b606c44a487030e8a242442d8207135a316413c89368e6b24e417c893b0e2e24a47d9830712563ed44a389e7129e1cdc39a85530bc618cc31689490e06317449f835112663fbc0ed803303722f9a62ec55302f61f5460e890b14ee22447aa8f15082e09dc14f828705260e044a68937126a2544837869f0fb631727aac0f507760f0c1e28f95126e24c4050814d128a163c23388c493cf24ac49480f50e2e0c1c13283570e9a1d443a7893f1266044414c817b03b600cc02d8fd512a61cac4a585e508d6279c1dd83c3078a3e5449b8931010a02840a68b5b128a163c27f8f5493cf00cc0ed817b05323de453988870f9e42dc42d881f12a2253410080890d2e30bc37d81b113cd3f561e387c314e53ed6495893905f21c5c4948fb31f6a253c1ab874d0ea21d3c088805b1696126c28a85db1782168c39c4fb59f6a24ec07a8717060e24e439d87370e6a178c4a48fbf12660d6c7f781db006606e443988211d513efe07a875d0dd624c42d3814d02960eec20183fb010a24dc49e81e105960bdc7d8c82111110be638b89291f660c1c1a1833f06760be44a78933127e3fbc7d88931029a052404284ef128a3efc495829900663f344a385a712a61ccc3de85e3129206e43818b6313593f360bd85530faa28aa7dfc14d029213bc4a2846709363fbc38b809b206e24dc4a38ffd03ae0b24398890112961b045c34fb1929e3fbc494871701e238fc4958c791f7e251c3ea85951f6227c414d846b08ce11844a6894b128a250461189f314fa014452a4fbf925203c44a78fef0e2e08fc81b8fb51676250c24d8fbf12961ccc0ef85a31f922504238883118861abc44f84f3010a20627e4c051210d3efe398862d12a6167c75e854f0aae2f044a04e3f81e23fbc38b8087053200cc0b18fb1128e3ed45ad81df1296178c398894912a606e41e689ad10ba2b7c71f4fb588d6119c230894b128a250431685150ace2f027d8c0f11fde154c3ea82c90b2a3ec27d9c30702a6064c0be8195032224fc4988947125603c42ca80871f5e24ec1a1833f129e24cc2a987d505923fbc14c8fb193e2242442d8b8a9f5f165407883c50286))) (q (ReplayFast.packedGroup 6 0x24ac0d482991faa254c39a8085011602244a289370b5241e239ac1db10422b845ad43f98a7a24e4131892f12520b2449d835b129e0d5c49981db04ca24fc183823f07f2054c0c4819f126224ac1e2808713090fe61ad894f06ae24cc11f853b0a9e24e4131892f12520b2449d81db04ca24fc07a830702221cd44a08fc912560a646548fe310422b821adc9291272098c49782c9127603d4183873b0e8214ec2ab85531282251c7e4892b07f224cc1ad8fef03b6068448b823f13bb20845ad885d051e081c49a829d037225346fc894887f3154c4a3855712820fe43078e288e8324e4131892f12520b2449d872301ea0c1c4ee893306a224fc5f3837f125605bc5bf8bc9128e1bac3a0893103123efc4a987bd195e22544628c590b1e166c0f0814b128a028449b4bc982de0dfc39180f50faa2f244a18499128a119c3a64bc98e4603d403485790a16328c46a88d311a227444428a77134202d43a1812300460b3e16782f296ff1c8c07a875d003a006400f89470faa3ebc1ce8931126e1d344a2902b07762d924eec73b125224e4131892f059224ec07a830703f63fbc0ed835b092e251424c8943135a04f40178033047e00ec088892b128e25044ee8f730fa2179422a894d08da243a4eec929003e1c8c07a89f113ba317c4f3c58f12620eec0a6413d9252125c4a284991286076c7f7872301ea0b340428025122e24ac2978931012624dc157813d114a310c4a0851900a2035209ec8870a9a04f417a42cd83b63fbc39180f504da221c48482f30e8a0b343818207129221742f18821136311ac4a549ad82a606840c3819d128e24c449585790a16165404380330b7209b446a449783b61c8c07a8467092e061c0ce8931125600cc823449788ce076c7f7872301ea41347ba854d119223143d7885b1116242c17a82f30e8a0eec16582cd0e0224f44d68951072e09dc21d42c9860e0d0c19f833b129e24cc49f8fef06fe0b2424c894508ce2dfc24b8bc912562fcc4f3823f128e1f544d889f715fd2fce24c894508ce3fbc13b8281051a0a6c49b8935129a01e43508c2301a6026c49880f10b3a3af44a986cd20da1bdc4a587af0e3e27c24f3c46706fe3fbc183874f10be216c56d889313ce2bfc62e89b10f7a2d6c4a389531b6235525e4c30700660a643a7885d10be2b6c4f38f9a892f12644a28307092e24ac0198bc8892f12644a284671fde067c0c2894712621f5407889f3092e25325e4c4671fde0c1c14c808b0e9e3f3442f894715b606244f3893101e22d6a5bfc4670686253c19f89331fde0cec49f83070a9e14e429f85570aa625044a38fc9047e24ac0b78299011632a43a78b5b031221740e9893115be38fc5bf814285930d0c4a7833f12663fbc19d893f060e250c24d82c9005e04340838b8305f2155c63c8941195224aa17ccfef05f22fca5c1c7af0faa1f4c3de8947129a254c5fa8b8285f300bc42d88a50e9e310c14c894100a224aa164c49b12860cec49f837f067e24cc1a1894f060e0b244988bc905f2251c0b987d50af22bfc4858a7711ae22442dd89b1082e15042a28281077640ac49b42f98936250c7f785a503120be472d8bf392122bfa5e4c54f0aa604440c489468593250c19d893f06fe0d0c4a7833f12663fbc18381590592251c11f8bc90a9e04440cf892b010e0a6467589a50e9d2f2611f80f10936250c7f7830705f2224c48489e715fe1ebc3e987bd129a254c3658bf50b462f243a287031292178c772894b04ee11ac2098b5b027a15325e4c7bd12a61ebc38b871f0f5a252c1dd820d04ee104a57fcfef1f6a1d1a17cc23f10b622943a78c43053225047e4892a859305642a985950faa15e42dd88d314ee0b22131c92905f20c1c49c826304ca064c19d8351129e24ec4998fef01ea076c3918aff128e08fc5b1888712120bd417983bb059624f41ca8129025a0db42628585093625443b485a30e021fac3d6874508761abc368853b04ee2d5c4a54aff84ca253c39181db01ea3fbc0c985b30aa62bfc42d8b63005e00cc00f803b022224ac4a090cb126a06c44d68bc904f2277449b904312612f263d787d11ee625340ff85e496c7216c1368207122e06c449590cb12692bfe443890905e61d1c3a282cb0f5e1f1c3dd87d10dfa1c0c49e895112a625344a48395197909b642d881f040e11ac7f64263860e24e449f8263067e0d5c49d894f01ea1c8c5f38fb312560fe4136875d003a007c01a8947128205ec3ea860f12620e7449b8bf3014225143a6c59109fe2bda1cec3c3050e29ca136c3f90e4603d41ce864115fe17844a689410c1e015461789310222159c4a387d504da306c3a189490e02178c4a8894b1a761a5c0f3846b0c2e272c62c893710e20f0c044828704b509b6391890b120229dc7aa8aeb11223c5413b8287052624dc1368934873b0fe439180f5073a09dc1438293053e24dc49a894d0e9a242c4808f5515d60bd4136802b126223143758fac8e9b1c8c7a489fd128e1ef43a08fbf12a50fe62a7855721260442136c0f505ea0bc40e981e70596252c49e86c907f209b21cec7230e9a00ac1ce890b14ee22445b189471f7e254c1e387bd082a0dcc1c0812d0b0a25425b1c7230aa63d5478a474d8e4603d47f1874d128e154c3ea8f4918be3d54485474d81ea1d047df882112a622245e4474188d6) (q (ReplayFast.packedGroup 6 0x24c400f8933129e3fbc192813d1276031c0a980cb128e08fc0cf892b1c7e0a6417f874f0776216c4498ff081970c942a987d50b2a2bfc48588d70b7e16ec85e84a1129a27cc4a140c7805224c400f8933129e0c944e78113021e355c06389470ada1f5402882f91256250c043829909323f344a240c79aae24cc4e78fef064a159c4a0805b08c202fc59d900d114a27ac484885d15fe1d3c3d787c904ee25441068eb90bc900a64a7801f126604f449d8ea50052430c49580cb127e031c4a381892199032e1f481871f260bfc31d8212818f154c0198fef064a311c14c890910b61d3a014c94f003e25042ab8029128e15b480781150226031c02d40299282155c00f89330076118419281890226043c05f805b201a2cec61d88a513d6126c484885d15fe350c49f904319f1007e00f89471e3a1bac1ad89411262044c2a781ff0ad2253c2f0820e803f04f449d85b320d20b24498801f0226043c0278055125615b41318265190a24fc4a5817b059a254c7fe87c307760ff449b86bf0e4a279200fc2c9126241a40a981a7127e06140be892b125e032c00f80290036152c13181a90faa1f0c4a78953059b100454d42638a1613fc53641a984c616fc4a588d30bc6321453b8949129e0c8460d401f859224c42a185910b2625144a984990802250c54d850b129e1f5400f81a8859303c42ca802884c706a44a18499128a28ac7d58287126d06a62bc80691b0a328a00fc7d520d2006c00f80290e9a164c4a28953093210044a1902b0a1615e4034893719460a1c46a89d11a1d04f67cc813d126606a449f82cd02a60d6c4a3906904c62c24085860f129e24ac498817d125e0dfc5bf8bc884c704f44998f99059a0d6c4a39069035224fc4a08263022a00bc02782c912550d6e0c486eb12610b26064846102a60b244a785e10faa2cd424042c9819211840a980f50cee0b2404280230116021c7d189451262222424c835b05ea0eec1e381510b52254a1adc7170a861d7c3d78c04859303240a980f50a1e099c49880bb016a05f413b8287053e24bc164893684c7250423081531f3203d42a78109017e07fc4a3856d06b624ac0c88185125e24c41bf83c504c63ebc2ca8a4d216e253416289e686b7054c07a803506b624dc044828704ce02ea1adc0350cee054c07a835b0a1e099c49880bb016a05f413b829f125e0b264a680690592250a1adc0350cee054c07a80230116021c7d189451262222424c817d128624bc03485791baa25341568221044607b44a585e50e52182c17a8ca5078e254a166c1a9127e03d4089810f0a9e00bc02780551256250423080bf03fe251c2b68677059a0214172c02317d50b360bd846101ea143c4988267017602d413b8287053e24dc4a682c91286126c66a84af01422354753814a859341bc7b086af12a60f1c3e18d1484cf118441288291032264467441ff935615a44a741a984ca253c0d38113021e01544a089ab0ad9069e7be892b1b6a0dc40d08187128e24c4287860f128104f67cc80f503b6069c49f826506e2253c24b8fef128a12644a1813d032626b4497413d84ca253c1b88f99139e04f20d3c1a703fe153c29d853d022a044c0d48051033e25042a889468353101c7cc80f512560a6439a8087126205f40c481a883ff3e640ff845708d6119c2308025129625144a082cd0bc612644a7894908aa250c2b58aa10912044c27a85190a2a30bc0a9892b128e253414c8653216e3b445c541ff880e076c7cc80f503fe24ac14c8735130a021c7f1817d126107fe0ed8f9901ea07fc4a782c91262061429790c307f200b44a0892f17fe099a164c1ff129e076c7cc80f5078a098c40f8735110e09dc14d8ae11ef1098e1e282e5012a024c50d8945126e251c0b3859504be3f0c62b8729201e252c4a0846d0ad601447af425f8f5e42dc3e1894d12a6297461186cb163907fe0ed8f9901ea0b947f782cd0a5e24c41e28a1b18be1f544a341a783b603d40178033003e00ec08a892b1282153c2b581a6820f24e41838263125e24a4164893b01ea0d6c4a7826506ae24fc499837f04be041c0178019006608fc00f803b1256251c4a08173154215ac08881850e8224c42a18729078a252c52681430f5e42dc529894d111a07fc2094107927624a41ab893303b624bc132893f06fe03d4183810707f22614297893102b20f1450d89470b2a3024394894b0bc62524560827705362b864a689e79846279a560cf7f082526160ed893f01ea24ac14c808b010e3f8c4a28931093206244a189470352142c2a18c6c820f0d5c4998265127e11ac2338461129625144a085e309322a842b5894908aa2f0426f8519185e041c495894d0ca632a21fcc1db04ca24fc07a881f0e6a221c13b8299053624ac4a68c2313ce15347bc858f07f20f144a389310ff22c521fcc1731f5e26141fc49e78e4e1ca44a9894b0fc202c21fcc88701ea15347bc8faf13cd097e49c8263125e24a4164893b06b6253c1ab893303b6099449f80f5060e153c29d853d07f2251c2a8894115421d04088825f005e24ac14c8fe30e691d0649f892f128e05cc4948307020e1d0400c80331f5e24ac4c2c18512611d0649f892f128e05cc49481db06fe03d40d4818512620f147d782f5012a2bac4a2888d0932137c20b8455216e2b044a641a9927e24bc4a3817303b6) (ReplayFast.packedGroup 6 0x254452e8c23041d02fe496892901d61ebc18f80bf128e1f540bc85550fae1f3c4a7894d12a22974611820f058a0acc15f8933126e24d401b81d703622f3a05fc9290f5e24b418f8b3b017e25343e987cd0f82253c4a88953035230ec2d189310bb617640af854f0aca16144a0892f08c200e47808fd101b6345c68440c39272007c014892b167624b40d485a30bb20c7c2038bb301861cac369809f028a13cc3d382ab0c5e1de41ac875a83532cec49480eb063e251424d8467206e160449785dd0bb205ac06d854f0aca163c6d880ff128220e4780889c828b1b4c59d892901d630ec04f85a3126203542ed90a509e6057c017854f0aca18bc08189411af620e2061cb3b1296030c24d809f0b461b5c2ed84f30aca11c2061c499128a160422e85dd0aca250205fcb3b0f5e24b405f80b10bca3b9406189370d9a1b3c4a9849b0f7a1a646e540c3967602c42f2894b12520c7c0f280c312661d74672810b028a1a644a088330936156447440c3967602c44a5892903ca179411f814510aa1d3c10086410362347437d40bf967624a4496831f058a0acc15f8933126e24d411f81d70362080442a8145129602fc52e823d1f9502fe49682b3126e0b14499823f1252075c18f82bf126a06c41008855028a252c2f1894910d6215c521885d13d62f0c59d87af017e25443db870512a62e6436280db0de224bc81b86ac817f178c4a489331252075c49680bf01861a744a0805d1286126c230855908861964763847a828b24a40758f3d1e6e024c4a28c3b1261030e49480bf0d3a126c474854f178102fe37889d70d5e1b1c4a989450796025c12d4029925a0c7c0ba8929006203ac05f894f0ab62f340a28839107a2c644e88adb112200a44a3820d0ae606a43d787c90fa61ef44a8894d12a62fd453e820f04ee02ec05980c300be1a7466889d7089a1792107c0b11a3e1bea0d4c55b063e06a4143829f126e069c4a641a982ea0c7c107841d06fe24ba0d3caff1266069c15681a880530c7c49480eb0062156c5e6883d13b220e44e8814502ea1f5413180291a3202ec05a8e1d129a254c13b82871d46190449b89430d9a41ba106c55b02ea0c7c106892f06fe084c57f841d126609dc14f894d03520a1c0d3893684271ebc3e487d3170625444a6849b17ea02ba106c55b02ea0c7c107827705320a1c14f8933126e25340d381a90f5e2e0c5a4849a83531d0c3a38c1b0e0217844a4895112821a5c3f98df6834f1c8c38f871b1276252c2ea8952817f24b449480eb006205d4055831f017e03ec08180db0a9e15542ac892f128e250455081a7041a25440d4889313a2083c0428023010e02247f1893120ae24da107cceb1286126484e8944835306a40ff894c841b1fbc2c28b4b1afd07fe1c087cd083906a65fa87f916922dbc2ed849b12a2168c1c089530f6e10720d3c27705260a7c49a894d17ea1fe45a481079662126a05fc92d125203ac0188175063e20e441e89d1114a276405f894b0bc6252409e89411542041c2a78565128e098c014894d185e051405d80b504ee0a4c4e980b1126a1a843d78ea312850516042802505c900a6131892901d600c40ba831f053e1f5c5fc805f005104f601884610ab22b3a083c92d063e24a401880eb017e252c58c8891107227440ba810708ae18e4236863d128a126c045881f027a13d461780bb053e253209ecaa1125224b40ba80ab063e04f449d8c85060a24cc02b83bb0532124c20984c1204104f6045803102ea076c0f08933126e3f8405d8d5f20363be44a34107954224b418f8929006203ac05f894b0bc620e44e881750156031c02b8c851276041c5e08489128a126c25f84670116207c0f08937139a3f844a6901b0175041e27a8c2f129a0a7c05d80231fc5031e2488a41091d02fe41980bf1276031c0428087011224c48198936818f11ac4198839103e42640ef8f96817f11ac575872903ce0bd440c80851f2900a658c8891083a0dcc1bf8129125d007e49c81071252007c4998029017e00bc01d81150ad6250205fc0bf02a6007c499802904ca24fc18e813d1276031c4a38189032a067c498892f125603c4043837f053205142098893112a274456f80bb19d6050c2678a6c828b099449f83bb079a0512063c0bf02a6007c499802904ca24fc18e813d1276031c495829904c6069c49882cd02fa254c49787c30b260dfc20e8fc70a6e224a0d3c26304ca24fc0788595010e26e45b387c30776051654d8952818f054c0c28931018e2504065c56b00a20452063c59501e2099449f8461201e1544806889f17a6024c04a8c57126e097c4a240bf803e24cc0148265127e0c7409e893b139e044c087854f1a9a15a42b589471282016c23080bf201a22944f588d510ba1d3c140893718aa254c3e185930b7e342c82985ae8053007c499813d1276253c1928fef005224c407880c7127e0dc406589cf0226043c0d385671282016c23080bf201a22944f5890910ba3ba43a78277087a0eec1f38cf9028a126a0d3c94f064a032c4e780f1128e42ec2b6859500a224ac0438263034e0eec1f38b67050624da0d3c3711fde0c947828f9305fe405c31d826d129611ac2a640cb86e203c40a981a1032606744a3892f12563b8c2ca8033010e2534287894114fa40445299009028611ac1dd894b1f2618ec17f40c78052)))) (q (q (ReplayFast.packedGroup 6 0x352c61f4029803e24b449c831f0052054c05f892b01860dcc1ba838106fe0df449e8951125e24d408d894f0ab624a401880eb020620e441e89d113b22b6c09e81831ade051c498805f010e02ca09ec92d0ab624ac0a98407128e06ac13187d51a32254c1fd876706d9046e061837d126a0dfc497838112a20dd449e8373125624b418f8153125200c4075813d028a253480d81a7128e155408d87d70206250c58c8ef6834f24a4075803102a6060c6b7893100be06a45fc853916cd051649480eb0062297434f87ed028a0a9c15c8937126602240d386f1035a251c2c28d6f0f1a01ec38381f789361b1c2f241ad84c615544158b16834f03ac01884f517ea30bc05d89471282155413341459252083c7768bf5128a251c0458d5e827b09dc14c8287053e24cc49b894d14be08a434f87ed041e3bb4125824e818724ac0a9892d063e030c4978929006203ac09e81831262021c0d3894f035207dc5e685390ab2050c526894114a61ebc550888d082609dc149829f028a24d44a681ad093507de494808710662c6452988911e82104c20b894504ee0a64149829f0f5e24cc49a894d14be06b65fa8b3083530f341e483c512a624dc5d9893a834f24a40c18931010e03ac0188153063e156c0818839107a2c644e88adb1122051c209841d19d602cc1df87c91286017c49e89510b060e84097414784ee0a64143829f126624dc4a681a717ea172463280b10bc904f6496892901d624ac0188153080e251c0d582630aaa040c41e8b1913b2224409e894f0faa107420b85bf050e0eec2c78591126e05440508944827b24a407580310aaa040c58c8891107a276441c88a513a2098c08d8943093604f468780bb082612bc04283bb1f76163c0a8413d8aaa24a413b829905260a7c4998935129a297c0fb8b311dda145c34d8941027a252208dc92901d600c42aa8103107a276441c82630932251404584670b22357c2df889d116a09dc14f87af12821abc4a68aa11925030e495892d063e101c08d80db035a030c4a18499128a054c494803101d6022c2338d0910722c644e888a5103e22440708941028a107451780bb0f5e019c80d8935129a1a846fb82a705722afa0a2c27705260a7c49a894d0d4217246fb40c381b6054c18f8069018620a44218c67094215f44a889291a1e09dc14c8293053e24cc49a894d0d3e2fd42e48ce481872c646848031125102fe0148153003e24b449c831f125230dc07580bf128e15547128839106620f442d89d915b608344a78147128a126c2c881a91266042c4a0900f018616fc4a682c5028906a62c88929042616fc3eb814503522532109c467201e42f42698941129a206455081d703be24dc4a586c920e908362aa831f07ee1f5457f8932828f0c7c4948c3702a615547128839114a20cc0a3810b15422d04499820d129a0a6c109420d8932250c18f8929186e15547128b19112220f44ec883910b607dc10681a985661b740d4420d841e2cc465c41f798a61fb42bb8950835309dc15f8fa50401051e24c89430aaa24a40758c371282118480780e120b62ee423d8819129a25242538fa91f3e178c23840bf803e24b449480eb186e00a40a98939063e06340cc8b3b126224bc06d8d09107220cc41e885b114a2b6c05f89450932250c0a3894f03522504230855901c2310c40c86411fa2132c049894d126624dc3fc82ab160106a624c8b3b1252042c550856512662f044a5846b0bf6077c4a688190ff2097c04985d3126e163415981a8828f24a461b831f0ab60fdc0a3893312822bfc7f787af0fa61ef43a7894d12a609dc3658246817f007c4968939063e24a461b802902a6066449780db1a1220cc5298839114a063449880eb080e119c04a8f4110320eec1e683c9078a074c0708953126e24ec17e89411766042c1b14029803e24b449c831f005224ac05f8929047a30dc11f894703ee05ac81d892f206e126a0fbcb3b125230dc18f81f70a9e15642ad8941129e042c5508933041a25343fc85dd0bb6097c24d84bd098639445d0425f95422f0427684e70bca19ec3048488841b0a6c20e820d112507de59d8929186e0c7c7128839106620f458c88a515b6224420e841704ee07dc4998aff051a0a6c4a78935129a1fe465580b1165d07de4948c3701d60fdc085894f128211840708819010a07dc7ca893112760d04670423f925230dc075831f02f215540818839107a22944ec823f1266042c4a08461201e2ee423d85bf1d86129c22585911136207211fc23d063e05e449480eb0aaa30dc0818b191122105c1dd841d04ee20f456d883513422bfc146829b0502253c49a894d126e2974611823f125e036c12f80d300be01e409185791285097e04f809b093624c47b08fd6847f24a461b8075211e04ac4988575133508f61b9837f06fa24bc40d8934842715540bc892901d60c7c85e80c31282042c4998037020620e4106c85b0e9e17ec3298fa6818724a4075846100723f4463140bf8f5e24e400f8029125602fc13b8145128e2cec061894f0f921f4c1098951129a15cc53e820e818724e400f8029125602fc13b8145128e2cec3d780c312a21f343db894d12a629745d78ef50df1030e49c801f005224ac05f8277028a251c59d87af0352253414487c1126e030c4a941a994ba083a0a2c7af0faa1f5c3e7894f129a) (q (ReplayFast.packedGroup 6 0x24ec18681e105960f3c0d582ed0a763ec203fc92d125203ac4958031122e24dc0d381ab060e0c9c191894f1266321433b894b0bca11ac84c882500fe09dc13e828b126a25346ae87fb0d36016461786fa80ff24ac4948031122e01fc4a3817704c602ea03fc92b125200c448b807f1aa203244a041a7925624a401889170a9e15542ac855b128e25044a78107034e0cf455087fd0ebe20943978d511ae2406c4a641ab925203ac4958031122e24dc0d58107035a251405381f7020605744988eb7029107de4948467020e03ac0188917107220cc4e8881f1e6e35440eb894b203624cc1f9894c835b24a40188499128620dc4948031090d06ae49480eb0062245c4a3817704c6095c41c8833107a2c644e889d9016a02ec02f827704fa0a2c0d58935129a07dc71a89450932250c2c4806920e5030649e892b125a24a401880eb04ca084c48b80c112760f9c133893300ae0b2416982d1128e05dc12b81ad107220cc13b829d103e3cf44a68467047a252c4a2893103e22f1a168c3e705a211ac2338461129625144a081f109321454182862d14a90b4e133893307ce09940e981df202e0c144a5833d0e2e18b42f18633129e252413a8fef0e061d14484890b114a2f0c0709029128212642728a5485a303ac018881f1072040c0ae8931029a163c2d38ff912a61c5c38d90c9129d0b26133893307ce099407580310aaa14ec2ac855b128e25044a7833d0ffa432480b843d0e5e2774158894b0c8e2532060c92b122e24b449480eb00620b2c0608257128e0b2429d853d0ab2250403f893303b63ec417942c984ae251c07580310206057449883ed1ac602840a689450b1e169c23389530e4e0f4c464888b05e1095e01881770aaa3892060c92d125203ac41c883315d6095c164894b01820f441e9893112a6358c050814d128a163c2d38467128e207c2aa82eb131d0b260f38f3c8427099449480eb0062084c4a5823f107220cc57582c912761ca416581e705e50b26494846b01d600c41f382671266077c164881f05fe21cc38b82d112a508fe0a98d091c4a036c2aa823e85a324a404280871262063c7de81508593054c075803108620cf44a7855b1fde040c75588391262021c40f426787ce338a132c30706460c34499893b03d6097e1f382fc8427084c2f1894902a624a4075803104be24ec1f381f1060a0bf419e81470e2e253c499855b1fde22ca12fc153125203ac01882cb04be24bc0cd8181128e24c42ca80871cee0f44557425f81b60dec684883514860b442fc82d2818324b449480eb05da0bc40e981db0e2e1c8c3938933129e254c154867706a6030436987e504421d7c242863e84af0eec1f78c4105e108fe497819b128d051e19c82fc81870c1c193843d0ffa253a058c92b005224fc00f892d1272030c058413d886a10ec3fe835e820f09f40838934816324ac4948917006203ac09e89470162051449b824b020e24c40ae811b104a20a458c81a70206051c12b81d30c763cf44a541a7925203ac4958031122e14ec2ac88191282075c03f8932816304f44a3892b122e24d40d3892f02d202c20d3c395025a04a42c18080827b24a4075892b0062245c0bb823f126e051449a81a7027a051c13b82a9035a24ca11fc5551256098c0bb892901d600c448b8253049624c411f871704ae040c69c8839107a2c644e889d9035602ea12bc327061a253c49d83df2191092e1f18149029a13bc053423f8aaa05dc49480eb0062165411e898f1ff220cc0e981471c4908f6131892908d6119c4a589450932250c1078213864e0c8c186894f1266321449d420f8aaa05dc0758031020634e441e84af035327646ac4147861a051c1ef893a818700a449f801f125a24e40a980c3128e06a449b8929006202242aa80eb041a389407e8307064e0c3406d894f127624bc1ef90c905fa060438b81d3126216547fc872f136108360758555011200c41318153107220cc41e8b1913a2276405d80b5035607dc4a28499128601a469b892f030224c20fbc4670b22263a0d5c0eb0aaa022401882630a86151c7dd881f095e095c4a188b11f3906a60618947005224fc00f892d12720f840a98929006205142aa80eb126a069c0a3813d020609dc21882a9107224cc42d81b1202e08020d3c92901d6155401881d3034e24cc19181b1051e2f3a0d3c1d3125203ac2aa803103da07ac4a5893b08d60c343948103107220cc40f898f10e62e4209ec145126a24a4075855500620f84131813d028e040c41c883d13a2276405a805f00d6019c4a1892f093225141ca812f0b2215d47dd4147860e0c347c7413d92520214045808704e6251449884ed02a1030e014893f003e24b40618938820f09dc141828b1266253452f87ff17ea1bec37c869b0d4207da061c19b125e036c0c7893102a624a40188087016224d4061811b04ee051449b8283051624cc4a68a5f0ffe2fd409e8106828b0e4c11483e106d504f624c89450ffe2fd46d286a1129637dc20789408237021c01884dd19d613d4064901b128625044a686a114fa1ffc15e86fa818703ac41288291632342407e8307061a14ec49d80c3103102c649480eb0062036c03380b1016620a458c8d0901fa0c1c186853b12762944061c3df017f074c17e40b184ee0a3c14b827d1266253449b87ff17ea02c452f85e50df2) (ReplayFast.packedGroup 6 0x285403a837306120f1c4af829508290b4e00088a511ee120c372802f008a1ae44ab896106ae34f2168c495128a308c16286c70dea1be434087af0fda1f844bd897d0aee1c142c985b711ae22e2164c495128a17944b986410cb219442f485eb0caa286450f897918460b143638d470df228543d787ed0ff21f844bd897112fa15dc1c085930aa2140c60742498492365207dc84101f509b6408887c84cb0a6c282820b13da11f2131c6b305361f5c37642478c9a116c02384f70faa157463588a513d6242442e824684a7010c2af84f71a2e3652124c839107a216c56d82478e8e08fe30c8f86847b13e432f8c6a84271544635420d8e06195c1928f271829041e3da8167079a2d1c08341f786fe037c16b41cf808a13dc46d41b98d320b143f38ce48363116c32284f918d5069e61181278d320b14672411982f2157c3eb88da82172a4c2df410787021f3c20b40db8aaa3c32061c71b0ab639943dd883d01632b6c60d407f96824102014c5750bb9007e03f8029127e007c4968939125230dc07580b1126e410c132893101862504230855901b624cc02e81190996041c4a2849b012a207c41c90391c49041e2ac8c370932250c52d8c43128e229441c8e7681b724a423082670f0e24ea061d04312620994494810b168224cc0618107024e04640d380db209a16542cf8945128e254c0d6c09f01c2296a0d3c11904ca030c0838127208624c40758c370a7611ac233894b128a178c36a8949034e253c7f7870304da387a0d3cb4101d630dc55080c91a8e251c4a68e77034e09b441c4119855e30dc0e981db03be046449d894b07ce1cbc319894f04e63fbc81340db96820abc0758c37103e3fe443d88870a9e15542ad8947129e368455087fd01b606b449d83e7067a10f20d6c7fd15420bcc17a82cb07760f6c49e843b12a60e541cb8b850e5616342f2813f889a2e8206dc75f0eb20cf437e893b05e60bd416583bb127a10ec0a28373072a24d449781b101b60b5a093cb41208624c40758c370e2e14f42a38119103e20e47128e772072251c24d8a5b013e03844a9871b0e4a253c064894a8233074c0ed893b07ce0c12083d043126209940758c3702a6068c0cb823f128e24bc41c8833106a20f42aa859501b6294c521813f028604641dd893d028a24d40d8838905ae041c40f88c903a6076c38b83051275041e235802b129609b42f185eb1291030e5a090431262099415780eb186e009404a89450932250c06181530346065c11f8947125e20f42aa8595018215e44ec88c90f5e16e47d090bd12a6253436b82468187410c4988095128a00940428b4104ca0abc0758c3701a60354061894701c2254c7d0859f020e1ebc3fe894f0ab63fbc4f8410792a6167c7d08095128a0994083854f0ab6176c4a784e71542032424485e5023718343b08759067a1ce2083c023004a03ac61b88c90a9a20f44458e25026e055417a892f12762d8c1f38fef087a0cf44a740e1970a168c36b848509e5030e24c8943010a155473b85951066263c38b8fa112a60fbc36b827101821ebc21d87a91d0a0d9c3b540c19cee20f44ec81610b2a1554600899a816324a403f8029127e007c4968939016203040428097012625144988c3b1232052c4a389410b52138427689531f6e3f02060c939003e24b4014893f00fe02c449480eb186e0304160810b128211842ac80e1060e0c9c186894f127632144a581e51e7a00b444f8107018610f44a387fb201e416c4a6410787d20fac49889530e4a167c46440e19252042c4a08461016203ac61b81071032074c0f281e101c2252c49d88a5067232140a388391906253a083c10b1282156449480eb186e20cc44f8e250202036c4978107093240044a1893118863f444a6811b0bc2253a08dc2c106a619dc85d8b3b0ffa10fc6a38ec9024e13b466f410788c2251424d904d206e3a5c63440c19272007c4968029127e01fc0588253125203ac61b89330646075c06081071202215408d894f035624d486582bb125e036c07d810102da05542a78559128e24c44a08b3b18762a846d0849b098a12f42618ba1151a178c0e741ab84f206c410041a78ca63faa08dc32304a624a461b855b1fde2bfc67c87af0936433c5e84107818224a40eb8323016203ac61b88191e7a14ec2a3846708c2252c7128101128a25042f1900101b62d044a48931125e06e40b090cb128e24d413c820110be2b6c064894f1fde2f5a064caa10aca2f02060c92903ae0c8c0758c37107220cc42d826d103e3cf47f784cb08ae119c4a5894f128225142f18b410932252422a8653207a1b1c4a640b1925203ac61b81530346065c0c58947125e24c42aa80db0126165407e88391066294c0a183bb07ae24ec05889330646075c1368f3d1fde252c4a780b38e5e4322058c92902160ce44a08461201101fe014893f003e24b449c892b0162030449b822f00fe24a4018808901d6032449980b3104a20a458c823f060e0c9c186894f127632144a5846b213102ce07580890062054c059894704c6155410680bb016a08fc07e827704fa017c193830d126a253c49d8eb3190a0922059c0890062054c0c7819b020e24c449780b302363fda064c92901d6022401883230506075c11f8839103e14ec23381ad128901fe060822f127a24dc495892d1252245c01880eb00fe))) (q (q (ReplayFast.packedGroup 6 0x37406f895712b23f240c8807512250fe60008495128a204425284af07f1112e2f1844b12e9117600085e312ea12544a28445093e004c253896b16820fe442e844b840e082c0ec829b086b258450f86cf14fa0b221fccb411786235c1fc89571f9201444b880cf19461ebc3eb8a1f14fa103e15f8b30819f054c0b3817312b6256404e8075019d0fe668483f382a6057c0bc839392b630ec4b842d1836e00042f1897512da12544a286410c2e187430c864d0c96191c4b58979143e2d041b5895705a2127c00784a906e2257c15f869b16620b2465587af0fc21b3c4b8897d12c205e42aa8f0286e30c741be828d1cb90dae4b68495128a178c4ba864d12d62d043238a1f0c9625e430c86410ad6014408a81111502124c1a18153030a13a4304896512b61bc437a80f30f5e2dda168c495128a00042f189750c9a25ac5a08647143e192c4bc86190c3a190418e81b701ba0b444af82bf0d362cc41648cab0f5e1f84367897112fa25840bc85550796164c61c8d9d02090b461468dda85930afc59c4275803e00044b68495128a258c22a89730bca070422482c912d62d04236904114320b4413a8a55091201442a7895701ba0c8c1b586530cae287c4bc86c7164e032450a897102f204145db883d00de129425789d912b20bcc2dc436b8002255c19180dd0a9e07042248275092a25145a0836b143e1b1c5938a1506e2257c038828d19b10dc615f86f50d021a7c4bd870507022ff21b5c32301ba00040e0844904ea12544a28b410d0a0dac4bc80c912e214244778a1507261bf4382897b06e220146bc83df80de0f3e4af89590757065c8654371906a215c47983708727112400088c30bfa247441a8e8300de36544af895902a6432a1b5c703118620d44818c1f020109d624a89450c8218c453e862b1542287c4bc8685064a1c0c4618857110609d2168c00112da12544a28b4108da410450c8449038200bc0218a8114aa243c4ab86411542287c2b389790d0a25c438187d11186240c10642c9803e00044b9844912c6070416482d10726286433b8a5f12f2287c2ab87030a0a1a1446188a112060daa1c9c001092a25142f2862d0c5618c41648973089207040238393075625e452e8a1f0a0a327c44f89eb15d6217413a830706160efe180896484eb082c13b828505220a6c4b0895f142a027c82181451cce09d44ad896712fa0eec1f3896501e6316a1d5c3250e06230c1cb43938d02128c3428693193e287c4af88a514ba0afc48489791eb20d9e3d7820c85a3007c0008963059225cc22481c1092a25142f282d11432011c1b3897116760e4c4bc83250e060eac50f86c7072e230c340868f0de21fcc4bd43978aae2284481847f0a8e1d121c9c01f000212544a2896312e617940e0844905920b4450c804706ce25c459d83930dfa1c543f78397143e0eae282868516e6327a1cbc6c71a8e1be43788a1504ee1a0418e8b748727000424a894512e617940e0844905920b4450c804706ce25c459d8397143e1b1c3fc8d470df21bc41c98a1504ee0afc340820b12be215c038837d1c410e5e50c836712e211d424a89450a0a1a1464f88a113d6230c42e870512f61fbc1c9820b050a0a6c4b08a1514b6291c02e43678aa2140c64f88a1114a26444f5883911aa23d442e8367143e1a1446186fd0e061c144bc897b06e30dc43d787f10dde0a6c50a437186e209dc1428291053625844af8a1520860eac4ad83931cee255c0ce8e7287270c1c185875b0e5e25921b8c6ef04161efc183830b12fa1d6c396896486cf12544a28c230d8e0d9c46187030e0a25e44bd8d470fda285437c831d04ee082a1b3c495128a308c34084ad0de21ebc17642d180020b244b98449038212544a285e505a225e42ab870306ce25c428183711212242c45288e111ae084c34084ad0d0a15042db8a1f0f5e308c36386f086e3140c2ab844906ea287c61182c50d8e1bd437c86810f5e0dc21bac5030aae112434287d106e3230c39f88a10a8e084a1b3c00112e60b444bc8703092a25142ab82c9089207042f28b3b06ce2384461890911420dc450f850506d7120c63580450a8e255c3a28f7d06d50dc616286c70df21ebc3ff874906d70c8450a4367892a2514340868f0d0a25ec50f86c71af90b4600082c912e6112424a89450bca32144b282d116760b4c1728a1f0a0a3284452883906b20d6c4ab835f809e36da1adc0dd061a03b408043598a9e156408b895685cb0b1436387f90df10b4e000802f008a36dc4ab42d1800217946428965059225cc22481c112e2154428182d1143e1a14172897d0f7e0b4c17c42e5800225c417289730bca070422482c90aa2140c1688a1f0d0a32144b284750e560d6417c87d7142a3df41a9856f1c990d6600088a511c2120c37e80450eb60d5c4ab42f9892a251444988d505da15d42bb857912f6256417985bf02a604ac096807506e60eb41d0895f142a259c14a8309077a1052179c58f0b2a256c04e8cc285db328c2db81530b1e16544ad809d02950b9600089730bca070422482c90aa2140c1688a1f0d0a1ebc172897d0fb21f944bd8a150aee1c141c088e11bad0b963d7800112e617940e084490592154428182d1143e1a14642896505ca0b4e47b8c1705a50b962c987af1126235468c85b702a615d42bb857912f625643f8812b025a) (ReplayFast.packedGroup 6 0xd540ee89790ada192c5a080d5013e0274278896112b60f5c62f87af0fa23b9450f4265800201c41ef41a9836e000424a894501ba0c8c0218555044a256c2ca80e702c23994132883d094a06a217cc0010bc625d424a89451efa0b044ab80dd0aaa08944ad80e702c208dc17c895f038a0eac555895912f201bc091832710862c6473242f98002178c4ba8f7d12ae03742aa8495128a0b04112895b01ce058411b859500e206f41328009008a25ac5a08ac705a20be42848a1f0726399441a883d1342276409185bb12b21ebc0cb8b2887270b041838327044625e43058dae85f315544078d5885a312544a2868d0d2a287c777897a84e325b42ba85790aee25644bd8197025a3a14095426581fa20e441e880d13b2127c25385b8846f0004017805301fa25ac41c84450a0622946124225813a410c0c5814b174e25840a484e112ca078c1dd80d50e520c3407682f5005e204a067c01f000209d42f1897512da12544a28963142a033c50c826512be01c40de837d044a054c1f98957009e04440878357046e25c42b6816705a22d044ad8419013a31cc50f4237809e043c1ab89790e3e0cfc4b28307092a25142258c3b12b60f14079823712c20aac55c423784f6078c11c8edb05e908961be8495128a0be44b88b3b086a112c11287af046e287c3e987cd0f820a544bc897b12fa08e42d188651126104c1dd82710f5a1eac396876712ca0ef44b34271877613c436b815112c20f244ad42378f5e297c16286fb1dca1a5c365897b0f6e25f2112c43516760df42f18975091e09dc14a827b143e258452f809f13961b3c34b86091dca25ec3fc87e712f225f438f870107263c3c4848a7710ca224411b8417044a0eec13843938a9e155c1c9448f93921072225cb3b0d021a3434a8a1f1ad625ea21ac31f0642255c1af897885f30df42f18975092a25141688419143e308c17c44198d1a142414a823910d20d7647e8de085f30df42f18975092a251452f82c505f20d744be86cb0fc21f6c37a897912f61a0438f83210aa61c042bb8a910e850d76162837d0bc625d424a89450e4a164c1ae8961013e272c36786810d2e18244bd8577083223544ec8865112e08dc657822512ca07ac1374419994616ec281854f07272c0c4b5435d84f60f2c20c8b4518710be6162849514be178c4ba89450df63b9430486af09d21b2c367904112fa25844b587250796154428189e485a31ebc3eb87c3143e25f461182c505931b2c7724265803e00044b18275142a033c50c896d092a2514164826505f225e433b835d12e21f5c50f8c2305a10d76000896d092a25140678a1905f225e433b87af0592071415b85e316762cc450f87cd0f8225ec4be86a50e0e168c309844f00a62c242b28223043a3aec4ab87590bb6174c183834103a6027c06e8717033206342ba896501a225644ad80ed00be0dfc09183c51086221417a42f98f5e0adc3ea87d312e2287c59d8a5f16610b2615b815307e6255c0278a7500ea25640b981590725099600f800112c609d450a80cf1432071415b85e312ea25b4132895701ba0c7c164802f00a634244b58839088a117c2ac83f9114a25e423f847b0c8a13d42818a1f163e25c2164ca15003e00044b1896d092a251413a85e3019e28640e2826512ae0c7c06e82b712ea0b2433b8223043a3aec1a081d3013e259439480ed06ba13d46118b3b1682287c4b8896b0c8a1544758844508be0114626880d05f10d76076831f01a2035402f807512b20dfc1ae80ff0aaa25c40c6895b078a2d921aec833106a2bac4d082f502460f142bc895b031a25c2164ca15003e00044b1896d092a251413a85e3019e28640e2826512ae0c7c06e82b712ea25e438f855b07f225ac5a08ac7044608741ae81eb12c20b2450f8643051238f2164cb31059213a42788f5f01aa17442b843f98ab6111422f80450c9211fc4c48d0884cb0adc0008975009e121c132896b06d625e419086490aae1c7c0008d210e8e13d425084a512162fa44228d4f12b10dae33b83570445099602782b7000212544a28b41158e2c247e48be9044608744bc897112b20cfc0fc855300de037c2bc809f02460354423818513b23b144ad40cf8002178c4ba896d092a25140db831d04ca00bc0238003008625ac4ab8b411f920dac4b883f912be033c242848708960a6c14084348897112c4d7448786e60dfc4ac8191103512163eb8a1f14fa0b4634d82d088bb12544a28681094612b465187d7143e29f416843f99f9225c418e837d051a112c43188d307f208e2225c9a314ee080c0ee862512ca3d244bc856b1b0d0fe67e48971092a25145a08681094612b43468a1f14fa0b441768ca30a9e2e5a168c7af0f861bc4365897c84cb0c740db800112da12544a282d104ca257c038837d051a082c42e885713d6235c5068239094612b42548ca11af225ac06e80df12ae25647e48051032225c4088854f0ad60bb4139c7d512f1099618e81b70002178c4ba896d08ba09cc6118b41143e25ac22f826484e700044b681b7063a11742f18975092a25141fc847112d6117c1328a1f057e1a6c225889f13d6267442e823f040e074c0ee81d90c4625944b0809f0d9e09cc2798f5907760ffc2c787af0f2e25f2225cca108fe140c2ab8971195625e21fcc00112da06dc18e845d092a2514225885d07f2)) (q (ReplayFast.packedGroup 6 0x25e40a3832707d20fac4ad80c312f904f60008f7d12ae0b0424c802f008a25ac5a08ac7140641da08dc01f0002033c24c894512c6046c4ba85e312e604f4176895704e200bc0218045143225ac1608ac7140509c600f800112c6033c24c8945023625d42f18973027a0bb44ab81c1034640dc4ac80df04e20be44bc8c850e5e106450c90c906460fa4082815512b50be62f1897303460c9c2ad8105020205542a5895b20860fa44b082f9143207bc0a342f98e06195c3a289091206216c521820b05ae09dc1428373143e1ffc21d42ed8002291c7be833b12f22864381832507261c5c38d82f905fd09c609e801f0002258c067811b12ea178c4b981c1034640dc4ac80df0932251441c88a505da255c5238f7d1f9209c44bc8a1912d6195c22c844708fd0bb641a8a431066294c2f18973034640dc4ac8499128a258c1e789790e261c0c19382d706e60bb41c4897b12be16043fb8e0c879f1cbc19e90c906060eec1f4896112b602642ce81551da904f600f800112c6033c08d89750bc625cc0d1903712b2037c4b283cf12f2291c3fe8957061a03b41fc8a1900861064080813d0cb2194c4b58a1f0aca0b1c6fb84c30a5910663fe85e31676153c2ac8da112d612f42c08aa107c306a438a8e7c827b007c00080cf12c625941e78979148e255c1fc8a1900860c3408d89750bc625cc0e081a3206e256406f8839106a216c521820b040e09dc0ea896108320b5c1b9837b027a0f844b3441980020f3c4bc8a4712ae0fe450c8043023625d42f189730382068c81b895901be2cec38285f712f620342c0805f1b42035c2b2805c87f300041e78979148e255c076830d0ffa046c4ba85e312e607040d1903712b2037c59d8499128a0b0433b83531b2210fc4b5837308b201142ac8447181a04042f58c4a879f000408d89750bc625cc0e081a3206e256406f8b3b093225143818723061e0f3c50c8f7d0582255c2ad83f90e8a190432a8d9112d50fe606f8b3b0002242c4818bc314860d6c16b802f07122b141efc07912bd0f3e00087230cae0e4c4ab80ed0ab6010c5e243938cae00047e4827112d61d1422c8447008e2424452847e8237000424c89450c2a119408d8957148e3df47e4827112f228644b5871f0c9206dc023832505e625940ee820710ba21544f58b8709a21202179c1a306760b447c982ff03ea1ccc1578eea85a30f9c1f581f50e660c0208dc0010c2a17940d1903712b2037c24c8945023625ac022855905e625e47378a1f0d6619140d8889f114a20e41ad8965067a0b4438b872521920be61f5897c85a311941688b8712b6074c7a342f38002156402284650c2a037c0d1873b0e3e1924168895b20862584179835b12ca0fa40a685a70e660c1417f833903e90bce360855908ca20e4119862901da074c0ec896514320fa40a342d18ab20554073823301f9046e00084990c2a11cc2f2894508ca068c81b895901be2cec2268d73143206dc1918043023606a44bc871f0c960b440ec89612086256c2ce815501ce313c07e42d180860004103885d10aa2f0c5c38d950d8209d60aa822592c2410c4ad41ad80860c8c0db81dd130e0d6a0d4caa10aca122208dc54f0ab62e845508978819f007c000896312da12544a282750bc625d406781a91676068c1128a19035a153c5c2827112ae15642ad896b12f22a843fe85db09ce046c2444271948e3f244bc855712d506b60db8001092a25140d18c3b12b609940d68957148e3f244bc896b064a192c222845f008e11fc4f5885d040e074c0ee81d912ca258411bc3e71f2506b60db8001092a251459d80dd0646010c0738101107220cc42d880d047e11144b581ad12fa167c4c7861b0c4e081a0d6c1a3170a15944bc864b040e07640d68960844b000424a8945034630ec4ad8b3b04ca25d47be82c11ae6255c4b580dd0ab2039c222845f008a089411b88391242040407e835b060e0c9c0aa896512f2256413387fd12c210fc21e83ad072a0eec1f5897b12ce25f43b287250b3e1afc3cc4237888a12544a28001114a203461281bd0a0a257c50f87ff16610896320867708fe25e44528327107204020d4c0010bc625d44b68495128a25c413882d106e606a450c8f7d0582255c06e8555044a256c2ca80e702c208dc176897b05e619dc55583530e0e1fc430584370eb61e1477f87a10e710bce000897112ae03742aa823712f215c438f832707f203fc4b5883316822b1c4db849085db0e341c583ce835300044b882650bc625d40db81a904ee0b1c15d82af143e257c4b086470a121ad434681d90dd223ec47a84b31346002410242d1800225c413285e312ea0be450c81b7035209dc16382bb055e287c4af89610c8e142435a868d1a4d06a600089710bc625d40d48957033a0b442a78551022201444b542d18002178c4ba89710352255c0ce81b7092a2514179854905a22a7c087811112ca0d54079856d12b62d0404e80d485a309940008495128a00bc028896b088a140c23d88a1114a201460188d501be0bb44ac87af0756257c34682d1143e308c52e8ee512f21b2c3dd897c85e700042f1897512e206a44ab81b704ca12544a28393005e01444b5844508be140c61288a11806229440280df12b20eac179895f0a9a1a34168871f143e29744bc4393833a25c42f18975153e043c0888965060e) (ReplayFast.packedGroup 6 0x27c404d80f312b508ce00085570166255c1848499128a116411989730bc625d43248d2118d61ebc4f5812710ba28640db804716f508ce0e084470caa1c0c11981d5902e07da08bc001033e40dc4ac837f1676126452e85690ff2044408b85d70bba00bc50c8581098606dc4bd8cab0de20afc159895f12c201b44de81d502b20dc44ad86910b4e25cc2f186d8867b00040598957033e40dc4ac837f01be2cec1848499128a116427c81b9067a25cc2f189750e521acc1c989790ad2044408b802f14320a6c70443938fa6348219ec001037212644a284f908b2070422382331142290c16b87030e0a25e44bd85690b023a32119cc6b08fa153c01781108373194432282f8823300044b580b312ae0c2424c894508b216442a884f70372046450f87d70356235445282130362194417c41198932251427b80010aa216442d98459046606ac46a88d3119e229445b899d042603cc4ad8185023216ac4be814b078e026c3cb86c312c1046613c85e312e6195408c897884f3308c4ba85e50c9a192450c89790fc2049a119cc230932251400084590f5e1f543e187cf12f225f44bd8a5d0d3a1bec56886f113ae09dc50c86af12ea011c3268e08837300044b58499128a13dc2a885910166255c18484590e2e1ca4391872712ea25e44be85e312e6070408c811b042600bc02388a5143223541ab81ab0f5e1f5c50f8c23191d046e2f1897312d612644a284f70aa2164422c846f177222944f588d510ba06ac3eb8a1f1846046a0d5c5bf0b6e054c0b98575206a256208dca5d0d8a1f8431f86f903a60b141038a18823319643288a19143e0d5c0278c230fc2323a059c30909322514000845901ba03b40228559020220e441988a5016625c42c884f702f2084c4c781191772073c32087290e4e287c4b987af12ea25f4611869901a31b1437840b3800203b4022855901ba0c2408080b312f220e44528499128a116459d80d10e521c9c4ba897d0bc61f8c4b98447177211fc27c8659143e28641628bae81a303740228559061203b40808839114a20cc22c8001131e163c267859d0b3611ec4ad897d002a06340a68b6d07f6259a059c8330932251422c8723131e08cc2c8859b0cb61954330897112fa287c4b98a19167606e204cc01f0002033c24c894512c6046c4b885910132259405989790aa61c8c18780d112d615b422c84f70356255c06e80ed008a277a138c833020106ae18780010e46154c7be819d0222286401781b70cc2084c45289eb121221745ee820712e6077409e40d1800202644b280b312f20c3c39189710aa62d0406889571efa06740288a19036e06ac2f189730e062f7432b89091206216c521827112c20abc06b807700f225644af80df07120b5a138c1d5040609dc13c83df01ad06ae3918553093225144ba85e508e6119432581dd0ce2287c35987d111cd03465a080010132259405989790e4625c42a98499128a164407b80ed0ae203444ba85e508e61194541898f005e20cc1ad40d181ba0c3c00087230aa6178c4b980d11432010c5ee8ac906b503465a08499128a16441608053158e3644248818b08ae09c44ad40b3800202644b28971093202cc4b58b4115420ce44ab855501a200bc0218d3b01522862068c001013225944b880b312d60ce44ab80ed061a03745a08499128a16441ad81ab107220cc23284cd09aa216c52989750bc602a44b98a19038203444b0904312b616b40b08ebf02861ebc1dd83db12fa1cac69940d183aa034410087fb050a287a19cc355019506ae000897101322594059896b168212644a28591061a03b41ad88391066216c4c787170e521c9c4ba897d0bc61f944b981c101522864068896120860fbc36985ad0f5903460ea81ab0402257c1428da5143d02a65508b4109320b041a98053145a364469f84c1031602a406840b3800212644a2859108b2154427b80b312ae03b4022835b107220cc452898f17721ca417cc973027b178c4ba40b38932251400084591efa06741aa8a19036e0c2c0238393114a27ac42e80b312c20abc821895b01e61534393900712f902ce0ea8201040e0a143208659067a287a04cc001093225144b88591027a28640598957033a2a7c19d802f00a2044c4b5854f0ada116427b82f912b60ce41f3896101320e4c1f5889f12fa1b0c4554393893225140008459047a31ac5dc8a1f0c820cf64b98c230d3236ba19cc33b033a3e4c17f874b0e5e10f415781f485f30b342d58c94816706dc000897101ba155419180430166256c821818b07d225847fe814712f20be418281d303ea178c4b98657040e217442f8bc315b604042a58bdc85f31c5c398897508ca1b0432581d916a5051e39690c881670c8c2aa859101ce05847328839106620f442d8a5315b6051c138846509aa25d40a185e3077625cc5ee80b312f10bb632b8744828f1c5c11f89750bc625cc0a389790cae1c6c103897d03a60fac1824147867a432418183bb1db2258209ec001093225144b885911efa0b0419c826712ae258406e8555027a030c4ba85e508ca1b040a38e6f143e13f4176895b01ce058404c80fd163222c2176c2c103160fa48638ffc828f25d44bc871f064e051c17f873304e2256c0c5814d0f3a10f2138c55501ce313c73241478aaa0eec1f483eb12b625f40738c768187178c64281ef12e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c00080cf013228540148b41154202cc24c89450b22258c08d8a19063a045c4be82790356153c2aa853f0a7a255c028811502220d0c0a98191030a25944ac895b078e0dfc20b8a4d111a136c48d4279863a00042f1897303822d0424c894511aa216c43288f7034e17ac38285f112f6287450f87ed0d3a262c13b82bf0416257c001823d86fa08e20d3c9d9112e23445b588d310f207045a0800103ee256403b81a70aea161c4bd838105ae03744ab80510eee1a0c3488a1f1d6a257a0d3c12b025e054c0bf8373082e0f344ad4117803e00044b18099142a033c0148499128a16445a08aa10166046c50c831d0bc625cc0e0872b022e287c14d8653034e1a0c34385f112f6257c3ec823d0356235446985f510f2001402182d7090e255a11ec0010a9e15543af895700a20d0c0888965032206144ac895b01be0f1444741a78ca60a6c00081190dde1bf438288fb12f6235c3ec81ab0a9e1d6208dc001161232144ab896501ba0c7c0bc855501da3afa08cc1c1063a0a6c32986ef173623d40048a04822f1cac00f8001019e026450a802916822a8405985e3093225142c887e10d8a1be437882c5057e1a7450c895f12f61c543ac854f0ad606ac4ab89d9112e3b32059c7d70f861f3c50f897d15a625ea014c099142a007c00080cf093225144b1896b08b202cc4b28029022e25c42c88551023228640db831d008e069c2f189730cb22ee445288d503561f543e1897912fa1cbc08d41a7808e0c740db80010aa212644a2859108b225d42f2864d03aa084c4bc88a5132227ac46a88f510ba06ac131820b0f5e287c13b8c2314ba1a6437d4119893225140008459023225d42f281d512f20d0433b823d0f5e1f5c0d38a1e847b00042f289750aa212644a2859108b206ac46a88cf114a267410981b10c32185c50f8c23058a1a6413c86f512fa1b643cb81eb04670eec17e41d586421f5469041198aa200042f18c85023225cc4bc821306421f543818dee822f00a400f800112c6033c04c8a150166259424c894512d611640668959022e10d4119823d0bc632144b989790382155c38181d518d508f60008963086a2cec4ba85e5047a25e41c98d21143e1ebc093423d8bca00044ba8233019a12644a28459068219dc16983590902264447a823d143e1acc19e83b70dda2efc3e6897d12f61cb457943b784ee0a54144895f12c20714678433d893225143d787ef0dda25fc3728277052a2584340895f00f207141dc423d96761fe40934233967606e450f811912ea179432481270ff225e208cc5e3190a25cc32a8978822f007c000896b1432045c326865905f1045e00f800112d6286402389630132285418e81b7019e03344ac837f01be00a40598965022e178c4b98447193e22844f58a4310ba0b5c1058703053625e41198a1e822f007c000896b1432011c4b18099142a0c740db8029019e02cc4b28499128a25d408c8979022e1fe43f18a1f12fa0a6c6158bbe8233007c000896b008e258c04c8a15063a06dc06780cd12b2037c59d80290932251422c85570726348438f8481143e22944f588391212217408c820b12ae10446844117800225d40238499128a116408b8a1f0536082c42e885f13d623f411e8bbf0a7a15644be8e7512ae31544b041178bca2cec24c89450d32297465586f104ee0acc357820b12c21b640fa885d0e5a0c14748840112b500a600f800112d6026450a80cf093225144b184f712e200a418e8435143100a600f800112c6026450a80cf12d612644a284f712e203344ac837f01be13e450f84d109a613d40598965005225e452e87f9022e08cc4b985e30d32049c4ba8cab0de2286413b82b3036e011c10589610db207d442a81d90e5a0c1443583bb04b508ce3fc800114ba12644a2896b08b2177c2f381c1088e25d42298c851432011c119847f1142290c40282d700be1c14668897a8467153c2ac8c9112ad045e24c894509f2287c27b89710ff2045c4b985e50cb2321450c41178932251427c8a1f09ea178c09389750c9a2862014c01f000225ac01486550c920be2014c01f0002033c4b58499128a13dc4b880cd12b213e450f84f5013228544b180290e3e1c6c4ba897d0bc61b143f389730382111c38181f710f6290c47083970d02011c37b82c5143100a600f8001019e25ac2ab89630132285424c894509ee25c4066895906fe037c27c8a1f099e13d4059896508b2045c01481191212240c5218233005e011c087833f143108ce45280010aae12644a284f712e203344ac837f01be13e450f84f508b211fc00a844705ae25cc380897b0f461fcc03c812712be28641468e228233033c00f8001019a026450a849912c61d143a386fd0e061c043d787bd12e625ec4be86990f4616043c6878300f21d9c1db4029800225ac2ab873b12ae15cc022816b138220e441a883d114a268456d847f0e8e003c3d780290245045e000819f031a255c4ad804518a103360cc9036816700044b58499128a0c240598957023225c459d819f206e256419e8a1f022e25e439185570466134426780cd12e6070432a870303ee21dc3a240cd8aae1c8c0cf8b3b061212644a284590bc625d432480cd0c523cec484854d0e0229ec079897b0f5e1ef44ad858106e325f42d385d8819b178c4ba872303ba078c50c8961024e013c16287af019a) (q (ReplayFast.packedGroup 6 0x1dbc34787050e2a046c4b885691bea1d8450f87af053e06e45cd411b8aa23202058c01f0002258c4b981c10052255424c8945016225ac22c84fb0082111c08d897b07021c1411f834312ae0d044b885910aa21f3c1acc5bf13262ee21a1c0dd063e2f8c6844341800225544b5804109f615a40f48195031225644ad80df00c2023c4028827016908fe4aa815302ea05ec4ab89710ad207a6088811306ae016a08dc0010236054c0ba816f02f6255c4ac89710b0e04ac2b484bb16dd046e0008117088e010424c894509f611642ef89750382034450c8119050e0a7c4b08a1f0fda2cca08cc041000202f44f1882901ba037c4c8895712b211ec1ab854f0aa2044c0ca897081a30c7432c8299105902c600f8001093225144b985df12ea00a44aa8963016213d42908c2f12e2287c0bd85910fae046c50c831d01a238dc08b897a8163007c00089730bbe25d45508499128a00a44aa8963016225c40bd84ff0b2202cc08d8a19063a00fc14c80d112f6045c71b8a2f143e27443f6869d0de2033c44986c912fa106c1e58960822f000402f806100c625644af85871ad9034614c803f063a05ec0e083810e0a1074449889113a221e447f800b05ad02c600f8001093225144b985df12ea00a44aa8963016203443fc87e30fde287c4be897b0a020a7c34183810e0a3d8c08c88f71432224c5848c8512ae25940ba8cae81a3159400089730bbe25d4550849912c6034408b84bd0b020f8208bc001038217742e981530b6206240c1895712b2037418f803d00c2342441c8835101a290c2fb81f681a3159400089730bbe25d45508499128a1cac5228759060e1c542c085dd0ba6054c2c785a712b6023c0678a1f0a020a7c5b88a4f105e259447e906d18522582067c69d01a102c62b2801f000225cc2ef89751542258c01487af016225ec38a87b70eb21cac4be40b18f5e159400085df12ea2a8424c894512aa16042ee85d30162287c34e86f11956275c31a86330b6212443af8189042e015a058c1530f5e159400085df12ea2a840e08501053e1f044be872b148a169c3ac830712b61bf40478b71104e20a45218b1903ee25640ca895701ba026601e8d088053007c0008963019e126424e8945013228540148b41022e16cc0668fc912b2255c06f837f02d60c7c05887af049225cc2f285df03820cf44bc8aa10aca08fc0fb887d10ea2f0c4228adf15d6342407f802f0006010c29f853d0926048c50c84bf097a321456885dd12ca287c0c687cd12b615fc1e288cb1db20bd442981e8867b1ebc3e487bd0fa625ec4be8a1f0d8a29f468242498f5e2d0424c85e3089a11cc0d489790f921f4c4bd8a1f0d4629f43388cd1018a1bea058c0011f92255c066895916821264058897915421594124813f8bc604fa124c001019a25647e48957016225e42b28aa1063e05ac1bf80df168225cc2f281c1047e07dc43e887917862244684841d082e00bc0218277092628642608c8501ae25940c683c512b508fe24c86fd0e0a25ec2c087ef0ba61d642ee872b031a16c207fc00101fe365407681cb943232144b240b1863e05ac06f80010ab6072c4b981c10e062f840fb854b016221fa0e5c0010ab62d0424c85e3089a25d42399041143206dc021864b0491045e06780291682026450a801f000212644a2896312e2164408b89750bca11cc226904114320c740e589790aa61f5438f864b1e92242c46b81ab09fa287c53e8671091201442b841cb803e00044b18099142a033c0148b410932045c23985e5089a410450c831d036e25144ba84650b222a8469d8489005e01442a7895701ba05e46ca8839107a2c6442d89d9112208fc628895b034e25641bf81cb0356302c20e84fd12f609dc50f86970fda1bea0e5c0cf003e00040148aa11682126408b84730bca11348208099142a1ebc3eb87cf143e25ec34c8cf70df60afc0e541a78932251403b817f025615d42c389b30f9e25ea08bc01f0002033c24c89450b2200a404c8a1512c6178c4b9811712f20c842a987d50e060cf450f81a714fa0d044be41a78e061f5400085530642070424c89450b221c6c0d387430356240c48084d1148626742cb81f707760f2c1e6895912c2423c4ad4341803e00044b185e312e61c0c04c8a1506420704067802916821b141a08a190cae0834484890310b6290c1a189d70dea25ec13b83810416001416b43438382000434086a111c2257c0098b988683178c5a08053058a09e435084bf03a23a1c820433d8faa12644a284fd0c9e32c40d54279858a1bd208bc01f0002033c24c89450b2200a45a08099142a258c5508117099a13f450f827914322c2464282c512ae259406e831f02f2155407680ff1066263c393897d0fc238c213cc499128a13f450f84cd09a600045a080b30bc6258c18e833d04f225f439587e10d8a1bc4350869d12be25ec38a87590ad6255c06e81791d9a26ec6ca4279863a00042f18973038212644a2859104f20d044ab80dd008605e46ca85bb107220d458c857510b6290c448834306e60dfc4ac8077025d0d0e18e85e312e60b5c20b8caf0bd60eec4b282070e5e2df21a0c0510ad604540888343032206144b2895912b61c9c0798b42867b12644a284d30b222d042a785550b6a255c02884930922045408884bf0c6a0d0c0c286f512ca256c13b8a4e822f) (ReplayFast.packedGroup 6 0x25d40838825104e20a441789d1148626444d1889304d209ac4b880b9143e06e41c981ff036232844bc897b0a9e005457e820b06ae286205cc00112aa25ac0208499128a13ec23280b90a9e14e42ab897903d206243fc895b0de2023c76940b98002309463580b90c9a192437e8a1912f20d5c2b48df484d7276427d800108ca16442a882130b7e06c430b87af0f86287c79c86f112fa0244366896084d3010424c894509f600042f1897504ee0a64149829f1432257c50f81c51bce184c3d786fd1a4202e44bc8c25195615444b8410780020d0c4ab80410932251427d85e312ea0e844af83b704ee0a64143829f1432258450f81c51bce1bd430987af0d5e1b34690897d12f2166c39283570e0e32ac10d897b12e216ac134826b020e0ee60a8895a876f12644a28001145e2dc402f8061010a024404784c912b225844ad858302fa05240a584030b550e860318293145d0d0e0208499128a13ec00085e312ea119406e831f0ab205d46848d8b107220d44af88a514861a9c61281b118d6110450f86410c9a02e450c86fd1bb902b605885e3093211cc4a2801f000200a44aa8963089a02b44bc81a9154225c469d8ba102f613fc2c8802f0a9e15ac4ab805701ba0c7c6848d8b107a257c4ec86a7038a16fc30987cf0e0e25ea056c0b1089a178c24c8473128a007c000802912aa258c19080ad0f5e1f543e487d312e225ec50f86a3022e19c453e904f0df600bc4ab827701ba05d41a0ca2f134e3422056c01f0002258c19080b1089a178c24c8473128a25d40148955015a1bf4380897b0d46045c0fb83410012004c1a18a19158e09b43098957038a05d44af8d0905260e5e41c89d1145d0d0e000871f0c960a6450b885d10be2adc47e8adb145e3d240ba897112ae413c50f85011fe50d0608b800112ea1c7c190849908e6251408c895704da2864325803f0532285c66c885d10be037c55b88fd15b625645178f490e8e161c0a989710a9e177482787dd143e25f42808f6684db2b1c02a8d3a83ef06bc0db861302372b1c50c40ad803e000405885e312ea1c7c4b183210e76113424c8473128a00a44aa8b93143e19c434c8a7d1742153c3a189091206274452180b9015a06bc0de81b70c26257c50c871100aa379c3f98570815b00bc00080ad0232255c2b3805512e2286427f88fe8173000400a801303ee0b5c4ac838106fa25ec585895e8163007c000802912aa258c4b985df038225d405889790e260c8438180ad0172112400484470bda25b44b58499128a09b44b88521067a034480f890913a2216c5178a1702ea28641a0895681a30a641498287053e28644af89611c02287a056c3210002017c032800300c2002c4b689590932251408b897b07021f2416b887d10f2235c44880ad019e25c42c1812b02a606541a18956819f05ec2c88af081731c0c19080010bbe25d4068896d0932251408d8a1901720a4c143829f12be258450f86a1139a2fd4617897112d6195413640b98002070408c89570932251438183210bbe25d4067864f0caa287c4b58c2f00aa0cf41a0897102f613fc2c885530b7e235446989d110f229dc05c81f7183a023c4ac89651e32256a1a0c0551e3a159c1a040cf8002070408c89570932251438183210bbe25d4067802f008225ac13689710a423c742b3833d06830cfc088896502a606244ad859d0613023c527426d82f613fc2c885530faa36ac2df40cf8002070408c8957093225143818321019e28bc4138829105e290c4c881f712b209b44b884ff0aa61f5470e426d832a09b2067c001093225142ef897502a605bc0bd895912e2160c095812d097601ec263895f04da22844f588c31b461a4450f897b14be1fcc1d08783019e1db2136c26d022201544b584fb194109b62a78567144e25aa08dc0010932251419081c10cae00fc14c8a1719b2217442f80df156e2b6c4ac8a2f041a058c0bd87af0f7a1f4c4ad897112fa287c2d38bf519b9034638183210382000424a89450232255c068815302c605ec4ad89710b4a052c04280a112c20a1c08d8a190cae00fc50b8b7510ba128c55b80b6823700042ef8975023609b44b580410caa349465040d18002177c4ba80d11432046c136896b0082155c32a839718f6360c4618287053e25c43408961143e2fd44e6426d8bbe25d408d8495128a1274563805515da29544b88c2f0faa287c14f86851825046e24a89450a0e142c4b58aed12e1034632b803f05322dd4251882c8163007c00089730bbe25d44b181c100522554058896d08aa12540328449128a03442368aa10232255c584856b1432122418e84f50a2a30bc4b88a1f02f638da08cc0dd063e00f40ba8d2281a3007c00080b112da25cc224802912aa01942ef897512c607044b5823f0a0e01040688a19190a2594184811912ae03742ac8f508233007c0008963016225b424a894512e6177c4ba802912aa07044b585070082019411f80d1143232144b283090cee11241ab811b12f609b44b88119053e0edc3f68a1e823300042ef8975190a25941848041038202f408c8341104a115c2a485470fae1f0c5758a1f12fa1cac80981d303da0bd41e18960876f09dc149829f12be287c34f8eec8683154402080bd1c2e0462136c00112aa25ac02087ef0ad207a43b081950dfa256406f826d03ed046e283897312c6))) (q (ReplayFast.packedGroup 6 0x268c1db896b158e07dc1ef8a1881730a7c286882911ea02f405b88dd02c602144b8895b0b4a0d0a003c00112da255405c896b0a0e111402080070c82297c52e8ca1143225e44f581b710ba285a003c0010bc625d40038971017225ac4b689550a0e0df424d806503fe11140208119077208f4340869b12be02040de823910ce2adc2598f250aea08fa1bec0010f5e1fe44bc83211a4108f64b685070936178c4ba86f109da13c436586cf068625f44b080bd1b4e0f2c4e8854f0ab2155c44985d30bb6255c4bc8413032a0c1c57e858c823325b44aa85070bc625d41b9837f070225644bd87f30d2e16143c68d7f0c021c1c0a983b912f2155c6d340b98002001c4b8896d093607fc4aa8a7d047a1a6c05c837306fe0e044ac897b0fe616146fb86f10f1a35fc15c84e90c1a065402b848c81731a6c0008a7d0772178c4ba83b5017228640db831d07be217442d88930232054c0ba816312ae256c2b385a5029a176c1dd87af0829046655b8065000202f420e849f0f5e046440886f112ae037c276856712b206542ed40b98d3629f400080b90572272c4ab8cab1bee258406e817512f21f9c2ad89c712f908f60008955093625b40ff8a7d0772001c4b880650bc625d44af8081037a0df41da83c107be286405c895701ba0c7c0ba81191a1212a441c886504790f7e18e83cf8402187410543c190ba215c55b8a0d0472128c34a80bd12f605bc11f858512b102e62b38a7d0bc625d4584805501710ed60008a7d0772178c4ba802f007a00fc4ab8a190ace36dc05ccf1d02222a0c2498979060e0cfc0c484e90c121c7c4b2895b0de2272c1e280f30f5e25840f18a4a800f00044b6849b03fe2554032817b017200bc003803d008200fc4ab896b143229f458483b912f20c843ea821d12be0df4247841d14f2117210ec5e30d3636e40e282b91396075619f81f9043902e6000895512da142c0bd849b03fe01940ea896b14fa0ee405e8827105e28344ec845d047a257c242869b0172328c4ab85750af215dc4ac897b1afe0ed40be895b0b2a16fc2a989790e0e1fb43c6423d837a08f2153c69b054e1bd21dcc29905260a1c1dc41d58a1605ec03280010bc625d4222855103aa369c4bc829905260a1c52e83b99432257c4b0869b139507fe000895500ca178c4ba84f509ca138c270834303fe287c5fa8c2f12e225ac22280410aa207546128da712f2229413b8293050e297446a895f12c21a6c65286f3162625f20ffc00112aa1394270834309ea019414f81ff12e214544b58041169e0eda0ffc7d703fd0ede0008445037232821a1c15302c609a60a5895a83ff00044aa829f0db613d403285b302f614d405c895703fe25e45848a19036e0c7401f8647105907fe190871f0c863d24484890b11ee235c78b86ee817305ec18f80ad807a02662aa8e14802b007c00080b10bc625d4014895512c612644a2801509ea12ec4b7823f015a02e44b58c2f0a42287c4b886b30fae07fc50c826911aa234c47b8b190dda190c4bc8b0912ae037418f809884d316442df80cf0a9e15544bc8fc512ad07fe0db831d007e191c70340b98002255425d849912de08fc27a894508ca11d402080b9143e14d40dc86b303fe003c5178c97105e153c29c85590aae22b44ab8979011e07a40c4895a8173010400084bb093225bc11f84f5128a11945fa89710b2215440ea897914ba02e413487cf12f6045c5178c97105e193430b8a19115a02444b082ad1ec109a624c89450b22000451585bf012223544b089d11ec20e84153895e817325c44a2897d0b561f0c39286bd13ca28ac51483bb010a0ee2056c001097612644b7823f096a12e427a89450bc625d413b829905260a1c14f8a1912be258450f81c517ea30bc52f824d12e225ac114855103aa259c4bc8cf71ec225ec4be87cf0e4a1af41e089e4802b12644a2801f000202c42f18975005225544b180ad12d613ec020834312ae02e400a84410c06130425e860d0c2207fc50f823f04d2309444f8991133a20a41db83a104ee0a1c4af86fb0dea09344b087af0d5e08a4366896712fa0f042cd87250f2d0ede27d8041184a264441480011b4e01844ac812b16e205f41b8c08f12b509a62a785510aae25c44bc87f90bba174c378875903121e942d8423f82a605bc095895883ff00044aa896b008212644a284fb08ca0a7c0dc86b3172a32843e987cd132225e44bd8829047e045c51740b98932251400086810d4e1a64351895f143e25ec03181bd06fa0a4c11c81b90f9a218200ac00112aa25ac1a18957008212644a284fb0bc625d42328015060e0c741908a1912f208fc33b80b912e216442a88269143e07fc3d787e10b7e25f446a87250d7a27944e88409076d07fe67281ff055a09ae048896084d313ec14f87d703721acc53241ff99ca1bc4083c2770d5e28fa05cc00108ca15a40898195031225644ad80610b3a023c05a88251ef622ac50f86af0ff21bc200ac499128a00044aa896b09f6178c4ba801502a605bc0b1817b047e25644ad897112f2160c69087bd0f5e0dc200ac00112aa25ac1a189570932251427d85e312ea119400a86410172287c52e8a5f12f228642ab82991a6102e632080410932251427d8001053e0e4c1db8979105219dc4d18a19036e082a00ac00112aa25ac1a18957008212644a284fb0bc6) (q (ReplayFast.packedGroup 6 0x1fec3ad82fb08790696000895501f6287c53e8c2f02721274090849b00ca178c4ba8119034a02e44bc864b03f620b424f8cd883f70a0c147896112be071636782a6834b07ec0008a7d185e127424d895500ca255c02b8d09107227444068441093e12340e280bc827300044aa849d01f6287c090849b00ca054c09c8a19036e053c0d2895700ae0c8c684883913a220342208445093e25ac05e8c2f14fa12340e2c283051e13a44b082a712bd06960a781b702a6127424d80650002061c0d0819312b625c44ac85950a1615e40d2882711a202f46e485b90b7a09dc4b085510f5e1b3c4b58c2f1dc9069600089a1100a048c222838d071225ac4bd895f14fa0af4777414f8002037406f89570326256209cc1530002255424e80fb143e048424d80650bc625d452f82c31dde25ec09c896b0a0e11140a781a1032625c44ac85510aee037c1c68a891849053e000896b088a255428380fb143e0b0c24e812100ca178c4ba895700b203742ac8c25114222944028839035e37fc55589788273000424e849b12aa03ec50f8a5f05863bbc4bd8153024230bc08d895701ba04e41838353086634244bc8b31106a1c044af8a43037a0e2c16b41398002127424d895501f6287c6178a5f023604d44ab80dd05863bbc4bd81210bc6332c09c86070d3618244af8081037a0e2c0a7848909ce13a42758ee50ffe109c217858902a204bc0d2414f82a6153c0a785650ff625c437c875b0a161abc27684f10d961b3c38b873905f605444be896112b61ed41ee89e4829f153c4ab89790ae21c04193818f181a039c4ad41398586297c2f18cdb1bca272c3f4842703f21ccc17f41358586297c305861119b6379437a87ff09d215c4244411b85860d4402a811a8243000424d802f007a010401f895712d628641a88c2f14fa0b0c08dc2230c163bc458740fb80ca00042f189750a1a03ec0178009007a010401f895712d628641a88b091e3a377c087897912e2257c0c986430fa20a5c3468e3912b103ee28680010bc625d408d8a1901f62b1c33b864112d625e422f83b70aae227c452899110722424414813502a604846ff8956826b00044bc850d093a126c032813504ee0a2c4b0826712ca0d6c1878a7b12ae3e2c3d783511d8225f209ac9790e3e02f405b814f027204d44ab896512b60d447b440fb8a1a019400085e312ea03ec4ab83510242044c087854f00aa25ac222845f03720edc44f88a513222bac4848829047a071405b8085027225941338961011a39e44ad4139810a1ca409a895b1ac6258435a81e3170d04d609a8139131d07162f1897504ee0a2c14b896112be099c0e2896504361ca40e98b870d621b7c4be8a7b07de431c4bc423d8372178c4ba845f1b4e28c413b828b052e02144b0895f04ce358c0e2814512ca256c10d89670e5203cc0e982cb07a20bda090c50d00ca00040a981870342064c4ad897112b216542bc823d017a2ef414b896112be099c0a2896512ce0dec090423d800220a4417899113b20edc2de896b0fa22c244bc40fb8a1a127424d80650002178c4ba80dd01f6054c11e8327061a25e44b2826712c20a2c05e88251052294c58c8991076e25ac11f895b01ce023407e85550a7225c40a187fd07ba3cfc4be423f82a614340c7818107d225c44ac81470aaa3cb43df897c847b342441c883313a22bac05e80b505160a5c042896112be099c0a2896512ce1ca407682cb05e20eec1e883d312b608de616897c81f70374286849d0936019400085e312ea053c11b80bd016a0a2c14b808512c2257c1338d63028a25944ad89670e5203b418683d1059603ea11bc0dd093a126c0008829105e2c644c889d91a120edc1838327061a25ac4bc8965046e25c42aa80fd0a8a039c2df895b0f7e0fa40a3897c846f14543fe85650ec2176c30684e70911053e0bb815d12e2256c2d2814d0296053c1dd83e907e202144b0896512fa1afc0f1828b04b62ac405b411b8a1a127424d8065000206dc14e80b110ba2adc05e80b702a6021408d895702ee05744b881ff93ea256a08dc001036e02c442e89eb076e25ac08c885f15b623f442a8aeb0c8e127424d80b912f21c7c08d8113067625940ee81f7203e1bbc3a384a90a7e0b3c40841f78f721f444be89710a2a2e1208dc54f0ace1d1c3e8897081730d5405c4119860e0c94191897912ae02e62b581128163191c1058dc7040a0c2c191896103a6259411b8956800f007c00080b10bc625d4014895512c600544b6849b00ca001c50f811903ee07fc05c811b047a0c7450c41ff80021914323896b03fe286211ec29f0a1a00044c889a3076e25ac0ff8a19036e191c10541ff80020194286829f03fe255c08d8b090c8625e20ffc0dd063e05d4695411b853e1434032800101722c644c88a77076e25ac08d89791612255c06e831f02ea342208dc3210e3e1f4c3a3855b12ae015408d41f7853e143400085e312ea00bc01e8041007e255c4b58a19161225e419087d30c86046c48488f70dde1bb434086890d1a188c35a897b12be25840e282a104460cfc4b282ef12ce0e7c56e411b8c861f4c38f83210e8e3d242a7853f12e2044408a8189032a0cfc4ad895912ca27bc1bf83c51496224c31188f7170104660008119008200fc08d896a8233180c30085ff0c820a7c28680650002178c4ba80b91322) (ReplayFast.packedGroup 6 0x1f441338a1f1432015c325804d0ce225aa083c0010aa612644a285910bc611cc4ba810712d6048441288cf016a16fc01787d1026b19c450f4121893225142c885e312ea11947a788ab1ef625f43578a1f0fd21a6437041198aa6054c24c89450002018408b895912f606040c987c712b6255c073874c820f154c24c89450b22119400080410c92084c51888a5022e23544bd87c71e2502c600085e312ea12644a2846512aa02c44b884ff01f604644ac8171024225e40838134824300044aa811912b20184058897102e212644a280fb09fe178c4ba8121034a25ac41280410169046600089550932251407d80b112e213fc2f1897508ca04644b58551026a25e40d2889f042606c43268a1f14321a643fd8de5097625bc09541a5893225142c884651e9e22ac7bd897d0d82287c4b08a5d05623d8209ac00112e225ac2a8895500821cec324856d042607ec4528957107204d208cc00112aa12644a280fb016225c42c884ff0bc625d42328473024225e438f8553020e05dc0b2895712b6069450f8699185e19c4136802f143206dc08c864b035a24243a387450f5e1f1c37e8dad12f506b642d88b50c46081a0d2c5530e3e164427f84650d661f447bd8643116229bc48088bb12c21d1c53d81d307da0c1c17e8964820f25c44bc8553093225142c884ff0bc625d40838a1f0fa23dec57d410792e225e42a985e312ea1c7c2268499128a164427f846508e61a646178a7d0ce21224017857104da286408c864b020e1ebc54a41078de2041c37d41218002255424c894501f602c44b8859109fe178c23989750172255c0bb85550242287c34c8c2f0ce21fec6f28056824300f400084650d6622ac51f883305160a741ad89611432099c4b240fb810a024409040b18002178c24c8473128a25d44aa80fb143e140435980b112b2160c5ed812d0256257c1b983ad00be12ec26081bd052e25ec345823910d223f437486450c8625ac0d48978816312644a2800112aa03ec50f85010bc625d42328061016206944b58041037206b4183823f049625e4523867712ae01642ac8d5d047a325a125c1b90aae0c3c64b89650516099c4b0423f860e055c0b4895b12ae291c4bc8f69061e25920d6c00112d6255403085010bc625d40d6815702d2256c4ab8a4712f234843dc897d07e240520d6c00112d606e44aa80410a02178c4ba81ad12f2291c33b835312ae01646ae85591c2208f614b895e835b00040dc80410a0211942ab8d2114621ee4042808f12fa33344ad41a580c2037c00085e312ea12644a286b30a021194239844d0a42434c0d4895712f200f40b4855b0e3e190c1938105107227443148a2f016a09540428121811e25846b1895a816300044aa80610932251407d8a1f0a02178c2398975143204840db803f0c8e0a744b580b1089a148408c81a910ba217c4168979156e23f40ab80b71ece256c042897d0b4e052a07dc0010bc61264239894512ea352c07d8959024225ac22686710273413c02b41218002255450c803f036e119423a84fb0c9a016c090895703f6043c2a78307067631ac4b289eb03ba3aa2090c0df02d215641918e7f1b2903ee00089551a96286401f87ff17ea1a642f189750932251423284730b062d245ed812d0a9e257c1d6828f12f603ec4ab80570ce225ac2b9864d195606b41588429083e259408dc1f505f903ee2a78001148e159c4bc896b0e3e192419287011c46387a046c01f0002178c4ba8007142a00a44aa8963093a019424d80fb143e048409c81a5011a004c06e80df12ae256408d896b0a0e07ec11e854f12e230945238bf50ffe26444f5897910ba192411f8a1900b60c94103810f03ba0cec4b2423f893a297c1618de516621a040408e57104508f60fd895512d6141c24e849b0bc625d42d98551184a26442b6835514ba1fec087805b05863bbc776897b0d0215dc41141fb8222044c1a8805a8237127424d85e312ea25546178a7d0172046c4bc8a19064a1c7c32581fb0416217442f8ab715b608fc4b8850b105a02dc042823c847f30bc24d85670ffe37e45778113010213b409484291dc908f62a981650e8e256c3dd814b0b5225f20d2c01f000200a44aa8007142a12744b180fb143e048424d81af037a06dc4af8a19056a1a6c52f8eef1dda25ec3d787fb0ffe1fa44bc871112e225f4309850b0aa615dc2c9844f0b6e30bc469811b1632255c09ac1771bfd023600f8001005225540038a15093a258c07d8a1f024201942f18975011a25ac2838445100a22846508c250c9215442ac897912e2291c4ab408d803e00a40008963000e285409c8955093a03ec50f8121093601942f18975185e29f409a81a512ae02e408d897914320c9432581fb19b2082c24f84a910ba215c42f8ab7141a290c56d80b7047a0ac415e896112be02346e6895b044e092c4b3423d95ce25ec38082d7203e0e2c3d78b3112bd0696617849b12aa05a40bb815d12b225c44ad87ff1bf21694040814b029a04a4278841f1dc904d600f800112c600a44aa8007142a03ec50f8a7d185e04e424e8121093601940d28a190586046c09a8ae712ae25ec11e8d09107220d44068a43088208fc4bc87110e02184c16b869b0716257a11fc2c30bc60d4c66d87fb1996181c772875b087a1b2c17d8738847b0b0c1838327061a332c4bc89651eda)))) (q (q (ReplayFast.packedGroup 6 0x1ebc3f48c151ffa2864211908c859f1be437882c30d02286432b85fc85971b1c36486c5014e16ac0a541fb8ada07ea15ac97314ba02e41aa87fb12d6043c5dc805b08b20b0c4a2843f09323bb4134c3ad07521ab20a2c54f0aa607ec05c8978827320144688827000225544f180b504ee04842a8855312d625e46178a7d199e1fec31986f8824302144aa812101f6251424c896d02720bbc2dc41398b1e16541344121830e064c4ad8959011e16544a285b9093215e44b6410582ee155411f810482230004032806100c604840db82b512da25644af8575096e255c0a981811b4a08fc4ad87af1335030e0e0800112aa04444ab80dd007a05dc2aa823f1a1220e441a883d13a2276409c80c3101a018409089590aea06046ac895a818700f406e8177000208fc6848835148620e44e881c1001e17dc71b80bd05aa28641458297018625844af8965028a0b2c4b3413980020ad440280b5089203ec09c42b58002017c030806312b235944af423f86460c3450c80c312c904460e0800112aa06dc088896d08921a1411f82cf12f206b415a88a118060bbe2ba85790aee25646bf897a859f1a1422481c100021c0c32787d111c22e6c484829d06ea407c50c896b060e423211fc001036e054c0a781870326256c4ac85950af223e460181ad11a207dc4bc41118002255424c89450b2204440178041007e06b44b58a1912f20d44563864f0fa2043c69f815312c207dc35d828b171104460008499128a16444aa8111104e20a44178991134629dc47e89d9047e0ad44bc87030aa6193c3e881f7203e30540b28307061e28644ad8f6912c90ad600080b903d225ac2a784470372120a11fc0010b2206dc0e08153029e201422385ed0be625ac0fb89791612286414e820b0dd20c2c106c25512c907de2a98e18822312644a28001036e092c14e8a190222054c0c38371016904461a881b703820004089810f0a9e01544b584470372120c08888a0836f000402f806100c625644af81931ac9044624c89450002201412580df029e0a5c4ac895f075201ec09440b1800225cc0e085e512aa07dc24c89450162287c150811112d611640208447037211f410688a11322255c40288290342037c1258959052e160c5ed895e822300041508499128a07040db89570342291c2b390d312f204440898a190c9e00bc183829d0416269412541b780020a8424c8945047e06da150c00100c204842c18958847f1ebc3fb87eb0ffa25ec4be89790e0a1a0c35b83270c9e306480f41b7807a037424c89450382000411f824b104e20a44178805163223f42f681b712ca09542f986e884ab1adc35d897d20da2582125c0b7145e054c07d423f807a03740e0800105160a5c14e896112be28640a2826712ce2594165830d036e20e441a880d148617dc16a41b7861a00f406e80011a120d6c0a981690a9e2d2c4ac40b1893225140e0800112aa2fd43ff8da512be018c11f81b712ae02c401e8b331b1237944b0897b0d02024413e838b0472283c05b41b794fa1ffc0d08567036d08fe3ff800117ea07044aa896b08b20104223820d12ae068452381fb01f625e42a787030caa2ee44508991118620a43408d97016d083622381c101ba156440288a1177107de0008973038217944aa896d08aa126c032844903ee255c06e803d100a22841068a1f0d8e2fd43ff823f12d6328464f86410232286211fc6c714fa1be452a82c300ad083622480650382201445080010d0a092c4b5846d0a2a06a44bc87030c9e24720fbc449038200040d08a4712f21c0c11f8a1f0d0a193c47088c312122284125896b0ace434c0fb820d1431092e02083b6847f11240008bf50ffe08f44b580410caa328445088c30d021a4c4c582bd12bd041e00f8001011a17940038a15005225540d28971020e06f44b684550936141c286896b143e08f6236904e837b06944b881a109ea12644a284fb0a0225ac50f8a7d0ace1ffc0dbc5dd097a130c727904e834b142c27f81399f3a25b2083c4f5003e000404685e5000e28540148955020e25b424d85070a1a25ac50f8a7d14aa1b1c3ff805702330b0c37c4107803e00044b1895701ba13d40468973038217940038a150052255424c894509f614044b58a1f0ffe36944af81d100c602c45998d891ca637944b0897b0c6e1a0413e87050716332c11c830715c902c6000895500c629f44ab803d01ba070450c805706460a3c05886350de21a0434e897b0e0a0e2c72c40b1800212442468565088225e432b8cd8811b007c0008007142a00a44aa89630bc602344b68499128a11cc05884fb0a0213fc4b58a1f12e211343388d4b027102c605881530002178c4ba8499128a11944aa810712e2066c0c781a112b2256c4ab80610b3a023c01e80b5104a22ac7bd86af0d82287c4b08bf51f01041e05881530932251400085e312ea25542c8810712f204640d28825119e06b405a8061024225642ba81930b7215544ab41ad800200f4020803f12ae25ac5848a188243000402f806100c62564721895e823300044a285910b6611940428091011e25844ad83ed030e05444ab85ab007a15540a389650e520d6c0768c4e820f000424c89450b2202c40a985e312ea119423989550e3e154c08c81070122023c4b0895b030e255c01e8dff107220cc41e88a5131e276407685bf12ca) (q (ReplayFast.packedGroup 6 0x6a2265c5e312ea119424a896d0d32149c4948015060e1c7c0938a19051a06cc32584cb0f5e1f244bd85810e1a382c3c689590736165c4b38957066a25940ee83bd171a217442a89eb15d62e1c17a86af09a214fc3788c6b14fa25aa265c5e312ea192c38f8465092a25b44948307072e255c19a896503ba2e3442a885f170e2b6c26887471a42153c6f5896a872f010c2ad8d9a824f12544b6869912520054183834b0666255c4b2855b01da091c3d787c9024e33944bd895504ee045c01e8f7702ea0e5a123c55b092a25b400a81c714be178c4ba871f08ca24a4123896b0c92174469042478bc625d434c844d2146184c4aa86fd09963dda004c945092a25b44948015060e25c40858a19051a06cc12385e512e611744b5852314fa02cc0048979069e0cdc4ab896502f2155402180ed184e1072004c49512da0c1c49481b3051a11744b5852314fa02cc00a86570aa60f944ab833512ca30742ec890912fa216c47b8ad304161e444bd80030012380a1f2c17900862782123c945092a25b40858a1912e216444948015060e178c4ba8465048e0d3c19b895712ca155402180ed0e5207741f28200848f178c4ba8945092a25b40858a1912e224a44bc824712d6148c53e844d15aa04fc0868570821725144b88591092a25b44948015060e297c1a5834d0666255c4bc857112ca05e42aa87d501da007c4b58523027e25cc2048c1d099a042a2ecc3c70e3a10544fb8c1a803f15542c8845909ee007c02285bf002623922ebc67f207d1756036857b01b220fc60545d1899e27c21e7c1b3051a3b3402183cf1125117622c84f70aa211722e4c98917711176023845c8b6b06cc2cb45af8086036466c459782d6010c06c8d0910720f3e42d83ce8aff1874100454794be341a1a0c03d0681150e3eb8ca28a832fec008882c8a730d3c6fa4537973a327a29ac54b183514be2aa8bc311ae14ba299c55502f2193c1e8883d020614bc2a588d314ee306a298c277154d11f6322804705360774188847d13da2e32297c1790b7e1514081452d85362e343118b808a27140c690450f8a0a0e4a273c85b1719139652e8dae89c71f2c69744e18dfe407a26eca7705dd132e56482ee898b1c6c60d44c18b1e16ea25cc7c91d1d12d63f68a60895f36142df44a98a9e044a253c34714d5125e385848783920b82242c27b17ed0d461a882c304450d4e33b83530435117632c8bb117710c76326831c843b19cc10e408d8faa023207dc08b01f5115e3368d9088a7111c63d444b8f7a2b5a21ac7f9175d10ce02088a2885b141c66a42478656091a070c51501c110a60bb8d5e884f14047b244238316400a20cc03119cd104607890468813156c7ab43fb82e23cb21fcc50b1ded0f8627f8a2887bf0b1c74443dd8c8e39d21e9c6530be90f462a98e1c8783154c59a43b9852e36fa1dbc03d15f10ed60238e22819f1f54067420f8a16083a172c53305c90eb624c8a5484c713f413143a9893241da1cfc03b1c8d0e362898dbc871705844cd4389806213721c0c6331eb90dfe3218f8a86fb00fc7a5437b88b23ce21bac5551ab10dc633e8e26856b19cc15a4367800230da10cc34504310d6e0cd8e9e868714cc74a433f858e374219dc0551bbd0c9e2988b02828f0fac0a34325831a30ea191c49913050c8638c8628863f00e47c6431d88b60774624430f8ebe1d641a48714861b1c9c1ec82f486170ca41408e3285f7298c10242f18d963a2a177cf4d0e910b5e2f485f115590b563398278859f05b44e041d1830210fc1d483a503a10b2e05e89e3105e17b454342b585863bba134c69713a908fe2b385d2839f12544a241c193263c4a0a7c277145d0516438825a8223294c618410780ca2adc408849f017904164d280b681871b2c3f48ee4816328f45b8408d89fe033c4da8b708053216c50b401f8abe073a00bc7e91e55003e2b088da800f00a400f800112c625540038a15011a25cc2f281c1020e02c44b880c3143e044400b8449088e003c00985ed0be617dc4b6896b093230bc4a28591028a255c0bb8555047e041441c8835107a274452189d904960b5c7dd85bf04ee1dcc734897a828b12644a28c2f12e225540a28153030e064c4ad8959011e02d441389a1029e39a44bd857b1151053e13b82bd151e257a0a2c499128a29f4617897112aa051416580b901f604e44bc8a19064a053c4ac8171016a20b44178277109238720a7c0dd0de21bd421680df8252131409640dd898e130c0954017800225cc2f280b112e2030c50f81c1002e002c06e80df029e255c4ac82cb04d229f452e81fa84d325cc15a8c2f03f60d543fd810f00b60b0c72986f304d210fa165c97112aa1abc36386c90d8a0b2c4a2896112fa256c2c880fb07ba059405a882514a622ac2a48142856b25c40a282b503f60d543fd810f0df20b0c02d42b5817225e4381813914320c9432b82b504ee082c42f8adb06ce0b3a15ac6570e061be437a87af0d02237c60a413986a24232088c01f000200a44b18007142a02344b985e5020e02c44b880c3143e2554017803d008200fc4ab896b143230bc53e82c306a22964111863d0c6e07447568a56802f00044b985e5016225c40618a1f038225540888805002e20d44508903020a255c09c815302e205944ac895b028a0ad44bc870303f630bc53e82cb059e) (ReplayFast.packedGroup 6 0x25644af807b024e0e640978a1f042e12dc28083a9125225e44ba839312d50ade32b8d80854b126c0018373060e25144aa82b7054a001c4ab897306ee25744948079008606ec2f2838b05f225641bc838701b2259c4bd8d090d5220e4419883d10b626744ec8363066e1c244b283d30aea12dc2c089710b2215542dd840d1cc202ca1e9c78b1dc21e343b1897d0f5e166c1e387270f250d8e494895d060e0d8c4bc8617143d0e2e066812f025225c42ba858702fe25ec4ad87cf07150a9615b849b00060dcc18389450bc6001c4ab837712ba25d44948497039201e4353804308ca0d8c4bc8251143e1c7c13b82a507ba258215bc49b00060dcc1bb82b700f20e6400381c3069a0b8412886a90e1d0e663538ea086ef0dcc4af8383070a25644bd80770fbd0be64ab816b12b1045e35082b90cfa149c3fc86fa81af00fc14c89d110b6035c47f861d19ad035e01f829913a2216c47f800d0401034e29486a1057e1fe44c54003892a3dac0018307128a034c1bb89771432001c4aa89290536140401f8547022e25e419b80d712ca0f4c1cc82f887a70a6c20e83d311250dde06984951ed6000c183894512ee2864003892905360ddc4bc834f066e255c4b28043073225d42f189730376194c105885b01ae224c1f2841d0bf225c206bc7af0fae1f344b8897b0d52160438480d68733119435987290c8e38221bbc29b060e1f4c32e811706ee25d42f189730c2e17844ab8897066a1054126896486ef19742fa800912d625c42fc8fc912ad045e32e87d305360c1c1bb841d12e6224c08b85e310b6255c4ba8b8d066a07744b241178086224c44a885b1786082c0088d0881a712547b58003060e251406981171432001c4aa8929069e0a642a38a5d12ae08bc4ac807b075e125c09785e50aea12dc2c189710b2202cc27f8c210b7908be03080d90681045e35083071432001c4bc895512520a6401f839912ae0cd44b284070a8e08bc3d787d50f921ef44b8897b12fa045c2c083b1145e1e244e887671126259c1de84128a8f054c0bd816f12e23e444ac44078c96195c17c439982ea186c3ea87c912e225ec08b834101b2256403d8d6e845f00fc14c841d1126274442d8a2f001a285a06bc3b10f19034e7b580030d42125418382bf0a56034c52e8cab0df61ebc3f08a19000e25c44be8929069e0cdc4ab8965008605e42aa80ed078e3182069c0031ed601e435082bf0a561254183894506c62864003897912ae0cd44b28723045e17944b9898b0cae1ebc2f08897049a105c20a81530502035c069896100a2026c4b5895b08b2155c2ce80f313e109361dd83c3078a25844ad818501360522117c5e3039225d412682511a8a192c0ee83b1073225644bd8967045e1f241de84071122105c0a9815901a6026c4ad44078e46221453b82f50a7e27f21b1c0790d420afc2958407060e03dc1b08363143225e449480430ab6151c2f28973131606ec32b87af0bc220f442f85ff0416256414083af019a2584097906d0b0e20022a3c55b0086178c0e4897504a23514325871f076225644bd85ff0f922b2a24ac5471ed60c1c4a2849512ee25cc0038929069a0d2c199897912ae25943e9864f0ab603b44fe85e1121620f446b85d112e2164427e817903ed0dde3e9864f083a224c44888f714ee0ddc2f8901e8c3705d401e855b083a224c44a89d11786331451744958a8e3dac18389450bc611cc4bb8975000e24a41a689790fa612542fa829f12d6132c4aa45479ed6049c001426d8a4609b2093c12702170054085834d0a8e25e2093c6a1057225142f184730216149c655812712f1185e3e98653053606ec2ad80430416217c47e8adb143a17c4653461589fe033a307c06102de28ba301c657037611642ab8447008e201a2ffc16b1381000e001895e8beb13e41c940098e3e098c5598f48800700244a2849b0006287a265c44d0a4a4102001c295060e005449485f512f20d341a783371432255c4b281b30086132c4ba85e312e61a1c329800304160ddc42e88570fae2f0c5068971047217e40058d088beb24a414a83070fa617d44ba85e312e61a1c327898111ea000c53b895d06660d2c4b289570ab630722fac929060e1c7c3218495143206cc1cb84cb12ae0cd44b244958c861c7c232830706660d2c4b2895701da156c3a389f11212133c24a44cb8c8e132a001c1b311ea23cc4d18a0d0416000c11c44cb8d6611940ee872916aa080a24ac8f70d66190c376400992be251424a896d002a24a40048527099617944b981bf0bea25e43fc834d14ba0d3c19b8a1912ae259414680430bf226f44b086c90de21be434082b312aa018c50883a08bf305ac0ba85f792b203344aa45f5892a25b44948973037e179429383070a8e286414686570bb2255c2f6885d10be27ac2f0833d12d6116402384470aae11fa2f6ca17041625540238fc912d5178647e8adb0f22407a2ecc6571252010c2ad820b10ba217c5e189eb15b617442a58549072e1d1419e85f708fe25aa2a3c9730a4e24a400a830706960ccc4ab89650ab603b439185d1107a2b6c60d87c90f7a25ec2a3897c8ba33ddc4aa80cd12b205ac4ff44cb928a12544b685271252005418385e30d3225d42398465099625e43fc834d0cde0d3c19b8cab14321bc44ab896504ee1abc021872903ba2d5c326896b089a))) (q (q (ReplayFast.packedGroup 6 0x30a44b081cb0aaa03fc00281031cee03b44ad89650e5e0ff417f42eb8a56014c58d86370c7a09e425f85d6834f003c4b88f6b125225144ab800312f225cc00385e5034e072e19483130395069e52e81790aaa16440d3895d008606ec1c98955053211744b58c2f016628ac17684d512ca03b4175439382f215542c8852b01660b54176896501da040c175883d099a27640d542ed8e5e0bfc18083bb03a63dfc20d42eb820620e44198b1910b6263c44882010e2e106c0e982eb077d0b5613b828d0502257c6cc8960834f29740bc85550b2232144b280ed034e255401e84ff1eee20e441e89d113b20e842df895f0f5e1f0c15c8c930d8a25f20d3cc8512ca03b452e81790a560b14059801f12d6014c1558c8f16362cb44b087e103a6257c13d83c3175625f2007c94512ae003c4948a1f12e225cc3e98392801f3dac4a2800312ae156c494832d0e7617942b8897112e61f540bc801f12d630bc53e800f12aa0b544ae86570086178441e85ff096e39dc4ac890b12b6235c0d3400f82f21f542c8832d007a13fc06880990016003a16ac2c500a6088431e80c6821725147b5895712d2000c2f1810b05aa25741e78a1f065224a44b8897500860bb21e7c3290bc60054494897912e225d438582df035e07244af828d079e165c4bd84b512b10b567b5800303f3005482f89788217178c4a2895712d20cb408581f912ba287c004c65d12e200244ba41f9928a3dac2f18473000607e450f87d305a907e64ab832d0bc6132c50f83f712ea17d44b5410b928a25a40fc895d0216035e2f1892912e225d44aa84ff01ad042e4a28f6b12ae0cb439d85e308e614ac2b8892912e225d43ea82f9021625aa0fcc9451ed625a400181f912e21f5416a41f99ed6297c34c81f915a10b562f18957002a25c44ba89550ac20cb430a909111a61bf426e41f99ed6297c34c873b0bc625a4001852b058a0b5431a821b03f2200400a863b8e1a42421fbc3f7124d07e63cf86cd0f360bfc0fc46359ed6071c00a462f837e0a5c50045f183460b0421f45d5832a16322dec7fd15422c92072c0e505e9166601e829700c62fea257c4ff0b32023c2574587956a0822006ca17001a02f22a3c043037623b229ac6f1057a1ab2299c2c314be3232292c5911e3512ee18d8c1c896f156c19784979e5e306a24ac5010b2215540bb85bf07322352243c50105161aec04880bb15862202206c55b01da0c6c4868c1c873314044e888f707322dc216bc32b0c9e235446988f714ee0b5c50e42ab83da0aaa1f2c7e1148902360bd8287012202321e9c7e31c990e6626d88808557014c15582208727156c196859102f213f42df853311a6001453b85351d7d0e2e395875a81af0cac30a80d711a90de6027810e829f1acc3728b5d11f6074c55b814f04350c262aa817704fa3c4217cc4f71a410bb6323826309fa1f5c29788fa855f1cb43f0875a8217113466340038216000c4b48347000d042e0858956854b068c29487f7015d09c63388e6f00ad093e157843a83031a643ff82c71bed037e1d280de821724a44a28003093625a4183800706920d14198897912ba2594203855b00861c8c0768181020220e4419883d10b62b6c3a287470dfa1ebc08589750bc625cc0dd807b041625ec13b83a7131a0b8450f81cd0fa21aa46f68970821711940ee810a8303001c00580d912b20e9406f8153032e0604081895512b620e4419808f13a202d42ce84cd131d09363e3823182da175203cc71f0aaa1644021846501da01e44c7801104e108a61618c2f1cd101e639181dd00f2119442a898f09ae2e1a085c98f09ae18a203dc6ff05d901e60ee864b040d000e4a280030936042c1b983071252001c1a5834f066a25744bc89650462257c03c895900f604bc09485830b0e054c0c8817d12e225ec4aa895b0b221f3c14c830880f308c44af840706e60de41c3896712f61aa412885e512e606ec03c8955007e0a6450b89a50c1d01e62038079049a08a4301896b0a4a3f2419e89710bc205cc681422984ee0a04127822912c103ce3918153030a067c4ad89710b2a03cc2a98f490faa27c448584d515be30c2128c70d090d08c6203837304620e0c1c281b306ee25644bd89550b0e00fc50b812d10ba054c10bcab70741042e24d8015054a126c0018373060e251408582170bca09444af82f912b201ec09781290aea12dc2c1858702a625ec4ab892901a225c401e84ff0aaa1f3c4d9809911a6002c1b1cb191a110be60b789571252257414c822e84a30dcc1188383070a07344ac897b05c2161c37e8709025e12ec1498957125225cc4ae8979037e156c20385d911d625c210bc0ab00ae0dcc4a285e305f2257c35381c9090e1c34300897b070e256403d812f04a204a425b827702a6085a17cc5e30156015c1b9894507060e14149895912f6161c386812f025a0b8425d81530c0a085e69d812792ae24a44ba895d12d6119427d864d0ab234c2085c2a50936000c1b9834d024e085c4af81c305c21c3c0858fdb12b1042e1528127054a05bc24d8307128a255c494810b045e0a7c50f421780060dcc1c1895909360e144bd8587025a054c097805f054a0a4c093834d06660c1c4a28957125225944bc810b007a03b42ad8a1f0a022fe2093c34d0936000c1b98307128a178c0e382e10e1a18044bd8387070a) (ReplayFast.packedGroup 6 0x5ec030857b1c6e25ec18887091a5a25920d5c00714ba06ac3d787cf0f8625ec4be8709071506ae52e81ad02f613fc0038591034e25ac2b58c2f02260f94068897d035614fc10f895b02fa2564307882f13b2328c2ba857b038225ea10fc08f079a28e20e0c69d0fda3f4a0d5c17b09fe16fc1f088d512b627440be860f12b1069e2c884590aa20d62059c9450b223dac00180cb12d613dc22c85510166287c3eb81b9034d02ce00180cb12d6111c2a8894509ee16447b58a5d0a5602cc079895d008e06ac4c98c9e81e73dac2958003009e0b1463e863703da09e42638996811b25e43ea85e51252154c4b9800701e625540bd8615011a2354469896113a223dc53b8791056e25740e08a1f053e0e620e0c1ed0cce0ab410d8221038600bc1d0895e81e7154c2c887d5038225ac86180f312b6287c0b384fd03ee235416b88f712ba30a43368217855625820e0c5530b221f5427b84590caa069e1098993035503ce29587d514fa0bac861805112ba256c087832b080e0b540b380f30bc2259442f8897171a106c0e98232819f0b2c2f989e28013003c7b58003128a00244b480cf034e1ebc49485e3000e25d4126870b20be11944bd82df05ba0b8c4ae87cb0c0a0e944af8a1f164a04d44ac806d1cde153c4b5895509ee011c32681711ca9069e4a280031252178c2c8800712ea0934385905f08ca25ec16f82dd12ba18141d289590af604d44b584f70aa219342db8993042504d605c856b085e2c92067c94500063dac007800912d225e406787c712f6001c06bc70d0151033e4bc85e30b22154c4ba8465019e2c144b5856d005e13dc32481130902054c0e040cf8bc625d4232871f000e154c2c8892900f225540db80cf12ba00fc06b80ff82a605c407f40d7880e13fc2df88d511a6235c4e88a770e8e092c05a81fd09b622f2067c1c702720154563822308560b6a03cc19d2181018e33983508013178c0078f6b0006251400480790fae1f3c3e18a1f12f619bc38388e30a9e15ac4b584f700c625744948047002a25d44be82dd055e0ec44b2895f06220a3418e407992523dac001894500c6257403c896b09ee178c4ba85910aa211943268c6b114a23542df81ab02f6255203cc9451ed6000c031895d0ad62a8408981150216054c0178051143e24a42f1801512ea255438582df0c8e0724131895f042e23ea031c73b03f1002613985e3128a25e4494806312ba0cac004896b05f225d2004cf6b0bc611cc00789450656178c06b800900a204d2031c92912f2003c001894500c615b408a804f12d6157427b85e312ea255406784650c9232da031cf6b0bc6000c4a2805504da2b1c50f80150bc6071c10f822303a609dc4ba871f08ca190c5af4049832e10fa009c70f05b9003e0078f6b0006251403c8012803f1b1472940138bca24a44ab8971000e155400f81a700261ebc126897b0f961ed450f897d14ba08c402486c5028e0f7c4af895d192625944aa804304ee03b418b84ff00c62fe2126c70901530e9c16e40498f5e25c41b88e530ade1b14114897d0f6a25ea009c95712e2001c0d3801f0aaa16444b985e5125201244ae8043037602a41d182dd04621bf43848a1f12f613f432986830b7e235447b88e10dca004c12a824d062e2592118c7fb057a1a846d28e4b0a4615ba054c95f039a0b7c16d870906e6363c118404992ae25c400381a70aaa164433b8049143e13f42df88d5114a0b444aa80a912d6194422c8c6a85a300f424a8487052e0b3e4b0842512bd094e2df88d31632040c0028ebe834f054c0b680ff81be2562024c677000e25c44ab87fb06e20b0c7298b330ade18dc4b080a9044232cc4aa802f0612257a00fc00712e617944948979003e1ebc3e387bb0fa225ec4be8a1f074e1b146c981a705b6394c4b58955039a257432c845902ee3f6c197825301b2256200fc9790aaa001c4b98929003e2574021832f080e01242f08955107a0b3c4ac819701bd007e4bc85910bca007c18d896503de099c18082fd12c21c5c39883bb07d225f44ad86c301ce05844278ed8803f25e42c8800712e624a400f8a1f09fa193c07f8959074a037c16d8197038625544af82970929007e2aa8591000e179449482d10e1e08a40d3896b12aa05dc00f42d18586386c16e898d12be0dcc1d2823192f608c44ac42718ff629743ad424d8aaa236a0d3c52b1d5d012632b832f0aaa012427f81770a4a0f44469883d14ee12da07fc7d10aaa03640b681f71d7e234c2a58a08817f0c0417e83eb0e6501e64a28957001e000c4b881a7143e03fc4ae85e30b221554494800700f21c2c16e82e306e60e9c1d2895f12f625643e5823080f325d423286470d6615544bc832f0e3e1f4403c874712ca242416880bf0c5103fe4a2897101fe003a0d3c5e308e63dac4ab800f034e2574126832f04e225e2126cf6b001e069c2f18473049a09c63fd82710cde15bc5928006849b3dac007894512ae069c4ae86990006178c4ba8929000e25e4325807912ca0b4417e82ff03ea1ccc15887e90d9a1bcc0e5c6050c020b7a0d3c00f128a03fe00180ff12ad042e617813e81ff16442aa8929000e071c82f82db0c7625e41b983a3074a25ec4af824d12b1003e4b489570216003c0d38003128a24a42f28a1f12f225c44b985910aaa05e427e87d70b7e235446988f71632)) (q (ReplayFast.packedGroup 6 0x14843fc875f0c6618e433d84bf0351023600a85e312e63dac4948009000625144bc80c512d6116432a8557011a287c27c87d318d622944c8890911ea27f44bf879112ca258439f906d0e3625f2046c979128a000c7b58009002a03144b585570bc625cc32a84591252111c29380dd12ba011c046847f04ee0a6414682d5114a25544af862d0c6218ac48486a106023d644b287af13f903767b580090a4e25e44a28003002a03144b585570bc625cc32a84591252111c0798955008213ec0688a27076e26444ab88290c1e25642c181950256037402f89cd04d602da079c0150cce3dac4948009019a03cc4ac8957008a0cb462585fe818b25e42f189731252148419e80c5143e193c093895d03760cac30b829b0bc20482093c5e312e6193c290833d12523c744ab85f9065a156c2f0883d112e174407680e712ca256c0f782fd07fa0eec53f8960818b25e4290833d0bc625cc4948665018a25740dd832b0cae0b542f085d90243217c2f68956818b19944bc8521067a001c2f1897312523c74175895712aa17e401e832d01a21034117861b12ca25641b981ef0602160c16e812f0c661c3c26387f30de1005600a85e4811b0cac301404d89b2153200ac0091ed6000c4a2804d125225d400a896b011a25a4062805900b6068452381131a9625e42a78a1f0c921acc27c81b1114a264448488f5000e035c093897a818b25ac4ba8929000e06ac06b81cb148e013c4bd812112f20bcc4ae8a1f12ca13e43e283191a4102364a280031ed6013400a896b12ea00bc046805b08b6001c4aa81f9212218ec27d86490aae1c7c37e897b09021f245da408d928a3dac0018009009a25d400a808d12ae25ac027819f12ba12a4089856912f20cac326852908b624a401785f50e3e001c50f81cb0d3206dc48487470e8a1ebc3e486fd0df625ec16f80c50b02184426441b78a5222941da847f04ee0a3422086fb12be172c590408d92d603dc02e8059019a2564494800703f218ec04680ff8f9225ea00ac003001225d400a896901fe053e4ab81a1219903fe07f89451ed6000c0048473009a25d400a89690a4211340d48979005e03dc02b8d4b0cf2053c50f418183363ee20a7c6431252119438f800712aa071c06b82a10a020b6c4bd83a3074a1f144af89590d1605a40a740ff928a3dac001800908e601344ba801512d2148422681a912f201e4029818112ae257450f86b3065e192c232855b0e3e001c06b897b0f8a1d1c484862903a607640ee896104be259200ac0031ed6002429080ff12ae159c09f81cb002903fe07f894500063dac0048473009a148422681a912f203dc19680570cf206dc50f871f000e255484886fd172506de4bc8003128a0cb4494800712aa071c16d863b06e625ec3e482470c3603b413b828712ca086c0f5896081ff3dac0048473009a148422681a912f224a4017805100a603344ab895d12b20cbc325816b01b2156c684883d15b61c7c1248746816706bc402404d80123dac0018945016625a40038975039603fc4b5804d0342043a026c00701ae25ec0e5892912ae01142ac81ab12aa13ec150804d143e1acc0dc81b1114a2644484882911ea092c093829d12f2417c4ae404d89f6119434c87ff0a4e33fc37d895d04ee193402689a9049506ae4ab8559000e035c4bd81cb125203344ac8121143e1acc27c81b9036222844528991141a242447a812712f21c2c82f82df05c60b744ae81af12be0dcc036868b052208e2093c7c50e3e1cfc37286fd0d160b8c4af41218a521a643ff8c3c816711cc0048f6b00062514003892912ea11940e580ff12d602cc087811502a606540c4819f0a9e15a44ac895b12aa25e4030808f008213ec3248a308167001c0e580ff12ae17e4059895502420a64149829f12ba257c6dc8a1e824325ac27d895712ea24a409081f912ba0ca409341218c920eda07fc521075102d61968d208167001c0e58975125214a40668959075225ac022855901661ebc05a8a1f03621f4c45281f91072257419485fe816b1a6437d8ad104ee0afc4ae895f065216d2059c5591252011423280b3011a287c0fc86b309f206e44ae829b14c902ce49480070d3219c44b5808d12f207e43858cab12ba0b7c13b8329035e165a046c559008a0cb4324871f159617fa007c687037e2e6a004c971001e3dac0018945001202344b480b30bca24a42c88973000e06ac4aa84ff035a06dc07f81c112d611642a88bb9114a264446a8829024202d20e0c4ff000e09344bd80b90ad6064c0c3895912b615ec04780b5105e276465187af0f6a29144be41ab800e09344bd8f7d033a01e44ae810f0226037c4b58659005e153c4ac84f7088e39242bd88a5132a23540ad8ef312b6108c4be40b3816225e42f285910aa6255405987af0f8e1eec3e8897b12fa287c3628d931ca603ee02d8b048167001c07f8929036e13fc4b985e50b7e03ec46a802f007e2c144ae866d016634fc10c8a1f12c2257c13f839881f713fc2df88d513a212bc05a895b030e03ea059cc2f0bca04e411480550e1e2d3429940b1833a01e42b68112811b3dac004800f000625140468f6b0bca24a400189450b2225cc00380b312aa13fc0bd81ad0356287c3eb829f034e0e644b5884d11aa2c242b58aa1194616fc4ae853b03822564799895b011e02c4618820c8383) (ReplayFast.packedGroup 6 0xb0c3ff8f6e884b156c026c46b0099108e27f8bd487ef19247c642338c8e08ca012c17500490f960ef8fdc87c31af4824423383be08ca1efc023162d0f760c5843c879f1acc32184fd0c52008c45a404d809a135c26d8ff8809b11ac314804d20910b4e169862705d90efe1588b00804b00ec1df88290176009401182a0877f00ec4c889a319e90ede3908abc876b20ec08142ed8c960bb21d4c3c51ef10e861408fde87331b3c1568ee481df03bc1c9c81f110e0bd21c7c6891df50e360cd843e8717040c4cc8ec284c70cc4131438184ee10f2168c03705a208221bfc03701120a0c6d48b1684c71fac1f5826308720e941d3858c86ef077c14c820886e3190c3588e3b06fd07e615981f885f30be43bb435986562d5a18fc189063d0d461598aa885971934165434183ae0a04104433d87f6256218fc3fd17d90c760b78d348613058c67940e38062038c6f142f9920a2452176cfe90c3e161a175c8fb1216190c6f08b810d02187c586861285af264c65d42d5810e038c52442d38ac637a210bc03b042d0a9e367851714fa0a9a168c41910b90aee4e888a505763112123ca5d048d0b3e1c289108597077c23188a685931b5c79a42bb9d3a009405b42af8b223fe2152c51b1f0509b6330826c84ab05bc12a426b8d6209aa150c03b18910a2635a826a84f714243e58d4883d300ec0f4412182e60482139c7e7059109b601d85571c8a0822135cb8711e22e02131c7eb1d95097e45289eb121221743a382090f5e416212ac0691a1d092e0ba8bf8849326245e642479846351a119c29d041107a62a881e884631564621422f850a0f72114cacb1c4908863e8832f053a1d1c53b83f8843f1b2c134421983ae081210bc1df0c9a322c0f4420d8f6a164c46041f98d9e3b920f4c64d1f1907066e78e24837b26d465141b78a1605ec323838d11aa150a0d8c7d7053637820d5c06b1425053e3228f8c824f235c5e181790a5e040c25085450b75048628485790a85045e38f846b0ab603ac7128839107a207c56d861d0e8d042e53e848c81bb022c14f80ba819f156401c80eb08ce20e441988a5063e186430e898f09b23cf200cc5910b7e2354233801b00322bdc30f88b4811b00e4712406d800600040368a15065a24b2036c0031ed63e742f1800108ce252c4a38a15125a0d9c38f85530b2203ac0bc902c802b1c7c32589f0801729f40854009897a174a001c0091ed6000c4a28015001625a42f1892912e6001c0698959011a25740dd80cf148e09344ab897b0086036406e8a1f0ca61a0c08b896b088e11642ac847f1142230c40286fd00da0b741d1895e822f1ff42f185210aca19a43af8639018e06a402b84bd1b41037606c80430ffa178c4b981bb0a4e03146d2896b12be111c22c86590ab211fc03689c2819f178c4b98929011a25740dd800701a625644bc8657011e07341d182dd0e1e1fdc0598955054200fc067805b12d62c142238557144e255c45080d91009033e00380d312b224a42908da5143e0a740a7832f02d208ba059c1a3057610fa047c2df05b60e9c387408d800e034c4ac85e312e624a4079895f037e01b40468a47049a32144ab897b12ca0364348838f01da023c4b5844708b20b4c2ac88051012200c450886308fe11ec11c81b909ea133c13b8a1f131e10d4393897c811f178c494800701a62564523895701b209344bd80f312be01b44b981bf0aca031404783d3143e25544be8501052e06b40b487b3019d023600380d312b2178c49480f312be01b44b98979011a25ac22384590caa155c0598957160a3df4017895508fe06f44c888290496037414b8a1e81e70e8c0e182da81bb1ffc2938da51666257c13e8960816725cc4bc896b0caa24a4223800701a6256407b80d9008a15cc23f88a101ba287c07982a5074e255416d82a1016503ce4bc800712e625ec38786830dfe398c16f40dd8ffe149c67f8de500b2130c0d18e04811b25e400380d312b2178c4b989291e3a19b4047895712aa156c06c8169011a00f41508a1f01ba0c6c4b2826703de258418084870e621ee44be40dd8a020d042cc828b059d034e0cd80de811f14840d182c108ad0236336852112f2178c4b987ff19fe0b0c6c482eb1b4a394c017897b0e1e0e044aa86370d8a0b74180897d074a25943d8895902d21032030c04f033e043a005c0150bc63dac4948009000625144b9808d00c225ac047895d03761964068895700160a6414d828d12aa287c069895e81a315a40898115033e016a047c5e3125225cc030896b088e001c33582d3190a25940478a1f09f206e465088a5132220e447a80d11ec625f41e9854f0ad2255c18980ed0ba1034613b8295051202464af8961038607b410d408f990a25942f1892900c225ac169845912e6111c3fc81171666257c4b0808f12ae15a41af81e907a625540a9897d09f60e84048859b0d8628f2047c95f04f617e42ac831301da174441c8b1913a222944488f0b090a0ddc4aa40618bc625cc4948565018a287c068895d0376194c14d800b12ae3f24089895502a606540c4895912b60184047842712fa1f8c522400b8bf2010c194820b10ba2f0c55b8d090016036451785f681a3031450f86690aca148478e8c8512ae25942fc831301a20f4c4be859b0f821adc39383c7174903460688289042e2552062c6690aca))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc4bd909105b6257c37e860706e60e9434a8eed12b21ffc2be8971034a05c47074029800204f2006c0070002178c01480751432000c4bc8647064600343d787d30f721f1450a897d12f6168c38683a704a2035c170895f060e0d1c198860b05221a3403889570e6e1e1402182c90ece08d44b0822712cd003600089790e3e000c19180291432191c03a800d064a256c0708a1505360cac287896b1f92255c021815f08650386000800300ea00a44bc800d064a256c38f83231432191c0d18105021a25ac7e489570086156c0738df30e8e2584484890b013e296c42d8bc301c204044be80110b3e081c31389f0821b14146904105800225e450c80750bc60cbc18c895705e62592006c00100060c8c50c864712aa0a7401f850d00ca043450a832b05da156c4ab8105001a02f43118b8f1051043650c800112aa00fc14e871f00060c8c24c8647000e13544ab82d3065e156c219896b06e2133c0a9851512fa098c4b240758052000450c800312f225c432383230e3e154c3e88075142a0cac623890910b623dc2964075800225e403a895512e21f440018323000e0da44ab8043065e37cc060822480eb00044b88003064614243e885530e3e12643238007053a00fc1fd82ed0442256450a895703260e941a383568053000401480751432000c4bb8979064a147438f840712b604344ab8043065e156c07382030e8e1ebc0fc896103b20d6c50a815f050212a4081435b8002000c28e87af03f2126416381a301863b944be84ed09e21ec467d835b12f5080e00080e70086000c484890b10b62f0c08081030022057c1038a1503b20a944b0410d800228644bc84070e3e00a403a80030a3a0c8c4bb8fc9021a25ac50a845f0aae011c622832b114a27ac484885d0e8e1ebc0fc83a112c101d601480011432000c4bb897912e20c8c38f8553080e01d44ab8043065e080c50a87d5188e049c4854203800225c42a9871f1846000c19182c7018625f43dd85930e8e0304480895b133a062c1b58ffd2116258203ac00112f2101c4b885530e3e000c191800706d2285419587d5188e24244808a7710b6267444880750a2625ac0b9841b171a0eec0e981dd12ca0cd417e41738002000c140828d08fd01d60008003093225c40a9816702e6256c4ac809d120e052c0a480750b1e16a41dd895f12fa06cc14687970c46080a1b4c347016100a600084311432000c4bb897912aa0c8c5fa871f080e00fc1b48a1506560a64014895702ea156c22e896b14fa10cc220c7bd0f92087e10f897c8867156c1cb87470022242c5e18d0880532864000895506d2285414c832b080e2fd400183230bc600a43de897d0d96116c2d1847112d613cc2ab8507010a10ca014ca19000225541b48a1505320cac01f84070e3e000c19180070882141c4b5845b12fa135c014833512ca077426783c70a7e29ca014c0011432255401f84d705320cac2038007090a06244ad844b079a1bf420d82df112606bc01444d79432255414c832b080e1c7c001800702a6058c242895b066a16944b2814b03ba133c1e380a10a7e14ec4b086bf1249110650c800112aa0da450a82990656000c1918065007e101c690896b020a20b405e81b31052257c4d182a708822582082ca190002255414c80030646019401f800702a6058c242895b066a16944b2814b03ba02140828b8c86d300044aa80030646019450c803f080e126400382a50ffe258414184d512ae0cbc220885d10ae27ac55b8a0d088e25ac6fc895f010206cc0ff849f094616bc11c895906e6066c09441ff97ea000c05e836902a605740ff44d583420d1c2424431800e0004001897712f225c424c84d50f5e1f543e38a1512f61a5c38683a701ae3b7c17082510b1618140408eef0862241a26ac00112aa25c40d28a1912f2101c001832309aa255c26b8a1506fa0cac0bd83d1105d13560008003064601940d2803f02ee0cbc04c8d2109aa25aa26bc00112aa000c191806512e2069450c803f12f2154c24c8007068e035c4bd85890aee03ec26a8d6107f6054c65f895889ab00040018283051e11fe23f8960899f07743908fe8801b00fc14e86ed11f623d455b89a300190b4e197829d0a22158c169445d888a11720fdc13903f51336280808b00660a745d144c98646000a263c34b0c7512de1a280d6896b07744638b3d01c912be1d882508953139c41c4495835e0e52176c29b092a188c17640e5878a039224ac29b0c861f4c59586430fa60cac59182ed8fa60cac176448d8a1a019414e832f17f5121e32d8c6a87ef00d41fb4485821e044c2b3805a8903074c102439586920b7a0eac1d504450d4628f8499013e3b9c1a8437780660cac325837686d702846b1435781ae0e5210ec34d20bd020e28f82c50ce61264027835706d60874087860b0322020c54b447f854e257a22dc567185e29f424c87e70b461b2c2ed845b047d0e562c4812c843f087c4bd410d833e0c9428f84990bc60b1c3ff82a505e609cc77284ed09e2337c5778ad919f604341ad843d087e16341ca840488bb141c02080651b4d116e13485d488af142c2a044478ac61114283848288830764141820886d302142789059016d0d6e3ff86971dde0d6c74286050c020da4041432794be308c0298f5f064e13a43048278886b0eec1b98416885715dc34a8e0e884f) (q (ReplayFast.packedGroup 6 0x2b450a8101016a140c4b58173020a0c1c1a7833712ae2594021817901821ca40ee80ed12b629cc7ea809d077608da082c007000a000410e8a19001a308c0568a1500060c8c08080b50a0625ac0b984a509461c2c16f82dd019606bc0e4837312ae257c1948179091d040600380050002003461180ad142a19bc00187c30f9e087a05ac007000a00040068c23015a285405a821d14320404183834f066e255c4b280430aaa05e4076838a8203001c0028001001a308c0568a15016a087450c800306461c2c01482df05ba06bc0e4837312be01c414681010fda1f844bd897d0d2a164c11c886710ca235c4498ca30b6e3b340a9854f0226255a080c0070e160b7c3058c23015a285433780030ec21d6c0fc86f10a9e1c5c4b086cb12fa164c1e5899e815b1c2c1a484e50c160b7a006c007000a000410e8a1900060c8c385802912aa01940068a1f0c8e143414e810105be0b7405681af03920dcc4af868d047221a447e88d88203040450a8007000a000410e8a1912aa003450f829d00060c8c28680290c8e019401f834f066e255c4b281751c26231a056c1050202285400080ad12e225540018323001a287c2868065000e001410e8a19007e1c2c16f82dd0ec206bc0e483730ad2257c4ab868d02ea284a082c101142a00044aa80030646003450f850d000e001410e8a19005219d40e5896b066e117c222847d12c9040600080ad12e2001c002821d143225540068a1f053a000c1918065007e1c2c1a484d505c60e5416e895712be06bc1b983a50d1a08e44ac886702d2036408340ad800e0014000821d143225540068a1f053a000c191850d0052191c01f8101142a1f5c1be81b7105e12b4543400d800225540038005043a000c19184990cde00344b88bf50ff201d402b80ad0a0e25ac2b284931502182477e40ad800e0014000821d143200344b8807512ae02b450a832902ea0a643fc80030646019401f802903fe20a458c89a31a1200442bf882c815b00040038005001a25c403a89570ff219bc00183230e1600a41a482a5164a0b8c16e89610a9e15944af83a504fa25ac4ac816908b90036002866f000e000410e8a1900060c8c01481a5015a1ebc0808a150f860df43e7897d105225ec36589910d2e1bc428b896b08be0032080c001034a000c1918065000e001410e8a19007e1c2c1a482e301ae0b7c16e895f12f606bc1b983a50d2a0a3c11c895910ce05c468840ad816a00040d28007000a087450c8003064602b450a837d02f606f205ac00100060c8c00280070aea15e42bb895912f61fb434b8e0a815b00040d280050cde001c10e8a19007e000c191870b0ff60d2459282e305ba153c4af83a5051e0cf204cc59d18a101d638585690a7100363268212800b00a40038001001a25e403a8a1f000a1f4c3e28a15096e25ea002c029000225e403a8a1f0c861c7c001800d000e00144b8809912aa0c944ad80ad142a01844ab855b01ce0cb40af874712162f0c637406186960182056c001013225540028971005225e403a8a1f0c861c7c0018323001a001c2f183451efa35cc848895712d61bf42ad845f0a0a2ed42434099800200144b8802912f201d450f86430e3e001c00681c7016a255c2ad8099142a0cb40708746813300044bc800512e202d44ab855b00060c8c0328075143e14340038029001a071c1a280f3096e072c84882db12be25ec3068373074a0a5c1758959108a15f406c816902450016014800112f201d450f86430e3e000c19185530a12026450a80ad12aa04044ab832d02f23d241e8890b107a235c09381f7000a2fc2080c00112f2154c0148075143e190c0018323000e00340e3834b009e131c0e5810f044625ec0a98530815b026450a800100ea287c00183230a1225e42a980290c8600340038065053e05ec553897b098e18ec4ab83070159026600089790aa600a403a8a1f0c861c7c0018323000e00340e3834501e612dc84882db12be25ec37e83730d1a15dc17c4075800225e40018029001a001c3398075013225c45fa810108822852080c2c30209026603a800112f2000c014800d0faa1f1c50a82b512f501d6014800d0ce600044bc8003000e071c03a8955058a308c04c89570202156c192827312b625f4073859f020a2854196815f079a18844b2833321220b6c37e837313f20bba082c673068a1ffc6e290908203001c014800d038e19cc000807512aa0b1404c89790e3e000c19189710aa615c4193896b08be192428182130a2622941838909161a424204cc34b009e088a03ac029000225e438f8003000e00340e38075142a02644b880b512ae00f4196855b02ea03843a382ef0c3a192437e896b21220b84199837312ca03b45e6839d1632258444882a7083a0a4c4af40e182ea00f40008003121629dc5e188911eee17fc07680e712b225944ad81830666169416d8435029902d6014800112f21c7c0018323001a001c1a58f1d212225ac37e845f0aae19242838445176a11e204cc075142a0004001832300ca25e401481a502f603844ab803d065a02d404c896b050e0a4c23f40e180ea28540bd8001034a25e42a980290e3e000c1918007001a071c1a584c721220b6c4bd86fd06e615dc2e08e0f11a61a5453b895f0e7e3274324805512d501d6014800d0ce600040018323000e071c15a82c3068a) (ReplayFast.packedGroup 6 0x7ec0a981870326256c4ac85950af205ce40785b8823f000400289730156004c153895f0d260d1403284490366073c24e866b035a291c584824d12e225ac4bd850b0aee300c4508ca10372287c3638262821711240328041042504263428d6881f7127407d410780ca141c2b1845281f730bc52b40f9807a0a4c0328507088a066479240ad874e1fd421b403f8a2a295a009c0010026257401f8954802700044ae82b70892001400081bb12aa019407d8a1f053a14343298685002638dc05e8b9f060e209c41788c311fa1bf437782dd05be1dc40e683b112f5004e15b80fb143e1a14329800112aa0a7400980650892054c056897101f228540838957069e121207cc1bb000a0004523834912ae080c37e8b7501f2247207dc0130002255403282b7089206cc0e786c714ba03ec084897117ea1fe406486f912d609dc167410981f6004c0d98a5d0002073c363895500ca0adc224810b00ae042450a8299059e25ac61783ac82130d24084410b8366297400081cf0d8e019424e800508aa11241a78109142a0a64167896b08da30bc2b584888213142c3fd824d12f61a3c2bb8b9f180609dc45082c9193e25aa07dc0130366297400081cf0d8e255403282b70376112424e8153015a25c45fa87f901921bc44b586810a0e196465088a1100a300c2ba811f02562562056c153000225540bd817702e2059450a895712b2256c1a480b900b631c2009c00112aa019415b81bb089225e4203810b0026287c14e850d0d0a1cf471b4013821600044bc895500ca0adc0dd84490366073c24e8005002625c45fa80ad12ae015c197855b176e03644ac80fb142a0a640b9896b14fa0eb207dc7ff074a066c09581290b0a020438782bd05c209144c540ad8002255424e800508aa06cc0e784d5142a0a641958173047a25aa009c10b000225e4203895500ca12740028455056e06ec22481b3039e16cc28580fb142a004c4ab80570ae202b44b5846d185e122a056c001080e154c19780ad0506258413b80650a1603ec50a81b3088e28d416989eb010a1eec42e897d040e074c73340fb85320cac4164013836600141a380fb011e29f461781cd075a2f0415e83a302122fbc009410b800225e4203895500ca0adc0dd8449093a054c0858a1f053a143434282f312e20be44ab832f0ab60694105895910ba04ac2ba84b285e700044aa850d02a6019424e81710fa2256445785750255042e0a9800112f2255424e800508aa073c179897117ea0be44ab805702ea057450a895b0b4a3e140a5857309d6042a17cc15300022554224849d09aa121450a830703b205bc4bd89590b0a04aa179c153000225540e7849d000a16cc0bd817702e228544ab8959068e03ec48383a50256023c53e8c2f01020b742c482410efa2cc2177c6590ab22ea2175c7170c7d0b4e28183c119410b3e32c8122859329f461786f8856f0014000897282e7155c283866102e50ad63dd8d18854f0d14079407f88da01fa131c0f305861fec1268f5a84bf00042644251868e00040d98003000a0cfc36382470162023c3878343039a090c16e412b825604b41d7808084971f5447e8adb0f220ada11bc3290a8d08d637e8b74844b070c5834223890627ac6d1422183860b7a10fc65114ce3282109c651053e048a101c2df1e620b72100c481060107fe02385030aa226520eec7d31e92142456641d98d1e1bfc46f81bd8f921382024c3a5009106de1d2838c836700142f241a5808603640b4848c8333092c41485491981060e3e785770d2a0b3a0b9c04710b104f65108ca0824f155463a41078536010c19481068247141c720410780ca05d42868106821b14540d44107817a20b4414801106c504162bb8b9c820330bc24440e7913e370c12f40b3874602ca05ac68d1ba502b60bb804300ca115a014c50b07f5003672f843c800b00040038029000a000c10e8a19001a02d44b8832512b602b450f864701ce0c1c1a4834f066e28544ab89650536010c39484b481cf00a400380050002087450c80ad143e191c08087af016a25c400183230e160b7c0e582dd0ec206bc0e483730a9e15a42b2895f12ae25ac148868d00e2010c22f8c450472283445040ad82021ebc0008003001a02d44b8832512b614740038005043a2864014866f00ea02b40fc840f12ae28544b0895f0086057c073832903b20a041e481b30402165c42e885b12b22f0c44981990206104c2a7838516de25ea080c0010006003405a8971064a256c0038005043a28640148101143e04141838349069e0cdc50a895712ca0a6c0af80e70e522de2082c029000e0014000821d1432040450f8647016a25c400183230e160b7c0e582dd035e18440e4837312be0a4434680710472218c43489a311fa2e0437786230a0a08144b5802f0aca137a080c0010006003405a8971064a256c28e8007000a087450c80290cde1fe403a80ad03f2103c4ab8a1512c2257c021832902be076414083c9036626fa05ac001000a001c05a8a1f02021f5c3e58a1512f60d2406b41018052001c0028001043a286405a8a1f0c8e000c191810106920d3c19b8a1512ae259414d80430aaa05e476e88c6820300040018323016a287c2848029000e001410e8a190c8e1c2c16f82dd035e07241b9895f05222bd205ac00d000e0014000821d1432000c19180291846))) (q (q (ReplayFast.packedGroup 6 0x1044b5895f039a19643498071051a0b6c16f83730dfa359a009c0010366073c008895d001e255400289730892004c50f8685007a255c021805900ca25ac5a0866901922f044b8854f00de2854132807f069209344bd407f8a121f2c61a406f8ca60a6c3eb8edd008901962828c9e80b300044ab86530376001445089eb1186217437e8045142a0d2410140458ca608da01ec001000a25cc342801112ba194c0dd800f12aa11241a780cb12d60344023850512e2328445088a51186235437e82dd05be07341d183af142a04844ac4013800200144b981b3039e00444ae81bb001e2554224849d18461b1c52e8247142a004c4ab8043065200f44b58bc10a9e01044af81cd00e22edc06c8959008a1d5c3aa86f105c20ecc3564045800206cc0e7800f12aa1b1c1238a15002225746118a5d007a25ac5e0804112be0a3400281cd019225c40098957065231fc16f897b0dfa060a020c2bf081e1bd43ab875305ba090c16f403d800206cc0e7801112ba003c4aa86c7048e285400989570652010c52e8c23000a25cc0dd849d007a103c37c86f1039a1ab413b8c7f05de0cdc0768964807b000400289730022257432c84490fc21fb43fc897d12f625c42c9857703fd004e0d98a5d0002073c363800f12aa308c008895d000a25cc224849d069e032c4b580d1008e25c42a885031c92229446a8013081e1bc40e68c7f0d59004e3d787e11a3225f2008c001001e255400289730892127422a81b3039e01fc4b5801312ae01142ac801112f2195401e8a1f0a0a328445288391212016450a83f30081016600081b3001e25540e7849d000a115403f896b0026255c0228973089200444bc8655007a287c2828ca1114215641a282a7011e257c0d782231d021bf4054897a80830cb43e98496807b00040d9800508aa01fc4b5804512e6308c52f82c50d8e09e437c87af007a259420683f3142a0a9c65a403d866607bc10d81c30d5a1dec3bf82dc802300040d9800f12aa073c24e800508aa01fc4b5801312ae1564022897308920d346428965007a287c34285050372328445088a513d620e400883f3142a0b04132824d180625ec2bb857d12e225643fe81b6802303b4000810301fa0c4c00880d9142a22e44ac86fd17c900f6000801312ae06cc642896501da19ac1a6800f12aa073c24e800508aa01fc4b5855918460b1436382e504c61be44b88a150f5e1f8428181790626094c2c9897c802700040d9800f12aa073c24e800508aa01fc4b589730892013c1a58061021e04546cf897102a606142a7856d12b2140c4ad866b186601bc2bc859512be16e4349880e801f00040028973089202ac0328013020228540208a1f0a1a1a1414f800f12ae00f40ba80bd173e20a453b805901f60d34199897912ca156c3e984ba80b3019405e8827141a02ac224849d0002257c04081bf01fe08e2007c101142a010450f829f000200144b986850a1a02ac009806508920d2c02c89790c9e1f4c45786ef01f623cc4af8a0d037e08e4007837320f9016605580130696010450f8101142a00040028973161225ac048810a8083040450a80ab0026000402c834b01f225e4020809182a605ec089856912e1010600081b30156004c0808a1514be01641a5809101c225ac283804100ca00144b98449093a048c05e85e90bde209c60180fb12be020450980ff83360e0c4ac40fb83860b6c1d783b112b215f44bd40f9800206cc05580130202285452f805906960244070896b0a0e0104032800512e6112424e86550aae32844c8882908a60c7405b815302f6058c4ac8085022604ac4b8895b0b86052a048c277050e0a4c04840e1839e11b402a80fa80b302ac00981b314be040450a80650002255c01e817501c232144b280ed062603fc4b580590a0e15645fc80f904ee2cb44af40ff8002255c0808a15036602ac00980e1190a259418980ed069a05d401e81cf0d8e297c0328c2f01922f044b8854f0a162fe413b82930592257c3a9822081c3040450a800112ae05d401e81b3039e1b1c055801314be00144b989790ab60cb4083896b08da30bc07d8bc10ae2047c0cc863f0e2e03fc0e182b905921ebc0708c1a81ff040450a832d0ab605d401e8065015600040028973089212744af8081037e1a4c5db80d912b204bc1b983b301fe123a097c1290b9a04ba0cdcb9f142615d4686419983de08444b282c90f5e103208fc32d0ab60004002897304ee0a4c164895f0f5e1f9c0e180e1098a25f2083c00112ae040450a832d0ab605d405580130366297c002897308ea041c07c8059050e257c4b081ed044904060558013000206cc0e78005093a0d141538081023e255c0cd8199143e297c36382630201066e0a98169117e25620ccc50d0002047c4ab803d0156127400982a70102257c002897308920ee4317857501b2334c4ac4101800225e408f80ab0026127400284550366073c52f8f1f0ae206644b5846d02010666000811f12ae06cc0e780ab00263c7c4b8817714be0a9c4af8345000a25cc23a810700b209f469f8960823f000400289730156004c153895f0d2606fc1a28065089206cc0e7811f12f2066478f81a11e3a287c087811312d614343278297005e153c650822311421bf45068d1305b90666000811f12f200144b980ab00260a9c4af869300ca11244b8850b0aa6) (ReplayFast.packedGroup 6 0x88c1858299006623f45ff82c905f211b48278109143d0b2622182c884470a64019817505a100960038a1904e6043417c83950cb2141c012830a84230e342f389831432001c50a82730a1605ec0198211060e0cac188833d05de0ec43978a2506021f3c2bb81f119460cfc46a89d106c5084650c850b075e0c2c0bd8299000e179c111833d069e084446a83b1144a1f3c71743b18e1242c2108c03313a2216c10843af806605ec14c80eb0aaa0ca45e68419107221744e883df1c650e862b384a6873b0d1c089410d88da04321cbc6690bce1b1c3fd85170a6a066a1cac34f01a10e362ef82648717230c6ec42a1807619645ad84d3054106360c682ce87031ebc1c0437f88c200ec5ef89fa86fb235469b835b104a189440c43718ffe06da175c32f215100ae0e9802b05d6263a168c32f0ab642a41688839004637c21b4c17b0f9e17021b1c17b01750d6e07885950a9906260c482ce84db0a040eb826c8177022414380ba86af061416742bb8a0e00d415d43558b4e0b3a1a8c187059d00de32581df0e3e03ac01b8424819f13ec1968175019e156404640398072157c08140ef878a03ba000c00117650d0e00085ce867f000449b433d8002253a193c00112550c8e000893c863f00044a9431d800224d218cc001125d0c2e000892c85f300044a042f38002251a177c00112750b960f0881e8137026c167c00112610b2e1568d3c8593141c64f42b786aa1f9452242b58a361ffc74c40658a12154401d8d7700c90aae2d18f20854f168c368872b1e4109f60bd829f0fae28aa13cc7bd140d09d604a80f10b3a3d4a139c00112510996000894a801f110c00741fb8b3e1ef438d855b065a07ec5458c1a84c7110c29b42238faa05ec28582990cae088a12fc4610aa2094e7a28250848b142c122425188c200d45dc42478a1605ec14f86ef11f6235c55b82459d46343a121c65303b60a6c01b81c0847b00dc0eb81790502070211bc039177108d6045829f147d009614c83290ab20092118c1d70615089608389891c49088e1e88cee844339c41488ae2843f141464c421b8a0e3262108cced1c65082e33f82c5092213a437c42038532108a08cc6c7023103a607480310636040a0ffc5a103f7057c1e6814283f313dc5dc41dd8a3e0b1c37c41d98cce32220e7c72b0fca06e20dfc7cf181506ee2a8859108b22bda0dcc34d0cee1d6a0dbc6c90562324a0d9c71f08ca154c2c884ff02f618543ea88d50dc62a520d6c72b002d069e16383dc834b147c16380c28233199c08c419b94fa145c37c41998a4e3a4a0cbc55b01da1c8c4c7418384fa28fa007c505001d0046221801083030c541db413f83ae0dfa032c44300c900fe236803e81bb140406e413d80760b2a09ac6750269048e27b81a680b3110c02c411f8aa60ad2072c31301c9042e01d83e4820f00e411841018b4a0c7a07fc55b097503ee24c813e81f3198c17240e18a3e07e206cc51b04e5035633682aa819319cc6e040918cde238a005c499001501fe2c28180800b00147e74071800a24a2037c9490003000412f405d8a0205ec3eb81a680b31a1432885fc80030004003404785660d42022c6c7048d010e0c785a5199101062bc8b6880270e8c16e401182f21f5432a832d05a5003e342821e800300040e7800512e611240078955002225740dd801312f2101c0208a1f0d0a011c4ab8043065e156c0228a1504ca01644ac80d90b5e2edc142827480b30004002897303760eac1d2895f039a0a4411a82e0808b156c19780430002101c0dd83f30fa60a6c022839710ba152c68d4047800200144b98041143e1a14008895d002625e420381bb001e25542248047142a06741a38079011e043c4b581cd005e01941d188a11cda0b72023c001000a25cc0208a1f0d0a06cc0e7801112ba004c4bc8407001e255419587d305362eb44b58fc9168201444b883ad03ba18b4318872312ca0cd4180404180260044000800f12aa06cc0e78c230d8e01bc020895707e62854163804714fa2f0458882c8808f0b1c000895702a601742b980d5157613bc4ad8f8502c225c2020c1b30002073c363800f12aa308c008895d002625e4203800512e606ec2248251008228544b5832b03b2011c2ab897b00b21a7c15f8f590fb61fcc4be89710e36140c09e8c4680df06cc00081cf0d8e004c4bc800512e600444ae81bb001e2554224807112ae010c197855b00de28541328bb701b225640cb83ab074a04b40e682e10e1e1df43c08fd880df00040d981cf00222574009897900e2255c19780430d8e003c4aa8c23080e00144b981bb089201640ec82bf12f61a7c01e8f590cca1ebc3f9806f12d501c60d98001039e1b1c0078955184600444ae801312f2101c0028973037611241288a15065607644bd804112d6011c02c82bf0d3e3d643d787f300df0b4c4b84059800200444ae801312f20cac203800512e606ec224895f039a1a4c038828d04162dd442b86fd141a344c170404194fa01441d6403d857e1a7c37a4013800200144b981b3039e00444ae81bb001e255422480130082287c3298685007a255c02c804307e6019450a896b04ca0d241268203168203244bd86fd12e215dc45c8509096501060098153000200144b981b3039e00444ae81bb001e25542248c230d8e29741238a1507e6255c1a781130196)) (q (ReplayFast.packedGroup 6 0x9cc01a82ef067e0c7423080f5011207840358d28804b09cc01a8a1f063e0a7c3e0800e80270e340098024807b0f143eb81408027260c2f384551432001c02080130c82194c32c8657143e0be419e86c70a3e11b419b8bc10ea21d5c31f819b056607ca009c013142a286403d830b017a09cc1b38307000e02b419e833700b201941778a2505e6076c2aa823d0382090c19f828d143e1b5418e851f14ba00f2056c27306160d9c1838a1514321cec2ad90a906c220f40568adb03ae09e404f40bd82f2057c17980b3864a0b3a056c55b04e60d9c85481c1015a0a0438d809f867e41b418f407b860e001c139834f066a0cf4177865703b603d4391804b05ea221c44588a515b63d241798fc905f200ec2ab8c4280970eec1e282cf030a02740a440418bce11544c18013142a2864139804b067a195c195807b0616027c17987d500820be401d80b28083430c2368051059e243c6cf8595143e0c64342829b0a120102059c2f3067a0be42b68443119a0b4a04fc32b04e6067c1928fc9021e044c16782f9005e153c0788c4304da227c452833f15d6242413c831f20da0bbc39183a880f70cac32b827306ce156c03d82f30a3a0c94167815f215220e441e885b114a2b6c118839f04f20cfc17c831f0daa027c2368ece80f7156c1b3832b0cae05e43ea823d081a08a419f82ef0e2e07c4180404b8bce11544c18013142a001c50c827307622894025830b06ce0ca402c86410ca6196450f82f90d8e147c236810d17820bcc2a785770f9e05e40608e25059e20f404e89d9098213ca02cc32904e6019417987cf00b101961398367064a043416782f902be1564112405986520d9c2bb855502f208f4712833f107220f445289d9073e3b0c2dd82f909ea163c2368aa28097260c2f38007076228943478a1904e6032c17c80d10076196417985770f9e15442818c4304c6229402f88d51d4632b40a98045920e0c62009c007143209cc2f3804b144a1a3c03d8013008a287c329805906160ce4523819d02260be4179854f088600ec28185770f9629a403282850b2a0cfc058c36b059d016650c85e7000e012c139807b0026011450f8653144a1a3c1b380b105ba0b6c37e81af039a0eac18c857d01660bbc0ed8317040e217442b885f11ae230c02c849f05f20434179816d017902ce397814706020c0c18f81d3067e1ecc35c828505f61b9a058c3670ca6001c1b983a3074a0c7418c81b5052201cc1108239062e218c17789a30e5e0802009c013011d01ee51280070bce0c1c1a3833106920c2c177833d0e1e0d9c0ed87230cae156c03d890910b6081c0d781b505c20e8c18e404b800e286413985e7074e012c17983250fee01fc167831901e202c4183834706620d2418582ef067a0d9c0ed87230ab602b40aa810281630b6c05981cc8097001c1d38a1904e616cc0258101049a0b7416d833d01621bf40d785530cae0c2c0758367065e040c41c883d10b62b6c103874503a6076c38b830105dd04060038307068e0cc41a4830b05de0cf407583670aaa040c0ed8723015b195c41c883d10b62b6c715404b800e286413985e702a6012c183834706620d2418582ef067a03ac1b3816102da1c8c1678319013a410c1d58149067e0c741dd8b3e809716cc00383a7049a0b6c05881cd06160eac0b68318804b0e342f38327004a260c22a800700960bcc056815302e205dc0b2831906160b3c483812b074a0d1c040858905ba0b6c3be824103a102b64c182f30a1628641398033000e04040568349049a2894347857702120be422186590aa2098c4ca805f00d2165418c8db3059d04264c18007020202b41a4824d144a15dc2858109072e23ec50f88d7017b1f2c65140ad800e28642f3833d017a023c0568013839a1c3c00940bd8cae142c1398033000e0c1c1a3833106160bbc12b82d1027e103441c829d067e1ebc4528a1f023e0b2417c40ad800e0e9c19e86570aa6142c13985e7011e0b740d786fd017a09dc14e8283143e0cfc3fa80ad023e0fbc1f382f9063e0bbc3dd837e823f145c33283be817b00cc67580bd004612ac258838a8203260c2858a1904e600cc00385e7105220bc4c889a311fa276416482f902020c2c1a38109067a023c32b8e6b023e06bc0e68a25063e0a8c19f8283043104264c1850b000e28642f383b1144a0e5c50f8653053a138a080c82f13b220a458c8007143209cc12b8555060e0cbc18b833d05de0ec40a38a251e520c7a025ca1904e600cc00384d50616040402588291632264416482f9021a0bac19e404b84e600cc08482cf010e33ac13b829d051e287c18e86c70ffe146c0cd86f9056a33f415582f90c82297418f850708c20cf42cf871b009504262d2818f06d6052c19f80851c59040600384d5061628641398153020220a4436815d02d20b3c18c85a5074a052c042812900be00cc2d2814d06d6052c1dd83e3067e13c4191828303ae02dc12c850d0a0e089c50f82f9063a1ffc15e819a8203054c50c82730066001c4c889a305920be428a810d07420cf418580570cae0cbc0ae83ad059e19941b58a1f1f120cfa012c38d0422179c50c8983142a11541798025067a040427a850d0a0e287c17c866508da413c02b83ac82030cac32b829904e600cc111830b021220bc42f83091aa60d0416782ef02020cfa084c2730cae) (ReplayFast.packedGroup 6 0x10e02180a082fb0d542f1806f00062514233800702fa0c2c0c480bb0142078c042809b01f207cc7e48061067e0bbc17c8a1901ea00ec188865904030a045ad417d80062514233849b01d60d9c100833d0686081c07c806503e60bbc19f809702fa207c29e88391c4a40bc0b5816e840f1cac1aa8c9b014202dc369818d014d0806001836701d60d542f1806f128a119c24d832d0ab6071441c8833107a27445758adb00220c9c0458175103e037450f85270d8a1f9c0f987ad0e2e18b460d8ad30f9228920f9c0f900ca0bbc0f0833e83c702ec0508065014d00461aa818d0386028404d83bb01f20cfc00882ee838b156c196836701d628ec817816f86320334193410982de058c084831881db03b40f183c30769011e0e2804683b30eec0e98f43028507462ab83f6839b1c7c32583588027004c719846701162d420e1c18d06aa02ea0e0c09d016e06242d541bd8b361adc45841b5813a02dc07f85aa834f1c6c5e585eb13e1063e5748e32827f010c3f4813e831711a41f041878aa60d6a0c2c32d0fa6045a0bfc03305060516410814482fb0f0c04b839282e711842ac823702ba28ca0b6c15717b1059618b825682a300d423080eb0ab2092411b414d81e2059c1e480930b2a05040a184a1141621420a5c55502f238920a4c3c71ef104fe0d382ce82670b341674131a11e0b3a08fd0c3059d046685682ce8223410c167410d9ffa0b3a084cf33059d041e0998404820b0fb4167410182fe0b3a07fc18f059d03e620082ce81a30fd416740c787d20b3a05dc14b059d02de0a882ce815b04cc2d840a9826616b2052c5a5059d028e2d482ce81430534167409d82920b3a047c3e3059d01ae09980a480cb100c167405f87fa0b3a02cc18b059d011612a89b50241010e1f882ce80831c6c2cf8a70807f0afc74c4039813a0b3a014c2830051004e7ce800f128900460f0872305e9003e1c685e70026260c007801104e6285422a82f9000e11b4563834501e60c743498041143e00e4179803f0a2a04341d0802f00a60cf4047830b064e085403582970a1a010c3dc87c5063e289436885a3153213cc1f883ef0145010e32786ef11f623d455b8a77016e0e2407f8085059e010c17740398bce2b1c003834501e6010450f831d0d2609cc2d980390a12016428c832701020a5c02f833d0c9e154c37788fb11ae2adc122815302e2011202fc007068a03cc18e806b161209341858a2506ce05dc2aa8f0680b3179c5638007068a03cc0208a1f0a1200e42d9831d08da11541d69041091200bc02a83270a9e15c4185806b052e09340bb8d610aee2892020c6c70a2e0b0c6ad4039800e0d143d78025143e145c08c4025800e1f443e5833d049a2892008c38d0026260c00785e704e60be42368ac7002200fc52b80c705e6146428b854f064e287c34287d7053e091c327833d16120c2c1b380eb07f20d0c58c902e8023179c22a805300aa0c9c185801106860cb419e401180aa0c2c0ba802f000e004419e810d069a0bcc2858555041e095c1678839107a27444ec80bb06d20cfc0128a24802305d4563846d215220e441e89d115b600e43ea82f30a2a004201cc55b000e03fc60d82ef0e2e27a2008c7c90fa61ef45128a1f063e0bc436385a304ee3c24279400f9306003c281844300260e342f38273000e11842a88041061608dc45088a5132223540088a15068a03cc18e8693007209341d3833d011e0b7432a81af1cd900e600385b30b1228942bb837510460b3c02f807302620c62008c27308c2140c2a88237114a20e4075836702f2004401c8343067901062a8827308c2001c28185b3088611d41a58041067a15b432a8113022a11e4017804f114a264419388d5105234dc167818702fa285418c87d519590106003834b0aa209cc2818443008228540798f7d049a0c741938a250d2601ac0828250808332141778677000e0d2c2a882730a06110c020810f02a60164167859500ca0c9c6cf8c3306320c742bc869300e605ca032c251010e044444f4059800e0d2c08781530aa209cc281844318e2061418c832700d200d412882131322287c41482cb06c60cfa020c007069615442308503088600bc027847b064e22944c888d510520da469b8363144a0b3c19f80258e1207b436a80a105be0b7410a81c3073608b4137400f85e6260c009838d001e09cc22185e7000e0cf432a8557004a28540208a1f00b21c3c51280650436041c193807b80c20c2a032c8a1114a3a0448481af047606f2020c5570caa001c13984430fa6087c02088a5066624244fe82ee80b31b1c28d8a5f0fe6076437886f9064e1a7c13b82ad006a141c128831d067e264403580891bf901062ab8655000e09cc22186850a0a1f4c10f88a51322242447a89fd0dde0bbc13b829503de0c0418e862d190d009619e85570caa001c13984430bce3c7c1a2808f143e06bc342821f11423a044618a250dfa02a2007c273190a009400382ef142a11841a2824d01e603d478f8a47144a0c7450f830b0ca20d9c2ac8107113e010418f87270f66263c007859f052e0b3c192832680831ff415340258bce11d42288025008203e41934041864e287c1af865106160d0c03240258cee09cc01a8041004a1cac3f18007143e06e414f8709001e1f345124041990a1b1c28d87f90df209dc15682b90a0e)))) (q (q (ReplayFast.packedGroup 6 0x3cc18e8677128a13fc001808b049a28942c88467093615541b381770056287c3fd8e53036e1abc0c1833e80571f2c14b8a2a8027251401182f30b22178c037800308ce126c03d831f011e0bbc07a80c5067a01dc193808b09fe036c0098a190cee00ac584830b0aaa0d9c214827d050e287c19f87e1166500ae4a284ff0006022c2c885e300de119c17c846f006a154402e8251143e227c362802b1031036e062833d01ea0c4c188830b14322c2417c80350aa2097c12882e916b101de001894508ce178c037802305e6164403d831f011e0bbc062833d00ee0c1c18983110616286406ac35706f103162a9880a80ef000c01182f300f60c7c04782ef01ea03144a285910bc601bc2338007093601dc1858357069e044c087811f0a9e00bc02782f91432196406a81db013a0a840328281067d0356042809b067e07841004077811e0bbc2f1806f000e15541b381791c4a035441e8b19144a27644488076811f03e4047407782f215543e781bf082e0c641b98077020204a206ac72b0fb21c240dc8a190486287c52e80d18a562b4a062c02300f60c7c4a282f30b22000c23383bb011e0bbc07a83c3077a0cfc19186d3018a0c9c04d8131013a0c641ab830b0aaa0d9c189814b106620f40cb898f13b20cf438b81bf144a1f6474d40c580060eec04782ef01ea25142c8846709fe05ec062833d01a20c4c18882e708160c2c50c81bb16120be2068c003128a119c2c883bb011e0bbc07a817b09fe031419e872b01160f0c19f86d30bc601bc24d8013143207b433b863f08de2c24185855506ce10a413e82771ec2287a062c5530e461f5457b401381ea076c14c80330025023e2f1806f000e41b46a0833f060e0cd419b833306160cf450c85550cae08f203dc2f3000625143c785ab00f60eec1e381a705dd01ee3e185910bc6001c03d87170e4e1c6c177833d034e0344642833700be0c8c50c83b106020cfc51281d3012e1b0c140876504b63c8c3ca407b8f86009c26884db0d860cfc03d80f505de017c0d3407b8b22119c03d8127061501ee03d83270136046203dc5910bc601bc233800702f6097c3a682f90aa60cf4584834f14320544177805f1a81009e3e1859108ce001c3cb89211246274401380db150a0c2c2a785510aa60be419e8b09069e28640898115023e054c0178203064d009e2c88467000e03ac01080f5061622d4177833509ee13fc17c811f064d008e0038003093625140be831f0b3603141dd802305de031c02f8a15067e025c361803100f6152c07580270f2e0c2c490886f04b60a1c140832700c2286203dc6c30b36119c003807b03a6075c50c8333190a0c0419e8717150a153c2ad830b031206d203dc6c3012e119c003807b0e360cf46428337143205fc1408327028a06340178367021e0c2a03dc6c3012e166c2338a850f2e248443788b5103e096c1b38477050e0c2c17c8fc9064d00c600387af0f821ef43db8a1f067a28942938a5d0b021c2434e89c480470eec4a2817d063e166c001846701ea1c9c0118a1501fe0414047820f067e0c8c04b86c303c2207c4108887124221c417b879906ca0972011c17d063e1c9c00180f5128a166c2338007093600c401184db01160c9c294818d011a052417a8a19062601ea046c8891116231454e854f0f2e1ebc3db80af144900c60be831f0e4e000c07a89450b36178c0378467000e126c018833f03e20c9c0668319031e0c2c18981bd040e05ac19e81db14320d3406a82f90ab2313c046418f81ea001c7e4806105f2286418881db00760e4a018c17d063e1c9c00180f50bc601bc4a28467000e1b0c0f082070616063c19381510062286427d834b1e3a0be2062c17d063e178c0378003128a066450a81a705de084406281c084230214045809d031a0c9a0d3c59b0bc601bc23380071a820c1c19a833706160cf407587bd0ab6069a0e0c31f067e0f2c4a286c30006119c07a872703c2081c185818f014e07020c7c1e1000e3f2403082f914320c44140803b031d081e1b38313072503164a2817d063e166c0018467018a0bbc0f88327031a026c04e41f182fa0c7c39383c7000603d44a2859b08ce126c01884f509a2140450f815114322ccc4e687af0ff21fcc3508797067a289418e899d062a0a4c1c2888d082905460198206818b178c037800703e20c1417e872f060e0cd4199833d0616286432b855b01d63af2018c17d063e000c4a2846701ea0f1c393803103120c2c1b38313018a0e4c0ed8a188063001c0018151005e00c4019830b14320d2c08741518e4e0f1c00180f5128a119c0a88a19040f0c440ed839282a31c9c00180f5128a166c2f1806f08ce001c062830b069606d478e854f04a60be2062c00301ea25142cd85e300de119c003849b062605440ba82f9037a0cf41a680c5143e1adc11a41bd8f7a10220dac34b022506664a2817d063e166c2f1806f0006119c003849b01fe06d4050808503e60bbc393820f01ea081c19f8111064e08440cc81db14320d14154843d0f5e1ff42e3833d0226102418541998b36119c7fc88150a9e06f450f8e050562130c0cc42118936251427d850105f2287c53e8370840f03d42cd84670d860784103420f800e00bc1b38b370615081e1ec8727102a207c48f8887061a1e5c0a28307070107ce1988d4082fb0d540be8a1501fe) (q (ReplayFast.packedGroup 6 0x291401180ad0011004e001836701ee0034078894508ce025424d80770bc6015c032803f00de3d04193884d14a6274442d881f111a03740338a1f063e07ec19e834314ba389473b855905e60be4018801308360a1c19f407780060d9c4a28467001a09940368077067a1c7c196809880ef01b413285e500060d9c00680f1128a119c04a800b068618945dd406d84ca17940018367001a03c44a280950a7a156c005833c807f000c1b3800d01e225142ce8467012a126c2f1806f00ae01947a0884d10a2294c42d881f153a2234033831f03f60cf41a18e251cee14f417980310a52033420b879706320e1c1c186b7144a0c7450f87f3007d019e0e98367000e019c177831303b642a47128e7714320cf42a782f3069a0f4a033c5e300de0d9c003906d0e620cfc180823106662862032c3c507920f3404f82ee80af0d9c078859d08ce025441c8833103e294c0e981ff1862050c18f82ef0776408a01bc5210b02364c3f980ad047d009e0ae84fb0b9203f2011c565154206a424986391b1a015a010c56b056d006e0c980de803314842f287fd0aca2a8405785dd097a06a431c830e8027159429387f90d922ccc33d8057097e124a008c46f0c7d00360018945000e119c00985e504ca003450a8023067a008401380111432006c1838315065a18ec177830b144a03e417e87c903d60cfc360803705e616442a9804d02a60d5c19384ff050e006451f404d836a043c02a856c806f0d540c480a08037004c2f28265001a008c19e8021142a009c0088a19000e000c24d894500360d5401b832703c6054c0c4830b06ce033c0c2811705f2287c3e4844d0192289201bc013001a28540118021004e1794132833d0022286400d83550e3e11cc001894508ce001c24d804d00c2132c294818d067e0c2c17c85730bb61b040f2855b0c9239ea00dca15000e251403682f3069606cc06a832680231c7c50a8003128a119c0ef864b065600dc026833f0d820a045c38899039a2404445801b1e92004417940378006251401b830b06560c9c0d982f306aa06240f1404d81360132013c33d04ca001c0018945063e1ccc01383bb078e0f2c177833f060a0bfc0f58335143200dc18540278f7a25142cd86bd0e3e000c23380070936009c3cb82f31242248c45a8bc3038a0c2c0328a1900c20d2c1938f1d09f60be2032c1df0c960c82010c01304ca008c19e871f001a285423985e500062514233849b010a008404b84d909b6022c19f8327009a0c7c03380770f7a0eec50c8a850996155c17c404d80ca070c04e835700d9008e0068a15002609942f28003128a119c003821d1432008c02c804d010a008404b84d901160cfc193807700ca070c04e82f302a60d5c1858555068640b203bc9450006022c1938097067e136c26c802108ce126c18f80670776017c01382ef05e60524294818d0119019e0428003128a08442d580b6809b004c13280590006001c2f2821d1432008c0068a15009a002a02cc0070e2e1ca439282ef063e0cdc07c82fe809b001c10e8a190e16000c4a2853f0a8a03ac07a830b05de0d3c09982df063e06bc0e486bd063a0a3402682f9072a085c27b82f2809b001c10e8a190e160d3c16f81c9063a0a340e5800300462514233849b023e15ac19380fb021213d451f4023800e0d9c019803b06160c9c17c834f023d002e0018007043a28640ef870b128a119c24d881f1032215401190490316013435786b3063e153c50f87e10016297464982f90ec209dc183810a8047001c10e8a1900062514233849b0c9a191c17c8a1f0016153c2b2854d0b220bca006c01304ca1794001894508ce001c24d800d05de03d40f3872900b20c9c045802301be083c18c881910aa01743858349043a0b7c16e82e3143206bc18e8d75051e019c3268a5105f205a409a830a80bb000c1078007128a0cf402e8a190c9600dc026830b0a9e0e7202ec33d0006083c003849b128a0d1402e804d0a9e156c089830a80bb0cf4324864305f2287c00581391a9615c202cc01304ca179400682ef0e52000c0f380f508e62514233800709360164088820f067e1b0404b904900ba0cf432586491432132c17c405d9cde087450f86471431003600380c706620bfc17e805d064e016408880a103ea0b0410e800c80bb031c003833105fa074c17f871700062514055808b0046028404e80a704c210f43ce87330ffa16aa011c46706a203fc18582f30aaa03ac1b382ae8027001c0098a1500460bbc06381f28047004c50a894500460bcc2c8800308ce126c07a805d067a154c391854d119220f403b8327011613fc03d815306a203a4185407b81ea154c39188b711a6153400380df041e0c6440f817103c2076c2df81f7067e28643d78b33143d01de07a846700b20444107833f012e0b9202ec00301ea004c50a894500460bcc2c885e300de119c003849b06920934512805d064e016408880df041e0cfc18c809703c2207c01688d517fe01dc1858555181600943da8a1f027e0c7a03bc11f02260be42a781f880bb001c0098a150692000c07a802305e6251423380ab0116017450c81db0066207c41c816506160d4408780b900b501764a2802305e613fc0098a15000e0d241268a250b22178c0378003093600ac18583510272037c08982f90632153c12881710af60b5a015c0070692) (ReplayFast.packedGroup 6 0xc24c8983107a2b6c41c88a510b6077c325832f041218a4621874704ee1abc36f82f90f5e066c50f400580061264007800500dd000e24d8003001a00240a98013142a083c24d800d0012004c50a800702a6037c18c81550616056c1798a47067a25142ce800308ce0254008800a8027059c00940118bc601bc00b82ef02a6001c0f980df07d60f9c18c831f067e05540ab871b06160c9c0088f7d03ae286200bc153000e1c8c00881db1432005c50a80df063205540ab830b1efa0c9a00bc0c50027058c0ac816f05e5004600380f1103e3fe40c3855b0aae0bcc18582f91f920e8419381631429002e39d800902a6003400180f1128a119c04a85e504ca1c7c00582ef03ce017450a831501dd002e132871f0e7600240a9800700062514233800d00220c2c19a800b02261ccc2a7830103a61042008c009001a057c2ad80191429002e0038467066a044c2a7841103a6079417e83ff067d0026003800d000603c44a2859d08ce025424d80090616004417783350026005c38b800b067a006c0a183bb1a820bf42f281d30396207c7fc81870a9e155c17982f90a4203ea005c003001a251404a84670b3a03c400882ef00120c2c00383350026005c38b872f0bca002c132401b80120c2c003801105de0cd4001894508ce003404a859d01e2004c00b8717109622dc2a7811314a62234426881f13a2126c2a9855705e60be47e483a11e3a06541938a1514320c6414c832b01ba077c25c8a1f04ca00dc51240178602076417f401380120c2c003801105de0cd4006800301e225142ce8095005e04542a780130e2e0c0417f83bb0286214400b833d0e3e1c6c1328005063e07bc03783eb1432285401d824b05f2159c17940178ad615a417c82f300760dec50c861f190a0992009c0090616001c00882ef066a00bc08a854f021e003400180f1128a16742338095116e212c0a183bb1a821794239826500260cf410e856b143200ec17c4013805e000c39d801305f215b401a819f064d004e001894508ce153c006859d01e2153424d86710ace287c1e782f2802300241858007128a00342ce800308ce025424d8011005e007400d85e508e609943948013002e0cf417c81810ce2285450f820f068e06843598643022a0bcc314854f06b5006e008802f00120c2c003800d000603c44a2859d08ce025424d801b0a7a1c9c391831f067a0d3c08a856b0ad20be4179803b006a13dc50c83270cee3df450a83c5028200f43e78a1f01a2289200dc5e300de00bc009833d002e0be400d8a1900660c9c7e482f3018a28540ce820e8037178c037800701e20d2c78e8ac7022a0bcc2a780c5116e28544258d3f02860f5c19f401780260cf40788557007600d445b8a19064e212c7be8c311429004e017800701e20d3c08a854f0ad622dc17c884b007600d46188a19064e3df450a401180120c2c003800d000603c44a2859d08ce025424d8013002e2854618884d1096274440f81d303b6078450c833f0696004445b854f022a015402782f9064e15442ab80dd05e60cf476b8a1e80231c5c3938723063e0cf43698b090cee004200bc0130bc601bc004830b000e00344a2834700361c5c3938723063e0cf45238021049a0bcc05482f9002e048c0128a1e80372514001800d012a167407880090616004c24d800700360c6400f8467116e3fe442581d303b607840a18a19067e0f6c7be82a9063e01ac733401f800e0d1c2f1806f08ce153c29e811303420674179832709fe154c12f833d05f22c24010824d14320c7c51281db0f6a15ec4ed802c802700241858007001a000c07889450b3a119c04a85e504ca079c394881f00163fe4426833d0aae30c42a982f9142a0e84179400980062514233800d06ce004c50a800904ca01b400c82ef03ce1ca4208401984ca1794003800d000603c44a2859d08ce02541988019067a002c0a38725063d006639d871f017e074c7fc4009802628540018367000e003407889450b3a119c04a801900120cf400f82ef03e60eec1f58041063d007e0cb831b106642a2004c013142a00640018367000e003407889450b3a119c04a80091432007c177831703b62eea00fc3490e5e0c040ec81f2801300240098a150032003400180f1128a16742338095190a0bbc00f831f0e4e0f6c538401f800e0d241268a250bc601bc079831d0d220b0400c800306ce2514006859d09361f9472681cf0092007c37e8319143e008c17980251821008e3f282c1000e0d2423381a30be2159486382d905f20fbc1a984f9067e074c35d82748013001c0098a150692093400c85e300060d9c4a28467001a126c19380230fca051c177802701a600240158a19003e03cc1e986ab00fa15942e285c31a0100ae18b81db1c4a038c419402780461cac0098a150fca0c9c0038349049a178c037800d0006251417980a9005606b47908a19143e1abc01286530999008e1938007002628541a4824d144a00640018367001a03c44a28467012a0c7c056800905e613fc01587b51a32286451588d511a6207c58c81fd0205002619380190bc601bc001836701ee001c00680f1128a167423380950936034c18c800905f2009c27d8bb902e6227c08e8a5305a900263fe85210aca002401140198bc603dc003800d0936153c2ad85550ab20cf417982f90ffa00641a485210346))) (q (q (ReplayFast.packedGroup 6 0x3c0378983064e002417c8507089e00041858007000a155c38f864903a222944f5890910ba0ddc50c834b0192424451286fd0f921cfa005c0030932003c037800900020c2c0038347021e072c02d821d2122109c026400980061264007806f064e0004185800713060014139846b001228640ef8033001628541a383a101ae0bcc51285890a16003418c806900220d4405c811301620cf42a7833f0f8e00a2008c0f1010e28dc0b6400d80061264000830b000e064c095400b80061264007806f00020c2c1398009143200cc00281df08d6145c003829900160bcc2b38075067a1c7c195864b06ee215400680f11bc500360c480a50176176c04287af16b614fc7f4400b80061264007806f00020c2c0048a19053209cc019800503be001c4c1817b0a16002c19e834f0e1615ac16e82df01220dcc0d781c9144a0c7434a81aa8017154c38f832b0c96288a004c0030932003c03780010616001c4c181c7069601546dc8063063a28540878b091e3a131c84882db02a60cf41798a250dfa0dcc28587d508550006000836704e500060008153000a000c139846b01d6004450a8009143e002c193815d02ee02c4179833f014a079435a8089051602841dd81448017000c0008011142a00640048a1f04e603ac00381530016004c0aa816106320bcc03f83ab074a0c7400b854f0019006600287290e3e1c94177833d028e0c7a00bc00504e611ac0038153002e0c7c3f5801900360cfc0f286b5012609fc0a2401b87de093a00cc46b02a60eec09b813b08723fe41a281df1431005e51280050f1e1ac42cf87b30ed2005a005c0030022285413980eb000a11ac00381530b1e002c0aa816106320bcc03f83a50b4628943b4812d063e1ecc2e187250d62003400bca8507760f541b68322801b000c24c800f00de001c2ad8559067a16f417c400b800613bc2c7827301d6001423580a30166027418f82f307761c94358855516c1002600180010022285413980eb000a11ac0a98009067a156c38f800b063e00341938017016602c400982f3021a0cfc2c787bb07761afc542401780061264007806f00222854163800b000e054c0aa816106320bcc03f83ab074a0a943ff8769045610ec21f836f0662041a009c039017500360018499001e01bc0088a15000e054c07b80ab02ba05dc0b482f30632146c3ff80a5074a176c09785731bf20202005c0030932003c0378011142a054c0d2832702ba028c021400980061264007806f0002004450a8273000e178c10e8a190692004c00682ef0e720c5c00580088023000c0ba80bd064d00360018499001e01bc385834904e100260018499001e01bc003821d14320c5c139815300120bcc0b08165014602ec01c832680131f840018499001e01bc4c180050a36168c06c85db04ee153c2b2813d05f100060018499001e01bc2f1800904e6001c00690a91c4a0cf42a785550ab21c2c17982f90a2a2a840008a1f1bea1fe419b87590e72168c36582690ba6176c378858d0c160494170400180061264007806f001209cc00690a9067a38942aa82f3000e153c2ac82f9154237ec50a8005043a28640ef853d01d611ac2fd822f0c8e0a6c42a885f067e22645ad8aeb0d62021418f80010b460bbc00882f4801b0014139846b00061264007806f000e260c183800d067a1c2c1a1821d05be0b7450a8a1903920e9c0ef8317063a28941778147063e1c940098a1f0522191c3d9826a8027000c24c800f00de001c38582df0c160b7410e81cb0bc61fec77682b1083e046a006c0030932003c0378007060e072c13980eb000a11ac4c185e30e76156c38f832f065a0c6c50c8a1505de071c25b909101e6099c05f82db144a181c18e833f03a60e9418c857d0026287c161800d1dda0bcc3f4820d063d004e32187c504fe0a22006c7ff05863bb2004c83516d620e443280030932003c037898300e2001c004833d0e16087450c800b060e0d0c18b82df03960b7450a82ef035e182c0e48373074e0e941c88147063a289418c8323063e1a543b280730afa1dd411c87af0f6609dc7768a1e80170014235883901d6000c24c800f00de001c10e8a1903be207c042870b10b620cc00580e301260c9c19f800d143e191c2fd8c07092a2852006c0030932003c037898301c21ebc3fc80c105e5002e0018499001e01bc003821d143220f40028059001602dc2c780a511921554179400b80061264007806f000e1c2c4198aeb1072216c1dd82f505de031c19b805f142a0b7c19f82811b7500260018499001e01bc03880eb000a11ac41e883901ee1cec2ad871f1192163c0048a19001618743248643103e0be450f80850a2e003400987af07320cfc0448093064e014c05985710415004e0018499001e01bc00381c71632224441e8adb10662bac3a186fd21220b841a2833306e628541778417002303941dd80b6801b000c24c800f00de001c0e38071060e0cb418d909105b62854177860704ce0b0c6f2833f01861ffc210842f01260432005c0030932003c037807100122864002871f0ab6001c4c1883d15b620e44528c4305f2002c183832d212218ec50a86fd0c0e289439f87c50f5e287c28b8de48017001438f855b00061264007806f000e08a43a287af0dfa42441a28333142a0bbc7b880ed143e0cfc28b83988013001438f855b08d6) (ReplayFast.packedGroup 5 0xb7c0d78216801b004400683268023000c24c80010616001c0098195001628540048a1f13060014055829f0a1a005450c8273025616140088a2510be1a243e6835c802b000c24c800f00de000418580070696071c0058a150012287c14f80ab002606544c1800504e604ac78e81b50aea161484882db05f2153c51286fd06e6191415d86890f9a375a009c0030932003c037800b142a002450f80010616001c4c18005063209cc0068327053e143412a88291322268c0088a1906963c7410e82f903a20cf2008c0030932003c037800b142a002450f829f000e00140ef864700660ddc1198205067a0c1c0d7905c801b000c24c8273001628540048a1f00020c2c0038983000a3f2403082f9072a2864282803b067a155c176400b80061264007806f000e000418583470012287c4c1800500e2002c3858a47043a0b8c16f82dd05e6286418e81af026a142414882f90aa2085a005c0030932003c037800700020c2c1a380d7144a002450f8983000a0cf4321800b05f201e41d0832705e616242a9800d063205c4553829d052e286419d831c8017000c24c800f00de001c000830b068e035c5128009143e0cf43e280050c860064038898308ea14142ab8b05005e053c4528991121223d439f838f0dfa0b8c848831d05222862004c0030932003c03780010616001c4c180050012147c0058a15068e06741398f7d003201e4089820f0396286417c854f03be193441886af1a8e07743ff856c801700240018499001e01bc000830b000e260c002807100160bcc008834f0e16020c06582df14320be40d781c90a06154410b828d063900460018499001e01bc00582f300e2001423580090a3e0004185800713060cf43ea855300220be40288a7d008e0cfc0a68039023e0464183834b066a163c50c82ef01ea0052008c0030932003c037800b05e60cf42a980050e3e01c423580090a3e000418580071306178c23a85030c9215b400888a503d23e3450c802f038e0b14339804703a9004648481871e920d5c18381128017000c24c800f00de01c4002846b0012147c000830b000e260c7e4806100ea0be450c833d03be193401d832b0aae1c7c0738c448013000c24c800f00de0004185800700160024179807503420cf450a801100e100260018499001e01bc0098a1513060c9c00482f90a0e00041858007000a01c42a88011067a0d3c385821d05be28640d78299042d004e005815300061264007806f00120be419380010616260c002835100e200d423180870aa203c4216837c801700240018499001e01bc000830b000e09cc0058a1500220cf41a7821d00b6043a008c0030932)) (q (ReplayFast.packedGroup 3 0x6bc3238033060e02d2008c0030932003c03789830012287c00682f30a12002c50a80010616001c00280130022064418c812111aa23dc00a8a190c8e0a6c0d8827b0d1a2894257831c802b000c24c800f00de260c0048a1f0016285400682f300020c2c009801103220c6409088d314ee1f5c0038005009e08748488115067a1bf42a786430e3e1cfa009c00304e6002450f800b142a003417987d700020c2c0038005060e0d2c19a834f14320bbc19e864703be03d4025855318bd00460018499001e01bc13989830012287c00682f30a12002c50a80010616001c002810f02260144027854f0ada0be450c870b0536) (ReplayFast.packedGroup 2 0x18499001a0bcc0058a1500220c9c0bd8009143e0a7c4c185090fae00140008a250d1215dc6f08aa50a8500060018499001e01bc0058a150012287c0088327053e260c00682f30a1209cc02283190fae00041858007000a1c3426383b3095e0b8450c82dd063a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok49708 : (runProg 6 (evenMask 217) (s49708,get4 s49708 0) p49708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1750 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2092 := (m.upC 40 0 [42, 56] (by decide))
  have Z2105 := (m.upC 40 1 [41, 8] (by decide))
  have Z2109 := (m.upC 40 1 [42, 8] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3896 := (m.shareC 4 0 8 1 (by decide))
  have Z3898 := (m.shareC 4 1 8 1 (by decide))
  have Z3917 := (m.shareC 8 1 16 0 (by decide))
  have Z3918 := (m.shareC 8 1 16 1 (by decide))
  have Z3922 := (m.shareC 8 1 44 1 (by decide))
  have Z3925 := (m.shareC 8 1 52 0 (by decide))
  have Z3956 := (m.outerC [1, 2, 11] (by decide))
  have Z3969 := (m.outerC [1, 2, 41] (by decide))
  have Z3991 := (m.outerC [1, 7, 41] (by decide))
  have Z4012 := (m.outerC [1, 11, 41] (by decide))
  have Z4032 := (m.outerC [1, 13, 41] (by decide))
  have Z4051 := (m.outerC [1, 14, 41] (by decide))
  have Z4069 := (m.outerC [1, 19, 41] (by decide))
  have Z4086 := (m.outerC [1, 21, 41] (by decide))
  have Z4102 := (m.outerC [1, 22, 41] (by decide))
  have Z4117 := (m.outerC [1, 25, 41] (by decide))
  have Z4131 := (m.outerC [1, 26, 41] (by decide))
  have Z4144 := (m.outerC [1, 28, 41] (by decide))
  have Z4156 := (m.outerC [1, 31, 41] (by decide))
  have Z4167 := (m.outerC [1, 35, 41] (by decide))
  have Z4177 := (m.outerC [1, 37, 41] (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4196 := (m.outerC [1, 41, 47] (by decide))
  have Z4197 := (m.outerC [1, 41, 49] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4199 := (m.outerC [1, 41, 55] (by decide))
  have Z4200 := (m.outerC [1, 41, 59] (by decide))
  have Z4201 := (m.outerC [1, 41, 61] (by decide))
  have Z4202 := (m.outerC [1, 41, 62] (by decide))
  have Z4244 := (m.outerC [2, 7, 41] (by decide))
  have Z4265 := (m.outerC [2, 11, 41] (by decide))
  have Z4285 := (m.outerC [2, 13, 41] (by decide))
  have Z4304 := (m.outerC [2, 14, 41] (by decide))
  have Z4322 := (m.outerC [2, 19, 41] (by decide))
  have Z4339 := (m.outerC [2, 21, 41] (by decide))
  have Z4355 := (m.outerC [2, 22, 41] (by decide))
  have Z4370 := (m.outerC [2, 25, 41] (by decide))
  have Z4384 := (m.outerC [2, 26, 41] (by decide))
  have Z4397 := (m.outerC [2, 28, 41] (by decide))
  have Z4409 := (m.outerC [2, 31, 41] (by decide))
  have Z4420 := (m.outerC [2, 35, 41] (by decide))
  have Z4430 := (m.outerC [2, 37, 41] (by decide))
  have Z4439 := (m.outerC [2, 38, 41] (by decide))
  have Z4449 := (m.outerC [2, 41, 47] (by decide))
  have Z4450 := (m.outerC [2, 41, 49] (by decide))
  have Z4451 := (m.outerC [2, 41, 50] (by decide))
  have Z4452 := (m.outerC [2, 41, 55] (by decide))
  have Z4453 := (m.outerC [2, 41, 59] (by decide))
  have Z4454 := (m.outerC [2, 41, 61] (by decide))
  have Z4455 := (m.outerC [2, 41, 62] (by decide))
  intro h43 h73 h117 h121
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u9 := (R u73 Z406 73)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u42 := (R u43 (R u41 Z2085 41) 43)
  have u45 := (R u43 (R u41 Z2090 41) 43)
  have u57 := (R u43 (R u41 Z2092 41) 43)
  have u106 := (R u105 (R u73 Z2105 73) 105)
  have u107 := (R u105 (R u73 Z2109 73) 105)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u5 := (R u73 Z3896 73)
  have u69 := (R u73 Z3898 73)
  have u17 := (R u73 Z3917 73)
  have u81 := (R u73 Z3918 73)
  have u109 := (R u73 Z3922 73)
  have u53 := (R u73 Z3925 73)
  have u74 := (R u105 (R u73 (R u65 Z441 65) 73) 105)
  have u75 := (R u105 (R u73 (R u65 Z447 65) 73) 105)
  have u77 := (R u105 (R u73 (R u65 Z450 65) 73) 105)
  have u89 := (R u105 (R u73 (R u65 Z452 65) 73) 105)
  have good : Claims4 f s49708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1010,Z1617,(R u113 Z2550 113)⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3572,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1206,Z1862,Z2734⟩,⟨⟨Z589,Z3858,Z589,Z589⟩,(R (R Z1410 u75 75) u89 89),Z2040,Z2959⟩,⟨Z806,Z1532,Z2369,Z3201⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3347,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1040,Z1655,(R u49 Z2587 49)⟩,⟨⟨Z346,Z3653,Z346,Z346⟩,Z1228,(R u37 Z1926 37),Z2776⟩,⟨⟨Z695,Z3884,Z695,Z695⟩,Z1426,Z2067,Z3008⟩,⟨Z822,Z1555,Z2402,Z3250⟩⟩,⟨⟨⟨Z154,Z3452,Z154,Z154⟩,Z1133,Z1731,Z2628⟩,⟨⟨Z384,Z3716,Z384,Z384⟩,Z1244,(R u101 Z1957 101),Z2806⟩,⟨⟨Z747,(R (R (R Z4167 u42 42) u66 66) u106 106),Z747,Z747⟩,Z1448,(R u43 (R u41 Z2181 41) 43),Z3074⟩,⟨Z903,Z1576,Z2461,Z3273⟩⟩,⟨⟨⟨Z258,Z3528,Z258,Z258⟩,Z1180,(R u43 Z1793 43),Z2648⟩,⟨⟨(R (R Z484 u9 9) u42 42),Z3780,(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,(R (R Z1358 u74 74) u89 89),(R u101 Z2005 101),Z2850⟩,⟨⟨Z784,(R (R (R Z4355 u42 42) u67 67) u106 106),Z784,Z784⟩,Z1464,Z2242,Z3104⟩,⟨Z953,Z1600,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3332,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1014,Z1630,(R u113 Z2554 113)⟩,⟨⟨Z306,Z3578,Z306,Z306⟩,Z1210,Z1884,Z2748⟩,⟨⟨Z609,Z3862,Z609,Z609⟩,Z1414,Z2044,Z2985⟩,⟨Z810,Z1536,(R (R Z2376 u106 106) u109 109),Z3208⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3394,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,Z1662,Z2600⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3660,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1232,(R u37 Z1930 37),Z2780⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R (R (R (R Z3969 u42 42) u66 66) u67 67) u106 106),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,Z1430,Z2071,(R u43 Z3019 43)⟩,⟨Z827,Z1559,Z2428,Z3259⟩⟩,⟨⟨⟨Z158,Z3460,Z158,Z158⟩,Z1142,Z1750,Z2636⟩,⟨⟨Z397,Z3724,Z397,Z397⟩,Z1251,Z1976,Z2820⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R (R (R Z4197 u42 42) u66 66) u106 106),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,Z1452,(R u43 (R u41 Z2185 41) 43),Z3078⟩,⟨Z927,Z1580,Z2471,Z3277⟩⟩,⟨⟨⟨Z262,Z3534,Z262,Z262⟩,Z1192,Z1803,Z2662⟩,⟨⟨Z520,Z3787,Z520,Z520⟩,Z1369,(R u101 Z2015 101),Z2863⟩,⟨⟨Z788,(R (R (R Z4409 u42 42) u67 67) u106 106),Z788,Z788⟩,Z1507,Z2268,(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨(R Z959 u17 17),Z1604,(R u49 Z2523 49),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3336,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,Z1645,(R u113 Z2558 113)⟩,⟨⟨Z310,Z3616,Z310,Z310⟩,Z1214,Z1888,Z2752⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z3874,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,Z1418,Z2049,(R (R Z2995 u106 106) u121 121)⟩,⟨Z814,Z1546,(R u43 Z2387 43),Z3232⟩⟩,⟨⟨⟨Z146,Z3418,Z146,Z146⟩,Z1095,Z1668,(R u113 Z2605 113)⟩,⟨⟨Z372,Z3674,Z372,Z372⟩,Z1236,(R u37 Z1934 37),Z2792⟩,⟨⟨(R Z723 u74 74),(R (R (R Z4051 u42 42) u66 66) u106 106),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1440,Z2075,Z3043⟩,⟨Z894,Z1563,(R (R Z2434 u107 107) u109 109),Z3265⟩⟩,⟨⟨⟨Z185,Z3467,Z185,Z185⟩,Z1147,(R (R Z1780 u66 66) u97 97),Z2640⟩,⟨⟨Z402,Z3759,Z402,Z402⟩,Z1328,(R u37 Z1980 37),Z2830⟩,⟨⟨(R (R Z776 u75 75) u77 77),(R (R (R Z4201 u42 42) u66 66) u106 106),(R (R Z776 u75 75) u77 77),(R (R Z776 u75 75) u77 77)⟩,Z1456,(R u43 Z2228 43),Z3088⟩,⟨(R (R Z934 u66 66) u81 81),Z1584,Z2480,Z3281⟩⟩,⟨⟨⟨Z266,Z3542,Z266,Z266⟩,Z1198,(R (R (R Z1834 u67 67) u97 97) u107 107),Z2666⟩,⟨⟨(R u43 Z530 43),Z3826,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1383,(R u101 Z2019 101),Z2887⟩,⟨⟨Z792,(R (R (R Z4449 u42 42) u67 67) u106 106),Z792,Z792⟩,(R (R Z1518 u77 77) u89 89),(R (R Z2272 u106 106) u107 107),Z3170⟩,⟨Z980,Z1608,(R u49 Z2527 49),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3340,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1036,Z1649,(R u49 Z2577 49)⟩,⟨⟨Z320,Z3620,Z320,Z320⟩,Z1218,(R u101 Z1908 101),Z2772⟩,⟨⟨Z621,Z3878,Z621,Z621⟩,Z1422,Z2063,Z3004⟩,⟨Z818,Z1550,Z2391,Z3237⟩⟩,⟨⟨⟨Z150,Z3436,Z150,Z150⟩,Z1121,Z1674,(R u113 Z2615 113)⟩,⟨⟨Z377,Z3683,Z377,Z377⟩,Z1240,(R u101 Z1953 101),Z2796⟩,⟨⟨Z733,(R (R (R Z4117 u42 42) u66 66) u106 106),Z733,Z733⟩,Z1444,(R u43 (R u41 Z2171 41) 43),(R (R Z3051 u107 107) u121 121)⟩,⟨Z898,Z1568,Z2457,Z3269⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3510,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1169,(R u43 Z1789 43),Z2644⟩,⟨⟨Z470,Z3763,Z470,Z470⟩,Z1351,(R u37 Z1992 37),(R Z2839 u117 117)⟩,⟨⟨Z780,(R (R (R Z4285 u42 42) u67 67) u106 106),Z780,Z780⟩,Z1460,(R u43 Z2232 43),Z3099⟩,⟨Z943,Z1590,Z2485,Z3291⟩⟩,⟨⟨⟨Z289,Z3566,Z289,Z289⟩,Z1202,Z1858,Z2670⟩,⟨⟨Z577,Z3830,Z577,Z577⟩,Z1393,Z2036,Z2891⟩,⟨⟨Z796,(R (R (R Z4453 u42 42) u67 67) u106 106),Z796,Z796⟩,Z1522,Z2344,Z3190⟩,⟨(R (R Z988 u67 67) u81 81),Z1612,(R u49 Z2531 49),Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3329,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1011,Z1618,(R u113 Z2551 113)⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3574,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1207,Z1863,Z2745⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,(R Z1411 u75 75),Z2041,Z2961⟩,⟨Z807,Z1533,Z2370,Z3205⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3349,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1041,Z1658,(R u49 Z2588 49)⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3654,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1229,(R u37 Z1927 37),Z2777⟩,⟨⟨Z697,Z3885,Z697,Z697⟩,Z1427,Z2068,(R u43 Z3009 43)⟩,⟨Z823,Z1556,Z2416,Z3251⟩⟩,⟨⟨⟨Z155,Z3454,Z155,Z155⟩,Z1139,Z1743,Z2633⟩,⟨⟨Z385,Z3719,Z385,Z385⟩,Z1245,(R u101 Z1958 101),Z2807⟩,⟨⟨Z749,(R (R (R Z4177 u42 42) u66 66) u106 106),Z749,Z749⟩,Z1449,(R u43 (R u41 Z2182 41) 43),Z3075⟩,⟨Z920,Z1577,Z2462,Z3274⟩⟩,⟨⟨⟨Z259,Z3530,Z259,Z259⟩,Z1186,Z1794,Z2659⟩,⟨⟨Z517,Z3782,Z517,Z517⟩,(R Z1359 u74 74),(R u101 Z2006 101),Z2860⟩,⟨⟨Z785,(R (R (R Z4370 u42 42) u67 67) u106 106),Z785,Z785⟩,Z1465,Z2243,Z3105⟩,⟨Z954,Z1601,(R u113 Z2506 113),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3333,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1015,Z1632,(R u113 Z2555 113)⟩,⟨⟨Z307,Z3579,Z307,Z307⟩,Z1211,Z1885,Z2749⟩,⟨⟨Z610,Z3863,Z610,Z610⟩,Z1415,Z2045,Z2987⟩,⟨Z811,Z1537,(R (R Z2377 u106 106) u109 109),Z3209⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1665,(R u113 Z2602 113)⟩,⟨⟨Z353,Z3665,Z353,Z353⟩,Z1233,(R u37 Z1931 37),(R Z2782 u117 117)⟩,⟨⟨(R (R Z719 u74 74) u77 77),(R (R (R Z3991 u42 42) u66 66) u106 106),(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,Z1431,Z2072,Z3030⟩,⟨Z828,Z1560,(R (R Z2429 u107 107) u109 109),Z3261⟩⟩,⟨⟨⟨Z159,Z3463,Z159,Z159⟩,Z1143,(R (R Z1756 u33 33) u42 42),Z2637⟩,⟨⟨Z399,Z3742,Z399,Z399⟩,Z1255,Z1977,Z2821⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R (R Z4198 u42 42) u66 66) u106 106),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,Z1453,(R u43 (R u41 Z2186 41) 43),Z3084⟩,⟨(R (R Z930 u66 66) u81 81),Z1581,Z2473,Z3278⟩⟩,⟨⟨⟨Z263,Z3536,Z263,Z263⟩,Z1193,(R u43 Z1804 43),Z2663⟩,⟨⟨(R u43 Z521 43),Z3789,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1378,(R u101 Z2016 101),Z2864⟩,⟨⟨Z789,(R (R (R Z4420 u42 42) u67 67) u106 106),Z789,Z789⟩,(R (R Z1513 u77 77) u89 89),Z2269,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨Z967,Z1605,(R u49 Z2524 49),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3337,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1025,Z1646,Z2574⟩,⟨⟨Z317,Z3617,Z317,Z317⟩,Z1215,Z1889,Z2753⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z3875,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z1419,Z2050,(R (R Z2996 u106 106) u121 121)⟩,⟨Z815,Z1547,(R u43 Z2388 43),Z3234⟩⟩,⟨⟨⟨Z147,Z3432,Z147,Z147⟩,Z1117,Z1670,(R u113 Z2612 113)⟩,⟨⟨Z374,Z3675,Z374,Z374⟩,Z1237,Z1950,Z2793⟩,⟨⟨Z724,(R (R (R Z4069 u42 42) u66 66) u106 106),Z724,Z724⟩,Z1441,Z2076,(R (R Z3046 u107 107) u121 121)⟩,⟨Z895,Z1564,Z2435,Z3266⟩⟩,⟨⟨⟨Z186,Z3498,Z186,Z186⟩,Z1148,(R (R (R Z1781 u66 66) u97 97) u106 106),Z2641⟩,⟨⟨Z403,Z3760,Z403,Z403⟩,Z1330,(R u37 Z1981 37),Z2831⟩,⟨⟨Z777,(R (R (R Z4202 u42 42) u66 66) u106 106),Z777,Z777⟩,Z1457,(R u43 Z2229 43),Z3090⟩,⟨Z936,Z1585,Z2482,Z3282⟩⟩,⟨⟨⟨Z267,Z3543,Z267,Z267⟩,Z1199,(R (R (R Z1836 u67 67) u97 97) u107 107),Z2667⟩,⟨⟨(R u43 Z531 43),Z3827,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1384,Z2028,Z2888⟩,⟨⟨Z793,(R (R (R Z4450 u42 42) u67 67) u106 106),Z793,Z793⟩,Z1519,(R (R Z2273 u106 106) u107 107),Z3174⟩,⟨(R (R Z983 u67 67) u81 81),Z1609,(R u49 Z2528 49),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3341,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1037,Z1650,(R u49 Z2578 49)⟩,⟨⟨Z334,Z3635,Z334,Z334⟩,Z1219,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2773⟩,⟨⟨Z671,Z3880,Z671,Z671⟩,Z1423,Z2064,(R u43 Z3005 43)⟩,⟨Z819,Z1552,(R u43 Z2399 43),Z3242⟩⟩,⟨⟨⟨Z151,Z3437,Z151,Z151⟩,Z1128,Z1675,(R u113 Z2616 113)⟩,⟨⟨Z378,Z3684,Z378,Z378⟩,Z1241,(R u101 Z1954 101),Z2797⟩,⟨⟨Z734,(R (R (R Z4131 u42 42) u66 66) u106 106),Z734,Z734⟩,Z1445,(R u43 (R u41 Z2172 41) 43),Z3052⟩,⟨Z899,Z1572,Z2458,Z3270⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3512,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1173,Z1790,Z2645⟩,⟨⟨Z471,Z3764,Z471,Z471⟩,(R (R Z1354 u74 74) u89 89),(R u37 Z1993 37),Z2840⟩,⟨⟨Z781,(R (R (R Z4304 u42 42) u67 67) u106 106),Z781,Z781⟩,Z1461,(R u43 Z2233 43),Z3100⟩,⟨Z944,Z1591,Z2486,Z3292⟩⟩,⟨⟨⟨Z293,Z3568,Z293,Z293⟩,Z1203,Z1859,Z2671⟩,⟨⟨Z586,Z3831,Z586,Z586⟩,Z1404,Z2037,Z2892⟩,⟨⟨Z797,(R (R (R Z4454 u42 42) u67 67) u106 106),Z797,Z797⟩,Z1525,Z2345,Z3195⟩,⟨Z989,Z1614,(R u49 Z2532 49),Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3330,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1012,Z1624,(R u113 Z2552 113)⟩,⟨⟨Z300,Z3575,Z300,Z300⟩,Z1208,Z1872,Z2746⟩,⟨⟨Z591,Z3860,Z591,Z591⟩,(R (R Z1412 u75 75) u89 89),Z2042,Z2964⟩,⟨Z808,Z1534,Z2371,Z3206⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3392,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1042,Z1659,(R u49 Z2590 49)⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3656,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1230,(R u37 Z1928 37),Z2778⟩,⟨⟨Z713,Z3886,Z713,Z713⟩,Z1428,Z2069,(R u43 Z3016 43)⟩,⟨Z825,Z1557,Z2417,Z3254⟩⟩,⟨⟨⟨Z156,Z3456,Z156,Z156⟩,Z1140,Z1744,Z2634⟩,⟨⟨Z391,Z3721,Z391,Z391⟩,Z1246,(R u101 Z1959 101),Z2818⟩,⟨⟨Z750,(R (R (R Z4186 u42 42) u66 66) u106 106),Z750,Z750⟩,Z1450,(R u43 (R u41 Z2183 41) 43),Z3076⟩,⟨Z922,Z1578,Z2466,Z3275⟩⟩,⟨⟨⟨Z260,Z3531,Z260,Z260⟩,Z1187,(R u43 Z1801 43),Z2660⟩,⟨⟨Z518,Z3783,Z518,Z518⟩,Z1360,(R u101 Z2007 101),Z2861⟩,⟨⟨Z786,(R (R (R Z4384 u42 42) u67 67) u106 106),Z786,Z786⟩,Z1484,Z2266,Z3109⟩,⟨Z955,Z1602,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3334,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1017,Z1640,(R u113 Z2556 113)⟩,⟨⟨Z308,Z3614,Z308,Z308⟩,Z1212,Z1886,Z2750⟩,⟨⟨Z611,Z3864,Z611,Z611⟩,Z1416,Z2046,Z2990⟩,⟨Z812,Z1538,(R (R Z2380 u106 106) u109 109),Z3210⟩⟩,⟨⟨⟨Z113,Z3397,Z113,Z113⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1666,(R u113 Z2603 113)⟩,⟨⟨Z368,Z3668,Z368,Z368⟩,Z1234,(R u37 Z1932 37),(R Z2785 u117 117)⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R (R Z4012 u42 42) u66 66) u106 106),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z1432,Z2073,Z3032⟩,⟨Z829,Z1561,(R (R Z2430 u107 107) u109 109),Z3262⟩⟩,⟨⟨⟨Z160,Z3464,Z160,Z160⟩,Z1144,Z1769,Z2638⟩,⟨⟨Z400,Z3756,Z400,Z400⟩,Z1316,(R u37 Z1978 37),Z2822⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R (R Z4199 u42 42) u66 66) u106 106),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z1454,(R u43 Z2195 43),Z3085⟩,⟨(R (R Z932 u66 66) u81 81),Z1582,Z2474,Z3279⟩⟩,⟨⟨⟨Z264,Z3539,Z264,Z264⟩,Z1196,Z1816,Z2664⟩,⟨⟨(R u43 Z522 43),Z3791,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1381,(R u101 Z2017 101),Z2865⟩,⟨⟨Z790,(R (R (R Z4430 u42 42) u67 67) u106 106),Z790,Z790⟩,(R (R Z1515 u77 77) u89 89),(R (R Z2270 u106 106) u107 107),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z969,Z1606,(R u49 Z2525 49),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3338,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,Z1647,Z2575⟩,⟨⟨Z318,Z3618,Z318,Z318⟩,Z1216,(R u37 Z1892 37),Z2754⟩,⟨⟨(R (R Z615 u74 74) u75 75),Z3876,(R (R Z615 u74 74) u75 75),(R (R Z615 u74 74) u75 75)⟩,Z1420,Z2061,(R (R Z2997 u106 106) u121 121)⟩,⟨Z816,Z1548,(R u43 Z2389 43),Z3235⟩⟩,⟨⟨⟨Z148,Z3433,Z148,Z148⟩,Z1118,Z1672,(R u113 Z2613 113)⟩,⟨⟨Z375,Z3677,Z375,Z375⟩,Z1238,(R u101 Z1951 101),Z2794⟩,⟨⟨Z729,(R (R (R Z4086 u42 42) u66 66) u106 106),Z729,Z729⟩,Z1442,Z2081,(R (R Z3048 u107 107) u121 121)⟩,⟨Z896,Z1565,Z2453,Z3267⟩⟩,⟨⟨⟨Z187,Z3508,Z187,Z187⟩,Z1154,(R (R (R Z1782 u66 66) u97 97) u106 106),Z2642⟩,⟨⟨Z404,Z3761,Z404,Z404⟩,Z1331,(R u37 Z1990 37),Z2832⟩,⟨⟨Z778,(R (R (R Z4244 u42 42) u67 67) u106 106),Z778,Z778⟩,Z1458,(R u43 Z2230 43),Z3094⟩,⟨Z941,Z1588,Z2483,Z3283⟩⟩,⟨⟨⟨Z287,Z3563,Z287,Z287⟩,Z1200,Z1837,Z2668⟩,⟨⟨(R u43 Z532 43),Z3828,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1385,Z2030,Z2889⟩,⟨⟨Z794,(R (R (R Z4451 u42 42) u67 67) u106 106),Z794,Z794⟩,Z1520,Z2329,Z3182⟩,⟨(R (R Z985 u67 67) u81 81),Z1610,(R u49 Z2529 49),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3343,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,Z1651,(R u49 Z2579 49)⟩,⟨⟨Z335,Z3639,Z335,Z335⟩,Z1220,Z1924,Z2774⟩,⟨⟨Z676,Z3881,Z676,Z676⟩,Z1424,Z2065,Z3006⟩,⟨Z820,Z1553,(R u43 Z2400 43),Z3243⟩⟩,⟨⟨⟨Z152,Z3439,Z152,Z152⟩,Z1130,Z1676,(R u113 Z2617 113)⟩,⟨⟨Z379,Z3686,Z379,Z379⟩,Z1242,(R u101 Z1955 101),Z2804⟩,⟨⟨Z744,(R (R (R Z4144 u42 42) u66 66) u106 106),Z744,Z744⟩,Z1446,(R u43 (R u41 Z2173 41) 43),Z3065⟩,⟨Z900,Z1573,Z2459,Z3271⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3514,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1174,Z1791,Z2646⟩,⟨⟨Z473,Z3773,Z473,Z473⟩,(R (R Z1356 u74 74) u89 89),Z2002,Z2848⟩,⟨⟨Z782,(R (R (R Z4322 u42 42) u67 67) u106 106),Z782,Z782⟩,Z1462,Z2240,Z3102⟩,⟨Z945,Z1592,Z2487,Z3293⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3569,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1204,Z1860,Z2672⟩,⟨⟨Z587,Z3832,Z587,Z587⟩,(R (R Z1407 u75 75) u89 89),Z2038,Z2946⟩,⟨⟨Z804,(R (R (R Z4455 u42 42) u67 67) u106 106),Z804,Z804⟩,Z1530,Z2349,Z3196⟩,⟨Z994,Z1615,Z2548,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3331,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1013,Z1625,(R u113 Z2553 113)⟩,⟨⟨Z305,Z3577,Z305,Z305⟩,Z1209,Z1878,Z2747⟩,⟨⟨Z608,Z3861,Z608,Z608⟩,Z1413,Z2043,Z2983⟩,⟨Z809,Z1535,Z2375,Z3207⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3393,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1044,Z1661,(R u49 Z2591 49)⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3658,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1231,(R u37 Z1929 37),Z2779⟩,⟨⟨Z717,(R (R Z3956 u66 66) u67 67),Z717,Z717⟩,Z1429,Z2070,(R u43 Z3018 43)⟩,⟨Z826,Z1558,Z2418,Z3258⟩⟩,⟨⟨⟨Z157,Z3458,Z157,Z157⟩,Z1141,Z1747,Z2635⟩,⟨⟨Z396,Z3722,Z396,Z396⟩,Z1247,(R u101 Z1960 101),Z2819⟩,⟨⟨Z758,(R (R (R Z4196 u42 42) u66 66) u106 106),Z758,Z758⟩,Z1451,(R u43 (R u41 Z2184 41) 43),Z3077⟩,⟨Z924,Z1579,Z2467,Z3276⟩⟩,⟨⟨⟨Z261,Z3533,Z261,Z261⟩,Z1188,(R u43 Z1802 43),Z2661⟩,⟨⟨(R u43 Z519 43),Z3784,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1367,(R u101 Z2014 101),Z2862⟩,⟨⟨Z787,(R (R (R Z4397 u42 42) u67 67) u106 106),Z787,Z787⟩,Z1501,Z2267,Z3135⟩,⟨Z956,Z1603,Z2522,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3335,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1018,Z1643,(R u113 Z2557 113)⟩,⟨⟨Z309,Z3615,Z309,Z309⟩,Z1213,Z1887,Z2751⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z3866,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,Z1417,Z2048,(R (R Z2993 u106 106) u121 121)⟩,⟨Z813,Z1539,Z2382,Z3211⟩⟩,⟨⟨⟨Z141,Z3399,Z141,Z141⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1667,(R u113 Z2604 113)⟩,⟨⟨Z369,Z3672,Z369,Z369⟩,Z1235,(R u37 Z1933 37),Z2787⟩,⟨⟨(R (R Z722 u74 74) u77 77),(R (R (R Z4032 u42 42) u66 66) u106 106),(R (R Z722 u74 74) u77 77),(R (R Z722 u74 74) u77 77)⟩,Z1433,Z2074,Z3034⟩,⟨Z883,Z1562,(R (R Z2431 u107 107) u109 109),Z3264⟩⟩,⟨⟨⟨Z184,Z3465,Z184,Z184⟩,Z1145,(R (R (R Z1779 u66 66) u97 97) u106 106),Z2639⟩,⟨⟨Z401,Z3758,Z401,Z401⟩,Z1317,(R u37 Z1979 37),Z2823⟩,⟨⟨(R Z775 u75 75),(R (R (R Z4200 u42 42) u66 66) u106 106),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1455,Z2223,Z3087⟩,⟨(R (R Z933 u66 66) u81 81),Z1583,Z2477,Z3280⟩⟩,⟨⟨⟨Z265,Z3540,Z265,Z265⟩,Z1197,(R (R (R Z1832 u67 67) u97 97) u107 107),Z2665⟩,⟨⟨Z529,Z3792,Z529,Z529⟩,Z1382,(R u101 Z2018 101),Z2866⟩,⟨⟨Z791,(R (R (R Z4439 u42 42) u67 67) u106 106),Z791,Z791⟩,(R (R Z1517 u77 77) u89 89),(R (R Z2271 u106 106) u107 107),Z3158⟩,⟨Z971,Z1607,(R u49 Z2526 49),Z3302⟩⟩⟩,⟨⟨⟨⟨Z61,Z3339,Z61,Z61⟩,Z1032,Z1648,(R u49 Z2576 49)⟩,⟨⟨Z319,Z3619,Z319,Z319⟩,Z1217,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z2771⟩,⟨⟨(R Z616 u75 75),Z3877,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1421,Z2062,Z2999⟩,⟨Z817,Z1549,Z2390,Z3236⟩⟩,⟨⟨⟨Z149,Z3434,Z149,Z149⟩,Z1120,Z1673,(R u113 Z2614 113)⟩,⟨⟨Z376,Z3680,Z376,Z376⟩,Z1239,(R u101 Z1952 101),Z2795⟩,⟨⟨Z732,(R (R (R Z4102 u42 42) u66 66) u106 106),Z732,Z732⟩,Z1443,Z2082,(R (R Z3049 u107 107) u121 121)⟩,⟨Z897,Z1566,Z2456,Z3268⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3509,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1155,Z1784,Z2643⟩,⟨⟨Z405,Z3762,Z405,Z405⟩,Z1333,(R u37 Z1991 37),Z2833⟩,⟨⟨Z779,(R (R (R Z4265 u42 42) u67 67) u106 106),Z779,Z779⟩,Z1459,(R u43 Z2231 43),Z3097⟩,⟨Z942,Z1589,Z2484,Z3284⟩⟩,⟨⟨⟨Z288,Z3564,Z288,Z288⟩,Z1201,Z1855,Z2669⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,Z1386,Z2035,Z2890⟩,⟨⟨Z795,(R (R (R Z4452 u42 42) u67 67) u106 106),Z795,Z795⟩,Z1521,Z2343,Z3184⟩,⟨(R (R Z986 u67 67) u81 81),Z1611,(R u49 Z2530 49),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3345,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,Z1653,(R u49 Z2586 49)⟩,⟨⟨Z336,Z3652,Z336,Z336⟩,Z1221,(R u37 Z1925 37),Z2775⟩,⟨⟨Z684,Z3883,Z684,Z684⟩,Z1425,Z2066,(R u43 Z3007 43)⟩,⟨Z821,Z1554,(R u43 Z2401 43),Z3246⟩⟩,⟨⟨⟨Z153,Z3451,Z153,Z153⟩,Z1131,Z1677,Z2626⟩,⟨⟨Z380,Z3688,Z380,Z380⟩,Z1243,(R u101 Z1956 101),Z2805⟩,⟨⟨Z746,(R (R (R Z4156 u42 42) u66 66) u106 106),Z746,Z746⟩,Z1447,(R u43 (R u41 Z2174 41) 43),Z3073⟩,⟨Z902,Z1575,Z2460,Z3272⟩⟩,⟨⟨⟨Z247,Z3515,Z247,Z247⟩,Z1179,(R u43 Z1792 43),Z2647⟩,⟨⟨Z476,Z3776,Z476,Z476⟩,(R (R Z1357 u74 74) u89 89),(R u101 Z2004 101),Z2849⟩,⟨⟨Z783,(R (R (R Z4339 u42 42) u67 67) u106 106),Z783,Z783⟩,Z1463,Z2241,Z3103⟩,⟨Z946,Z1599,(R u49 Z2490 49),Z3294⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3570,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1205,Z1861,Z2673⟩,⟨⟨Z588,Z3854,Z588,Z588⟩,(R (R Z1409 u75 75) u89 89),Z2039,Z2957⟩,⟨Z805,Z1531,(R (R Z2350 u42 42) u45 45),Z3199⟩,⟨Z1000,Z1616,(R u113 Z2549 113),Z3310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p49708 ok49708)
