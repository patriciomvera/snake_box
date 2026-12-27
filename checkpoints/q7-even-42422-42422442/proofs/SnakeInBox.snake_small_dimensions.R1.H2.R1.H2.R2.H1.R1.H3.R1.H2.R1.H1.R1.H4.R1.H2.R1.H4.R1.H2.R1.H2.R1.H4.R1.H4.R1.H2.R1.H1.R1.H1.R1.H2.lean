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
private def s71717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113643749955258445950812216) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 3391869) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 14564384919)) (node (node (lf 112160656195725) (lf 9445881521099197104318) (lf 112160656195725) (lf 112160656195725)) (node (lf 34637770743847) (lf 86868129726470) (lf 34637770743847) (lf 34637770743847)) (lf 96718788228421268288241696) (lf 53332690001951)) (node (node (lf 17044108140551) (lf 3457297) (lf 17044108140551) (lf 17044108140551)) (lf 64324987412501) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 1302559) (lf 3457353) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 62128917192777) (lf 1974385))) (node (node (node (lf 1543626759) (lf 9187586568371679461560) (lf 1543626759) (lf 1543626759)) (node (lf 56628540203047) (lf 83569729011716) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956063) (lf 66526963769429)) (node (node (lf 113811198713999) (lf 70926889525345) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 105559961894918) (lf 1450033) (lf 1450033)) (lf 9445602264933595545760) (lf 140202699579551)) (node (node (lf 117659959230615) (lf 3440927) (lf 117659959230615) (lf 117659959230615)) (lf 103366442524820) (lf 100344827939109294114897932) (lf 66527500509225)) (node (node (lf 8191075032088930599054) (lf 3424597) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136901614182553) (lf 132506252353737) (lf 9445818464107210014928))) (node (node (node (lf 40133315338245) (lf 139105067245789) (lf 40133315338245) (lf 40133315338245)) (node (lf 128105521160329) (lf 102261292744708) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117047) (lf 136904298930389)) (node (node (lf 88520417992841) (lf 141304358772929) (lf 88520417992841) (lf 88520417992841)) (node (lf 62125695672337) (lf 136347495727110) (lf 62125695672337) (lf 62125695672337)) (lf 13691846853) (lf 141302345490653)) (node (node (lf 119307817394313) (lf 3506477) (lf 119307817394313) (lf 119307817394313)) (lf 93696104730988573316399126) (lf 5436465167) (lf 62129722466349)) (node (node (lf 35736342732825) (lf 3195235) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 7852499029) (lf 64328208916533))) (node (node (node (lf 1155085) (lf 115457138711701987074490430) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 6845923332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 9371810785588751483038) (lf 68725718556701)) (node (node (lf 29138736029701) (lf 3457285) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 13826064583) (lf 7315693605)) (node (node (lf 85835946946058649289785356) (lf 3408183) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 31339772715033) (lf 14966972559) (lf 69826572574799)) (node (node (lf 106113677910161) (lf 3408241) (lf 106113677910161) (lf 106113677910161)) (lf 106115557187757) (lf 9003002018649834291348) (lf 69826975162455)))) (node (node (node (node (lf 4630585349) (lf 136905775554793) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 3506557) (lf 29140078338053) (lf 29140078338053)) (lf 9298023808194401697964) (lf 16577650887)) (node (node (lf 17043571204103) (lf 70927023841393) (lf 17043571204103) (lf 17043571204103)) (node (lf 91277957943850287122169894) (lf 94564711235590) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 106115691421857) (lf 69825364418639)) (node (node (lf 47830433718279) (lf 3408153) (lf 47830433718279) (lf 47830433718279)) (lf 33538661720085) (lf 1687756) (lf 66527500755017)) (node (node (lf 86441664234464075638292494) (lf 3440973) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 101717107875993) (lf 123709085573321) (lf 62129454063665))) (node (node (node (lf 4764917767) (lf 69827377979451) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061861) (lf 86868129726468) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705583) (lf 66526426865689)) (node (node (lf 113261375783055) (lf 70926621089857) (lf 113261375783055) (lf 113261375783055)) (node (lf 62125695688749) (lf 112157031759878) (lf 62125695688749) (lf 62125695688749)) (lf 1613893) (lf 1843297)) (node (node (lf 84626873552489231146975240) (lf 3227941) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1098981675520925844) (lf 14027432077) (lf 132506789159081)) (node (node (lf 1318945) (lf 3359063) (lf 1318945) (lf 1318945)) (lf 9150418326558640242840) (lf 8855446076609906933904) (lf 9445818464106941382832))) (node (node (node (lf 22541666230281) (lf 139104664395965) (lf 22541666230281) (lf 22541666230281)) (node (lf 127555698237576) (lf 109957874253828) (lf 127555698237576) (lf 127555698237576)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 97317584773261) (lf 141304224686305) (lf 97317584773261) (lf 97317584773261)) (node (lf 62126769446929) (lf 136347495743494) (lf 62126769446929) (lf 62126769446929)) (lf 47834058006599) (lf 9445746397716005191840)) (node (node (lf 7969822186296669536392) (lf 3440943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 135252682408119) (lf 7449862223) (lf 68726792233005)) (node (node (lf 53330676293661) (lf 3457381) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 7852433429) (lf 139104664330421))) (node (node (node (lf 24740957921293) (lf 141304358953151) (lf 24740957921293) (lf 24740957921293)) (node (lf 103365905588364) (lf 139646433263620) (lf 103365905588364) (lf 103365905588364)) (lf 70922862583865) (lf 123709890928797)) (node (node (lf 46731190509573) (lf 3522821) (lf 46731190509573) (lf 46731190509573)) (lf 132503030833297) (lf 99135754527527676485877828) (lf 107598678076773038304034852)) (node (node (lf 103914386186389) (lf 3522871) (lf 103914386186389) (lf 103914386186389)) (lf 35737953542169) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 106113677893785) (lf 3506545) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 7986683991) (lf 140204444672215)))) (node (node (node (node (lf 2483200005) (lf 141303956283625) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370633253) (lf 3441023) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 35738356244527) (lf 1777753)) (node (node (lf 43432789811215) (lf 70927023808609) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458762415) (lf 98962757812230) (lf 131404458762415) (lf 131404458762415)) (lf 106115557171361) (lf 123710025162959)) (node (node (lf 47832447049751) (lf 3522841) (lf 47832447049751) (lf 47832447049751)) (lf 93089501971846011145191444) (lf 7315529805) (lf 62129454227529)) (node (node (lf 122606352326807) (lf 3359055) (lf 122606352326807) (lf 122606352326807)) (lf 106115288703129) (lf 123709085573265) (lf 111225898279995991998988336))) (node (node (node (lf 13745036271623) (lf 17047707834) (lf 13745036271623) (lf 13745036271623)) (node (lf 89464347826477860678582308) (lf 94564711235588) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216672799) (lf 66526426767385)) (node (node (lf 26940249612301) (lf 141304359002353) (lf 26940249612301) (lf 26940249612301)) (node (lf 35737416622097) (lf 116555078336518) (lf 35737416622097) (lf 35737416622097)) (lf 55531042054213) (lf 70925010280481)) (node (node (lf 84628054252200188107210760) (lf 3457321) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638307680295) (lf 15906611405) (lf 131957033337000)) (node (node (lf 53328528793629) (lf 3539287) (lf 53328528793629) (lf 53328528793629)) (lf 34638576115755) (lf 1761493) (lf 68727597867093))) (node (node (node (lf 92919001391241) (lf 9335178535360133824700) (lf 92919001391241) (lf 92919001391241)) (node (lf 163831125229611) (lf 113256409186308) (lf 163831125229611) (lf 163831125229611)) (lf 140200551866543) (lf 53332555767885)) (node (node (lf 7674638247921714299016) (lf 141303956250817) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030849709) (lf 783720899873718316) (lf 132503030849709) (lf 132503030849709)) (lf 47833655336967) (lf 843877)) (node (node (lf 32437673631771) (lf 3277107) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 14027448519) (lf 139104127393965)) (node (node (lf 53330676293649) (lf 3424615) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311925) (lf 16443449557) (lf 138554908508340))) (node (node (node (lf 42333143932933) (lf 140204578889919) (lf 42333143932933) (lf 42333143932933)) (node (lf 129754989961356) (lf 139646433280004) (lf 129754989961356) (lf 129754989961356)) (lf 70922862567481) (lf 139103053717709)) (node (node (lf 117108525703317) (lf 3424519) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 99135754527527676485877768) (lf 7047274535)) (node (node (lf 121506572181645) (lf 3473729) (lf 121506572181645) (lf 121506572181645)) (lf 66524279119897) (lf 53331750412305) (lf 140203907735759)) (node (node (lf 123708011454621) (lf 3408249) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 6376054807) (lf 139654621749462)))) (node (node (node (node (lf 1006706695) (lf 141303956054201) (lf 1006706695) (lf 1006706695)) (node (lf 30239321546759) (lf 6845153284) (lf 30239321546759) (lf 30239321546759)) (lf 35738356211743) (lf 66526426882121)) (node (node (lf 43433863536647) (lf 70927023611969) (lf 43433863536647) (lf 43433863536647)) (node (lf 130853696299150) (lf 100062403674118) (lf 130853696299150) (lf 130853696299150)) (lf 141300197695665) (lf 123710025097375)) (node (node (lf 118209782161559) (lf 3490077) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447573) (lf 5167947789) (lf 57731139051561)) (node (node (lf 105014032031895) (lf 3539279) (lf 105014032031895) (lf 105014032031895)) (lf 136901614280857) (lf 114912724066449) (lf 141303419347177))) (node (node (node (lf 40133852209159) (lf 114852675792889672121417788) (lf 40133852209159) (lf 40133852209159)) (node (lf 89464347826477860678565896) (lf 98962757812228) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405471) (lf 136903762043081)) (node (node (lf 82209907429036952849072140) (lf 141304358969569) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 26941055115281) (lf 123152013983750) (lf 26941055115281) (lf 26941055115281)) (lf 46734412128261) (lf 106390194929471084095537184)) (node (node (lf 88520954912905) (lf 3260715) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407855654) (lf 1695823) (lf 62129722662989)) (node (node (lf 35736342749201) (lf 3473761) (lf 35736342749201) (lf 35736342749201)) (lf 137451705696443) (lf 5973385285) (lf 66528305913909))) (node (node (node (lf 92369178460297) (lf 69827243663455) (lf 92369178460297) (lf 92369178460297)) (node (lf 59926672416781) (lf 117654455762948) (lf 59926672416781) (lf 59926672416781)) (lf 140200551833759) (lf 53332555702301)) (node (node (lf 1220629) (lf 3391749) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 56630151012359) (lf 7047258181)) (node (node (lf 12483543195) (lf 3473717) (lf 12483543195) (lf 12483543195)) (lf 66524279136309) (lf 14966972615) (lf 1957999)) (node (node (lf 123705863954589) (lf 3260777) (lf 123705863954589) (lf 123705863954589)) (lf 33538661785629) (lf 14832803989) (lf 69827109511223))) (node (node (node (lf 112710479126669) (lf 140204310388927) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060967) (lf 83569594793990) (lf 61026184060967) (lf 61026184060967)) (lf 70922862534705) (lf 1135028616360984732)) (node (node (lf 116558702772373) (lf 3244303) (lf 116558702772373) (lf 116558702772373)) (lf 32439284441139) (lf 8560262142083443769540) (lf 7986798663)) (node (node (lf 8117414157133615939732) (lf 3211591) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 44535388905489) (lf 139654084813006)) (node (node (lf 123708011454609) (lf 3506553) (lf 123708011454609) (lf 123708011454609)) (lf 106115557073053) (lf 103367511432038939215052822) (lf 2039929))))) (node (node (node (node (node (lf 872488965) (lf 113643491687329514818043960) (lf 872488965) (lf 872488965)) (node (lf 29139809902597) (lf 3416479) (lf 29139809902597) (lf 29139809902597)) (lf 139100905971869) (lf 14967038151)) (node (node (lf 112161729937549) (lf 9445881518900173848766) (lf 112161729937549) (lf 112161729937549)) (node (lf 61027123585063) (lf 86868263944198) (lf 61027123585063) (lf 61027123585063)) (lf 96718788228421268288176160) (lf 69825498701903)) (node (node (lf 30238650343447) (lf 3490065) (lf 30238650343447) (lf 30238650343447)) (lf 33538930286613) (lf 8560262142083443753096) (lf 66528037642343)) (node (node (lf 52229017165847) (lf 3490121) (lf 52229017165847) (lf 52229017165847)) (lf 106115288719529) (lf 53331750363153) (lf 70926084202601))) (node (node (node (lf 2617368583) (lf 9445854497302006923448) (lf 2617368583) (lf 2617368583)) (node (lf 56628003266567) (lf 1116976278524854276) (lf 56628003266567) (lf 56628003266567)) (lf 34638576148511) (lf 53332287332377)) (node (node (lf 113811198828687) (lf 70926889525313) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365801) (lf 109957874253830) (lf 26941189365801) (lf 26941189365801)) (lf 9445602264933595480224) (lf 140202699514015)) (node (node (lf 117659959279767) (lf 3473695) (lf 117659959279767) (lf 117659959279767)) (lf 134153036562613) (lf 14027432133) (lf 108807751488355205353373736)) (node (node (lf 8191210140627843104918) (lf 3473749) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084382990303170461848) (lf 123709085524113) (lf 9445818464107210014896))) (node (node (node (lf 22541666164741) (lf 139105067180221) (lf 22541666164741) (lf 22541666164741)) (node (lf 101166882300040) (lf 102261426962436) (lf 101166882300040) (lf 101166882300040)) (lf 106115691307167) (lf 123709622493337)) (node (node (lf 97316511015049) (lf 141304224751857) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416572945) (lf 138546787418118) (lf 35737416572945) (lf 35737416572945)) (lf 14228717765) (lf 141302345441441)) (node (node (lf 6789122479188201341064) (lf 3522861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135802505339063) (lf 6375989319) (lf 68726792429645)) (node (node (lf 53328528777241) (lf 3375461) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 6241820693) (lf 139104933028053))) (node (node (node (lf 15944059559941) (lf 115457101795695841518534718) (lf 15944059559941) (lf 15944059559941)) (node (lf 90673421238059478307602444) (lf 131948912345092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 9371810785588483047582) (lf 68725718491165)) (node (node (lf 46730922074117) (lf 3482023) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 14362935495) (lf 7852564549)) (node (node (lf 85837127537679366701088780) (lf 3424567) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 66524279136297) (lf 16040714383) (lf 69826572574767)) (node (node (lf 123705863954577) (lf 3441009) (lf 123705863954577) (lf 123705863954577)) (lf 106115557187741) (lf 1761367) (lf 69826975162423)))) (node (node (node (node (lf 1409392645) (lf 141303956300009) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 3539325) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 14430036119)) (node (node (lf 25839664226311) (lf 70927023841377) (lf 25839664226311) (lf 25839664226311)) (node (lf 91277957880799342247591950) (lf 94564845453318) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 141300197744829) (lf 52232641437727)) (node (node (lf 47832447000599) (lf 3424537) (lf 47832447000599) (lf 47832447000599)) (lf 64325524299813) (lf 1679437) (lf 66527500754985)) (node (node (lf 86441664369572614550765582) (lf 3457357) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136901614297257) (lf 132505178595529) (lf 111225898279995991999184976))) (node (node (node (lf 4765048839) (lf 140204713140411) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128485) (lf 86868263944196) (lf 57727649128485) (lf 57727649128485)) (lf 69823216705567) (lf 66526963769417)) (node (node (lf 113261375897743) (lf 70926620958785) (lf 113261375897743) (lf 113261375897743)) (node (lf 35737416622121) (lf 113256409186310) (lf 35737416622121) (lf 35737416622121)) (lf 46734412161093) (lf 70925010329633)) (node (node (lf 84628054144109948558278664) (lf 3375401) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1499191) (lf 14832738501) (lf 136904835670185)) (node (node (lf 18144022470681) (lf 3424599) (lf 18144022470681) (lf 18144022470681)) (lf 9150449853405433495704) (lf 8855446076609772716176) (lf 9445818463007429755056))) (node (node (node (lf 40133852274697) (lf 9445872513900345131228) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432255112) (lf 109958008471556) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 105015911309471) (lf 123709622395033)) (node (node (lf 97317584773257) (lf 141304224686273) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524526761) (lf 138546787434502) (lf 97318524526761) (lf 97318524526761)) (lf 56630151028807) (lf 9445746397716005126304)) (node (node (lf 7969822190145161576584) (lf 3457327) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135252279746710) (lf 6375989263) (lf 139104396091597)) (node (node (lf 35736342700049) (lf 3506533) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860077) (lf 102762974726248130400518164) (lf 138555110105300))) (node (node (node (lf 42333143965709) (lf 141304358756543) (lf 42333143965709) (lf 42333143965709)) (node (lf 129754989985965) (lf 131948912361476) (lf 129754989985965) (lf 129754989985965)) (lf 35738356162593) (lf 139103322218701)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 99135164195684672269221896) (lf 7449944167)) (node (node (lf 121506572230797) (lf 3375425) (lf 121506572230797) (lf 121506572230797)) (lf 66524816023605) (lf 62127843434569) (lf 61029808201775)) (node (node (lf 123705863938201) (lf 3539313) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 5973401623) (lf 140204444672183)))) (node (node (node (node (lf 4630683653) (lf 141303956283577) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 3473791) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 53332287348809)) (node (node (lf 43433863553039) (lf 70927023808577) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458745999) (lf 98962892029958) (lf 131404458745999) (lf 131404458745999)) (lf 106115557105825) (lf 140202833862871)) (node (node (lf 47832446984199) (lf 3391773) (lf 47832446984199) (lf 47832446984199)) (lf 93091568025198314593337364) (lf 5436448781) (lf 62129454227497)) (node (node (lf 105014166282383) (lf 3440975) (lf 105014166282383) (lf 105014166282383)) (lf 136902151184565) (lf 132505178595473) (lf 111225898279995991730552880))) (node (node (node (lf 22541129293831) (lf 114852675792889672658419804) (lf 22541129293831) (lf 22541129293831)) (node (lf 89464347790445215167578120) (lf 94564845453316) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216607263) (lf 123709622509769)) (node (node (lf 82208726765350394861289480) (lf 141304359002337) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62126769446959) (lf 1008923970718318598) (lf 62126769446959) (lf 62126769446959)) (lf 46734143692805) (lf 70925010214945)) (node (node (lf 84628054252200188107194376) (lf 3506473) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638307680279) (lf 14832738445) (lf 136355079848104)) (node (node (lf 18144022437905) (lf 3375457) (lf 18144022437905) (lf 18144022437905)) (lf 138001394393243) (lf 1753300) (lf 68727597867061))) (node (node (node (lf 110511187435657) (lf 9445872510601273245884) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124898341) (lf 113256543404036) (lf 33538124898341) (lf 33538124898341)) (lf 140200551866527) (lf 68725987057749)) (node (node (lf 7674638256168252850316) (lf 141303956119745) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106114751783081) (lf 864785693166534700) (lf 106114751783081) (lf 106114751783081)) (lf 56629748359175) (lf 23757373540)) (node (node (lf 102815008792731) (lf 3375413) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 14966989007) (lf 138554573168844)) (node (node (lf 88521357631641) (lf 3457383) (lf 88521357631641) (lf 88521357631641)) (lf 35738221912093) (lf 14564368533) (lf 2023543))) (node (node (node (lf 42334217674757) (lf 140204578824415) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062952877965025420) (lf 1008885487810772998) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 70922862567473) (lf 121510330736797)) (node (node (lf 117110136316053) (lf 3457287) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 99135754527527676485861384) (lf 7986864231)) (node (node (lf 121508719730837) (lf 3506497) (lf 121508719730837) (lf 121508719730837)) (lf 35737953443865) (lf 62127843434513) (lf 140203907735727)) (node (node (lf 106113677861009) (lf 3424633) (lf 106113677861009) (lf 106113677861009)) (lf 106115557138605) (lf 7986667591) (lf 139654621749430)))) (node (node (node (node (lf 1543577607) (lf 9445854497302812360920) (lf 1543577607) (lf 1543577607)) (node (lf 56628540153895) (lf 79171548217348) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 48934106505241)) (node (node (lf 9961593105864873598982) (lf 70926889590897) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071961176731410574) (lf 102261292744710) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 141300197695649) (lf 140202833862815)) (node (node (lf 118209782210711) (lf 3522845) (lf 118209782210711) (lf 118209782210711)) (lf 134702859493557) (lf 7315628109) (lf 66528037642313)) (node (node (lf 122606218076311) (lf 3277139) (lf 122606218076311) (lf 122606218076311)) (lf 106115288604825) (lf 132506252353741) (lf 132507057856689))) (node (node (node (lf 40134925950983) (lf 114852565098911132447113276) (lf 40134925950983) (lf 40134925950983)) (node (lf 101716705222793) (lf 98962892029956) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117051) (lf 119311441666201)) (node (node (lf 82209907429036952849072136) (lf 141304358969537) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62125695672361) (lf 123152148201478) (lf 62125695672361) (lf 62125695672361)) (lf 55530505150469) (lf 106390194929471084095471648)) (node (node (lf 101715631349909) (lf 3391789) (lf 101715631349909) (lf 101715631349909)) (lf 93696104730989123407855638) (lf 5436465223) (lf 62129722662957)) (node (node (lf 53328528793617) (lf 3490145) (lf 53328528793617) (lf 53328528793617)) (lf 137451571470490) (lf 7852466261) (lf 68727329300565))) (node (node (node (lf 109961364504713) (lf 115457138711704186634747998) (lf 109961364504713) (lf 109961364504713)) (node (lf 59927477723149) (lf 117654589980676) (lf 59927477723149) (lf 59927477723149)) (lf 140200551768223) (lf 68725987057693)) (node (node (lf 15944596496389) (lf 3416479) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 56630687883271) (lf 7047258149)) (node (node (lf 1286173) (lf 3506485) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 16040714439) (lf 69826572574823)) (node (node (lf 88521357598865) (lf 3211631) (lf 88521357598865) (lf 88521357598865)) (lf 68723570810925) (lf 16443416773) (lf 66528440279127))) (node (node (node (lf 112711552868493) (lf 140204310257855) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 83569729011718) (lf 34637904994319) (lf 34637904994319)) (lf 70922862469153) (lf 1826911)) (node (node (lf 116560313385109) (lf 3375377) (lf 116560313385109) (lf 116560313385109)) (lf 168229171806259) (lf 7969930299079227113608) (lf 7986798631)) (node (node (lf 8117414157133615939724) (lf 3375433) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288719541) (lf 62128917192781) (lf 139654084812974)) (node (node (lf 7084274890716363292816) (lf 3539321) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 14967054551) (lf 70926621122617))))) (node (node (node (node (node (lf 1409359877) (lf 113643749955258445145505848) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 3441021) (lf 55528894308389) (lf 55528894308389)) (lf 139100905906333) (lf 16577716439)) (node (node (lf 112161730035853) (lf 2105473) (lf 112161730035853) (lf 112161730035853)) (node (lf 61027123585039) (lf 92365687947270) (lf 61027123585039) (lf 61027123585039)) (lf 96718788228421268019740704) (lf 53332689936415)) (node (node (lf 47830836387863) (lf 3522833) (lf 47830836387863) (lf 47830836387863)) (lf 64325255864357) (lf 647245) (lf 62129454243913)) (node (node (lf 52228882915351) (lf 3539273) (lf 52228882915351) (lf 52228882915351)) (lf 106115288719513) (lf 62127843385361) (lf 70926084202545))) (node (node (node (lf 4764852231) (lf 9445854496202495295672) (lf 4764852231) (lf 4764852231)) (node (lf 56628540137479) (lf 85768618082308) (lf 56628540137479) (lf 56628540137479)) (lf 69823216705591) (lf 66526426865737)) (node (node (lf 95668115996815) (lf 70926889394241) (lf 95668115996815) (lf 95668115996815)) (node (lf 35737416622125) (lf 109958008471558) (lf 35737416622125) (lf 35737416622125)) (lf 9445602264933327044768) (lf 1144037465621446862)) (node (node (lf 1253401) (lf 3490079) (lf 1253401) (lf 1253401)) (lf 134152768102548) (lf 14832771277) (lf 136905372803273)) (node (node (lf 8191210140627843104910) (lf 3490133) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9150449853405433594024) (lf 132505178546321) (lf 8892402629997261095088))) (node (node (node (lf 40133852209157) (lf 141304224719085) (lf 40133852209157) (lf 40133852209157)) (node (lf 127555698294953) (lf 105559827677188) (lf 127555698294953) (lf 127555698294953)) (lf 140200686117039) (lf 136903762026697)) (node (node (lf 114909770817679) (lf 141304224751841) (lf 114909770817679) (lf 114909770817679)) (node (lf 62126769446953) (lf 139646433263622) (lf 62126769446953) (lf 62126769446953)) (lf 14228750533) (lf 9445746397716005191888)) (node (node (lf 7969714099905612644488) (lf 3359023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 135802505322647) (lf 7449731143) (lf 68726792429613)) (node (node (lf 35736342732817) (lf 3391845) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311931) (lf 7852433477) (lf 139104933028021))) (node (node (node (lf 24740152582149) (lf 141304358953199) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915728511117) (lf 136347495727108) (lf 103915728511117) (lf 103915728511117)) (lf 9371806279240076607646) (lf 123709890928845)) (node (node (lf 46732801155093) (lf 3490053) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 14362984647) (lf 7852564517)) (node (node (lf 85837127663781805736280076) (lf 3473719) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524279136281) (lf 8781650092566125265038) (lf 62129856700463)) (node (node (lf 123708011454623) (lf 3457393) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 6376071255) (lf 69826975031351)))) (node (node (node (node (lf 2483134469) (lf 141303956299961) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404677) (lf 3359103) (lf 55528357404677) (lf 55528357404677)) (lf 1564735) (lf 16577650839)) (node (node (lf 43431850270727) (lf 70927023841345) (lf 43431850270727) (lf 43431850270727)) (node (lf 91277957943850287122137102) (lf 95664222879750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 106115691389089) (lf 69825364418591)) (node (node (lf 30238650327047) (lf 3473689) (lf 30238650327047) (lf 30238650327047)) (lf 64325524299797) (lf 5436448837) (lf 57731273269289)) (node (node (lf 86441664369572064459407374) (lf 3490125) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 136901614297241) (lf 114912858284177) (lf 111225898279995991999184944))) (node (node (node (lf 79187223900077411688054791) (lf 17047716091) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727649128457) (lf 92365687947268) (lf 57727649128457) (lf 57727649128457)) (lf 34638307647519) (lf 53332287234073)) (node (node (lf 1187857) (lf 70926084087873) (lf 1187857) (lf 1187857)) (node (lf 26941189333009) (lf 113256543404038) (lf 26941189333009) (lf 26941189333009)) (lf 55530505183301) (lf 70925010313249)) (node (node (lf 84628054252200188107210772) (lf 3408169) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638441930791) (lf 15906480325) (lf 136355549880520)) (node (node (lf 18144022470673) (lf 3473751) (lf 18144022470673) (lf 18144022470673)) (lf 9150449853405299277976) (lf 712789) (lf 2007157))) (node (node (node (lf 40134926016521) (lf 9445872513900345000124) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 112156897542148) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866551) (lf 136904298930329)) (node (node (lf 6493974569610265067656) (lf 141304224555201) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751783085) (lf 139646433280006) (lf 106114751783085) (lf 106114751783085)) (lf 43435608825863) (lf 9445746397715736690848)) (node (node (lf 7969822190145161560200) (lf 3506479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1107989974287310998) (lf 7449731087) (lf 139104396091565)) (node (node (lf 53328528744465) (lf 3539301) (lf 53328528744465) (lf 53328528744465)) (lf 35738221977645) (lf 14832836821) (lf 138555110105268))) (node (node (node (lf 42334217707533) (lf 140204578889967) (lf 42334217707533) (lf 42334217707533)) (node (lf 129754184654988) (lf 136347495743492) (lf 129754184654988) (lf 129754184654988)) (lf 70922862583841) (lf 123709890863261)) (node (node (lf 46732801122309) (lf 3358983) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 99135754491495030974873608) (lf 7986815079)) (node (node (lf 88521223348365) (lf 3408193) (lf 88521223348365) (lf 88521223348365)) (lf 31339638497305) (lf 44535523123217) (lf 69826438094895)) (node (node (lf 106113677893777) (lf 3252619) (lf 106113677893777) (lf 106113677893777)) (lf 103916399599773) (lf 6376054855) (lf 136905775308983)))) (node (node (node (node (lf 4630814725) (lf 136905641238713) (lf 4630814725) (lf 4630814725)) (node (lf 25841275035655) (lf 3539327) (lf 25841275035655) (lf 25841275035655)) (lf 69823350956091) (lf 66526963769431)) (node (node (lf 25840603750407) (lf 70927023743073) (lf 25840603750407) (lf 25840603750407)) (node (lf 104465417232526) (lf 963870381587218438) (lf 104465417232526) (lf 104465417232526)) (lf 141300197728433) (lf 123710025162911)) (node (node (lf 100615985504407) (lf 3440925) (lf 100615985504407) (lf 100615985504407)) (lf 93091568007182266614972436) (lf 6241755205) (lf 66527500738633)) (node (node (lf 122608365609119) (lf 3457359) (lf 122608365609119) (lf 122608365609119)) (lf 101716973658265) (lf 123709085556937) (lf 111225898279994892218925104))) (node (node (node (lf 40133315338247) (lf 114852675792889672658419772) (lf 40133315338247) (lf 40133315338247)) (node (lf 89464347826474012186542088) (lf 95664222879748) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405495) (lf 136904298930391)) (node (node (lf 82209907356971112272592904) (lf 141304359002305) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62125695688721) (lf 117654455762950) (lf 62125695688721) (lf 62125695688721)) (lf 55530236715013) (lf 106390194929471084095537232)) (node (node (lf 88520954929289) (lf 3522857) (lf 88520954929289) (lf 88520954929289)) (lf 30239992635415) (lf 15906480269) (lf 1941613)) (node (node (lf 35736342749209) (lf 3408225) (lf 35736342749209) (lf 35736342749209)) (lf 138001528610971) (lf 1744981) (lf 66528306045013))) (node (node (node (lf 110512261177481) (lf 2089087) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 116554944118788) (lf 26941055082509) (lf 26941055082509)) (lf 105015642808479) (lf 53332555767837)) (node (node (lf 7674638256168252850312) (lf 141303419248833) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 97318524493969) (lf 864786792678162478) (lf 97318524493969) (lf 97318524493969)) (lf 56630687948871) (lf 7315726437)) (node (node (lf 10604478619) (lf 3391797) (lf 10604478619) (lf 10604478619)) (lf 31339772813353) (lf 16040730831) (lf 131957301805228)) (node (node (lf 88521357631633) (lf 3506535) (lf 88521357631633) (lf 88521357631633)) (lf 68723839311917) (lf 14832804037) (lf 69827109511271))) (node (node (node (lf 42334217805837) (lf 140204578824383) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 79171548217350) (lf 1433647) (lf 1433647)) (lf 70922862567457) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3490055) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497287824) (lf 128106595147913) (lf 7449927751)) (node (node (lf 6936696433977169445004) (lf 3522881) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524816023593) (lf 53331750395977) (lf 132507191861423)) (node (node (lf 123705863905425) (lf 3449251) (lf 123705863905425) (lf 123705863905425)) (lf 106115557138589) (lf 5839052823) (lf 136356019486902)))) (node (node (node (node (lf 2617319431) (lf 9445854497302812360888) (lf 2617319431) (lf 2617319431)) (node (lf 56627600613383) (lf 79171682435076) (lf 56627600613383) (lf 56627600613383)) (lf 35738356146207) (lf 66526426882073)) (node (node (lf 96217938927759) (lf 70926889590881) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176731410574) (lf 102261426962438) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 100066162573463) (lf 3359007) (lf 100066162573463) (lf 100066162573463)) (lf 134702591025301) (lf 6241755149) (lf 66528037642281)) (node (node (lf 122608365592731) (lf 3375445) (lf 122608365592731) (lf 122608365592731)) (lf 136902151184553) (lf 123709085556881) (lf 141303419347121))) (node (node (node (lf 13745036271621) (lf 114852675792886373586534460) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521225897) (lf 100062269456388) (lf 128105521225897) (lf 128105521225897)) (lf 106115691372719) (lf 136903762043033)) (node (node (lf 82209907429036952849055752) (lf 141304358904033) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737416605713) (lf 6845923334) (lf 35737416605713) (lf 35737416605713)) (lf 55531042021381) (lf 106390194929471083827036192)) (node (node (lf 101715094446217) (lf 3440941) (lf 101715094446217) (lf 101715094446217)) (lf 93696104703966975552176150) (lf 6376005711) (lf 68727060930637)) (node (node (lf 53330676293663) (lf 3514795) (lf 53330676293663) (lf 53330676293663)) (lf 137451705688218) (lf 5973385237) (lf 68727329300533))) (node (node (node (lf 109962438246537) (lf 115457138711704186634747966) (lf 109962438246537) (lf 109962438246537)) (node (lf 90673421238059478307651620) (lf 123152013983748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7084410014100092207262) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3424517) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849681) (lf 12027736550504854511622) (lf 7852630117)) (node (node (lf 51129505521677) (lf 3522869) (lf 51129505521677) (lf 51129505521677)) (lf 35737953558553) (lf 13893165199) (lf 62129856897103)) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 14295802005) (lf 66528440279095))) (node (node (node (lf 112711552966797) (lf 9445881521099734106334) (lf 112711552966797) (lf 112711552966797)) (node (lf 61027123601455) (lf 85768618082310) (lf 61027123601455) (lf 61027123601455)) (lf 96716463925156082222497824) (lf 53332690001999)) (node (node (lf 116560313417877) (lf 3408145) (lf 116560313417877) (lf 116560313417877)) (lf 1482805) (lf 8560226109437932765320) (lf 6912794663)) (node (node (lf 8117414155484147122316) (lf 3408201) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 101717107974313) (lf 53331750395921) (lf 131957436039342)) (node (node (lf 29140078370853) (lf 3219847) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 14564384967) (lf 113643749955258445950943320))))) (node (node (node (node (node (lf 2483101701) (lf 113643749955257345633878072) (lf 2483101701) (lf 2483101701)) (node (lf 55528088969221) (lf 3473789) (lf 55528088969221) (lf 55528088969221)) (lf 7084401006900703232156) (lf 14967038103)) (node (node (lf 1171471) (lf 70927023841401) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 92365822164998) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 96718788228420168508112928) (lf 69825498701855)) (node (node (lf 30238247673863) (lf 3375385) (lf 30238247673863) (lf 30238247673863)) (lf 64325255864341) (lf 1695949) (lf 62129454243881)) (node (node (lf 86440483642843358226989070) (lf 3391821) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 136902151184567) (lf 62128917192721) (lf 70926084186217))) (node (node (node (lf 2617434119) (lf 2056315) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 85768752300036) (lf 1384489) (lf 1384489)) (lf 34638576082975) (lf 48933972287513)) (node (node (lf 113260302041231) (lf 70926621089889) (lf 113260302041231) (lf 113260302041231)) (node (lf 26941189365777) (lf 112156897542150) (lf 26941189365777) (lf 26941189365777)) (lf 9445602263833815416992) (lf 1144036915261587614)) (node (node (lf 31338296188951) (lf 3522847) (lf 31338296188951) (lf 31338296188951)) (lf 134153036538004) (lf 15906513101) (lf 136905372803241)) (node (node (lf 8191210140627843072142) (lf 3539285) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9150449853405433594008) (lf 132506252353681) (lf 9445818464107209818288))) (node (node (node (lf 40134925950981) (lf 139104664527069) (lf 40134925950981) (lf 40134925950981)) (node (lf 127555161366664) (lf 105559961894916) (lf 127555161366664) (lf 127555161366664)) (lf 140200686117023) (lf 119311307448473)) (node (node (lf 88520417976457) (lf 141304224751809) (lf 88520417976457) (lf 88520417976457)) (node (lf 62125695639569) (lf 131948912361478) (lf 62125695639569) (lf 62125695639569)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576596) (lf 3408175) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168982) (lf 5302181903) (lf 59930162339885)) (node (node (lf 53328528777233) (lf 3424613) (lf 53328528777233) (lf 53328528777233)) (lf 33539064504365) (lf 5704818709) (lf 136905641074869))) (node (node (node (lf 42332338626565) (lf 141304358953183) (lf 42332338626565) (lf 42332338626565)) (node (lf 130304812884109) (lf 138546787418116) (lf 130304812884109) (lf 130304812884109)) (lf 1581121) (lf 139103322218709)) (node (node (lf 29139004465157) (lf 3514795) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607917) (lf 1646665) (lf 6778560549)) (node (node (lf 85837127663781805736230924) (lf 3506487) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953542185) (lf 1712209) (lf 69826438291535)) (node (node (lf 88521223381137) (lf 3482023) (lf 88521223381137) (lf 88521223381137)) (lf 103916399665325) (lf 5973401671) (lf 65427854778423)))) (node (node (node (node (lf 4630618117) (lf 136905775456441) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 3383707) (lf 55528894275589) (lf 55528894275589)) (lf 35738356244535) (lf 9076798002144061472918)) (node (node (lf 25840603766799) (lf 70927023808625) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155279) (lf 95664357097478) (lf 105015240155279) (lf 105015240155279)) (lf 106115691323553) (lf 69825364353055)) (node (node (lf 47830836371463) (lf 3490073) (lf 47830836371463) (lf 47830836371463)) (lf 64324987297813) (lf 6241787981) (lf 66528037642341)) (node (node (lf 88521357582479) (lf 3539277) (lf 88521357582479) (lf 88521357582479)) (lf 106115288703145) (lf 132506252353743) (lf 111225344864161882050265136))) (node (node (node (lf 1122313) (lf 16913490106) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 92365822164996) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672815) (lf 66526963769369)) (node (node (lf 26940249612303) (lf 141304359002361) (lf 26940249612303) (lf 26940249612303)) (node (lf 62125695688745) (lf 116554944118790) (lf 62125695688745) (lf 62125695688745)) (lf 42336097181701) (lf 70925010280529)) (node (node (lf 84628054252196339615170568) (lf 3424553) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 65424767508503) (lf 13758931085) (lf 136355549880488)) (node (node (lf 35736342749213) (lf 3490135) (lf 35736342749213) (lf 35736342749213)) (lf 1531963) (lf 22683500628) (lf 68727597867109))) (node (node (node (lf 40134926082057) (lf 9445872513899808129212) (lf 40134926082057) (lf 40134926082057)) (node (lf 163831125213227) (lf 112157031759876) (lf 163831125213227) (lf 163831125213227)) (lf 105015911243935) (lf 1810525)) (node (node (lf 7674566190327676371080) (lf 141303956250849) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 97318524526737) (lf 1135043453861691398) (lf 97318524526737) (lf 97318524526737)) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 1269787) (lf 3522863) (lf 1269787) (lf 1269787)) (lf 135252682399894) (lf 100949364644900102929432590) (lf 132507057627309)) (node (node (lf 53330676293657) (lf 3359079) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 14564368581) (lf 136355885252788))) (node (node (node (lf 24740957888517) (lf 140204578889951) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877965025420) (lf 138546787434500) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 35738222010401) (lf 139103322218653)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 99135754527523827993837576) (lf 7047274567)) (node (node (lf 121506840682637) (lf 3440961) (lf 121506840682637) (lf 121506840682637)) (lf 66524279119913) (lf 62128917192783) (lf 13503584177088541540430)) (node (node (lf 123705863938193) (lf 3375481) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021037) (lf 7986733143) (lf 140204310192311)))) (node (node (node (node (lf 78582687194285503361908741) (lf 141303956185273) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 56628003282983) (lf 6710935556) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 53332287348761)) (node (node (lf 43432789794823) (lf 70927023743041) (lf 43432789794823) (lf 43432789794823)) (node (lf 130854635831471) (lf 100062269456390) (lf 130854635831471) (lf 130854635831471)) (lf 106115288670369) (lf 140202833862863)) (node (node (lf 118208171548823) (lf 3473693) (lf 118208171548823) (lf 118208171548823)) (lf 93091568025198314593222676) (lf 7315497029) (lf 66527500738601)) (node (node (lf 87421577519247) (lf 3490127) (lf 87421577519247) (lf 87421577519247)) (lf 136901614280873) (lf 132505178579145) (lf 141303419363561))) (node (node (node (lf 22541666164743) (lf 114852675792889672658288700) (lf 22541666164743) (lf 22541666164743)) (node (lf 89464347826477860678582280) (lf 95664357097476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405487) (lf 123709622509721)) (node (node (lf 82209907429028706310520840) (lf 141304358969585) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35737416605737) (lf 117654589980678) (lf 35737416605737) (lf 35737416605737)) (lf 55531042086981) (lf 106389051217826615441096736)) (node (node (lf 101715631349911) (lf 3195179) (lf 101715631349911) (lf 101715631349911)) (lf 65425170161687) (lf 8707854109071898083468) (lf 68727060930661)) (node (node (lf 53328528793625) (lf 3440993) (lf 53328528793625) (lf 53328528793625)) (lf 104466222637210) (lf 6241853525) (lf 66528306044981))) (node (node (node (lf 110512261243017) (lf 70927023792223) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350157) (lf 116555078336516) (lf 33538393350157) (lf 33538393350157)) (lf 140200551833775) (lf 68725987057741)) (node (node (lf 7674638256168252833928) (lf 9482770506747171700928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 47834057990151) (lf 7852597349)) (node (node (lf 12483526811) (lf 3424565) (lf 12483526811) (lf 12483526811)) (lf 31339772813337) (lf 14027448463) (lf 138554371571884)) (node (node (lf 106113677910173) (lf 3539303) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 16443482325) (lf 69827109511255))) (node (node (node (lf 95118293082253) (lf 140204578693311) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189349415) (lf 79171682435078) (lf 26941189349415) (lf 26941189349415)) (lf 35737953509409) (lf 139103053652125)) (node (node (lf 98966516727957) (lf 3522823) (lf 98966516727957) (lf 98966516727957)) (lf 8855301943827363070096) (lf 128107668906121) (lf 7449927719)) (node (node (lf 8117288054694580748428) (lf 3547567) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524816023577) (lf 62127843418185) (lf 140203773255855)) (node (node (lf 123708011454617) (lf 3473785) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 7986667543) (lf 139654554370230)))) (node (node (node (node (lf 4764803079) (lf 9445854497302812229816) (lf 4764803079) (lf 4764803079)) (node (lf 30239724199943) (lf 83569594793988) (lf 30239724199943) (lf 30239724199943)) (lf 69823350956079) (lf 53332287332425)) (node (node (lf 113810124972175) (lf 70926889590849) (lf 113810124972175) (lf 113810124972175)) (node (lf 130854635823246) (lf 105559827677190) (lf 130854635823246) (lf 130854635823246)) (lf 9445602264933595545776) (lf 122609976598687)) (node (node (lf 117658348617879) (lf 3408159) (lf 117658348617879) (lf 117658348617879)) (lf 134702859460757) (lf 7315496973) (lf 62129453998121)) (node (node (lf 122608365592727) (lf 3391829) (lf 122608365592727) (lf 122608365592727)) (lf 136902151184537) (lf 132505178579089) (lf 141303419314353))) (node (node (node (lf 22541129293829) (lf 141304224768245) (lf 22541129293829) (lf 22541129293829)) (node (lf 128104984289417) (lf 100062403674116) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372703) (lf 123709622493385)) (node (node (lf 79724190736521) (lf 141304358904001) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446957) (lf 131948912345094) (lf 62126769446957) (lf 62126769446957)) (lf 117111747322053) (lf 106390194929469984315408416)) (node (node (lf 101715631349897) (lf 3457325) (lf 101715631349897) (lf 101715631349897)) (lf 93696104730989123407757334) (lf 7449747535) (lf 68727060930605)) (node (node (lf 18143888220177) (lf 3539297) (lf 18143888220177) (lf 18143888220177)) (lf 1548349) (lf 6241820741) (lf 68727329169461))) (node (node (node (lf 109962438312073) (lf 115457138711704186634616894) (lf 109962438312073) (lf 109962438312073)) (node (lf 90673421184014633310388236) (lf 123152148201476) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 9371810785588751548590) (lf 51132995575837)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 118211393167559) (lf 7315693637)) (node (node (lf 51131384569869) (lf 3359031) (lf 51131384569869) (lf 51131384569869)) (lf 66524816023607) (lf 16040845519) (lf 62129856897071)) (node (node (lf 123705863954585) (lf 3375473) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187765) (lf 16443416725) (lf 66528440148023))) (node (node (node (lf 94568470151309) (lf 9445881521099733975230) (lf 94568470151309) (lf 94568470151309)) (node (lf 61026184060943) (lf 85768752300038) (lf 61026184060943) (lf 61026184060943)) (lf 96718788228421268288241712) (lf 69825498701911)) (node (node (lf 1237015) (lf 3440913) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 8560262138234951729288) (lf 108203214782563847118569510)) (node (node (lf 8117414157133615890572) (lf 3424585) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101717107974297) (lf 62127843418129) (lf 139654017433774)) (node (node (lf 24741763391493) (lf 3375485) (lf 24741763391493) (lf 24741763391493)) (lf 103915996946589) (lf 16577667287) (lf 113643749955258445950943288))))))
set_option maxRecDepth 524288 in
private def p71717 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xc05d4d0788320d7c2424d05910a206a681c8c50cde1b3a4a9c6d704710cee17c83c106220cec4af89529a03240c11c88e7126533fe4b6896f11b6237c46c892f002e1b6411c4cfd907a1e5467dcc7b140133e65018a0098271ffc609816699ef2ec44c848ed91da00b267ac8b90d361b32679ccc904612dc6044818b16e202ea678cb590ffd2f065e0833e987b089420c833f187a062a677c9f5142133b637f879319d72ec44e74cdf99be08da674ca0f11d9339e3cf8ce5847a1cba671c23719c31bfc4958a0f139d337e49988f5805a239c47a4cdd805a2dbc05d4cdb960602f266cc58917bd335e2ca8cd58cda1b3a669ccc9045d33464308ccf95ee25aa666c419067d332e2c685990a11332619f895f1255331e2c8859d0a1131b64978c6d04c5331627d8bdf0a5e033a661c1430ba6052a660c6a30ac932fe4028cbd8bde1af265dc5cf09f932e635187770ac932de0f08c9c996b111c2524cb393ee305c3c94cb185e2167c06b4caf918e2092656cc63100d2ed61d08bb4995722143d54ca98a6a1eaa653c6fb10093296336853699471dc42b2424b85de092a650c8df1215327e59386bc993b0bc42c980d4993728344304c998e9e14da64bc0cf01ae0b740554c958cda2e82649c7c30bc1324639a8536991f2ce44034c8d91b6255418b4c8b85ae0a72644c601023d321e46d8737190b27143744c838eea1ea25a0c8df1681320648e8c7f941e26ca63ec5610d9924ee49d8c7b9406278263cc6150d7931de46a86cc98eb27bc4afca0f12bd31ce21a834898e3302c4954c6f8aba13ea636c9f5127931ae33586c498d3239c492499f91b6267c2e54c6781aa14a40664c65900a318e47589fa98c318dc5ca4c5f83f2164406a4c5d8742052a62dc6930d89316627e85030bfa139262bc5fd0b652466473891898ab0bbc3d54c5385aa091a5c0cb81090131464038bf50d7d313e4758904989b30ac3ca4c4b87fa05fa624c1030fba04b4623c805188b243c4de89f8988707e4620c2eb01ad30fe48189bd13d130de2c881f5186d2f260a1814d0c022f2261ec921187727d44b14c398b2207e461bc0a101a92f4e4818bd3090530d6473890298672414618cbe30f2530be45a84a6985b201c615c9f313c530a660588fa984f2e2c483455189fe15442814c258fbe200a611c8ab100d30863c98c1f982e25c260ec6bf18371e5460cc9b9182f279c4f24c1585d60e0c1214c1395f227c2608c621114e1afc2e08806981f0a1c4a5c8e31295303644286c49817283c4a24c0988820d3250ac8eb1429300e0f98c02980f07cc5c94c05915610742424c03870a052a600c89b0f62201a5fbcbf70d792ffe37a84e897fb201c2e58bfb93e2280c4cf4bf98d7e2fde4028bf593e626da5f9ca0117e3280c4f84bef8c6618fc2d94bed97c224725f5c8eb12e92fa631d86470b652f9e30a88a7166d2f963ca8be391d627aa5f0ca0f13dd2f7e26284fa97bb1ffc2dd880497b7139427d4bd993e623fa5ebc621114e1ee44034bd5883222b42424bd391ce25ca5e8caf912112f3e3a5867717452f363ee8804979718dc5e4c6430b652f1e2e4880696ff2dfc4a24bc592e626ee4de89ba93e727d44f94bc3819a155c06b4bc1890a2efe5bf895e977b0e445ddc14d0c02050a489cb1b12252ee649089f513552e3e0fa8b8e976f0f4423f4bb583ea052a5d9c9451763283c4ef4baf8432041c11a812f15c32b844984bad896216143888bab89e62ea63ca8ba792fe2e964fa89e29747100c3e28852974307bc2ce86ce973f07645cec69b0d912e6e21f834c97330e6c0a54b97886e0b3414b4b9591821a4c3644411882209341434b938c7a0e7c0a54b918ab215443634b8f8c8605125c6c90113ce25c25c5ca0f12392e2632086350b652e1e31c86450b652e1601680b316df2dbc4764b8389be18e427c4b81923a2dfe507896a96fb05dc0bf83e302b12dee4b68b79940625525bbc52309892dd605d8b738a9e23ec507899096e324745b7ca0f11f52db62ce86650c821b3a5b5c4af00ce13cc5b4cb0301692d9e05a8b0309e12d96059854101792d8e332863f0bc12d8633e857116bf1af458780ba96bb0dd401f823896b708e4589848695bf2b7c2d94b5992622d5e4f389f696ab0b1456c4b53857a02f41318b5191fa2d3e501893a969b01945a5c0bd1693005c47e8b47940623625a2c9a90bf12d0e57e8238968327cc4024b3f8fae201259ec35f16771f7c4024b39962227ca59bc805166b17e44f78b33941e26a2598c027003608d2597c4ef165b24cc595c9bd13052ca603c817e964f23ac4df4b2593ce2402591c913140626d2590c06301692c7e315856909e52c7649d8b1b940625b258cc3f71196214a58bc0db02652c5611c8485162724bc588c9f512dd2c3e48089e713712c3635c853d0d7d2c2e0e48375090d2c2646486ce960f08c400e8238960b02ec2768b0392fe2c064fa88fe95ff23fc57ec9f5125d2bee47e8af99406244a57bca0f141924fe471893e95eb1ae4579c90b13ea26da578c1db01552bbe35e8aed89e62bae4db8ae993ea25fa56fc7b515bd2b9e3a8827295cb04bc571c98115c3279c4864adf8b621b4456eca5700022ac256dc2bf15b31e5429f878c95af0b5414b4ad585662b4e3b2879295a32b4c15f82b315a12b4e56a82a915a5) (ReplayFast.packedGroup 6 0x283c4b58483035207140a380ef144939de1a8812506ba016c51e86391ce71fb44114ded899a37b24c0ce6106a20ddc1af836b14c20924122802f05420b5c1778e73152229e454b8a1714ea015c08c8aa306960d1c384862509661f4c3f7840d158a224c4c084ef09e6132c73ac5791556141c553498192fe26044fa89e712de27dc3fe87ad064a0c8c07783bf14fa07142414e7394c2000451e8a1f146a286c02b81190446022c524834b068e1c2426987d30fde103453487691cbb1bfc1468e5d13a139b67368a651cca0dd47374e6d9cda3982738c63d104539b67328e6d1cdf2a7c0008a449cdb0d441b9835b1cd6000453c8e69152d39ae50f8a3d1cd30464733c7ed0695298655e800114c12996560800114c9399654280011459398e283858b098a2e0a730c5b50b65296655a800114b126a62fc89a90d7126be4d785f89cbf12145c6cb8d1a1139764fa894892c7258c19f4e5b83a6388272cc52d0989366e3ba8d9a9caf04b400281309cab2c3c05e4c7f8bf21af44d4cc7f1351394e1c583489c530cfc37f8e2912c932060de8c810d793946278800909d12ee62fc8bb90315393e06e81669c9b0acc2424e4b84420cfa724c50f0d7933be2fc886119de26aa723c24d051139164d989df0d6a146c3c54e43911e201267bc093056a153c67b87929c4b17e42a78e2513552716082804b0bf213c44e289a897c308841b289cf8dfe20145f089ce941b2184506878c9c832b8c0984e37836a041471b4e3f867e31d440248ef805a06d447781309c7b27d44db86be9c77133c2784e3983da243a71bc131166717e459989069c6b004400a812f1c672b8c2774e31846e2cb42784e2f915620124c1c237126626f44c18e2d89de38ae28684f09c53279c4e94e27881a0cfa5abc76910c127964f28b571009307639e8657183934663f08d1897e32fc42a74e2593ea264a6a2cd4509e1388e15b83d5090d379632b87431bca1afa710c0ef0285387e20c81110315238e47189e50f29033616a80cc9c3b165c2c585089c3731a40c54e1983a20b0c35e8bc50909385e5d282389c2b1d9456a8e138daa1e42066c09d0199384603c80d2962325cc242496392c62c4423e4e0f88fa383658e82629c17105c10982ab045e2c4c23e4e0984722b840994e078cb21afa702c5930b3e1422701c14f0779334e10982a319a538062fb88029bff1f7c6fec8050dae20026fcc7171bf137ee3c586dd0ff937e63db836f100d37de41e8cf9136937d66e1812e91bf237c48581309be7070c32d86b89be3006401182349bdf07cc6584ded811a00d42a784f117e326444e2ca0f12f526165f889c491d723ac4c24deb862e1ba44ac89c993ce27226f4c1331bcf02f4580cb01121537566ea81329bcb26e46f1c5211317238c4c54b47802e2d1c4be4de182a205826efcb2302cd3206640818a9bbb26d435f4ddb882e11f26ecc58f0b361422613cc270315375e00c818a9bab2b8c2794dd387ee129a6e8c0a3034d33a626884ee923b255418b490f80ee035a477cce9120d239e483890f11de239c48e89f9031617bc4004dcf854a082c1314dcd8e762b6a6e5cd69090d37261c183489b8f0bac06a4dc587f2129a6e1c3171b832de44844dbf93c61e3a597cae30265236e597823891b3236c46c80169b7b055c0d04dbb9afa13c26dcc9e7130136b638b8dac9b6f35ac0994c9b91de326a6dac017168e24b24d8c5f911d626c26d9c8e7121e04ba4fdc9fb026236c647589109b5f1f7c6d6c7b7100536ae04680ba9b530fcc1934da78ff61e526d2c37f0649368e0e581309b430dfc0a34d9f81b204ba6cec4431b37028c14e4d998e5235b26cbcc45025d36564de890e99ab166c66a4d938fae36463d787fc9b1f1b3429286c88aa71b3c2a986c89b1b225c3b087929b17081411c4d89856a023c05d4d87899215046c2c4f10db213aa6c1c017168e24226afc5211abe25f26c0c7af1aff1ff46becb57130135ee69a82389af32cb411c4d7781b20efc1934d75805a33a44bd4d738f7a354a6b3c04301c2359c11c4cd1912e108466884849adf35bc3c94d7198da08e26b7cc3f0175313e22a834e93d727ac6278b649207278c4f488df11ce24bc4818239001a2d92638cc71051935b627284f89ad712146b4cb111215280641e8a01090d359e57081289acb07ac681495597e2255258dc317107a255c4fa8a0494032c6c5004d638a42358647e8d5f9406261a6aec7ff10c2356e57b89ee9ab30efc1914d5785920f4467e4d5599f620f26a9c7951aa31ba468989e09a9f35346a182389a9b07f41e68316974b2e944974d4b96fe0a326a4c9731232059a5f5c9fb17d6121a6a3c4ed1a8b2e9c3c94d4392aa280c4964d4182ce244c2404d3f92960a3269dc2c91a7534f63ee835f0ffd34ee381875d0ae632cc3ff4d398e161f7410d87ff1a6f2d6411b4d3593ce24c2699c8df125e34c611b80070461347e46f8d1e9a5f28344304d2d91de273c37f4d2b91821a5c3664ceb8dfe33ac3c54d29887a0d22693c56f0eba33b2692c45706912ec62888792941b2ec45064d23881a0d3a690c7b30ffd347e49782369a3b23543674d1b910a345a68cc75b19d9345e10d835b08322f0268ac2390dd224b4689ca031389344647189e516a9343e33586ce9a1b1d3c1354d0b862e2dec23f4d098172)) (q (ReplayFast.packedGroup 6 0x3e845554fa793d23e9659584f29f470fe403e82729f43000452986d114a12ab61f9827295572ab43688aaa95f72bec05e4f9f8c9e14da71ec9c90dd125fe71e897e979b0d645e64f9d8d021ada7cdc21906aa08da7ccc21906c608da59dc36316753e5e59181629f2b01e46584f938b3a18dc0a58145072203f403c8ba10932035a7c8c0e702cd3e3e39e87949f1b23443d44f8b91aa169c3654f8993d236ce06c8db29f0f36544f44f85805204ba7c1c3fd088e128a7c0c2d304853dfe32c8f7d825617c435b4f7b8cc6059a7bcc1b3011204c47bbcb0101693dd60d281a1087e04826f3cde702613dce2be80890d0202d47b8c51d0d6d3dbe03580bc9edb0f841344f6b87f2149c1394f698faa338a7b3c44703493d9646a859b0d9524be7b080b711fe27d4497897f04723d8e00a84f29ec300340078f5f84722cb42794f5d8e6e1e527adceb901793d66009800b1d013d5e6f38f329eab25544034f5396de02da7a8c93b04c53d3e32585a10d8d2ece5d9828c9e9b168c32586c691e7279c479802c97032e040c54af58c2e1a0457a81309e97360c7994985930a1ba27a4c6190fb6133c4028d7d1ca13d1e09885f710093d1633f86bc9e872b8c27848e191c2005a7a0c1f502993cfe3a382629e7b145c3ca4f3b916e1fda79cc219067d3cde00c80b89e6b35f4402490b921627d447f8f049e6704cc2f581289e631c14269858109e13cbe17780d69e5b05140a5839501f93cae04e81a69e5304641c4814a9b6301f40bf4cd5919e33524dfc9bf1b6204ca793c74b10a539ce1c58e729e4b130c29b4f23921a04ca790c66b18b53c7e1df817e9e3b0ff433b817e9e37169c0694ce989a233a2715c101026133a67158ce8974319b45d08f198bf61b2a78bc44707fa128278ac237005613c2789c1eb19a93c464b8847c9db3045c0ee8ed89e1f07dc0a386071b1d3c3632686c49d9b045c7664f0b811202ea784c8450f952dbe5b7802c9e0f08dc0118f058176144c0594931937226fc4f389771262244411b802702613c0e05d802102613c061c183469dff1a540f286cc9dfb01a45c24efb8b0613c2505c97714153be6335874b0a6d3bde0ec86ca9deb1f4c3074ed583b23b52778c66d1de13bce2108b709de307643634eef88322dc2776c69503b21b22775c6cd1d361b22774c8d10f5536f634a81e51daa069c21c8dbc9dcf24b411c4ee5801a08e275bc2df04892e5631b81f711821a4c75b8b949dc707a407781469db31a8476c4ee191421e4a76fc8c10c663b760f88cd69db71a840f08ed9888e069a76bc73710653b5631985950cda1a543634ed385420912768c1e3034d3b3e4b884849d9b2e2434a860e9d971a4c5c4860e9d9308e400881329d8f0bb41224ec5887e069a761c8d50d953b0633686c69d7f1c041224ebd8dfa08da75dc9e50f253ae600581329d6f14943664eb59712208a759c6f7046d3ab631b8eac9d6301e433681ef02fd3abe38b8d149d5b1a4c3074eab88b2069a4abc9f512ad3aa648c8a089d4f19343644bbf867e2efc23f4ea58e86198c03581c5006a3a8e2bc84ad1d43358c05e4e9f915a074474ec7950a3e02f271dc70d1c752d165078b4495e3034457880d69d3714942844e998d42116c0d34e97877e09c274ac6bb0bca1afa614cd0918520a32749c4af1d2313cc747c5e709d93a363a587aa924b26f449281869d17161405e4e899056213a743c8a91a0d3a1645c88829d0701042c280631d0339b405e48e391c625c273fc4f3003e13a266dccdb09e139f631289df12f627bc3c986f50de613a42e287fc9cf717b42744c558b3e315273bc7a30a4e1ea2480c9011cc139d66be84f29cc71d5c3d0446f88de20f26f2c2ef0f5125164528de49203251448086d106a216d42848e75000212f45548e771cf62b24731863d154a208c41287ed0fd21eb454c8acd06b60d4c5438a93048a092c3e282e314ee2b2c54580670af21d0c32e888d07aa262e41e85211316281a73dc4bd00021b441a887b506ea2a1c1248245049600bc02b82e314ee2a9454585790e2a189410687471cf313cc689c6e91a2625f273bc35114f60dcc1bb8a871cf22b2273ac6d106a216d450c8a4f1cee28fc73a8a2106e60ddc5178a6d1cf309241228e6305de016a73ac4b70da228641a8811906961fb45368375145e0924122824b00ae0a8416b82e3143a292c51b8a330af239d273bc4b70da20d442da835d06b60d7c1a98a21145e29b451d863d049609147318825143a0a8416b82e314961f1451b8a3314de022c3a3806d0cba358257dcafb02cd39d6045806d1ce9092e028824a9ac315e401a85211ac202da73ac7150c4a00d473680b6928b240436889449cdb2c0c2794b6b9406261c29049818af201045b549459542000452349019cda39bc4a2898114ca39841a8890114f20d7454b87ed104639ae300834a920339841a8863d10461fb454b83531cc218f441188250c1a1fa45488a17158a092412287c5083600bc02b805105420b8c5618aa314ea2a2444683d500ca39ac0a381a9090625c44f3890116ca39d405e4e6b81b203bc53e81c50cc2059c4898482928b26045328e6106a200045308249048a0a8416b82ef05c628d450d8a310446022c73b8a1f1cd618f420b83531046209451c860d0fd21f145348a670ed222341ea828d128a) (ReplayFast.packedGroup 6 0xfec42950bb8cc2059a85cc75b1a8d42de112810d083223a437c833ea16b12ac269870d09dd42ce2bb904ca1631a540d050af8c12206a856cb1308fd329e6538236a1571bf427750a98b8e13ba853cca113e64142852c40d094541862d19060a1470a6414a84450ef1428637a878ea13f10f414a509d91ee2bf47ee509b8f421eac16d877e9eef00c40d980891eee04aa84cc08911d9425e044806b0169425630184f8a127189c7e4509191aa166c33681f11e31423e03982bf0e8242365b589e121171e5437587909287098c4788942921f079c487508984c620f45058942a093187c824508793262816502883ca0ef41dc11c50858ebe1d045b589e10f1d420e1d08248a1030f5c0b3507f829605240f480fca0fb1004138507b915a0b2472a5079994223da62ec63d18b941de5f28934a0eb194c3d8899ea0e727cc717507183e60e446e9c8cb1ba541be5708236811f023c15680baa027404c4ca506d91c2245c0b3506b98a241a632987b11bb9419e10b8232a0cb0ff42535063937e1af2830c053019d417e3a0878e92630dcc1628930a0bb006c096505b80da1d0475049cd964a305c4e64f379e6e02f282cc7dd20af318c401505587e609a2829c6bf136e32844f9904f0dda41465e38132a09f04cc2e48800a09b12ac7e44c518c423142825c2c5046d412635f8aeb1f91271e1b089c6a0870ff482150478df213ba628c5bf0b8a3142822c61f20823fec2e086be9dd30bc477450438cee214a820c709137226dc6dc89f309d21be4402503f915618842e185c90d7e40f65fa8c22a0772bfc11b5039903a17fc412503796063f2281ac8c91fd61ccc3d05033933227e4401503185e207b4069502f81be4074806502d913620ca815cc2b0ffd3b9e46c8ee6a05307e446986cea04f40740965025926a08c2710c1e71c41408e50a8910a043201c80fcb59047140764cf8908a03718a48064ea98cda32620b2c1651d5220f280cc0430265405e02283771ba9405660b878aa02736e4279501184721b843ca500f87fa0fd43e8445f82a6117a806c0df0265402e38e88a70f15402639b8e3ca00f072c03282bd1bd1326603e8c98974316745d050058d0e2182801c6ad100d400639b878a9fff2c3c05a4ffd8c7a0e640a34ffb89e635f46114ff98caa37764cf8ddc9fef0dd46114bbd83d22ef27fac7371aa53fce44f88069fe303f40a247559096213420287549fdf146c7e34fed966204ba7f5c5a705de23243d34fe98faa20127f3c07303fe23627f2c3ff04e13f8e59280bc9fc3168446787250f413f7e3e280fc9fbb0ae41194fdb841a1d1c7e34fd98ea609c27ebc1b301753f5645187949fa722a43ca4fd1923a34f27e7c9a31286098a7e6c40504e109ce03b83ff04e53f2e45488069f9313cc37784ea9e333c643674fc791ca26827e2c06d0e8e2daa7e1c3f904d127b638b89ec9f83074416180bc93db0dd44f64fbf91ba23da74fc51f13cd38261728c8587f609aa507c40104d5280e1b982c5039e38224fec2c5047127d65c384fe93db2d745ac8c2293cf23844ca49dd970e1cac27f49d98006001c4ebc5211341275657584ea8ff71fec09949d385421e9a4e8c3bf02cd27361648e9e9397232c25349c7843608da4e1c1170341270631b8119029526f63f78882935727744ec493993ba24e2494c9ed12511b4e4fe86d2926f27f449b497792ee26aa4d1c9771345265e4bb8996931b25dc4c648f192ee23c24d7c9bd135d26664de89988a9f26f42a74521937a1482472c9bd11c91bfe4f386fe9323279c4c848e193ce23824d2c9f5134926764fa899c933727d44cd499393ea264a474c9f511d123764fa88dc935b280c6424989941e2622476ca0f11d91bfe4e986fe9357275c37f49a793aa1bfa4d2c9d10dfd1ba64e186e89347273437449a193961ba24cec9c70dd11b4e4e086d28bf326b42fc499b935617e22e5c99d0b9526664d285ca932f269c2e549959346172a4c9c9a10b9516be4cd85ae8a9f265c2a74991932a153a4c7c9930a9d26364cc854e931326442a74521931a148247bc9890a4123c64c78520805b23dc01648e991e200b200bc8e9002d2396472801691bb237400b4fbd85da090a7c9c1f71f253dce0dd8f7297c31f745f049c58c36271261ec10d1879355e4518d569ef304047bc4af5820a2bd2498c037126139f63828e7c983b15ec60e4e458af6391267bc57319ed34ee4548d3a99ff081c67f4d6786da359a19dc40f06752ebe01b8bae97f718a45fd4f498e123d22787c6371e1d3b2e3f48eca9c170d6c7054e1585663852602c1bd18092f560de8bd4961722ac5854b5d85862d725d0c1ef174135361b38d4c976b01445da4411854a10427d6c0571f592ab616f8aac9f1707e47c54fab87063e027b6c2cd1ed93d360fa8f4c9df3166c77c4eb7871e3ada771c3911dc538e61728e38996f027c65b4c3985b230e2639c37b18e52d8e25f8b629393172c37489c913452fee3dc83711f562fec4034fbb887a0a5a7dccbf310793ede30584fa9f6b2c040994d839b0604ca7d9c63b0295395672a86be9f632c0405d4faf988a04ca7d6c63b1e513e862e585211f42268273ace7510053eae3dc80e50b953ea61ce872c92ff25fc2794fa79f4e1e2a624c365189131ee7c3878a930f14843ca8c7b130d3e864fa89889557))) (q (q (ReplayFast.packedGroup 6 0x19640358e54973704545cd528591a64a0e33481f10d9d312e33a8c4aa50306a43634c09870a302293fc5e90ffd49f64698552a4f7073409952798af201b405e527785be415293ac73f1585489e2be9226a4e721f4441843b105d439e1ce90e6a4e31f0c2d9526f837e49b603480b8a4d7073435e52698aae1ea2933c8ab0909251e5bc8946a4cb18ac35e526382a62a0260fcc1f090d49860498b60a4bf224c400429d85ae0a7292ec7b906d6308a92dc43f150549662b684eb0a8e02ea92bc1d702fd49560858da2a4a71fa4457881a99ef1d9467b4b5f81221a145af52518f720d6440351538c8e454a927c5290101492e0e6924aa49b07c433c524b809202ea924c9bb1d29491e33486990d8d48060e888ab2401491634a86370d8d490e2238830a3c7478c18a52418d061af291fc8d3073e209291ec435088220c291dc171010148e645c8b9ea46f22040ab83b3094148d66a1822ea467054c0d15231838a470a917c1d1090d48b626f84f8878f0f1c54e4e4f837e393a915c65f095623da914c89b0f29489e32b86bea44b0e744125223936e23fc0e691db0179488608b91a8994b166c65247a38f5615543d1521f8d06224435e521d9182129290dc655038e468a90cc89b0f66201a90bc89b100d48562e08c22a427100456551dd8eee115c8ee521183f20352066c1db0199483e32d86b6853b115414e520d85ca01dc5e1520b81aa033c1728084a41318dc0a24f8d85e23e328fcc57b23f1481e34e8564a40b36540965203969e2582900c6510d7d47fe2238882a3fb07d431b814a9d571a6c75551fb836a04140c551f9926624d44dd8be30d7e146c3ca4e7b9cf61ad28fbcbc50d7947d608b8c5ca3e722143d051f1914a0dcc0e78e22a3df1a1c0db86b8a3db1a5c36551eb89c615928f4c5630f51479e0e786be986330c449a4f9d836e3e728f2cc9f0259478e6e0813282eb05d40a98a9aa3c3244409651df9376476a8eec2d50539476e289851d0d7d47662a48792a3af2cb411a51d58d0a327e64f89109a072e2468151d3919a19bc36551d18ad61d943c751cf8a26146427951cd8cd646f28e5c40d090247261df8268a38f2b8411a4f1b83f23c6a8e2cafd0465470e1eb8486a38328840e08a26a37f11fc23e888503523c628decb89118a1b3a8ddc8b10f5146e64548804a36f14ec27751ab8c3e184c8d551b58cca165431f86cea367199c5c486c4a363188430a91aaa35f166462051ad86b2201c40287b90fbe46ae55785b1156946a605191a78886069a8d2c2991519468e31088a70d7d46860d481e903e629f453a86550b061afa86dc2af21b5467e1fe83fb0109463e30b81b7231d467625d8073041a005a8cdc7430f5e26b28ccd01f1009465e59589a6a32b27dc40251939a6a305c8085191970e35b2874c67321d1454606d9150a31f0414098518d8ebe085c671518b971625ea8c4c8d3073e129a8c3c713057646161008b06a307002c6ca9018a3030aa43c6517f83f2234c5b6517d80e2036c6c1517b8cb23efa8bcc657113a3a528bbcaf713fd45d6571812aa2e704140965171921a04aa8b7cba50f1d45b610d82349a3b168468e516b8f6e3f1a7b3c69b1ecd45a64478d18973b23045ce516798da08ba8b2cd2d12f633a28b1c6670d91458607881449d1f1c64747914ea0cf1c1c833515f8ebe0f647a8878ea2bb306435e515b822a051a8accca10255455e3d987fca2ab03640954791987e1e428a9c0f302914546082812aa29f1c64279514d8e3233a2740c0410e2a3a028a5c8d50f4d452605e88ff15d23a42867c663219d451e402914598562ec28a1c3f304d54506163803f040e1c4c680429b888a0a6a89fc9851bfd44f63a683fb04dd3c1e0198905126a3c1a89dc1f7029944e62238122a26f0efc137513591fe44ce57e9131846e1b6c117512f85da1292896c7b7135944ae222829ca17b19c485e512983ee449e3329106a24b03c46d85123987e1e3a890c6e310050a6e3b9829a997b32f46fe511f821204c288ecb270d71446e69a8db9047200542775119807e3d8466d5117857208e265fcae91b7226dc4fb8cbea22b1dcc3d35113964e318c65f4951914e1af249cc0bd1bce24142f88c9e876337dc74a42fb88860a52128c31108fe0ec420d841f05f6094449c8950a22301e43398536a21f1f0c429510d81ee178278fc0d91e3d2c4e5898e22a217100c42951098436338a70bce170f25441e2cd8d1ca20b07fc680cd010179440e7b08de8a20319cc07885e09b630fe46d850ff95d61ad287ec7c321f7101442950f98e962c627acc1cb06ee18c47ac8133202e24340078fe29843308424350f78c8607ac87ac0f1029943ce0318b4aa1e30f543a28fcea1df0f8c1fe882ea1db03848764ff5841e3fd2876c371026543ae25f84fea1d30fd40bf4aed95da1ada873c8230ba22072872c7b117f93ace7598792a1c723fc05b50e18c4e038c0e590df965e424a86ec8cf1049436e38382170ebe08dc86ccba517632ec43c64f1b85e23c6a86bcb251e0943563f784571105434e34990d1917a1b32867c73d1136261a866c605103542ee1eb90baa19703bc7fe50c98b3619ac4648f18a06f40dc05e50c789e643166be8806a18718a41bc8132a183193c39e8b6aa17f038c3139019121a34d46dc84b30c4e1c348558236a17b) (ReplayFast.packedGroup 6 0x15c433e8615115640f435e4f4b81c20da401e81cb1e954f6e07393db2785503698c940b80024f82575c6bd15d63612a04c0e106d2370c7995407858600fc1b381d1041e0f443de848712e225bc59289571f82002c18b540583c61a9aa01c3cd04c52d0e1078367058a1c4c3ca8d5313c600245a15401881a0d1a9ffc36b11563d229fec82b080d4fee4548f48a7f3241c09753f7825e17dc6d653f58e2e200a599c617020a2ccc8b953f393ee36e427753f18c3606ac082936b0255471e021836d0406086c8e393e4a40704ac486891111c22c9c28685150d6d3836152822104c6480c19f4ccf9c1a121a5abc2a5083e120c6678b56a7df187425784cf008a1c242778ae31e65459e1b383cd056e459a700c7b7135a24244f88e01025d4fb61b787b727d726b49f4c61912fa27c427785f310054f9e1b38d14a7cb03841ab810b025d4f8e46787a8a7c32b743688aaea7bf2b8480c53dd994240629edc8e512b548260fa9208a7b30b142bb93d104714f5e27686f50f254f5644c81bd09094f4e17492daa7a32cb427653cf8eba0b144568792a7931c3426580470ad222ac3158e511b722cac4fb893327914d462b793509e87010c31685691e8640629e6c5691ca14f2e48689111a6a318c9e4c80526231bb498853c78ad61c7c72853c58c26394293fc7b70e2e0dbc93f8df8a7870f3c9e0c0e7062d4efe8db84f2a77b01142b49062a777132c382856b1ca14ee65fa86bca76f0f444528480a76b12d46c14e49904a206c1c387f695eb463c4888b27036e1a0430b8e4915e94ece15181fd045d4ec62c48efea75f00c40e68617223d4eb621e8f00a757185c0e68109006204c47bc89110a3a2c9c7ce53a989ae19f45a253a78bca2dc29d2c07702fd4e8e1e888a3090d2dde2808b7709fd4e8632c806b1ffe3a529cfc05325e94e7699e847ca713233c9c452338d4248ca9cdc67d0ae231fa9ccc41705622f029cbc41b11322f029cac1d10c2a22ac5b053938ed634b29c8c8910d0621829c7c385068d4e3631b8eeca7170ab40268236a71337640ef93878c9a1b329c2c0952707087c476538184320d6c19f4e3f8fbe38fa9bfc1d116c14df66dc85f8a6f735f440153798a66034a9bbc6eb13214dd63b992e2a0971c1c82553738fc219fc5a2516589a245928f4d1e901a94dc646a82f123d23272654c8d505e232a4658536f8fae224c59b4d6b882e35ac096536d91da241a9b5c90d120e36e45a2853d09e13f5e0448fd6a6d31a6c0d1434d8fde11641a65367840208e29b2c39d117612929b1c1ed1e394d865ac8e2ea6bf224c402535d83b60682726c8a91c994d6e30e911e9f6300c430b85711f62447a9acc5890ab613e29abc351068d4d5622b8346a6a71a044d74b358fbe044c1af8b351bf94d4645687651c2a4d3e4c489dea69b25bc23e534b93d21e4a9a4c8fb01754d1e4bb802ca68b025c345932ea687015427e53418062368a4d4c9a90a1e31fa99fc7ff0bd2201a99ec9711a6a44c22d5cdf9040a407a2d4c5ab0a0e16a299dc1dd02954ce621c81a6a05740ac3ca5337919a19bc36453358d224c3a7cbc65900d63e5c35d53339ffe1ada998c39f03ee19340a3532f91e617e2936c2c124d94cb620b822105194cae1e0847c98ef376463b53299a6e2012993c71509e54c9610b870d046d3a765928c171d392f56162835b17a92b4e1578ad2a5e30514978814aa6470bc4975532183ea331c9775319a6322b7298fc39f028d4c762ba89b312f61ad428a84eaa637134c27853198da229527f4c88f1fd14c5e10a82af046d4c5634e8771116e4b8a989c0f9064d4c4637d823490831fa4971887d103e10ec420882ea61f23542c786cca4431a7c0ee9220a61b15b402684f08097012c31884f0a09708748254ed188aa3b42781cd95186a3c0a985c71326131cec3c7530789aa1d744c44e139c261e4a982c70f0fae2cda981c03d1b4504460dd811117714c062c2803509e14bfe454835f100936de4498377083e36da97ec761111e1e4a97dc8970ec2384c6c65173836e45ca97cc8b725ef1dcc73b4f9f8f261e542a487351f3e1ad25f5cbeb25cd4bd6283858d17bd4bce0a292f1872203f2977c6910c6e1b32976c651096e2daa975ce050f4d43be0f690ef09454ba63488b8903de164436652e786ee3f2a926c6cd249a1b12972c3650fbe2cd46ff52e38fd2220a970c6eb0de24b7e474898ea5bb229c2e485c3100e2fd48d152db83de01dc06952d989f608fc27c52d78f62227c4cf8bfd13e24b563768800a5a715f40338fc0a5a3185471752cf88ae1fbc1a752cd870a4b2e21f8346a5931a5434c85b30cca1422963c727116e1fa4738c3a11ce14b1616e92c38eea0a62960c1310b7a04a295fc68b23f54af608080311709375e00d8dd6a577107c3b4828ca573072c09485bd1b454ade26d92b5821223b2959c0010202041c5148a3d25431fbc95052b19a5a27bc40152af85d60bb402d92ad8e5a0922955c38b25531fac1a452a785aa4a9604e8294a547233c5b652a188b2046c1a7529f870e1fb421f8348a53b1c945c1529b8fda0e041a55299888a220a94bc5c702654a5607781d3028d30764508c1ca52717742d9525787ea495a948c5f702614a3e2e28806a467074c919528d8b761ffa933c1d124cd4a2e2238a80a5130fcc17384a6a50f)) (q (ReplayFast.packedGroup 6 0x22b474a54db9bd2004468054d98406505aa6bc8c5104953566af8e8ea9a71d0c3de89aca9a32dac4da8e94928708341e98942a99f17dc6fe54cd8c2e36544dd94c2a997185c0e7870f2226244409894c30bee53264db89f31bf9531e38684cf0c36010c085821b1c6a08d2a62c705008e0b1410d835b09da2cb469850b9912e42e2a61c1cf0d7a17c409854c1858a34c437b8bb0a97f15d47a454bd8aee4feaa5dc9f7043634d46984e3985ca38e2a5cc4fb0c061b1a993c62509624c9aa5bc04f06da12c410287191af252baa5ad037296716fc72a54b18b323162a57c04f229d52b61008230a957231c3e190bc9ebb22847ae54a9971219942f054a7873e234c78754a585ce3dae3a7826c9b87370c0994e399ed638e2573c3fb15cd52761e4949ca94701348a74b098cd62c22a50c7af267d527e4428486a93b1ef418b4a038c46280aa4dc8b91dd552662ca8bdaa463227c9184bcf91862f3aa4bc2dd25f13ffe7ff86bca92b199c8de498b8e7a228c4c5549394b21b4455b549181c640644848af900860f4c0ff81670b7e360aa47c8ad05921af4a46c54b0175489646392249bb70a946ed548b895a1d0c6f14bdb8c7e2f6aa44c39d0489520638c8d791b093e7e2b78f9e9c0318747004e0d882e38328d0c61f2341472e14791caa8f71c34a3d54698c2a51a2a20c71d288150d601f9434a7e313249f853ed8e2a4fb29ecc71f27b1504e1649412a60b223c98241118d020442740c4b51d01413e314904ea06b169c81a50178c62405a808c713202141463149050925f01044974ffb8c563fea7c9c5b11f2516ae1b785aaa04f1ee4813543d839a50f2757c2051d5d5076022941ca7930dd49e453a1838e4e829b5c4c926d53d5e01e8f569f6307347d853cb8e164f2aa03c8a5280d3e5e2be8f969d3b15fc74e52e189b24b8296ec62125b9210645d88409e0700c47815345821e4d12972c61d25c94af60d992bca50f071c94352238afa488a5afc57116bd45a63819168a31b1c1c8c651938e26464a85bcc3b216d41ee0e8907aa22718548894cbf8c2a32fa834c89d20d1416e160905a9eb300f47ac511b808e446a85fc04f217d401e01e90069fb701cc7ed4f61808e3d824ecc00913b138d60038e34a18f189486354758c0a51d2985c2bb261550de0229436a2cf07f48b34b338d022cca63cc8ab18f14dc62c79370a75715f49d553cf8ade4f3a8f4c59323d1453601d914c9eef04047bb49cd8b0e273285ac03b21693de60188f789bdb15b46f64d678406359a19dc353067534e61b18d38975f0d845d7545b8af65202a2cc72728b14f5621093d4a70b04349c24fd780623f5a6d6c36f1b5945ce30b91729fd31c0c7f44ed1813a3b42969c03f25a544960f491249f3b185c7ce50bd8ea242f2833c2af20cd41d63109074a8a318fca2d53638e525142630c1f718c10d3608d834ca66f01e49b152c583e24cda94ec0a1258949162c5929c97370e145cd520d83da483291fc1df24891936326923e819b014406651d383e2474a89ec2e722792e760f28b9c85370b6c14d4f6783ca3d9a894c643225146260fb9188a0e30bc4838506183ea4182a43c50715552ef60778bbc976b19345da53198b624c62966c1152599521655885ad156d520e2838aa995521b4455350c78e2a12c43da90c6a9031cf432b8b6aa8ff1f5437f547d8c4a201c6be8e7ea8f7132c10d8e30a8f32cb411b54778c2e26bc6ca86ab026151d62d885fb1046206c1c987d0a8e71f94a38c42f067d51be1b982ab22614c2e389820126162e94119546d86e60704094546b843a00dc66f51bb8ee246eaa34c8ab090a25cc4b78975137627cc88988050a1e17bc35c52d5a5aa201aa33c6d50dba308aa32d01d026542263dd82010e8a4222a31c1c3162d518638b87b510053f7610086d91fb9237e31781cd244e0d9446f89b6a8bf02f45a589050db22f92a2ec0671e95368608c8da0a14f1afc85389b6a44f2274913545b8cce168458454598742230c3e1882492db120c4b8896d164a33e479b94578a1e20f2a2ac8910fb22002a29c6212401192e32586c4a40315f4900502781ca0dc48135451945a1b44517544f8e5229243688a4aa89b1414555543d8b0e50f2a25c2c704712c860488b209d1701047455449808215cc3ae870509961e4c6a389e9001e30d45b254478e2213b29ebc90517c623fc574870527ad51160e886baa887201c3ff86111de9510693f803f06de0b1c8c989f6a63f18f498f543f97d22ddaa1ec8a720c550ee164803d0b0a1c6c7ac4fa385ce3e8aa1cc2a116c950de070862d026550d610182c3169550ce4a6828ca863024c4c44eaf8f6e3abaa10d421121950be1b6813296032c04a08542d80ce30d4472850d017950ae3f683870695356e57f80b690b720146ad885aa85318dc99a4f0d919e3c32a13c61d21d950965b98d08961f2c3c6845423890e25c44b78b2512ae0c5c002800b16c9508669a8b5ca77b18b49de541f80c63402831c62f20c53e8e3a78fa292a318544a84b5184c62d4405b541d896a083c070861b11b225f46c2541b828a051c1cd805c9eaf03841b481cb1ead50661b481cb1e65505e1b39415845e1bc411c54038412500a49cc6171271504e1018367007e1c1c70b541180ca0af45b2540f96ca2c047994c7983a219f463c503d83a2) (q (ReplayFast.packedGroup 6 0xbc0de8b13282d4ef62d8949302c2064456785b106a22aac27294f529c2442c1d393f105e64d0a1d3d4e1221607fc15b8351073253c4a7184bf0b2e191c27c84fb0e0200bc029823929da24cc0328571186a3f02179c3a705e61d14530510b950a1b445434acf8b62524c56785b115561394a7a887529be4fc488588a526872b0c3688aca959f16c45679492a30725bc6ed4acf872e0e542d88aab09ca53d49f8910b11562294567510ba9c2073c1a889d529c61ca488584bf0b2e13f411d87aaa217073c4ea94e30e52149c29684fd1e9640f601794ed057a01942b8893893ab185c33e84c90ad24ef402286bd002627527a5c7292685388e037865b01b6377c6f94d998fb6227c7a48709021614f459b491393ee34d471e8009047121de03781c9199d0fc6452806f0392196c71189131f210e9e0ff82b723e2010c1d3897085e707fc15b88a5039e185c8f88ccf230625ca0b0c5b108ce05840c8874b0ce20bcc2cd94fd221621d47898d99075a0e8c3e1910f2366525442583f103b220c408f87eb10ee0d3a6ccd4e11e264fc407085b129260d445558cff29c6366430d83190da2083c25a8a8b1e9629da18cca89063229d2789cbcb1e2536662cd8c5505de07bc03c824101ad33fe2cd85b1097e2fbc6cc42f399fe0bcca7a4cff8b62524a179c1910e9619c4555816106a20bcca7e910b0b6221d4a7095030da2083c5458a87056e33fc9f880f129e6538c25f8597276a191c88887ad0f8635b453b8ac90e0240f2a79c4c90ad2184ca795503a9c229845448a8504120adca808a750b3e444425484bf29c615a4309870d008e35e47e45501856e082401f81d128222bfca0b4d439a86505a179d4f503221d2c338816129fa442c2d88351155621d4a4994e129be4fc417994ff95121b4454554dfa9c216c4a49835115560e241d0887329c613242b48613032a1b445648a9911561c546ff8d7d278921ce39494de85e7073c070887318aa0bcca76510b8f92442aa7eca7d0da229fa7a5c0651e9553ee592941099ff073c070861700864064a04890d0dae35ea203cae31b090c662b6900685e70af403285711ead05862d8846706a22aac0ad816105e614243a5867129261394a7094f5039219f418c8cff00fe538c26494f10ad2184c3e1838d0c92443c425840710561fdc40d8701278a36e44dc86bd113253e656286d1159901fe25f85970a6e01fc32394f780a613ea67fd4e10ce21d2c0ad846706a24fc41d680f70f8633fa18cd4f50ce21d2c1a887c910a60c6467f93f107324ed4a7894e2a9eb2aec3688ab8a9e316c4a4984c90ad2184ca7886d115162a1c10682b729e7011ca4054f194c22a245428a65279307fc9e453b5897e191c2f04cff8b62524c0e080db29de1b445458a871576083415b804319fe2a940378617276933fe36884bf0b2e178429b8b8700c22b2467f8b0aa9df29845448a85056e07fca744a7392ae3532179c1610b620d4455585090e960bcca4994e127e20e541d0887514e63154a6f94e3032a1b445458a7715762b2403781c5057a15c43098e80a9bf12fc2cb805718b129ce380872929c613240ca86d115762b240e485690c2622ac65f8e50832b298455c819514c921d654886d115250bce338874b02b616c41a881c12926538406d887318aa01fc17985671c3a538c264861b008a3ccc4868db91b0a2a248038a7490e71c0439494e30992186c0228f33121a36e427884ef0ad212d455c42f38f560a8429b84a9097e538c264861b008a3ccc4868b251b7213ac92c856914e506562b493fe82c316c4555866729be05843e4885310960fac18c8831032a06442cd8b6329265384a7184c905e64fc41cc8bcb0e661b1443987a085e72d8c2cd8667109616c42338351024a070406d861b008a3ccc4868db929de1ccc43a87a10f561dcc17954ef971246cca54886f0952206c38084ee90eb0eac81a887310da21d4365834f03c6047aa75c04301b63b9aa74c1c10086036c799890d074f34d4a0a41958cce537c0b087c91096214c1f58831063216c4233835115560e541be81910b362d8ca4993f129c2538c0e0861b09920114a748b1718aa3fac48689070e0221cc6dc8b8b09de1b2c72884b503c614f42a08a971c3e2a020c8caab0a0a2aa20b0c19102c2537c284859b0cce056c2d8846700fe3be49f885db0b9e214c4258b090d8a101c0ef83a68323058455594df0a12166c0ad85b108ce0d4409281c129d60eb41d187c3292a46cc0fd8191032a01fc07b94931df22d8ca70834f0952538c06d880f0c36011479987ab121a0a845928db924b253b653a86d114ed53ae0e0816129be1424233835129d304942cd866702b616c4555949300fe538477c84a90b9e12fc58486c529c607ec34d861b0992011458b890d1b7213bc38087a10f560b5c3bf41619556537c284859b0cce056c233936902c2539e9f894e583ea2f2c36753f194f21b4453d416188ce04940b083aca6d3199c2d887c3221e52548d9884b080e078c1d3c82b0d4d05860e081250b62119c1a88c550e021c9c3949493074e538406d94e30c3613240228b17121a24244888db915f2318c277800f096a05845308a65029e1f6c40293f126d6224c54080ff158a078c22c9368a9c72a8c3688aa4a9c328643688a16a81f00f4a0754df955614143a58aa8a9bb) (ReplayFast.packedGroup 6 0x12cc2b494371b8624343e08db91f922982a8bc1610b655456a4885b90b6e41b2a86cb6511fa23fc46c8ca10b7204ca788c06f1b05192e0d48f10863354040b083190322166c1a88aab2a1a4f8432585b32216538415b81ff29be5454a76803f16ba24cc61a9411035207140dc90c912b65444a87ca7d2a1e2a02a8ad4df03fe0adc1a881f51f6a43244ad951114c22b1467888930faa0dfc3ff887513e22de4a89c0ed062d54460ff86d1097a2b2ca88874500063452678d4df14c22a5c562821b0fba224c6788d30aa231b447e787451595256e3d887b51585192e0b093e12a1a064418c835115560e542d9887529c203b410487b9062e256c4ae8c632a2253b415e80650c96538c259804111c9192e31b859b0e52015ca1f85030c0614ac3258f4f110a06a4a1155118b3601440fa82ef276a091c06b94e30e0214cc3128f19110a201aa87c66d247d54360c8831906a24f849f88629074e538488580e3056e07fc02185b32a0a537c11c89331b2a40640e081b52a17541ca84c6d114fe3b54541550794fa3b5454054df8e2e537a1d3c6291556538407185b32a0a4ed41d394eca76b0bbc9da550581c618a455594e309c212cc02293eb12fa36e448689f7026604bc0d481b501fe4324a8286d1041a1ed438a8acb0e8a26b2a82ca6115022b0c3848695113e1ec4a2153eba45e29848dbc715236e4c9a917c4cb0e1213ba1d3c2bd074d3ed631b85a703ea434a647cc8f08fd3a2636a8262874f019401e81cb1f6a2d9218cc3510a124fac9f0950106a25384a7a8621115648bc885831910ea03b43dc891d1a9a0e9c5304319a45e442c0ff82b7115618841a8837f26c2298454c84bd0f6a1c5c18c8ff7159a27dc4f98e3d12de1cd43a2847f16162b2c2078a7f080622c454e86771d114d86368870b152e086c3ee93611a6148be455862106a20e541c4887501da08243dc891d062e298454c895b12ba255c25e899918c625bc3298c2328aa2b2c3808715159a1d2ca7188b10b2e31543d594ed054248ba9f5d3e127e24faca80ca650da22b229f5d3eb232b538488582b703fe53d445591951226537e3858a60a7d72aaca7094df27d622aca7a54df81c618a4a7a8b5b232a53b453082ef276a44fca7153eb85420af4a7a94ed276a538c2b48045227e4ef68638a60a76b1ca48ccc055048d465610688ab0c42038c0e7848712e625bc6ca89f30266519c0018cce923b03b410487b9123a4b5289fc1cf01c612cc2b48709202d2d6e2b8900692ab010c30e91989227073c0218b5a82c316c4a7f816129250e9e4aa8df88633106c3ec847f167237f20b0c161110a0d442848913074e233c464910b29c20adc0ff8b130da22b2c18c8ac89627538445e88cf110a2aac5308ac1158a13543ed870b0d122c4ca71861922364652589caab117a2b143b388cf15821c2c2cd88850b6212fc5f78bdb1ada00bc3cb879f19c608e410b892b151a2bdc409c2970813103443043a782c21424489888506a22aac1d388c311621d2c33894f52216538415b81ff29e2538c25f85970a6e204c3688ac9159a185438b87d7081237f2409d4e114c22b0430a87db0e162014204c9f713e634d44b78b5d161653b41f8c07929f90e9ea7a934329c205842848913221607fc15b85b109ca0d4455582f327e20e9c43a83f129fa19cc20480f129e6538c9da88130f99244e4428aab1226233c4648cff29c64d0c26494e106a22b3c43a8209207a4fc41c48b130da212d43a287bd15922a6430c8715227d2c4ea708a6115822a5c384861916262f34009800527e540f6a70820901c2011481e86d1096a1d1456487151c0140f6a7080e10c3629845898ac0922722141a894f529c220549f8839529be21d240ac5b109ca2aac0e789d529c612fc2cb87291e9640f462c43198e8a1ebc38b8913267d05862d89493032253fc40a816106a20c649a1910b155653fca7081ff056e19942cd93bd17963c4ca7286cf29fa53b40d4806f007e504447e88ff169e2bf41318239045e1d143788a60a77b442c55594ff29c207fc15b859b27e2010c98686d10e8a4ef4a7184c90e3212d430d88daa77b442ca7081ff056e166c2d884bf236a2fbc6cc81a91ada53f4392806f1592227c667530da9c2442c9f88043155653fc0ff82b714c253bc26a94fd1b32538c30d870d047224cc4968b2b169e4c3427794ed0952003c888873504c536662d884bf236a2f6c0f7805886332aac0c894ff102a058467f94e326865384332859b29fe2b3c43a820906324fc45e583a11e26539436787cd29fa53b40d4813b00de039c15e80410ada17842548b4a863353845678875041219942cd835101c2011418c86d10e8a12d43de9409062e06a44ac86cf1c7a2e2464bc71515910c6630d804501c21324332859b06a2298418c8b1314ca2e241c592a30d8a2a5c0f1867b0fce38dc5404b138fb6227c3d98709123a2012567d4e106a20e541cb837d27e2011456786d10e8a12d41068ac90f5e1c549f54acf8c3613245308ac11b322a5a40ac5b129264ef40b08191159e53d49a1819129c221d488581fd056e05842d8835115560bcc1f893f129fa19cc078840929e6538c25f85970c8e4ed46b688150f9910260788673114a538443a910b03fa0adc2338aab14c2540ca8085350a4e53b40f3817702fe10240a98c971502))))) (q (q (q (ReplayFast.packedGroup 6 0x46549f888a906a20e541c495350da221d4a8f8fd1142d54d6a708a6110ea54be39d820d1bd54656a9988a9057e0d443148319142e038c530952f1ae2442c8ca94e303fe010c80393cb2a0e06d480c43198c5222a415f873b0f6a0c6456c552f8c5222a415f83510da21d7450b952f1ae22474a7a94e310ea0df4a8f87dd100a27cc4b7847f090e10640e09506aa6716c49f0553198562b62a97c1cf2a5b15bc610552baa5254043878a60aa531c0ca804d5191521ed43878d5115b1549e0e786230ade121c4b9896f1376255c8f385c1062d54963ae84b30ad6132c0238d469fa303b410487b91fa1548e2b584b5008e35e474854a98ad61324022861b1ca22b8c9f254918ad64feaa36c7db279e30ac96853698216011430d936b27c9094612885b29bd712f407687c11bd5401e0ff806f038253ac2dc94909ae31d74313856b008a132c6a24a758ae601940e5803d200e16e45a54251a92629d4555816106a22afca7082bf04a253b4032936927e20e841c6910b2a3e07fc01f8acf14c21cec3898d70959f1c1c5675369a9c201942b982bf007a072c7ab940f10ea036400880db0f8e0c9c5a994fd0e7e100c9a1425182c22afc15f94e114ea2aac28483512a3a09441d0838d2216547c0ff8acf14c21cec6708adb110a22b4a7a92758cca1674a724ce183fe278c4f08afd169e08e40018262959f1d7426a821b0fce0cee670823084a3142453a8161157e547415f94e108ce0d449f88251110a22b445194f517123254a7e80db268609741cb83812216547c0ff8043021608e4570946c84bb2e2464a80f7171232542ce87c326d214b4a5442519556142453a8161157e547415f94e106a20cec368873b041a353c56d81a90382073c0da89e313c2305ca7e94f515062bf44ab8b4f12e22e242ce8c9519ea098c12e9495102e2b34001800b15964644128823929c621d4567910a86772aac2848a7502c22afca8e82bf29c20d44530875d0676442ca7781ff008653f4489823929ea24d45c48c9517c6231493a878c86772aac53084d50eba547415f94e106a20e5c1c588752a3e0824070810b0fce0cec54d95230ad6548425f94e2aa4729846108ced036a08845408a8d089e4a9aa90caab0ace15ac2b794e329ea01545ed551d8e024644a8bd4e32a2b1c14a7bc71114c1464625f859923213d4630d94809a9f0afc60f8ada94eb524c555850902c20d44a8094e1157e0afc4548a7527e2353ca768065219a298439d820d0e1e3d4456d50cd8ae622a43ed8d3b1e9229f43d694e3182e12fc5f489712202121c0e294fc9a9f2afc2728aab2a0243343688d4f0c221864a7194b1897e1664a7b50cd9556540455f88a9057e0d445308703219a1cbc88581ff246a527c11c8ba514f9527e55585670ad64e26a7184bf00a6316291ac02f008e538c25f94b0a19b298445483510712014454b90cd08fe103420c841715024a9c54650cd8e061f6c4548aab12e225bc60b89f314fa4b442b3856b29ea538c561c4bf17b529d645482bf06a218746a786d10fb61c0c5618a75100a15cc744c9f7182e29f26a7c8a9057e0d44530873b041a1c3c56d89e313c22bf44f98b4f267e37fc13187b71532000c43a837d04722a1a561c61d11520afc3ed8703100a27dc4f98db9182e25bc9dd8a7d15b6121ca7185670e6a070425f911129f92afe56386d1157d29f63ae87030f250c6661592e682c353fc0b0835115560c6428490cd07420e641c685b327c2442c43a94e1056e07fca8f894729da019401f951511fa24b45b2941703a206e4a7a93891505251e9f080ed03fe0adc31e8aab1a9e06a45618a7d0b3e0adc9f0863d1556014c3928c5916ee14bc30480d7019e0b7404389470da21f045478d4d042648d2561c59f27c203b40ff82b7155600bc001804729c61c9462c8b770a5e182406b80cf05ba021c4a386d10f822a3c6a6821312b234d449f8e891a61251e15b8a61151a2b0c3b58d4d128e4cb26a7d3e101da07fc15b863d1556545c705949f14fb538c6a784b301da07fc15b8a610e1a5474773856900de53d453e88cf1741527e2cf82b727c218f4029872518b22ddc29686092a421b443e08a8f1a9a0b744ab87ab12de527aa8bc59f27c203b415b802f008e538c3928c5916ee14b430495210da21f046a6895712de121c6ed88852a2e2a3aa90c2b7158635344ab896f090e376c442951715192b0e3d687bf1036230c561551f95321b4454b4d4f8f821c646a7551da82e1c34265947b126616e459584eca7131a549c4551785ba1eaaa8ac0ed03fe2de446c85c51a994336284831902c20d445559517219a4f849f8951529da442ca70950d857a019401e81cb03fe038ca86551586a20e5ca76887529c20af4032803d039603b41048b6511fa2de446c85c5062d460e4ab9182a19b0d4455593e127e2433414088cf1742442ca7081ff0086038ca7e806f03825452a8dc5b90b6e41b6037906caa33038c02181ff056e40644868d35047208bc3788a7f00de5242140c59f221653d4a7082b703fe010c0e7862301c604cc4868ca11a6a24fc4b78239045e47c4243847d0e021bc4565888514c21d2c3d586d505ba09741408a8ea19b4f842cf8351072e1c9ca8c88cf0c6a3154298874b0d8a1f44866551985de4fc49da824710ea53d4a7094e3005e03b410481cf0c46) (ReplayFast.packedGroup 6 0x43340cd831122162afc16294e12a3a0d4464993f107320e3443a951f04062b3c5308eb9110a22b4a7a81f516d93ae610182c5090e25c44b78d35182e255c11c8b55000a1b7418b4c938a120584866819b0622442c55f82c529c254742338351024a324c243847d110a22b4451840d29ea4d0c3328b6d0b3a46cc3e18751221e212c0f18401023e1a9c1d1886f069d324e021897112e634d46ca823900223cca198c67119250c460b0850900f6066c86683511556540455f872f2216538491a833106224fc4a4f8eb929ea16749c493fb858a4fec46d8a609d7306a438e88a9058a51b430a81c914c216aca7e88750ce603c46ccc3ff02fd0c4623381250382073c1d694fd29ea03d418843318e3a22a41629537090e29844b8875d292251b460b8c2129c653d45aa8567097e1994648431187fe3ac20cdc5b31556058428490cd2a82066c3a78351221653b4a7082c3007e552475c88851b324fc41cc838d10ea547c101954b29ea3c4ca7e8f2101ce23f447f8b2516f22bf44b88311045e0cc423e554b8406221401f82c30ae222949a18671221e1014a7e80631e42039c68088ff16962bf436c941714c136664428aab2a92442c16194e10e9e119c1a881252a9653d4332859b17121b3c362940f29fa01f46cc8ca503b209c4a7185db0d4e0ffc264856d0c360e8c88c87eb0e02206aa07c06301b6503aaa5c8850ae222949a18671221e101420094fd10ea018c7ab5549839607440e293f129ea53f4aa3c8cf1e253ae601f82c3090e25c44b78b251a6a255c7908b6529fa0184006800b04e208e4117840507fe0fb4378934310ea2a74a4e8a60833716cc1a895011d724fc488594ed29c2537c161803f0336551444288ab29ea3c4ca7e8f2111fe2bf45ae82370406081c43a8a6106fe086ca8f419b88ce06a40e881c529ea53f4332859b179601f478980f102fe05dc36388bd07fe0fb40ac819b0fe20e940ce834eaa8b00fc161848712e2550e5928d3516ca00345ae4eb9aa021d3c2338351024a0eb488594ed29c20b0c75c88851156227ca7a93430cca1f242008852aa8314240b0953f8e9e0ba47e850cda19a524aa9ec71109e5433686685b2aa6f22a4387848712e225bc60b89f315b21b7499f55358dce0c5a866d5350a1205841a88aab157e5384a9094ed0ae60b248669501072e0e8443a93f101c23d5c0e5803d00c63ccca7e8ca10ce625bc9d184872686221487ec75121f94336164857329c20d444548eb927e20e541c490cd10ea547c53087df0e1e083c3db902b28461cd439b81c5268653f403e8fcc9d73072c01e861d090e25c44b98b251b2a3ae45b25521957e0d4403d82e104da1d44293852d2686228ca9093f107420144a8082472a6e1cb2a90d4e106a22aaca909501072e0e2ca8e88752a3e52a4a71872b23215486451952129c22aac30e953729c613249fd80450e36298427887af218954dea908aab00aa091c5ed80d101ae1c04a7a8087035219f44a889b7136627cc983933f0f5e2982a9ac50902c20654a4953e9932e257240cc4b3245d0656a9385b30e9e0b8ca76826d00c214a4297853300fa53f40ca83a10e4e091c3d5805b103235b20cad4e106a254040ca953527e221cc1ca94e310ea1c5425a8041041e1edc07388d927d154d60e294e11556187401e8b17121a24446dc8b2718f253d467f94e3099215b46c24195955654040e294e106a2298426a953527e221cc1ca94e310ea1864384856d008206547a48b671796221404886cf03be2a02a9acaab09aa0714a70861d007a2c5c48689111b722c9c63c94f519fe538ca97c7090ada012aa93c74f05c63f4603d826c98f315c463c4f2180c607145b248db8e2e081c2648619096a011c46d4a7583822c5a128c1cb22310586a7f816106a22aac1288abf057e14247e895371e4254cc88594e114ea4fc41cc838d10ea547c076952f14c2086c6988933125a24d469a8b2b16f22f8c4b88d4d279e16ec3df94f527764d0c551866b0b2a48fc8df8419150129d6a7081ff057e038c8038a7529fa53b4a938885115a2e84a7a552783fe0afc02182391a6a25c449a8be312262d5424394f50e7e06a4336859d237a4d0a539c7c104021cec15f88ad0ade2d546a989e30b8e29ca790d537057e0d44555839707420e2ca9993f110ea547ca7080ed041229d4a76952729ea18d42ce952f14c254d444288a3112e4d0c7908ac4aa6b167431a94e10b622aac3688d7115461cac02a824718b22ddc16a852b0c062a343628221117254d43f18ac4aa4f22b4a935537aa76442c1d0953727e154ee383871314c154de5559533057e0d441cb838b10ea547ca7080ed041229d4a769537110a22b4451889729ea4d0c31a859d2a7319ac362869329f154de55594e12a6603b4380952729ea18d4a9b8a610e221b5ca71831700aa255c123896f05aa11fc20b8a8eaa6f1c0436887050dda1bc4a9a8aa294eb0afc53a55358b2a16c402a824718b22ddc16a852b0c062a34363841703c62efc0818a80a32b25ac2434fd1957e0afc1a8952b2a0222a4a99919527e23f44a9a8a610e761ed456c89e313e6201c2dc8d51041a5382a9ac8a9057e0d44368910b142e07fca9a8a9706fe21d407687b91a9a25644ae8d3518c634c437d87feaa6b1d743ee821b046224ac49a8d2d17c614ec53e4fd1aa66)) (q (ReplayFast.packedGroup 6 0x1d3ca7083130b624f84756910b040e00fc368863508ce3f8439287ab05a21dfc547869321a6382c362951f0cda0e341c0906a9d5b12f4368863506a20e5c1d0895310ea4fc455f80ed0f82083c01e857305922d2c6e1942300c6189c442889729fa538c566866d0667165462d4313955605840cd850908c204dca7683ef29ea16c49f094e106a22984189910b058600fc75694e30b2a0ccc55f87070ae6527c188c8851146225c9a1866b06213ab601f83510ada12cc38690bf0996446427693f10b7616f44be839916f221d410183168667233c2cd874f0c6a53842d883511fc21c943d582d10efe21543f48311103614cc335827106361f42189c351072e0e841c5887527e2547c076803d12a62afc2b982c906262c946dc8f211a122d94048800f2a0e424ca714313921a25644b88129026611f419985bb0625254e3a782e30e4e166c46787aa87df16c49f094e106a20fbc885803f1d5a1b4425e8ee5157e1d3c4a991ad29c623fc57495369dcb5384389952c92a718e4a708ead040e1b4401f82c30e9e1c948d688ff164a2bf44a98ee4a35b00fc16185711f823424030809304da0b445474ee58b624f844ac8971090e229444c9343159a494c3e2951310e93ab616185710b624f84a708a61195625c475694e30e1a187c26591189d5b121c4568abf0e9e1c942cb8eac995700fc1618b251a6a32ac7e086f11dc93ab6243847d110a22643d58ac505a22a3420e84171bab2a04950951e995700fc1618b251a6a3f04006822e87df15c41a88397074221d49f880ed007a188c099890d12222c94593948f157e1d3c17187272a9e14a46558b22826f1184284819b0b6205841a88aab2a02554409b910b29be53b4a7a94e127c20b0caa2803f110a22a444f8893157e4d0c2cd866b06221b441038acd04721a4c49986c51b2a18dc90a93f0862316c49f08a61158a1a4c36286370c664fc485f94e2809b15b40268b251a6a36e4188413795561184a80835129da53846ea819b0b622aac0b0850908c255449f094e129ea53b4a80874f05c6553c2cd826b0a6601f4a7e80e9235a221444f87ab0f4e3c649a187010e5210041f784e129c61f3c2b684b3202e212c9f8883110da04dc75651ad833616c49f0850929c20584aa7807d29fa03a4299806105c61d3c23094ed06a22aacaa987010e52538c2b680410966189480b90c727d64fc46dc8395071227dc43a91ad2a3d554e2cd85b127c2091c3d287ab005e232445e93430efe198485d8d41122a103465082952036029c91f93f0aaa354041a888ab2aa2442ca6f94ed2a8a5382aa8c5b12a0222ac1a894ed29c24f843108b232a9e375655f8dd5171a2982aa7c74f05c609b2591c06100fa53f4074865502ce2c8c586506b87464a840fd4dd5aa0254ac454875d0ae60b2461044618a12066c0b0846706a22aac03d8dd5221641aca70953f157e54eca9694f50b3a18d4aa7888511464d0c3a8866b237a09b413886c503ea078c16783ef0802181c3498605074611841a7554f858a121c4b88d35182e34c45aa873504da09c4167954d1d721cdc43a8401268555365308217151954b61628351115a15bca96949f0eba010c53093f11d720e6443a506b8b62442ca80906b29c24f84a6f94f50b3a54fc55f872f058a22a4243897112e625bc69a8d9513e634c490a93f1179607d4aa5862529c6014c28085030c0614ac363554b900e20143da95418df6298290ac0e30c524062835c07b0b6222ac9f094df1bee25d424382a1058a09b43a78abe9bef18844558b2718c648545864dd5955605840cd850900f616c41a8952705c22afc8358397074237dca7093e104da53d443a93f10ea2149c29680ed26861efca8b9541005e0154a71856b0966189c6ea5541848e035c39581ef29c653f425980450c4e1984a3255178e02548ca8b4df7aa4e2afc170807b0b6222b49f0826d10ea4fc439a875126861efc6fb506baa4e2afc170807b0b620d44a80952b115241aca7093e104da53d439a87510a4e4d0c4ad954127e201440fa80d6aa83038c314880713f227c46ca8cf9026620f4017866101ae07bca7e506baa0222a4a9582e100f60d449f0826d20d61d449a14b8d859215cc38788a91842121c2a68b8caa6f187c2b4914eaa5b22b4a96552380aa168c62c4df78ade194c3118df70d7d41ae2b7862125ba41aa0cdc19b292544262b490c6a19b19844cf4311817608e42a386e709d9066e2d9831103364334284816106a22aac88591092a4606a455f94ed29c20b142b981cb03a2071401f93f129ea53f41cc838d0cca01f4078817f10ea547c2028c932686298445187370f7a2d0aa91d1091556442c55f94ed29c254ec1628573007e527c44288ad114653d49a186650ea2443c202840129fa21d403182031a01527e1628c21271251b63ae8a60a7130b14243919312e14426555910b2a02442455f872f29da53842b981cb03a24fec9f894f529c62f2c25f85951ad9442655f94df29da5384454954486230c442d94c9389aa1d743f3870722110c460cd90cd0a122aac1888abf2a3a139488594e1058a324c0d4946d27e2073c9c494f5110a2db2a36c351073219241c688752a3e080c5678a612962548ca71538983520b1455581cf008653d45b6881711724644a71856b0992186c6a287610eba2b32649c5091556) (q (ReplayFast.packedGroup 6 0x547c43a861d152a46bca71870926d146be070949302162aac25f949929ea19f45a2890727ca04b401e81a9038653b4a7e8079235d559685e94feaac707f488b5561a6d604ba54ac7dd0fb62a52aafc7df0436065426a892b168a15246964ab39e6604cc3178ab2aabb2a843688e6eaab7554c0ca85c51b69555e12c8238aaa71f7438581952a532d64401550d8fae390a9fac7af27e9065610d870b046904de1a88aab026e0efc28481952a1a54a4a70955329fe555c3a8826b04e20a8403d807d29da53f41e78875072a0e641bf910b2a02547c01f94df1e4223fc57e8d3116ba086caacc20714c1555e1df934307a20f5c43a94fd073203bcaaac7cb064d554ea7083bf079a0f4c1ea887529fa4d0c1ca839906fe03bc33b910b2a02547c19381ff056e549c3d6955329da00fc5ae8933186a50440d4847503a206e40bf8d3929ea2a0c294923eaaa701e40f3817eaa532aac09b8509032a16cca86c3bf06a216c4a49955110ea0e541cc80f3064e442ca8087ad0f92537c9a183d707aa227ca7e94ff267e01f413889f704d21cd43a78c1705422b6455f4c498c4237720cac509026e0efc0ca952910e906560ca85b11892142409b83bf06a22aac9f093f129c2072c01e955322160b0ca8694ff12064d0c3a8827100c201f45b280f929fa23fc1938ca10f8a406ca80490385860efc1eb94fd00fa09c439a874f157e54ec451890316a9554e071803d03960efc1a883972a0218a4099890d12222c94631941129fe554c3a8827104d60184a1c5553a686256c1eb889f25aa53f44038a6100fa1c3caa78abe832b31242848137077e0d4455585b329264fc4a7081cb007a554443a819522160b0ca0794fd01ea0c9c3d687c70f9254049a194df113e4cfcaa189f6aaa30efca94c3cf07a20f34a7e93432a4353fc03e952c832b00f40e594930a120d44555837d072e547ca80810b0c3a4c0c4868911164a305c631941129fe065455f8573059222a453e8dff14c13126a9094ed0a1204dc1df835115564fc462494ff00f654fca70826904e22afc15082e1059e1cd43a8910b2686010ca9d88a316aa278c57e8d310472081caa652638e2e3fda624caab0a1204dca9993f106a20f341e983d507864d0ca70887529fa19dc07180791892442c02182b703fe549c11c8933126a365463192632a022f3c55f8a0329ea16740f791bca4c70efc3149215035211d40da817b100e1ed49318a9aaa4f54eca6f8abf179e5402624d4fd00f2538407186770b620df41cb951f2a0218a47928abf057e54ac18c88a914c235c489f94e329ea541c0da8c489e4b167c9da874b1e4944fea8088ab0c521f7489f94e3276a2afc15f875d2a5215bc65992feaa43142409b8aab29da54842d983bf06a2508403d952710ea0f449a1952d8ea209c2a93d42100f60efca49953f221609c455f87350ea254ec9a183d7114653f45aa80f513c60c9c4f987ad0f8e4cfca805521826e544c2d985092a4e5484a4955138b6650861df94ff079a0f4c1ea94fd10ea03d49a187c9064d4e2610381cb242a1c5ca104b4980c62d2479051198396038c2b886231956243480c4c2d987e3422230c6290265066e38380e3039e188c9e78f872031057e25e80e30c521ed46c1815f205d05863878318826f0d44555819b0b62142409b81a908c2072c0e881c503724fc4a7a94fd29c24f845e581612a020e641d08cd510ea442c55f80ed04060b0c01f953b0472446449687c11919058609b846103a22aac1a8816103361424a7a81c529fa19b42d893e129c2072c9f881b9185a442c16194df22321b443da820715062d7434a8ed5022e4e3449a84e1110a318ca215119a9fa19b42d893e129c229845409507247e4e34a718dd9110a549455f4c2d80fa16c49f094e106a2553c1ca8389157e21d4a8f88a90ae61ee46168a6115063b54a718041218d30b63ee8d3a88c304dc0d48509033616c40b08351155630b4a7694e127c201eca9f8abf08c253d42ce863520d64fc41cc838d074221d4a8f910b01da080ca9d82c5239a4d0c45187bf062e256469a8c171a622d5410d873714c141ae0d481c1036a53f433686c70d2a3b965408d338da22a0a230d3e106a2073c0e493f129fa0e641c683a110ea547c88582032a76329453084611bd5329616293cf043634cc4f14c2d826e06a4284819b0b6205841a88aab2a0253b4a7093e100f654fc55f952b11520fbca7a859d194a442c39782c5185a3ab4a7180472a4a15ac9de4ead97961674029850118b2180c2958f4c985b22a42338351075a4fc40e0862929fa0ffc13887350ea22d544ad8c2c994b01ec170831304da035c9f88751005e0154314895b29c64b9c2598d7d27d50fbea9f8abf00f616c49f094e10352073c0e481bd27e253f4189910b058a0fbc25e82071aa2118639a873704e210149a143ef858a16c49f0862114c22a049b093cf2542278c56289f31fd10c4e03d82e100a209b429380d6826f14240cd85b102c20d445558461026e53b4a7093e107de53d41898ead221600fc6528abf0ae645049c4806100c6228ca7e93430ea23f32652c19b0a122aac0b08461026e538418985b129da4f841f794f51d5a442c103803f05860d443a78ee50986538c2b687191a0201840318ca529f93b9609b8aab02c2066c284846129da0fbca7a88cf0b36) (ReplayFast.packedGroup 6 0x4d0c448865317f94f2e3dc81ff0c52010c18d946329fa4cdc9a1889d07b62472801c1ff29be18a402180e306a20deca8f91af2aa6298425e9313036e070c54194fd00f240c404e8a8f04260a8c8988933126a26646319002a62707fc02190191b06243469a95571c7946be3d6895b11961d2c1fb9043262537ae2ce8deaa12b4baca76500b95c24b0278ec6290ca622748534c5b9e9605fc2d88aab026e1424aae835122160e741c1838f2a0218a462d90952a3e21d4a7180fb29c203b43dc84b327d625f46dc899f121a27dc32781330352402ca7a91af1e3214a46ec859d157e53b4a959219037e4d0c78e94fca35f540444288d524a254ac55f500b839a41d432a900b29d94256a71804529c1316ea80862922164f2ca7080e32a3e21d43dc949d29ea18cc2ca9095157e54ac8d794ed2972244463192512432200c442888f26861f743358c5b159952e60978133020606fca8551af8b2a18cc02a91aea12b1654319872905da23543d585310a5a4254362549d81c65404314949d157e54ac453925113f23654099946303520734a7e94ed00f20bac2cc805501ad52763dc80e30c524ed439482ed1c3a53b40e690ed121a24446319455293a12f410788e100c20194aa794fea93b298456292d5117e22743d5944b8e964d0a9e5c5b12a02442c01780fb29c2002401e887529da0bac2cc93b5048e2afc38090f929ea18cc8d7cc4303f214bc29994b8a1f3229c5fd86550ca6402ea7e933726853d2ea99817e9bd707e478c4b298e260b1c7734a9587b241b24f2c7451bd50c6e385890d122234d46319311100505fe2d994e1155604dc284955d292605fc18d805f29c60e741c1838f2a02547c43a87df26d21c2438a8a6086371424a70817f005e524c09b955d06a20c6ca80838707260e74a8f887522160164070820322fe4644a7a87010e4a185c55f93e5238e24344848a611a6a2de411a823904260aec54794ff295601ec7b69343293a2a7218dc50929c205fc0179493155604dcaae83510ff2187454a910b00b23c9ca7a867d13ca1b44103831b10ea0ea407087b7078e36b493f87d30fae17dc44288a7159a37d455f8441077e0bc41a784a303c2047a1e3c0e129be18744fb89f913e234d46ca8b79047243b48b99463062e0a840d48a8329fa0efc339807904d205eca7f8153078d0c6ea6f861d06a20deca8f87df02160c6c097891118c6200c40293f50f5a229c9a18abf0ce243e218dc0d901b63d2ca7e85d7063607b459449e58b32524c30e84bf06a229848d787db152e0dec43a80e113ca03fc1f84f278b3212fc332863f03f235b468e872e93cb080c070949314c21f6c26a94df0c3a1fe45998a81087e0d3c3f889e529fa518c48693cb1a6a229c11a8239157e553415087731f75279653094df22221cd47938abf0eba229c2b789e520153c9e03c8a6129be40c43a5809d2686553454687b30ed64ac21f8c3f11e4d46be53087db29be1874085955f07e20044793c911025d2a56a49861d005e0d441c1838f00aa090411d951f10ea53b43ef810b01c24f94486891118c60fc410787b71bfa200c442870f0db22afc4708e1d0f5601943a794fe87e3298426a89b10cfa1a2434594f5158a2a04332863f173905fea498aab026e557454a83f12216010c0bf94e3096a1c64264861b09de36e44868f272a020e1c1c9951f27ca21d2793c0430e32186c26484b509de36e44fb890d06a23c9c43a80e127ed3c9e30d871906a20deca8f87df0216200cab093f50f5a03649a183f7064d05fe54a8aab07e2442c103804309ca524c09b955d06a212fca4c94f50cfa185c0bf9501070e0e4c5c3951f10ea13fc27d93e50e021c942cc890d157e53b469a944a82ff524c30b84bf2216081c02187f91d5617342e985d11e9621d407087b71e4e17dc6d689f913e236545bc901928c60c5c0d481cd29fa0efc0bf807929d93c9e3db812f1bea24441df8c631bf2221444e88a726863c9c55f4f4b864e0efc1fb83f507e64d0ca7e94ff113a388e0e18e229d5713fc27d85970e5d0fc654a9493155604dcaae8351073a0e0c1c795012a3e21d43ef83f129c61c549b443f181c2524c08587df0c3a139455584bf293246bca7a85ed0a760fc4a76803d287a2afc3948ab385da091a1f8c2eb0b323d2c55f88a723ca06a40e183f101ad2a56a498aab026e55745308a9522162acca71870d1d5629941c383932a3e21d43f393689d57524c30d8a610e1a010c26a83510ff21f6c9c98a9706f621d4070956529ea1994ab080ff0be20414540843f03ca0d3c3f888c10d363aac7b286cb010e2afc2b3875d17e24eeaab0c61b2ac15596386949309aa3d0c2b481a9039a070c7a494ed29fa229c03c8cb1157d4e4e30d870d008613540858e352abd2ace5308a9522161394a4981372aba12fca4c94f50c2e2acc532838707262e1ca8f887509fe1c048e34ab3a92612fca4c94f50c2e2aac33e8a61152a442c02184d509ca04dcaae83510ff2537c3ed93f9152e0dec43a80e116662a049c994ed0ae250f40e69063157e2acc442889d1c3a24349a184fb1a6a1744ab19564a727010c5308aab0b32078462c872f19620bc403c8c6729fa0274a31954d151a4e4c48353f98fb6185c33e804309aa042caaf8b4500224fe254acaab2926135409b955d06a20e741c1838f2a02)))) (q (q (ReplayFast.packedGroup 6 0x3ab49a194e31136011c2b58f4b277912662d88391281a21d407687b929be0d444538621100e27dc4f88db90932538c02384b327d512660f9839f0b620e443e7940d17d2014c2cc8b770a06182c254852d0a5e051483a80d701fa4d0c24c904284b716c4a06887501da54043dc910b0406537ca9f94ff246a538c02384b31e96298412d862512fa4faa12dcb79135a236412d8316a46b07cc2d88be900a632c429780791d5603f43058144a3c729f4615cc2b25a93d2e02386252aa5126e0af813706a22aac284955d07360e7c1c883852216126c7a594e1292616b4a76940d007e540443a8abf2a3e15cc1638c9314c2510446d8885114e538ca7a8f6d83ee46d27a5d49302be2aac09b85092aba0e441a8839f070a0e6c885849b29c216b4a76940d007e44a4a80887529be080c272951f29ea1f7c30a857118b61eb43d987b72686298433888cb0e9613540ca90bd208624cc03f8b2b278a538a62dc20329be00fc40189f713e234d45bc9563047253fc8eb8fa3077e4f04a7e49e59b7227dc6d6449ba92653844f28aab0a12057c09b955d0736442c1c28391073e0d442d6940d2a0221d41018abf09ca547c397817f0fbe48d4a7184c90c32126c9e349e58a12057c55581372aba53841cd910b070a0e441cf835109ca21d4a8f9493040654042d994df0fbe44a4a7a861502fe538c02384c90ad213c424dcdb9165627dc4998dad032a29820bfcbe92961057e9f88aab026e1424aae835102fe3d2c62d822729c2038c021815f2a020e1c1c9951f10ea080c0ba94ed00b22794a7a88d30c6a494c24d8abf2a7615cc1638239126636545958f6d0b72189c47294e300c63b74a7e4f6d81c652e4a7184b309e5126e55581372aba0e4c43a83872a3e53840718351212253f40df8f6d0c4e538c392849a9edb080c021901923c6370c48682f9077e2c9469a91d71ed9494ea7082030086038c1a887ad0f8217142dd87bf14c24d0c10d9253157e54ec2b98235215e24cca718d952971494e33590c90e96124442949e5a9c2080c02180e30c4607342b89019121a24445928d351b722c9c4f291e31b860be41df8f6d058e485e8eb8abe9edb08e41178b650de2084c0308065153a2a3c7b694fea3af0a8415c8d0d29fd279631187ad0f8217042e287bf14c21adc9a1909304361a0ca718235158a18e4380925282eb538443a82030b6203ec02180e3155605d4a7a88d30c6a16740fc90292aca2e8477585330a624d0ca7e94750f7e3ac41ee870112b234d411c82350542086c1368a6113ca53fa0bad4e110ea080c02180e30c46475c55f953b242e05d425e89c926864cdca7e8655038640ba4e4c6530e6e27220bac2030086298410d8235126624b46ca8b792032518c18a8317035206dca7e82f9077e2a0403c8174a42f188c10180430f821efc530934304364cdc11a94fd12663654a3151d78c46538443a82030086038ca9f94ff2012538c2598569215e2984a5b87c10e3252bc4be89ad04b22362857d09304361c348eb50098b3e23442d886390e4a3ba478ec52d0e9613e43e890ae82bf316c284817f29c2010c7a580e3044e2aac09b955d06a21fe431494df02be53d478e8abf0e5e4024a7680590ae60b1c90b849b29c612cc2798f611b722cac77389f71266081c40195411a61126e2d886330b2a31645bb852b0c061b1c24d86c4a42f2aac09b955d06a21eb43dc87b512b621d4530866b119a0dec1fb88532a3e149c296947b18b2538a804d4df0c52538402183512012538c25993eb1b7227dcab2934312b6485aab2c66b119a37aa804d4df0c52538402180e30b620d44319949d2686256c44d880713ee27e44f88d9516f204bc758837b2a3e559425e820720115596a6f94e12aca2982758c87501f6080c18b83bf07ba3ac4a7e55658c52010c07195530fba040c00a95070cc240caa4ec1f90b3a23346874f1d9556142409b955d02fe3d2c62d815f29ea18a4a70804301c60d442cd909111aa53f413794ed00c606fc80c890d164a2d9415082b929fe1d3c136826b0a66124478c426fa12253f446a859b29c2089c0fc8deb2a7e0bc4864864f0a6614c4a7f80d30f4e256c65887ab03fe01bc02f84f713ce3bfc63b84bd0156181c3028a610526554c1a78a9682bf537c31494e10086089c2d8835102be53b413794e300be12cc9f58db916562434499921528c606a4a7e80791c7232c4a7f8abf03fe0aec11c415fa9be18a43fc804301c60d440e6857120323c744889343164e318c6088abf11961d2ca4e87cf10ea410c3dc82031b8653f418d815f14c152761a880e30c5240644888c63121a34d4a6f804306f646bca8f88030fba298425e82072626238411c90f9a9fe0184801c2a104d909bea6f862929c2010c2d883510b32400c55f88a70ade09bc43a80fb0f72080c87c8807097a31444fb8a61035206dc0e18d3529fa419c03c955e84df15bc45394df0c52010c1a8837b2a3e527440389f713f2305c6ca8ad3242a518c0d481b729fa01e41fa955f097a081c71e91930e6a1cec150826f29fd557e5468a8105b2555e04e80d2a93b15bc45394df0b821ed4530821b0fba1d7440289f713f21bfc4dd93cb8a861ad2801d4df0c521fe4a7080e3044e16c41a8953f29fe400c1d4887501f61ee49e58a61097a4c4c0db81c3150653f49509337159a) (ReplayFast.packedGroup 6 0x6449f88617026e54045808b4106e20d9443a94e1157e4c0ca8f8b0f0ade229ca7694fd007a073493580db136e32848d64b419556540433e813729c22afc2b791f1168253f4587887501c24c0ca76803d28794c0e17591e58486091402a872c9683229c30b80db038625448f289b70bee2d028f8c70f0e062982580d50127e2185c1768b0106e20d9443a94e10486547c122802f0e021ca4a71856909924f146dc890d161e53f406d81c3235b04ac89fc0ff22330d2c1a384410fe12c3e07a83f506412c0617693f10c2e19f4a708243048a00bc380872929c6016c2b484c9278a167c4bd8db9121a27dca31918f29fa07b403c80d3010e26243ac8b01110a2274a25932296033d244028a830fa61f5c3ef8acd2a3e11641a442f3912a15bc0e68093056a2c3c920428193c61e2a0cdc1371556557417985b127e253d4a7093e105022afc580910b06e6280c0cd8a60960322b42b785b127c2188ca7080e3039e2c041b4835d06ee21d4a8f950125363b2407f811b0256244459386bd0d0a3b92580c8ad0ade16c49f0862329c2038c0e78b011d9204cc4868911164a36e45938b0d0d7a16fc2a184eb29c61cac124948f00aa53b2764c02f008a092439594e2960322b42d893e10c46538407181cf2a0254ac6fb891112ea04cc096802f007a03fc12194ed05420b8424294ff081a0c641a38a61227e547a140d4f50b624f84311819129c2038c0e7813715562c048858373008640644868b251d920a04a76941115161d3c8d6428183225384555813729ea2c0488585b127c23b245308207039e0dcc0718623203232844b7890d1a6a010ca9f94ff2a320adc14091f1079a08e49a1952710e93b261b980e30c46073c80c890d1a6a010c88c94ed2a7e53fc5adc1ff056e5052580c5b127c2188ca7080e3039e2d6c1b4835d06ee21d4a8f950125361c9c07f8249048a00bc17182ef025653fc58094ec96b74f8431194e101c6073c5ad8243048a00bc380813312221c9c6fb950096b70b8c17794ff16b653b240ac5490d790bceaae93f1102a0bcc76494929407038c0218713040e280a7adc03d059255ac0994ec9a9c204dc5558abf29ea16cca80867d0c2e073c2b788ad0d7a26e45928db91d920dcc1b4910b10ea1f1c19285dd01ea53f47ad94e3008a13249dd8d8514c13d6e0c885b309ca04dc555872b13ba09148c8802f05423c84a764ec98c2e22b4555867d039e15bc35e89b7194226e469a8b2513aa538c7ad910b008654ec1628ec89eb706442d984bf09ca04dc39589dd048a464401782a11eb653b2179d493102a53d417985b2952f4cf424242f38322538455593f1026e54042728913221641cc1b994e305e615a4a768a970586081ca795073897e3874322872509f12a5e021861714c232ac48689b92606530c07f810b11322a5c56287eb06950bce555819122164fc4a9f94ff28420bcc0ff82b7268641cca7994e30e4a4642839c74b29de53f45e7950310e9244e393824504920bbc02d84bf1c3a191427c481595564fc440a949329c20ddc30e8abf29ea22a433e81cf0ade4f1c4a88a61136e1f6c3819072902b524c0c894e115564fc41bb94f50b6619f445581cf102a442c02194df122653b416185712b31244e88593f12a7e53fca1081ff056e244a40acaab039e2754a718191026e1ca440a824505c653faaccc9390016418a9e0c5712781210631b8c610d262102acbc0470c4a404a5a6c20d05822d32acac6272b272d1c7e455919f92563e6dc8994ab1b0d8c863558b937630d4a4686baab13018c0b3410382060cfaac3c2c100ca08245a55585807a0b040328de8ab071cec6a95581856a024c05d4fff8ae21a140488ffeaaff30c411b50df8c46038c25980450ad2437aabec56b00820b240488b0501761514619557b8a861af2abcc7110966081c0239537058a35e2abbc7110ad2010416484f328722ba44dc88ff291d3fe60748ff8aaeb1c141629524aae70b24a245571933e26d2767c2c928723b3aab7c1ff28222bfc5ae491d879a2472ab6c7370ec23e9aab5d439121955a65798b0c93fb010c10389fc9f0f072c01e82c90ae604cc7c38792aacf1ea43d082e70ead55063e98b44a4d719f493554cf86ca37fa948c61d06f24a446fe54cb8ae619f430b81cd0d7a50e44dc54b98ae60ad43b28093017630fc70949fb8c3a042c1b289fb1bfd50e62b98b25182e50e468454b7937226dc60b89f328ce2d52a58c93f04c551062ed84f8a873153470953c78c3a0ddc33e81cf0ade1af4a6589b7000a27cca6791e4a7830dd463c8cab13714bf62d394e4a4c350e412242a78c2e07341539260893715a47a44499915a530a0afc7eb116e207209bcaab06a204dc0af849b0b621424aae839b073e0e441c294e1281a442ca8094df10ea547c3e782030f721264a76803f246a2afc2b982c7047224d45f18c6325fa4ef4a7a8b9529f14ef64538621100d48d601f80ed0f72080c91a94f503ee424486494fd2686018c1ee831712b234d4470819524a712f45305235807e03b43dc820329be1884aa98a61097a3d2c442889d26861d2c82194fd00c619544f34f4b8c421ee42d58bfd0572475c32a94ff07f253f224cc49b0b62057c55581370a1255741c894e1281a0e7ca8088750f720e6c8858203070a547c1a8825b157e1cbc24c94f52aca)) (q (ReplayFast.packedGroup 6 0x2c04885836d0406388c0db81cd29da05d4a8f929f1dc9388e021862301c640644848911164e2c3432985bf0caa4d0c46c94fd07fa018499b94ed00ca54b4a7f4b0190ea188c0718ec91602538c2b484b31c46070c0e694fd29da4cdc1759343048a1efc32987012025388e2b48b33121a24446dc8cad964e55ec2754b3390ea50dc095835701fe50aca8f4b019d92188c071872b078e091455f82a105d60b7c2b794ed29fe073403294b32b0d27262d893f127c2188ca7080e30d4a1eb43e293430ca62c048858043166606a40db81c3039a53f4a7683f500f2327c55f856f2a7627245308a81195a4a7c29385992a3e09c4a71836128f60aeca7f49c9897a081c4e44cad94c22a04aaf875d253e085c157951f06c255fa64fc8d105e2129a599c043161a26dc650901902560d8407f8b19a536547a580c62301c63b2458094e30ad212cc4c989951b7226dc9e584ea96033b2439583c71d6e091455f94ff05420bac2b794ed039a019472a4ac785d60cd60f684a685e71d94985412795564fc4a80862f2a660bcca70887506e21ee419a94e3008a12cc09393eb14c236e44fb92d4866b54cc0c895010f720dc4071862f026e2754885804329be080c40389f713f227c469a8d9516f208e411a90ed28c604bc18b8315054206a40e694fd077e0cd424e94ed2a3e10fc21e859900f202ac06949d5aa021ee41b8862f078e2afc981952b277a53b44fc803d039a365487642f3955616c40c893f12a665404317813705e6538407194e30d4a011425987ad0f964fac1fb897d1b720c844cf89f701f2193c4e5910b06f21c8440349cba55e090c122805b0e5a01e479242f3955616c40c893f12a665404317813705e6442c1bc94e10086537c35287ad0f96201c1fb89f713f20c8469a8c171b2a03e490a81a9036e0734a76859900f2202455f856f15a6557c368901115062a3c15082fb813a0bea404c2f113950bce55585b103224fc4a9995010c5e04dca7080e3078e2afc981856f2a5653b401e81cd07e20d94a8f86a50f960fdc17986d1097a52e45a68a8f29fe0b4c371c75104d50bce0e6803d0ade0bcc07f811b0256475454042f386964eb43f78a8d05e62b12352c32506460fd407c43f18c5e04cc85389110b8232b21e3c2ed0e520912024c0490b65049e0229108818713247284049a9ea524c55581910336049c88593f1026e185c27294e10086012444280c32a020f1c368820707e22b1ca9d88a1112a4d0c56694ab0f8653fc99e82bb10ea0db4a79823929c624cc3228d95103e4f943f5951e87e353849f886170cfa442c8398b0129c621d42b48719099239443e38b0f1b724cf4a7e89b92686070c90743c7a216030ca8094e127e2185c53084d507e20f1c55f88a1112a4d0c56294ab29fe07fc15d8acf2a3e1fac9e343f1a7e20db41b088752a3e1f1c9e3933d0fd64d0c4458ac4878f5384885907329c61c342b48e511b7224349f880430dc6518c8d640c3910a4fc4a7080430c2e0de444e8891114e4d0c55f86710e96030c3688207054e21d43db83f11b5a316c1e394ec87e31f4c3ef93c72a3d0a9e3e48b188187537c1bc94e10086185c33e8a61158a13543ed93f92a3e11041a380ff168a241c4f79463100653f43d6904280932aac0c8819b024e442c9f894e10086139430b867d026e0a9c711887506da03841f886d116022b1c2b7953b00922754a7694e32322166425f864509f62ccc0d481b703862a0ca7e867300f2030ca8f93e5121a305c8c98ad30542555c54740c3a78e10fc3f588091016129425086a50bc2030c0b48f749667185c64f8f3296035384070836d20e6538c02f85690e3213247a1941d035207340308cb129d90fc6a7093f10cfa185c1538e2310ea0384885836d0086298426a86e3157e54ec4ea91c729c6547c9e387d316660fc454080ff25951b8ea70907329c6017c3868f430352070c0e694fd1f2a53b2153d10b29c2010c33e950106f2537c5808a61040e0a9ca76906510ea2c3ca7e80db03861b8c83194ff0ade44fea9f8abea0cb081c1bc80430c2e37e43db83c68dc7185c06d81c328c601bc6c189110dc6318c99f4b0186f2185c33e84d50fb64fe459b913f2a3d01262b7861700920b1c935919313710a9e38b83790c2e01242b881cd24d6444c4db891113e64a42093d493155606449f8813716022d04a708abf024e2214450889526861f0c1539065267a21d41ab951f278e1faca7c533d87ee0c8a832d4ab29fe15bc30b906529da0734160940f2b0a46b6a7e80e1161e21d2832cec90c2e0bac122872b29c613249e28db9121a518ca7e81ed20c90a9e0c881370e0254741248825170e016a093caab16022d040c893f129c22afc2b781371d92185c33e8e2310ea46b41ab951f267a4f1c3e9812729c61cac1229191054d049e30b867d09924f144bd8db9168a26e409386bca78f0d2c1a4843f023d4cf609b81911d922aac380951d048a0a9ea7682a105a60b7ca6594ff054e2a328d6caab032204dc33e86171c4621d4070856f1d924cf44ea94e30e5609148c891ac93ab03842b78617099252a44ea93c52a3e06dc6dc890d025e03fc1a3843f1dc94cf6555856f032204dc380951d048a46b6a7682df039a5614a7f4e238f8e2c3c19194fd077e0fdc1f993431c4653fa5a0c191026e13944894b019556) (q (ReplayFast.packedGroup 6 0x4c1c3c98a8d010e0a848514ec78c9e06a4530864911a2327c17884a51bc217e407f81470bbe03c4a7e865b03624d0c540874b07ca490c4254de18fce1f84a8f844129f1316e324814d1986177c07f9541103d27961018a6109aa19f4839817f157e53b42b7953b058e1d7401f879313d2278c2a78afd012208e4540835502834b34a8f40af8cfa0c6c55f856f0eba030ca7186130e0a4eec4bd8db915d24c1c4dc89e30d7a1e4c15080af04860144a7640c3897e015c4ee407fa926065c0248191026e2aaca80861509ca538484a80c3110a227444888a7268653e455f86710e960a9c43a81412216537c101836f00fe538c3998569008e21cc26489e509e121cea70804714c213542788b2b126608e411a82a125ee553203fc36f0e9619c4a7084bf17d205fca768c5b0f5a440485e807e828306443a58137212a1854555867d10e60bb4a718f43048609142b484c9005e1c04278897d12f636e45748af9168a27dc47f80ff02821edc40183592a3e11049c74141805e53b4a71856929c205046f081a9038e3b1ca0d4de1a9da410ca0d84a7094a036407883bf07ca111ca7e8a9b1502018c6f0504383d207747c8d4fd16422a0224dc0910169050633885d1028242f4821884b10a61294a7f94fd10560efc2238065038e039c54d8de11501030e09b81911556540484a94e109ca185433e849b2216537c75f89f713f236e44dd8f9114c2429ca7185690185429e88584bf17d23aac0bf802f29da15c435a86bd0c9e071ca7e9125161e53fc43a82b90b553e4630a84d51f224f34a714f9197d205fc7c894eca12b1f4c3eb87df29f2547c808c44106913e462b886150cfa1f6c26a8ebf13f226ec4d786bd01fe06a40e381471d8f03c4a7e4ebf8ffa20143d6836f10ea2e6e0798324893753842728aab2a02185433e81371d8e538c7a18569099253b4020849b10ea03cc587832529fa1f2403181c726861af432d89b91caa36e41508ebf1ca1126e02084c90ad2185433e849b0da21c546c287b71b7226e44fb92650ffa06ec3e987df15062e6ca8f449b899215a430a867d14c2126c38483591ca2547c6dc92cd13722a040dd92649d8f1854555867d032204dc25f8be900ae13ec0bf84ff10e6090c2b394ed0e022afc15082d305be53fc0cc86d10e762a3c56c8cf713d2278c2f989bb13e61af43fe81c70f5a21b688094fc8333298454684d519ed065ea49804915560644aae8ec70c9204dc33e8f9122164044a70900929c621d42b484c90c26011c101836720ca25ec6dc8b2b137224cc0cb8885115a229444c8abf268653e433887c30e96212c40f882510da1c0411c82a1058642520cbc6130d7a1ad40d481c903a206f432794fd29da03c403c8177028e03fc5a2931114c22a0ca408199032e0a841558295151d41960238e511b0a418e3868a60a0232aac0c8910b1d8e04dca7084e502fe41cca768abf0ae2074401f953b201221d4aa88367115a527a804c0f31fef1f1c1924f9180922aacaae8ec70c9204dc7c88ff7115a229455f945926853fde33e94e129c615a426486131fee53b40e880410d7a26e45928db91ca213ac380800f24c13fde264856900a2090c12482a105de0b543808abf278a2ba44f1879315aa1d745474f9180920644aae8ec7097e015c27289dc9d8f3b1ca494f75982e2b62763c191026e2aaca808ec729c2538c2b48f7529da3d0c885837527f644fca784f75899215a430a804118f226e46dc8e511b0a1c245304f4380a23c96121824905de1cb2763c8ab03222aaca7084e502fe53b42b881d118f226e469a8ec72216537c9e0955916b93b1e60b8191026e2aac02b887304862afc150943914fa2982599c35522d90c2e57c80ed0caa018c7c8899f06162362566c20900ca2362249c4930641066eac5934a82eb1c2c31083750ae2074465589b913ee2c342e08ff6824f15a4a469264809353d455580490b6206449f8819b026e049c0ba94e127c22b3407d88751666442c79294e300be3d0c0d481c3039a3b1ca7e94ed268601e465888a1157d3d0e259836d008650dc86f890d14c236e4a9b4b018966221444587bf0ca6267c580897d2a6d3c9643a94e10b62442c10193f106da010c07d93e10c46038c44286391e4a2afc45088952a764d0ca7c8ec70fd204cc40f890d0f5a34d46e18239077e0a8415d82c729fe53b403d82689e4b18e480487251c3a275402c8e238c121402599c5b127c2188ca7080e3110a3b2418d8abf0ade228444a93431d8e53e43f48e2329c612cc599890d1b723f24a7b84f29d8f070c0e694fd266e53b2711c6390e56208a566c5b127c2188ca7080e3110a1a943d687c5268622844458653157e0c6c885804316021b4425e8acd133e1fa44be89d52a6e538a580ca61158a1fa44ea94e30ad212ccac849d58c721c94411431b8e4e3b1a0bac127110a16c40c893f1026e5404317889d114e2afc0ba87cf29c24f84071934310ea1d2c1b887b9208653f40e186551396538c4ea910b0086430c10194650636494a4e5c0e3008a12cca324175824e06442d89501114e2afc44e93f10c5e04dca7093e1268646bc1fb832101f23e8ca7f8175221627240d481cd101253b24e4c1ff29be010c1bc80e3242a0c6c53084bd262505d633b83c71395049e55585b103224fc409b812729c24f844e480fb10ea) (ReplayFast.packedGroup 6 0x547c69a8119271e08d421e954ca08b18846a88ff9208753f474bc3f51bab03bc1904c2f805e188402994e30ad212cc91790491b72194c2e0865513ee4d0ca7e92d5266e0dbc0778874824f2984017862100a2015ca7694e30ae212cc91790491b722ba43298655137223fc9a194fd2342490409383fd29f20a8461743efa9c25404057955d0c420fbc25e87b518b6442ca6f8e9729da15c401f8dd51e9721d41b780ed0b563d2c7dbc2c7157d3a5ea709501015e55741f784bd0f6a316c885881913d63754a718875008e0dbc8634c5ba146090c12494ed05420bb416f87010ae22afca7f8b1f8e7608346a943efa9c25404057955d0c4229841f7910b29be316ca768571007e3a5ca7184b3163e41246ea8db90b8221d44fb836f25a93a5ea7085b12a0202bcaae83ef2216316ca76803f0ae218845f48e97157e1cbc1638b7716be182c99d8a809d2f2fa4a8094e11c3a3a5c1b7836310ea547c6ea8119069612a430484fa9d2f16c4a8094df29c231446ea87cf10ea41fc91a8de18232547a6eac621177a53f47fc8d518f5a4cf44ad4c5baa025384057955d07de442ca6f8a610c4220644f594e30966011c58f90491b72170432a89f729fa4b545de8c2386de21d24f5c1f30b622fa47d9860b1d5650fc2978cb10e5d20660f985670ade15a455f94e319622fa47d9852f1f6d0fbe53090a3048653b415082ed05a615c455f8a8d14fa05d60498c2c815f22ac05781d129da05d4017805300a2538c88585690e420dd486383ef14c24f24a7f4175815e0724a7e81bd035222ac3108bbb01b203bc43a836b0f7205d4a7f891d079a08245308a83062e045c4ae8fb318c6538c38a8c2282eb0744a7681a906260fbca6f910a815f18844f5802f02ea298425e87b51032442c057926329da27dc0298db927d6538a40cc7b5097a00bc455862100a2015ca7694e30ae24fac8638ff915d20daca7e88ff10ea5044077832107fe53fa0bac02f11562064885837529be05d4a76805329c615a42599044986717047fd4819805e22ac310805100ae53b4a7185710966206438490491b7217044fb8c219a7a30463fe951f0fa627b608c834a93d722ac31089eb097a1ed44f6910b06ea537c10380af24c637dca7689f713f2257471e89bb0e6a2c342e1865529fa01e40f38bbb01de21d46a6831715d73a5ca7f49ed91561884121824905421c044f694ed0ae22bac55f943913721af42a5854918663422575c2a105c61ca4a7f94e300ca3a024f6c2a1097a0bbc1708abf29fe083439d8d5093d722ac3108a6113d6442c1ba94df02ea37dca76897513da0b1415b8abf159f54fca7f49ed86ea22ac9b08485023250024f5ca6111561884121824905421c044f594ed0ae227b455f8a7d13d226ec61a86bd0a9634224f6c2a105c61ca4a7f94e300ca0104a5a49eb9156188417782d5157e2a342b78ad513d2278c4dd89f30d7a4904608868529f20d7c6ea49e5aa6601fa205c1172529065e1e78c2080ff01fca7a415d8caa2652061c67d0992184c57540af840e27b203fc5b30092065c03f94930c92064409b8aab015e221480484e529c221d40ae820f081653b42b889eb157e228444a934329f252ac3e194ff104a207c032873b05821c043f5951f0186538c26484b500824f144be8b4f159a26b418682628187538410784bf0186442c01f835513ca34024f5d4ed0ae25384107867d20e60c6ca71910b00ba132430984b5008241944be897b18b607a4a7e806310e3039c46c440ba9c2402443a815d041e221433e864902fe428ca71910b0ad2132430984b5008e1c64832897d1b72429c205415da01221d4a7088850cfa192453084d502ba53b42b88871157e228444a934329f252ac3e194ff104a207c032820905821c043e987eb2a3e27ac88580c329c6184c02093bb19b625ec0d481c7168a53f407f80f1028d27ae1aa8ace90e353b42b88a6109aa538433e90730636538c885805d0c260104832897b15d2316c47f81a92085057626a94e1110a19f4324817f2146538c88585690c2641946dc815d08172afc39888a1104a1f0c9a1415d83e640244428649193e0bc4a9f84a51bc217e407f81470bbe1764078881f02ba4d0c205888b087653e20aec74b07ca212c4388830815f2aac33e8649032204dca70900909ca21d4057820f13d6538c2b484c90c260574a7680411b0a36e457489b913c61af435a81a9038e193ca7e80f1224a0534a7f805d06362afc388873b05822b620aed4e3096a184c32481f32146442c023871920ca25f46dc89b90d7a1ad48538abf0e6242f43e985f901fe051c06c80f111b20574a7e50bd9046208446387ad190f321c9a150a783e61924468953f29fe429c40f87d30bf203fc0a380d901e2236403794fca14f1eb43e189ad0e8a4d0a851c2eb00a2090a4f5c649097e41cc0bf80c3157e53b4885856f2a760b1c01f89e5287226e474a864f214653f40789125066253fc9a1806513d63d72851c20f00c6039c763d45f0dbe2d2a4f2c2c70da219240e381bb29fa2a0c0788673224a4b3419894ff2a3e4d0c1ed873b06aa33847ae40af9556064409b900910ea1394a70867d14c21354057910b04062794a7185690c26011c38693c512f636e45748b2b1372278c49986bd0d6a06a485188d11d8e017462d50a394c22aac55f875d20ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53f432a8819157e0b1ca9d875d03352066a708bbd29fa018c32a803f0b6223446188e550c3e538c392881913a930c615c91d707e653fa43bc63d0b621c04386882329c62066304943e88e7090c1248fbd05421cac55f944929c50fbe0578e692a3e53840f990a3180e2064885811707de11cc36884bd040e2a0c0d894fd00f22ef46588e3910ea2afca7f87c1186111ce0f98a611502086c0d894fd00f22ef46588e3910ea2afca7f820306aa21da1f7c5b12146442c0f98bbb103202bca708473097a081c1f7887501fa1f0403c8cb11c722afca7f8c31aa760aecac143ef980e045c3688a830d0a182c30690a3221607cc5dd88190c7a2ef41f794fd157e1954a9d86bb137226d460b90bd15a61cc4547859909f629ce16c852f01ad11ce0578c07022e16c4851910b03e62eec40c8e692a3e53845308a8104361a14239887501fa080c1aa8079196238e455f94ff10ef54ec3ae82bb186208c2239cc070c1a07cc5dd863d177a53f432a86bb1372305c1f78abf2a761d743c9878b05420aec39a914329fd0fbe4688c9f063e207a093c07f03222aac09b804913ca02bc734951f0c7a5384093910b06b60fbc44288ad114a226455f934329f21fa440f882313aa1eb43e2870129c621d42b484b30c3e011c27980ed040625f45bc88d9062e11cc7b043ef826e012403f819115562794057863d10ee39a4a8f85b129c2049c885835b07de53b42b882c3007e251c36884bd040e32ac541811714e605240a581d301f932ae04884191cbd29ce08b8e5b029253f406c8b48928f0b0c2b8835b14c2308c6558abf12e2121420684190836105c54094f9151a1a8445b937490ef06a40de830b02950fbe03f8191155604dc02489e5015e39a4a8f94e1024e442c1ad83ef10ee2afc2b7953b128e21d43e08eb914e62d0c1df94ff0e6a01ec1384947aa760b142b78207097a3294a7e89470b76354c39a873b0e6e53fc9a1807b20f932960f38c2f81de2eea4a3c56f097a19547fc8b0d0dba34444dc4877955601fc2d88191026e279402494e1015e049c8858207097a39a4a8f835b2a7e53fc15b894710ea21dca7185690c3e011c608c7191ebd21de31e85b10e4a2ddc304860b13aa388446194fd26860f4c3a2887687df01fc0c88aab026e01244f280af1cd2547c2d894e1024e442c1ad8a6118462afca9f94ff07de21d44a3c3cd128d0fbea7080af1cd2547c093910b14c2308c55f8c1107de187ca714c2386b654ec6524c1194c253840578127221618f46088abf07de538c2b484b3008e4124329865526862f3ca7e4c118ade54ec9e789e913761afc35e86550d0a2b6ea7e840b15010fbe31e94e10b6254fc39294ff16ee182430589d50696052471088b72a3e0364a7e8ac506b6195403783d308363502093c24304921c04393872b157e538c45684b30c3e049ca7681d104b755ccabb8a60824f187c25988ad0ade0a8416a82e129fe02c4106873b15b6354c4f485c1165626ec9e58e508163298454693bb174e2b52057d4e12a0202bcaae81270162221444e8891114e4d0ca7c8abf185e1d2ca8f83ef1822442c12d94ed038e410c7a54c118352014417694ed094e071c4f5c3fd29f90fbea708c2307de442ca768f4b038e2ef4a7e40b1824e5384a8080af2aba1884058802f208a442ca6f89eb29da01740dd81c717d253f460886d115064b34205951f10ea3d2c7db85aa9823429c540840b10e927aea6f802f0c42014ca71856909664fac6dc89f713d61ed4ac68c1093d712cc31093eb1b7227dc4dc85690352429c4f5887503021a140d886b529fa193c03c80ef16f94116017862100a2015ca7694e30376071c25993eb29fa36e44fb89eb0da21c5454192cd2a3e494474b887493d729845408709259a547c92887dd10ea35443fe40b1824e06a4a709501015e55743108bbb01b2308c88594df13d653b40e3803f29fa2ef443a87b906de080c8538807097a16ac4fb80b111c127aea8094e1015e55740938c232216537c0d48bbb01b2188440c89eb29c612cc02393eb1b7227dc82288751bf2429a822c4b3177a3544a7e86552b2d308e0d490a304923ef4a76872d03763ecc185c1171dc9049ea709501015e55740938885113a2244453934329f22afc617951f184600bc185910b29be0d8c12d94ed0ae23d2c1fb832123ae04e4077928929fa53fc031910484b75404885836320e2096a185c02f0c42014402b82ed29da538c25993eb12fa3ffc25381e9027253f4190830a9fff0ff41fb94fd06170c2c43a4c23aa02049c44894f9185e547c44e9343114e2afc3a5888529c202bcaae8fbd2216537c1f794ed0ae200fc1b18f4b177a0fdc61194fd23ae081ca0f4f4b8b6254041b187cf246a21d2617c1190fde0d2a611c0af2aba3ef4885803f29be1d2c3108bbd1aa20fdca7e91d701d219540318b6511fa23fc4cf8afd002a12cc11994e32a9a387416d911487df27ac178859f0e661eaa093d4e12a0202bcaae862107de00bc09384bd185e442ca6f8c2329c6014ca768571208a3d2a611c4bd0ad2431c8228c22985f1ed425e802f0c42014402b94ed29c615c48db8715218e41146dc887513ee0d646084127805e02bcaae862114c2049c88594df185e53b42b890a710ea41140078c511ffe0d8c0a08a80a14f1ee4101836f29be298496a955313ee) (ReplayFast.packedGroup 6 0x2b0c0c8419b8eba22a41648d44824f27dc3fe40af86ee3d2203fc61b008a0ddc38487db188e29d2024d4f500fe01240c8813715562794a7080af0c7a39a4a8f8127005e066caae830b157e15bc23994ed102622144508895268653e43f48823103e1c043d687c510ea03b412d910b058e080c1aa8239125a2de418b8315077e0be421d8a9d0da22a6a21dc43b10560ee212dc0ed0e0200bc02b823f29c612cc30f84f312fa2b344cf94ff04b61b8a409d4ed0ade066caae802f015e39a4a8f863d29c2204c885953b058e206436884bd040e21dc0d481bb038e2a0ca7e811708164c7c43a80d90f820d546a98ee70e6a1cec03094ff07f209c243bc4bd0da215bca5c943915de2a3c4dc94fd03d2251c2e185b7169a21dc16694fe928f15bcac586bb13d2476243bd241161a53e412d88bb094d2066163856f14c21d7410d87932afe27a44f18355186a2bf443a8233001a02f40dd81c715b5204ea76856f0336557401780af0c7a538402b94e30966187c4098a610e2213cc4be8db9137220640d481bb038e2a0ca7e81170816506c43a80d90f822b344cf94ff04b60b7c03e8268903329842b79241161a52e4a7c825b151e22ec22282d3093d204e30f84b30ade1d7426587051f4e351c39a82a1058253fc135826d077e0fe459181c729f911ce555807f06162afc2b78191026e01244f281270336557401780af0c7a538485180532216538c398953b0966187c279897d12f62ba457b89e308e6221444a881888e712cc0c88aab157e54ec2b7813715a611cc3688207151e42f416c87d30fd253e43bc86830ec2204a239d53b15a62984546875d2a4a0b643c582bb0e6a3f44a7f430b9556064409b804900fe2794093819b2aba02bc31e88d106360c2c02e8e1d0e4a27543f4860909f214b484d430b955601fc0c881370092279405781270336557418d910b11a200bc734951f29c207cc02982f12a7e327ca7184a529fe15a4259861f03fe096c239830b10ee1b444a38a83036253f41fe83f5268621d40768b00928f0bc40c88447088653e43bf888b28964baa43bca6104363f243868b2b126608cc11a82a306aa2a3443a844520e253e444593428617187c2b4830b0da254dc6dc89b910ee1ad2185c56914c23f246dc89b906161ad2239c56908e61b4438c8aed10ef1a0c34294f9088e2a0a239c56914c21c34576830b8d061a1494594f884b7194c32a89eb2685066e01780af1cd2547ca70819b157e15bc456830b29da0744164825b29c6015c885835b1846251c6558a83040e3b3c08b8aef081a106c20794fd29f248cc54e425b83a222b4259861f04b50c2e456805300a2538c885835b2aea55e4530419b815e39a4a8f94e1033653b40e894e1015e39a4a8f819b29da00bc31e830b221601743928473110a226440cc8230d671fa4a7c4473858639a4a8f835b0ae218f44a38cab0da212f41038a8307de53f42058875280e03b43e09343286a508c3a5806100ca2baa1f7c0e916910c2e2b8802f00ae1c9c96394e3048a53e430f82e311324904a7f94fb1371066e017805300a254fca71910b29fe15a4259861f06b607fc15b947b14c254dc38c8d78824f012403f8aab026e06444f280af0c7a53842d881272aba066c442830b03521ac43568b9317761834305811701b2207c3d683ef157e228444a934329f21f1443a80fd07fa19dc250843b02b205ec03085290a5e01e403e84fb29da53fca718209096601044f343ef955604dc0c8804900fe2794057863d024e55740cd8885061606a45c9860d10461c0440f87ad1776036435986ad0d62538439383ef13aa442ca7694e3007e12cc809430b955604dc0c8804900fe2794093955d033622140578e692a3e18f4a7085b10616442c2398abf0ade54ec4508895268653e43f4881f10461f14398887520fe080c1aa860b022e2064a76803f058e3404030806300ca53f4a7f83fd2a5920660f98599198a13ec53980aa88e72aac03f85b1032204dc02489e529c202bc093955d0616442c0cd88851cd2547c31e83ef29da15c401f847314c212f4103881910ea41fc1aa860d022e207c41189d515061f4438094e30122187ca9b892f12fa3ffc8eb4819807e2ef461894fd01d243ca239d4e1007e39a4a8f863d0b6221dc10d847310ea41fc10183550c1a3442239c03f177a30c4a7e80e90caa018c05e88fd11fe2be457e816704660efc0ff94ff05ce34321f7c07f0092064409b81f3180e0bc4658859f01aa045c252853501560a4c991430ba146090c1248fbd29da0a8416f87010e562afc2b894ff29c60194259861f008239b4745419b815e0fbca76819b035206ec1858b9283370fbca768571015e39a4a8f94e10336298425e8473221600fc1038819157e0b1ca9d94b928722a3c4ac8aef29fa07a45de8bbb10ea03641aa87c12b0e0c5c6a994ff077e1cd4166826a95df03a40318ec6903353841f794ed0b62066c5308473221600fc25e8571015e18f4468881920fe183408b882313aa2a0c38094e30d0a187c5774473897a090c7de8c5b05422afc2e085bb287226e4586419b87de53b42b880af1cd2547c31e94e10b6211cc885803f0436066c43a907f04060d543068d11157e0b1ca9d875d2afd3446468887713aa08d4a7189330966187c7d2419ba9c20fbca7680af08e6442c01f8571177a)) (q (ReplayFast.packedGroup 6 0x154793407f95561b4455a84d5032216cc50b8049026e557403f94ed0332442c01f82c3033a538c02e870d0ada09449f88bcb21ee066ca7e8a651e42402447f887515fa080c185c36704710946161861b06e609420cecaab03220664885807f29da557436885b3142e13940248137097e16545f784f9016201640ce8abf0e5e1d742b9900910ea504c44288a3236a4d0c09c8330833b0664368807f032216cc05880590092165425f84e517de13e438094ed1556557488582c3142e00fc55a81370e4a29940ce85eb0bca0c2c8da8f130352077c09a94fd15023c8404888fb1716062c70f840d068e547a185c375058601240c885b30cca2ad450b813715562214589820303fe21d4a7f80f3064232641df94fd038a55120cecaab03220664885955d0da201242ca85b3097e13945f784f90e4a29941ba8ab50fb601fc05880590e0253b41618a17007e06748da8f13027253f45b18f210f5a23fc4f98802833b2aac0c881992216557436880490b2a16cc25f84e517de13e43928a6506ea2ad43ed807f0162016438094ed0586285c09b8885119222f4589934329f2080c0ff86890ece216c43a94ff105203cc19083e71535066603f94ed15560644aae80490da216cc3328ab509aa285c09b819d005e0c2ca71805b0ada2f2c0cd8a6508122afc3ae8705059211cc291852710da179440981991146225c9a194f90f860cc4425881f027221bc775419983221b4455f82c90e0a2aac3ae856d0092199426a8a17026e55cc3c98199035207140dc89e91dd653f4540854f01e22e7c04381470ef2067c14f486d859215b42788d4515d2228c47f93431e421f0c4364473957e0b24555856d142e012423985e510261b3c0d481df16ea20660488a80902717942f48abf00922aac44288b90f260664a7c877913d2277c2a78af7010e2184371c40d053d11ce164856d09e23514574888511fe1b3c79081eb29f9102633286d109aa285c2cd95490e4e254c786824529fe19ec16b9411151a24143b580931319066e2b686d1156a135430c87090812066c55f44098e121b4455a84d50ada18642788db913ee25ec57b8665142e166c20486cf1e2606a40ef94fd1502018c0488b6688131b4455a87db0ff2221445e8b3d0fe253e4a8f83490d121d9c204430b83221b442d9807f29da0674555955d156a139402484bf0b2a2fbc67f84f900ae1cac55f870127e229944548573059218741bb87db1d1220120cecaab0322557402486650da22ad426a8a17026e090c12482a10e0202c4a7180410ada06745328727157e1d7412e93f121ee4024a7e81c500c63c84ab98cdb120a221445188970bca2f8c4c6934329f21e3c04987c30e6a2a34887884b05964ff212ec0410c36072c6a28cdb110a228c0318065268653f487e94fe84b71d4487d419da9c615b450b80410e020a843fc872d0c320b8c16b84f129fe2a3457480650126438a058c049032212fca4c407f95560644aae80490da216cc3328a17026e167412d802f00fe442c0588a65033a538c02f870d29ca402444288cf10ea2afc10183670eba15ac1628e16833b064402486d1171216742d98665156a139409b8aab20e605fc8c88abf27e20b141b98c932a3e06743f5880b236a5014362419d86960d2408f819f03c61b1a064c5b316c63fdc3d6881110ea46d4aa8820303525022058caab032201fc88580490b3a1b442d98665156a135450b87db29be0dd405894e300be1864a4894e5157e2214a9f880529fe27dc15b911a8163064488583750ff201242ce85b3156a285c27284bf17de05fc27c872f2a7e53fca1081ff056e2c4c986407f805e0644024859d0da216cc3328ab5142e139409b8aab00a201549f894e30c3601fc5328b8912262afca8e856b277636e4486819d01b21774064824504ba53f40f78079192a1b1c069888511721a9c04e80b084bb285c0e08a7502560d7407f81052a3e2a041a581e310161b3a0cecb89156a186c2ce85b30cca285c7fb887506d20384a548a75025e04cca8f94fd01fe04140d4834700f205dc540819d0d8d01fe2ce86d10b66199455a8a170ff21f6c1bb870929222afca9f82ef29fe544c122825d10ea0c2c19280d90ba603d4ab094fd020a01fc540888503c61b3a185c59d0da2285c2e885db0f924d0c44f807f29fa44443cc8c9484bb2ad450b80e126d240f4ab0951f268603fc3a58feb06960d1c43c87f084b70644024859d2aba1b442d98665026e096ca71847314ca2e2412e830b29ca07d40a688cf1172330c36385df0e621a9c41081150fed0c2e555819122161c343688a17008e2ad426a804927e2186c1b9830b157e1d742b582c51a8a446c442890d192a29d4a7e430b8322442c9f883730092167455a953f119e0c2a12ec6d103222aacaae847314ca01242ce825b29c6199455a84d5142e04dc121824905420bbc16a82e10e022afc546875d0ad609742ee80c927e253940fa888511721b1c3c980b129f219ec4ef85e9083e326a064c56b0eba0a842ce866509aa186c02293bb1a8a2ba444289e316da1e3c0648c9084bb012409b8f41155615ac0c8955d009204dc9f8861b008a351444288a326861f0c192825c88e70644024859d04b6538c33286d1156a285c09b8aab0ff23c94885837529222afca9f94ff03fe0adc58992fd06175084986425b8092) (q (ReplayFast.packedGroup 6 0x186c2778db913ee017c5648733212a0de42398dad11b64fd4a76887523ae0fdc9a141999556064409b804909ca01fc05880c92aba2adca7184c9290a538455e84b50cca066455f856b0e220944a7680411d2225ec57489e304ba090c122805b0e5a07dc5e588d303363a9c547867b0eca50c212ec71105420b4c16f8a8f29fe1cec8e84251a2fe4c0a0cccaab032204dc02484e500fe02c4064955d156e538c264948529c22af425a8665225223547de82ed16824fc4017805b048a2b2430d81f91f161c0484a84ef094a19ec4bd8b450216041492d951e81935214a708abd29c612d43328ab70192442c02382070e3209442ce825d157e15ac1628e8f03322ba45958ac913c624cc97d823929f20dcc45c94e684a3538c38c94e1008e132425a94ed00ba15b416182511d1e4fc457490f711fe3c84a7e425d957a1c64a4294e1040e12d455b953f29fe0adc0cc8ac9254607d40f793f129fa0dcc03794ea83330dd446d40c9a90a538455e94e3096a199455b80c9157e15ac388819927e22f2c12e94ed00820b247488ae911fe278c79092fb29fa53e42e788b9173e2a0c0dc8813812234222e7d4e3157a1c442b58ac90e5a22a41228ad50f2a2a3c291c73b059653fa12ed4e30e22538425a86650b3a0144a728f4303ea0c4c12190f7118a4024a7f9513054253f49a188750e76083403787bd1f9d0666a718abd157e1c442b584c929c212d4332861b008a13ac57488ff033253b4a1d82c903962b2412e854d1a110666a708abd29c612d42648045157e15ac30d84eb15d2278c6dc890d03322e240ce8b6d192a06a40f194fd22a22a0a0cec7110ad6221446288b9268655b4a7c4199a9c62af4388856b15921cb4454824515aa0b5454740c9956e538c264948529c22af406494ed008215b40cc8bcb033a2b24aa4895328b24024a7f934310ea019410683cd0e8a2d4a0cec56d29c201042cd84c9157a12d433286190e2a13ac6dc8ae913ee23fc0ce86cf1e2606a40ef94fd08132c84541419d910a232445e93431b2653e20ccd48527e2016c489824304922b2415087011eb103262cd948529c22af425a8ab72a7e0bbca7f8243048a083401780510e021c9c9f88ac90c360ddc2778db9121a27dc53a94fd019232542e985d10b9e0c9488888750e6a038470040c9910a22f440287d729f102c60c8807f290a139402484bf0b2a2fbc27c80b1019255740cc840903220124a4280b1033253b40178595097e139427c870129c2199455e8ab7026e2aac1e380570e562afc0cd93f1159215cc54790950c3a0ad43b28093033a46d476e81a903ca53f405d8a8301b623fc0829158833b22144668e132686278c4f98d90819301fca4280b1005e01240c88595097e13945f784f90e02538455e8ab7026e2aac06494ed033a442c02c82c3040e148c564907320122afc43a857306ce08e44998935186a2f8c79092fb29fa53e40f588b919ad148e16184bf29c20dd45ae8933126a30d46318f2129fa07ac66b9101110a1eb499f419d955604dc0c8804909ca01fca4280b1019253b42ca84bf17de13e4a708abd156e33fc02b872b157e4fc456481cb115218741bb8b8d1eb60efcaa880d9064221d2064c02f0b2a521425f8bef09f21c04a708abd156e05fc02a93f122160dcc0ce8abf0e5e27f40648933126a03646ca8be31e6606a48da9495110a4d0c1f3c73716a9067655e94e1040e0dcc3808595097e54fc39294ff15920adc30e82391266365453a94fd03de335c3cc911080ff01240c8813715561b4450b8ab50b661354332807f07ce538c29194ed008215b4409805d00b607dc5e59129157e1c140ce8eeb0cf6066c54682b501264c1c47d897b016e003c276419b85a6066a0cec8d3033a1cb454682d30489204ea71856d0da22ad426a85b3142e204c885870d10962afc39882c710b607dc5e58cc3029a03fc2ef80f30c9a21d4532836f0fb6186488d892f10db152c2fc485b858e1d74386856d0da2285c0208ab509aa4fc430d90651a8a25ec5748b2b110a23fc49989c72a3e4f1c3e98d2d2a9a10f41a380ff023e2d140f2854b094a02dc166806529fd212ea71856d0da2285c02085b30cca2ad426a912911aa166c9f8861b20ca2ba447f884b1712441c94181a903ca3e42425d4e30da22ad49f8861b0e1a135450b8a650e660de49c9951f278e1fc443984411c6a03fc1a348138ada1b4450b80411f7a090c55f82a105a60b7c54694ff0126019405b88fb11fe4c1c57485e52775148e1f394e300fe01240c886d10b66199455a8a17026e2aac8bf859d14ca1f6c30c87090a4600bc409910b00be44a4a728abf110a4eec6be8ebe902716cc8bf8a6503f22ad450b90a305d64c0c9f888d5224e12942e985d1064a21d4070837126d25584a8f8105087e2a02291c04903f2538c0c886d115562ad426a8a17026e3c94885873308e62afc3ae93bb12f634b410d954d2a3e0b647dd843d243a1de2239c59d03f232a21f3c07f03221b442d98ab509ca012425f859517de13e4058819907ce102602c81f7225246d4469872e87cf53b402481910b2a12fc27c87010cca1b4455584d5142e04dc1e392d9157e1d742b9819b151a0ad4049819d236a1b140d4867b2849067644288c119ee1a24a7c419b83361de45ce8445014e0a520cdc299052e110c0534199a2fe) (ReplayFast.packedGroup 6 0x11caba856b218e2af212ed55d0b360974a768a172aba18dc2cd849b04ba53b4a7094df06ea1024aa2846329fd126e442889f112654e49a144638e9e538401f859b0c6e55741df8271120609ac299807d26860b4491f88c902aa1b1442786070c0a1a4c418834b08c60eda204c03f2add09762cd86370b624f84a7094df06ea3ed40fa953f29f22c24a7f88932686256c0ff82b707aa54445308cf10faa27043ff802f203d067603f85b127c20644a708aab02ea442ca8094df2aba0dd402480e3008618a412e94ed0b3a067455f88a9058a1024530952529c618cc8359019121a244469a8c632a9608da0cecaab032201fcaae85b102ea442ca8094df29c24f84071862904ba53b40ce8ace84bb010c1ba82c303964064aa1890c833b0644024859b00fe16c49f095010c5253840ba910b0086038ca6f955d06ea54140ff82b70c6608e483593de82eb557403f85b10092064409b8aab04ba53849f0891d27e239a4a8f849b29da251c55f8573059221cc27094e3096601040ba86b3033a06e46998a7c833b545402085b127c212cc1648573033a1b4454180912afa10646848b05112e23ec2a194f917163b2c07f818a8d6718d40ef86951d9a202c775419daa2a0b242b98a6114fa132c0488b0482eb064403f8aab026e012412e85b1123a4fc44a38abf10e6538ca8a849b29da538402093e1096613841648573048a279474d85270a520674a7f82cb04e21acc0ba81c5037253f453e840507fe4d0c43a87bb1fe91ace44288970d6639c20ced515008216c49f084b3059215cc53981c5037253f453e86d115064e34442819d0b762c7a53ed51514c22a0426590b9022e3b2ca7c4a73859215cc5399411268624144628be31ce2363435949e5848a21cca71951529c201042d893e109660b244f5934311462794a7f82cb02ea285e0e281b910f253f4368866d247e2a0a4f2c8a3059215cc2d893e129c229cc43c87bb163d21ce3958872928f166c96388cf0e4e39c4122860505ae3c343bf85310f41126e03f80490c6a064409b859d176a01440fa8607022e090c36382d50a66126a48ec07f0b6206449f094e104ba012409b8aab024a038c764894729da072c4f28abf0ae6285ca71805b0966189c12487011239285e16494e10b2a1cac12289eb2686228c50b8a7329fe0b2c0baca7d0ae61b443ae8a8d02ea1e4a539c8a30592504439f890517c62b6250bc8a30b624f84a708a1729fe0b2c5398a7d957a52e45474a73859215cc368875d0de22a340498d09185223f420e8af92a0e018c85d4a1791460b242b9806528220f5439f890516a62f8c36d908b14c127ae31a866b118a1b143028eb493cb18d42cd88cf0e4e3ad412482450c12181402d92d90a561b124a3c137032201fca70825d1d9216c49f080e3009218d4555859d20d60c6455f852329c6130c25986270ad6545c48ec4f31b722434099812b06d20d7407f8b1910e9148e39583a780aa092218cc72705de091212ec07f0b6201240c88137155654041d38abf2a5622a4a7093e104ba4fc418c94ed059215cc48e94e30e5a12cc3128041048a13cc57489e315aa29f43ca8a8f0a462af248ec573059216c49f088a90b2a015c121881911b61b443da84bd15062c7c0dc809129fe34241658905151e2f8c70a48db8ae60b244548a6110f22a0453e80911859206608b81df1f650c6603f80490c6e06442d881370b3a3d0c02881f5048647f416a860b022e02ac662425d80fe53842d893e1155654041d38abf115254ac07183770c520c64a76825d28da3e1a18cc3a7026e0c64a7f82e123c90c660c880490b3a01fc2d894e127c22aaca80862906ee04941d38abf115254ac09b82bf063229846b8891d29c621d4319805520d6090c16a881901f253f419283d30f5a2faa40cc1910092167403f8ed503de01e424dc0ab019d0e9e555819100fe16c4a808049026e166ca7093e1074e4fc431b887729c63d0c259862529da01042b693eb12fa2ba447f88190da21ed438a88db29fe553c030853300fa48fca7e8a83038a126a46dc59b041a50444d681a90e8a2c249a148198b624f8431284b300824fac57488ff0ada166c53084cb0e1221e4a0894ff2a9e01842998b67247e206243cc1c50372543a43bc72910e7015c12443a780fe06442d893e1009204dc0928377074e53fca9f82e310b7090c122872900b5212e10680650e763f1a2e7c1f905ca129a264c32506420fdc3e544b587e60c82239c1c11e21102638b83750f6a18a49738b5913f909760e58f5a84a338cc53a40c9840a0db406441998e6e226c56c40c9809e3d42058c7c329ad01fe2728049032204dc555807f156e2af4a4294e10162538c25a80c92aba06648858047040e1c641288abf0e6215ac747897d04ba2b245c488d3104a1eb43e18c8684bb5384a7184b52216011c2b58e8f1b7227dc4758719040e425430c8dad10ea2c3ca7e825d29da0174163806311b63a0c00b8379035203645e493f084bb1864885871929c219940fc859d04ba53944428ebe84bb081c02384b527e2017c1bc80db11b6005c150806101ad094655e94e322161c64a4294e1008e2adc26484b50cca44a446a859b27e2186c2778ae911fe09445c4917f220e4a0ca7681a903ca53f42b6840884a32adca7184c9290a53848858047157a1c6425a912927e2)))) (q (q (ReplayFast.packedGroup 6 0x16c49f0863703ee04dc55590a329da01bc77586070c0a1a545cc834b1dca00bc02b951f0122538c3ec84b30ada18949f58db915d227dc47f819b06b221d477194fd00c606b405a419b83362afc8f88e4283370bb4864824512b61c04401406fa14653b43fc81f70b62221446a88cd157e4d0c3e5895b23e215cc3b0819b00de538c39684b30c4a01041228fa705be1cfca7f419ba14653b42b991f10336538c2598625008243149f5419ba3e2015c7d682432a3e0a8416f87d929fe1cfc815406f80ae3eb4121951f092a0d64191887480cb05d403f804903224fc403281a900de540431a88d31dd61a5477281b3035653b45d094fc80df2aac03f85b103224fc4a70806f2216010c03281a927c2038c0ba80490c520de4a6f819b29da06cc0df94fd2a164244a718abf096615b4163892f1ec23b9c04385470126081c71a8a81151a03fc34a91a6833701fc2d8819100de442ca6f93f106f24f8431487f929c2010c0718175009204dcab2826f26861f2c4ad8abf11361a947aa8eb080df01940d4807f03224fc40ba8049026e01bca80863511a60c4477594ed0d2a06cc772406fa7e21fe403794ed036606fca8586b280df16c49f893e10c521fe4a7080e32aca4c0c9da87cb12b623547de90912a7e538c3528deb005e53f4a7f84b310ea193c037820913cd019603f8191155616c49f88175009204dc0cd95010c6a234c032910b09260164409836106da547c43a87ed06960d243038eeb03e2122407c83209027124ca7685b127e2538402193e101c6204ca7184b30c4e15b480c890d1b72528c8498a609027124ca7685b127e2538402188d30c6a165476e846301f253f455f80632a760b1c2b98d01040607fc43a84b529fd124e2d893f129c2010c469863527c2038c0fc859d2aca40a45d086cd0c9e03e4a7e86070c0a0d2c40f951f0fa20d8419083f3077e53fc0ff806f20da059c2dc93dd12290196555819100fe16c40cd950129c24f849f88175009204dc18d8ec9157e0c44a7685730926538c02d84b30c4e545412184f305420b7c57494ff11fe01945b2449391a618d42d885950e563b744f5882528ea091407c87d109263baa188caab00fe04dc0c8817506362afca7085b127e23b2402488d30c6a4f840fc859d2aca40a429182eb0d9a4d0c29594e307de1a4ca8b84b30c4e15aca7f94f90e7e1d844448fa6833701fc2d893e103224fc4a7080e302ea012409b87f90c520c44a76803d0336442c1bc94df203224344848d3516f2204c43a86a5099235443e580f9063e2724a9048138f72080c11c8317058e0efc90b419b826e0644024807f02ea0c443fc819b0d674abc02d824283371fe403f81910b624fc40ba8049026e1654319819b06e221d435284c90f9603e446681f11a1d066e555807f032204dc0248175062253b41e38abf0ae618cca7085b127e200f49f0862901c604ccac2890d29fe2c9416f83ef0336102424dca8f0da22a32204c5732b010fbe299853104d90c462d893f127c218a43fc94e101c655949a187cb12b61a9443a83710622442c80c8dc11d610c46ab2895b0c521fe498193b511aa538c6f5864f13950676265952e82eb2aac03f85b1032205d4885955d009204dc0ce863529c24f842048e692a3e0d6c3598abf058a54ec46d94ed007e15cc188859529c60174259849b157a081c1f7823929fa24d40f58be302963634303949b29f1126e26594c48623538446d94ed007e0b14734951f06b616c49f0831129c61cc425989eb2686228c4814311893615cca70803f058a0d6c2d893e106222af410384bd07de08e4a7e89331daa30d44098a8286230b141ad94e10da21d7410d83112afd236e1628e692a3e0d6c2d893e129c218d42ce81f5239a4d0c45188db10f2538c2598903aaea2af410387370f76345243cc1f50b3a014c43c8fb291b71674017804723fa538c43cc6070c163d3429584fa8d671024734951f0b624f84a7086352216233c35994ed007e0b0c43c94fd01d2018c79088fd15f2236c0e290bb2685236e31a8879119e166c2d8866b13d63c3439286070c0a01740a48fdf103d21e60f58cd48d67166c1ad85b127c253847da81f52a7e2e84a7c8b091e321b34a7f94fd08364d0c32792c9056e03a403783d3111a350484481af150110262d893e129c2442c9f880e300860dcc2048abf058a54ec35985670b2a1674a7194ed0c4e072c88146b3aa760b141b994e1008616c49f080e30c6a41ac3598abd13fa081c25e8933125a3b9c6ca8b7900c240642dd8d150e6a1cdc39d934329fe09c41df8401062e21d2359c63520d60b141b994e100861b44188875d058a0dcc2d893e10d66547c4e3821b126634d46ca89712582121419b957f0a76338a359c7ed06920d2c20680ff090a35a496044098b62442c9f8837327c2538407186350b36233c835840929da0164161846329c612cc2b690bf0c4e2af480c8ae3295d118e3928e2313a910261b994e1008616c49f080e32a7e2e84a7f94fd03fe54641e9951a84bb351c2dc8d44833b2aac03f85b1032205d4885955d009204dca8094e127c206749f8825d157e1cbc23194e30b2a3ab4a768409093707140dc950910f110262b994e1007e16c49f0846329c6165445494df06ea1024aa294ff077e240c9a1866b0ea248fc13888db00c24502231c8a906ea) (ReplayFast.packedGroup 6 0x13a62e284e8a1c700d412e4c8f839219545864c518e12411c40145b98b7213b2032c37700c930ce1e68c8e92ff25fc6288c32a1bf2c9405b4ff9936e32843138039252e3fe2853cf8509dd320e16d8c829feb00dc11b89331b2a3fd4853413786e604dc92550c5804e4b02861c03503a222ac2c18c5112fe1704a3e497f8c3e31444bf4f1580763c5447f80bb004a008c5f54f1580762ba457e8f14a17b2fcc41950b98ebe273a854c7dd1879429e3138d95165642a4099509b838619548d143f1a5ba0fc284ac629213624344888db92129426e314813320a2171c9f940659156073c0325099820206cc9604deb8e1637aa84acc63251e13ba5ffcbff0f153ace1628eb2a1131e545d28b06a1032314974507d842e4e2a838c04f055e424c596932480c70ddc4558062a0df1f54696506b889a20ba832c10d20bf23cc4b2833ea03b407409750538e7a48a2822c1f1094d410e08387dd025e17244014e5f895618944548e5ea08322744034ff38f623fca81ecdb91c453fe631380391ff13f7e4558fdea0770704806501f8d8a4ba433c501983864032807c69f23513ffe3af82af17613f7e25585751fbd3fe64dc89b71b7232842758ff580524b027efc651039e41227dbc691171216447db4fd18ee249ca7dbc8d303f21b327d2c8bb25c53e4601b823715c234ca76dc09f1db53e1ea9482369edf00dc04582ad2076492a7b3c62920a53d6e0e68e429eab18a449989351b2a318c09981310b923bd607f8ef510053d463148237265224cc49a87d31b2a318c30792d501fe17240974f4b843a0b0c11b4f41926624d46ca8c6320a13cf6381875b228a3fa279ac7030eb632cc7f44f2792e2252c95d4f25934a25226e8c1df1ba13c860dd8b709e232c946dc91cf016926f622089bc9e1f07dca144f0b883a0a324c1c70d13053bee269870d043a338a767cecf0b1e233c9774ecf8b1e1a440f586791e193b2646793209d8f01b479b4ebf8f621ffa75cc58f25dd3ac610a82ab046d3ab61508bc293830e144e04e9b9f4e1bcc3fe4e89926630d405a4e5f8e0a397a741c6f527a139b616284ab0e0a22a431283751cbf397c2748db915d227dc4f188050de62ec272fc6f50df2451a72dc3591005385e0e28e169ca31d7c5d84e438ca2468a6e8c4551ba138d60e28f6e9c6719bc9c64e3183723c2a703c1c91c0d38ae072942e9c471efc07289949c4300c408090989c2f01ac8404c3f8f1e30fc7eb4deba6521bccabf4dc19266365495c4d9381ba04a26b8c23f094935a687f931a9a8f331c0fc8b009a6706dc7154d1f9e0627e2688c62f0e16347c9114983843a134c4c14d0d8d2e16245f78b409a131ddc94c4aef998e07e45774cff8f6620f2678d4b112c9307e60f879499d30dd43ff4cdb8dee1e3a65cc57f17ca3c1a655cc631e0d263626b802d12ee17bc4c64ca98e061f6c4548cec993302848ee4c9597ea5372585c37525a22ce45854c93913a455a5ddc579177532461c486c7028a1a640914c879e6a38b262dc96512964cb2618c7f7103530b648293d717c63cf2614c417177d308e7b38447246d2af60e28abc982711444174beb807638c25e8c35519bd2f263af8b549777071c0358cda976b15ec4508f8e84df07241374b8d8d2e2d025b2c51f0f1d2d5669689df17612d2663682309683199c45986c49647223c4e74b2185a644aa58fc74129fd2c6698785cd1d852c4e1d98156960334ac2e68aef918247b2575c769139d2b6e0968bd102cd2b6622d829e95ab06a43664acf857e417a561c8a9139d2af60358f3695031f6c8dc4a7d8c364592539cdb90352243488f4a179c0a3e324fec2c7046d27960518cb8939b134477d49c98c3633a24a3c2af231924be623911e923b229c1bc82c7100a27cc91149158e1a4c6a481d06f223d236e2be81d10e0e27344dc94dc902722b4162908a8933133c30b870509e236e448689b90931151e2c18fc889271c1498d448b8386381a244c6a30eee116c441431f937636540e794cd0262143c2f886b886230734913426f8af61964a6e419b8fb6136c30e8109223e243448888f318c61bc44024191987e422a0bac08d059202ea09bc623039e23fc4828ca1164e04cc2e191e681234db4960407f902a3512032d03f07e1018e82091e680932aac09b8191009201fc2d8817500ca07dc31b8b9529f2018ca8088d3294e3bac30386050d2a052c75a881f1dca00bc380806f23120a8411f819b0b2a21e466b89d5239a53b4a7e8abf268602440d685730ec222246b7419b80ba327c398406fa01e0c7c07e406380fe0124032863702ea07dc2d881370ff201bc885806306de0d8c43a951f02324e3c1a586051dd6233424587cb0645018e03f8191155616c4037910b29be05d40248065172a53e4a7093e10c6e07dc09b806329c612cc023862527d636e44fb819b1dd6181c302834b0296547c02e87d92aca256c401419b910a23344ad880680c701fc0c88aab0b6201bc88594df0ff205d40248065172a53e4a7093e10c6e07dc09b859510f253b40cd8f0f1dd6335c68786cf1dfe0364303860529fa03f49a187cb12b6193c772834b00c606b419188872a3e0efc3ec8c12833700fca6f888511aa233455f895b0ae61d84163879313c62bf44f982390ffe081c3ea8a6080df064403f8175009201945ca94f929c2)) (q (ReplayFast.packedGroup 6 0x4fce3ed93f2a3db036c0df9588a207186c8f64e838aee1c1425794c11d06440a9ebcae915fa4f5c276534d8fd6207a8fcc669173d45262bc9148a23736e44868a749d7b1c340238d351d7a446a8f6c4af039640da845c51b2115126602284989d671c14456857503a2019c020934c91b70b248f6431f8af60b1445687070c2e073c021837323f23acc18f89e8902715ec969803f120a236c5f1851b10252d6e1b9804316b54f3e008822ea3db184c7a451d98d9a173436550ab86ea1c2c8ec504783de19a48f64ca78e12411c65390aa9bd71c2c6f54fd18d2e3f42907cf8b0b9a31da823c70b194e411c9944be5807a2f927a4c1d1279d39560e18c1c97cb15ec03381cd1caa2f9405e4d1183fe0aec3a08cdb99b608ca48ec1cd0086019c90745818b023d22317c62f114e1c2c163891d1a214ff610b93fca22f00fc0ff9116a7fb1dac67153fb8ee60a7a194c3f501ea0ca29fcc37912a94a1e2be9286a7a31c2c1b193d097cb241428d8be49c6f1a2c71b53f58aee3d229f9c61d12aa201400889f91b2a3cca9efc7691c514f760f186950d9933463b08cd09ceb0de43188e74a7af1bf469853d184361f74994491d8df624727b1c70b06c6086c3ee880513ee34d46dc8f6304694f3e2579036a79b15cc0468033058e35ba9e5c57700724eec57192c0a79336e49dd505183960b2438183771d3a24344fb9050a70f07d49c350a1858242829c9c57f0ca2188c9c946bb8d7616dc35e538d8c524b9a97fc62327194236451908c9d77188c32892fe937f19440e78623137d37ae75d8deaa78f221497453c591a649329e0c04f28f24eea48ac03b0c3e24529ddc4ab21254e4e0e686bf1d3a26e29c6c8a10ca6073472a537b8a824dd629e818a903b1fa4457881ca1df43bc43f501f8d222e2480f508d8cba1cf4846536d986a148405e864f0352154a9b4c57f0cba1cf475050a196d625f44f090a109d94d8632e873d130d4d366168e8aa697225c2424e55807a395299dc9870f2a000c5d391ce97ff1c142908b6b13d225f45ff52ff8e7a378c7115265808e187c7e4507d8eb62ec2826c1cb24c93a6e57194369857234c8c481f707f60fe433c8552965f073403380430c46038c826907d165d13a60f4808089971c0c3ae879313d22cac31284cb09d230aa081c4190205394608382250fba4d1a653cdb9165627dc4998ca6925312e430f903691f31c0c3ee92fe84230acc728409b8afe0b2438188a900ce12e4000862509e630b474d8e5f206e25f46dc8ae9016e423c1b581b913ee278c5d886f30ebe1ff404d85c911f223644948210a46f188491b53378cde4c1a75dc6f70df63aea736c5771cd94c960308aaca62715fc03393129f4319743d8873d1f414c4e16383791bd14c46418884ca61b223c79a53078c6e154a74dc7030c4a13cc6dc89f70b82146c74d432f865e34b2981c7b920930dc4a3247fb8c42424c824897d1b72267c48687faa5ef1cd413551a7806a469a83ec4b320f94bae32990e4a5bb078422393649bbf188432a81c91bbe323a049c0932659438602084b321c132b647f890515d232b2965c03f05865362951c14502960e6407e52998d1e262294bc35504694a4607682030f720c5a947c3930d492bae3ea8aeaa51700cc1ba870b1e95499625c8627206d151e0208546a4c3038c0e68ddca4b7100c19352538c42019c01f82c3246d48560748fe68e430dd43909214a4a315e43138de8a4871d24667524191ca24cc11752378ca215f40e888ab1ca92fe63ea889117f148d634f8ec4a4670fe4135522f8e6a2daa81bc579206d48a6348863711921b3281bc04100ce40da913c5c91dcd48764f88c50a42f010425980670af2005c475904ca12b233c3664c658e1218a4099909512221be46325215915625fa907c57d29b5481e31884af0af213ca83ec547206e25f411488d8965b1c342bc907d165a424a4dec7710d3a22fc4de51e793e21ff22a3c4b30a8d4396310889d21c9477631285791f91476610b82ab2651475e259872109e5401e15b900680c7194431484ab0aea018a8eac771240d470e31480e50f7204cc622925e90db11643f8471f89b621b203fc1cf115a18b401c84cd0ade1c7c49882c500fd46e601393289893229c6244fafa31a277a12bc25704aa370a7b3cfaf0b823d9a4dfc9bf23cd3ebe31183771ece4b542e18faea35f244409951ad8e0e4f3a6d5c5711b55469e384931aa347045c30751a18ee643525ebc36f17ad1ade32a86b6a2e323cc8b8518d8d0a025c4c44f2b83c23caa1f8c8a707e145b64538bfa9a8707f46a18d4c93fb1c1c4fe50b7883242dc9a65165844a041c04851598b724c028abc1cb1e29171e31384ef0b8e04ba025c63100950a4e14980ab088e1dfa6ddc6310e3615ac6dd92e6a2a34db409751478ece4d1a4fec21d13f945163b3906ea28708943ee8d2ca17b42f440343b3876620ba89fc629207631147f9512b8faa273a7b4c70b0ece3da2615c70318561e4a88ac8a32229417681d81c120b944560e091c2a22315cc019957ea213008405d404ba6f6012a882c1e1094935a64508d68931b26342f585f11bd921b643685490a9a4cba436c4db0dfe21b49a351038e3e0b143c951019b7213aa87ec21d007643ce1ba9328a1db19ec5ba4d458ad61e4c6a289e90bca153a2e2c7b32561) (q (ReplayFast.packedGroup 6 0x10c30e90ab100a2a344fb8d35182e530455f929d281e53b40e593f284cb00043688aa70b622ad43ed821729ea18bc024858917de03cc46f94ed03ea014c0a68b8f06fe048c34c809f1e9a035483086690bae0214132832691bf0dd4000870b00ce00fc16188df077e191ca7f81ff222e24b469a8b4f12e2098c2438749038a4d0c20194fc91bf0c84193837f0f5a34e4a8f464785860dd400083ff080253f49a18663246225c44b98d3512322d740088e168c5f0124449889f096753e46869342842f0dd400086d10e1601248d88e2f115627dc5928d35182e4b4c10b94c129da2a3494e8abe85f71b4400080650b622ad45538a851582012423684b314f20de4021861d05f653d45f785890c5e351c0fc8ac50c8e2afc4478f3d21b60a8415d8a8d29fe02841f9826b05321d4c2af86670d8d191e0fc8589241e235468e85610abe4a0c2ec85d71e364c8c1938267010918be000804908da1b445608aa7150a01942598a7905f653d42c48bef0b622ad430e83790e1653b402c862f157e1cbc98985510a0253f42ea81f1172118be00094ed0086235494194fd010206fc58b890d1a6a445ca7f83f305ce09a217dc6d1000216c455a861d00860de431794ed0c8e2afc453857b21b637ac57a8a8d05420bec77246478da200042d88ab50c3a010c1bc87db0e16012494e954d151a191ca7f81ff0546255411a889d12664d0c6ca87c907ee518c19380f529f9191e178800107e609ac134874d00ee4d0ca7e889d188e518a317c61d00860de400086d10e160124317891d157e0a8415c82ad29fe2a341f98775052e110c5968fbb1dca4d0ca8f810511bd12ce3688001158201942d88ab50fb62a9c542870b009211b4079864707220c941908b0f0bae1f242ed83f329fa4d0ca7f86630e9212cca7a858903ee34745c8872f09f112ce1c880f3064a1f249a18321077e1eb48d88475113a3ee2032c0010da22a14560870b009211b42628aaf0b66137c03294f517de16243488bdf09f200bc39784b3153e0dd4a078dd114f2016494e954d1ea234c44428de195aa3d526e8c375005e000402486910b121b445f784df0e16014ca768de1109239d42dd8ce91a7227dc4f9951f1a6a25bc1bf8119068e085c2068a8d090a37447364849910a227c36286cd268604e409f832510920c8273ac37500921a4438586d126524f44402954d2a3e27cc1bf8119068e25bc6e8840d090a39b60dc8ee49bc31f4c3ee8de10c1d12ce787933503f20162032c001009211b436885b309be2abc5428ac10e162a9c2598a9f06ea22ac92994ed1996367c53c804300ca073c2bd8f41157e085ca044d9f97d2014c5ef44b38da200045578aa70ca22b048d8804908da16cc26f84b9098a2a1438584b314f20de4071804321ca4d0c1fb8b2d29da332c6cf8abf0e5e229c2bd83f121b613e40d481b7151a17ec30091a91dc9367e00086d1236229e455784b90e16038c328837921ca4d0c1fb8b2d29da010c2d982f1194e40cc3d686a5064e0dec07c951f1b3e53fc0ff80732ab5367e3a68272994f01243ea87dd29f226f4a8f4b2d80860de438580010c5e247455f82a1057253fc3a6826a8967000402486d10b66137c5578ac117d20e4426480d901de4e7c3688001154e53f40388651236212e4a768081007e15f40e3906926864cf43d68c4913ce2afc0ff913d29fd085e15582171a6111b636880010e6611b42d8804915822a8c5538a85156a1c2c30c8047099e38b43ed8db9165624344fb8933096653d45968a9f06ea52f44028abf1126227c6ec940f29f24d0c6988239237655340ff82d129fd2cb600086d1158216c455a87db008e1864385804912fe29e41bc94c71006547c3d6837b22320c9407f8d9e92ff03cc321839103ee0c943d685d70ffa22142a944b38da200042d88ab5099e1c2c30c80471c5a2cac4998db913ee24343ed84af0aea12cc54f87fb86ea38ba259c0010da216c455a87db008e1864385847514f20de4a3194c71cea53f4a8f87ad06f60ca223ac0f307220c8419283f70f5a4d0c44e87fc88db1ccc368800115822a8c5538aaf150a189425980471cc225fc53c805f06f21feca7a8b2d153e39b455f8dd9281e3af465390bf12e2227c236847503824d0c8df93718cde53f2596c0010ff653d407183790da2398402384b30c4a1c2ca088ebd194e42fc4868885035204bc07f8b2d157e15dc838930d27822a34a7c821b259e547a596c6d1009237649b88c8329da2cb4546541180921b447ef8abf0aee41c41638a8d187253b27efc2a10092376446a8c830f522a342b182ad18be53b23fdc0e300021b4402384b3009215d43288fdf0ff649945978e6f038625f4a7694fd1fce4834a7f497f80021b445578e61008e12cc56086250e1601244bf94f51ec62a7c1ba8e6d157e3764a078ca7110a4bbc99081a9206e53b2a07c04905860aaca769409a53a2a327b1c00100923c3c1c88abf099215dc07794070cbe53f24bfc0010da22abc730804709662b04312870b0aea19449328db913ee501c54f8375115638bc4bf81bd1ec61f54772951f254253e2a03c4b300020e4426480d91aa2565a989c04301b606fc9894b11915a073ca668b109a93307c243851b1a91446e88d84f29b3303d433481ef00ee3662907c1f9241d50161b994e8a1d301e40f680f521d1) (ReplayFast.packedGroup 6 0x38c31393bb0f5a1f146dc89950cba4d0a19ac8d31e1e07dc3988b930c1a3ad2057c6d100022a9c2bc803f00ce02b42d88aaf097246ac3288547165e25f453c8af916d62ef439a94fd010203a40e38fe71252059ca7f82a1226d01961fa833480c70fd482240118002099403286d1000201245608aa708ea2a7c03185b3156a1f6c00894ed015e332c02a93b5157e47c445488db14f20ddc30e880513ee27e460b8d9504222a3416a80a1048603541be81a92a3e042c72b48dba76a2afc02a839501e62fa447c8321029a1eb43e483bf035207d49a194f50cae1cf42bd83b0815f000403286d1158211d454f80630b662ad400894ed154e01245518709095e186426780af14f20ddc0228251297a237ca7e8abf110a22ac4498e0529ea411ca7c40af872a3d0a008c0010da22a9c46d94f5015e538c317893914f20ddc0e5803d0c3a004455f91f105922a0474e89f680231b440008aa711b653d405794e30c5e24e453c861d007a072c1bb80670fb60124008837d2a3e042c6d189071222257c63188050de24e6419f8103151a103477287750146322a008c72906ee0004368862f00921624553824505420b8c16b94ff151a00446db94f91a1a1dc445e8e628023000406c8011064a0c843e483bf12b7490c9a14939872a03cc02b845f11f2090c124832121ee2afc3d687c905421c041df94fd0afe4d0c829873d0cc63552057c7db00021b4438484af008215e430c84cf09e636e44fb893911f229e41bb81cb015e405c128889f01b253f492d934292731eb43e487fd113e4d0a46dc0010da246c445581d10136538c46d8abf23e20b2460e8be5268629e43e488f9872a2e6a46dc57d03a222ac03380010092117c53c8377007a2bd449c8ee505420ac454688438eea028c14c445f872a21da04dc1d100021b448d880490e1212bc81b88db13020a841588abf010e4b0c546406380021b4423a8a9f154e2b0402480650b62131455784b9013653b44248a7906ee038c314806300aa4ed426f8abf25ea22a431994f5039e19442bd8e4320d226fc84789b52686000ca7f8b6b05c2100497b40638da200042d88aaf158201940248aa708ea2a7c262809b29da212453c862901c60ddc25c8aa3008a018ca7a85910d22210c1be951f0fba23e455f929d151a088422f895b0352078c0998ee5120e257c081445faa3e1b4454682210fba01242c885b1155e18a454f83770bfa180422f8c650266224c48394f912be47540818c21813e3b9247cd0b31afa23e2421c0010da216c45578475153e2b0455380650092131404d94ed109229e4551806329ea1c241bb8c2110862afc39685771da6397a421c00100921b442d88aaf153e018ca7a86910b2218a407183770972210c4ad4c21808a18a40718377097200040d481ef202e53f407c850f064a1eb4817495b8d9a1b1c464864f25ae4d0a421c0010da2012494e85b1155e2a7c03194f50d220114384862901c60ddc25c85fd0bfe18041a5845f202e3194099850f110a224c44f8911132e53e49a187ad0ee221f47f588430645117e02486910b2206a40e081b529fa3b9404f81a70342475422f48498b620e540288f430f3f2fa426f92f481371b4400085b1155e012404d94e309be1e7c53c8377039600f4071862902662444593945329ea2fbc2c484f90e522afc45490508f3f12e400086d100920e5443b805717d22afc12184fb23e222a42bf858929ea46c490086511372423c60b94ff04220b2c546409b8da200042d88aaf0af2026c53c837721c1026e00086d1009214e411385b1155e010404d8abf097247746dc89b928a653d46ec89f70c4a1c241ca8bcb1092090c12482a10f3e40dc0d492ee9093012434886d11bb216c45578849184201243d6895b064a04e4914447580021b445538ac1009201941c7847505d6428c121824514f200bc02a87010e5a2a8c318897f0b622c3c55a94fd099e036c7168db9121a26e458b94f503f2483c46a855f2646129c94483f70ead2c5e0e185751efd25fe1c790a309921a9407c806f0f96232c563447580ca0e3c00086d1154e2b0402494ed00ce11d4a7a8b170b662ad458794fd010225fc5f78589078e2afc2bf8b1f14f200f406d861d037e2cb4a8f810b06ca379cac282a120aa53fa596d119023e079421f8d2b0fe20d2258fc38f01e6015c89d497f8da2000456087db071e012455187090c3212bc020857909e636e44fb897f0d652c5e000847529ea01941c780490b621a442648b1717de162426f8bdf00ae1a9407c92c50f952c5e032838f0d661b440008aa3154e53b42bc85b1155e2b0431284b90e1201042798ae900ca0e3c264847529ea019c0248f0f01de2afc39694fd1d6e2c7c9154475800253b4032838f0da22a9c56091b10afa2cb41e38abf23e2229c58b85b1161e2ad4a7e87db0cb2071c74a89b7136a27cc57c84750ffa29e43d68d5923d92c5e2be800115822abc26484b9162e26d47ad921b14f203bca7e4b2d8afa00043688ac123620e3c5518709095e0104279897d1b7227dc58b85b1156a1f6c23a86b2962f2b048d88aaf0992194406c8d51133d237e30e87db0e1201142678c8688db169c8a542fb88860a5a032c00100ca0996283804880cb1b44000846d00922b045538a850e1601942d88ab50fb60bec54f8375042e53d4317826514f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad46178323064a29e41df80d90ba603d42ec94fd00e22a9ca7683190a462afc55184af008a186c2bb8fc912fa36e457c890d1372058ca7a859120522a7c0e081670256198c08293431dca078ca4a4aa780e200441cb80010da20c9406c8323077e2ad401e81bf155e2a7c5538abf059215fc88180bd29c623f4482872b15f22f8c41291ed110a422a553c0010da22ad43938aa7048a2084412815f05c60b5c3e98885119e2b14a7f8a8d16ae19fca7a4aaf80e20efc1cb800115820c6c1f99343157e53fc331857f05822bea553c72717c907fe2828011015e0e5c3688001098a2aac55785b3097207fc54f8aa714f2322c9a1865d1a220c642918abf0ea62a8c39e88a30c4e1c142bb933b211e43e45ff4d1189720004a768c8700ce00f40e58abf05924da2645c7c5064a0c8c20180f8990f1c9c9228b5b80b60922553c6d100022abc25c85b3002202bc1cb887315462a9ca76831900a22afc1218ca50e0a15dc15082e105aa53f4a7f8a8d00e2197c8424aa78da2000400880af072e21cc55181ff153e2abc25c85b300ce15e40208aa7157e0b2484693430f8a0c9419180ef080253f4a7f865f038a416a553c6d100020044057839710e62a8c2828aab0e4e0914150832929ea233c76787c520710ca6368800123563d220ffc6d1000214145558aaf097216cc00880af072e0c6c5608abf2686197439e81ff14f24a3c07187ad065253b41758fb70a46090ca7a8aa3005e46ac2ba958f27750ca63688001155e038c25c85051556019c01e857f11ee2ba44c990930c22188ca7194f50d2216249e241ff800202bc008839706362afc56093430e7a1b44557865d0972428c43994ed08ea2a8c03380410afe53fc38290a0815f00443688001015e39840248aa7150a2abc55a87c706522a7c0c28c2f14f20dcc643804329c62e1c5ad94fd01b650140ff94ff1916070479994ed121a32846658d35182e25bc68894f51a3a2afc383911529824d0c44b8d0d29f1347639288cf05d2209440d87a907021dc43fb4d11808607041b980db1e66242457c807100020c7c32c8abf02ce0ba41df83d719b309ac664c74d2685322e06d804306e60004368818500ce072c64594f51e6624344848b2515f202f42bf850f157e385c0b388cf26860efc333874d221d2d6e3688001002230bc53c83730f8e03d4192832707020ffc1f4951f29fe2a6c10d87e70216103c6648b5a9917072c033804306e615f49698617123a23fc6f486f115fa4f3a643c37300221f1c00080470e1a133c257861b1c5a094459594fd126603d44e383250702547a617c39920110ca600086d100221f1c553839315820ca48048ff706464d0ca7e8a7901b2174c2ec83bf07e6198c03894ff0eae07fc3a48c2f29c63194a768ccb162e40a455f94f50e0e0aec30b8e5498cb07fc8f682b92962245a617c0430e1a133c257861b168e13ba60ec9bb04dd2f964128f3b10412c5e39285a51dd12bd639285a51ad926fe30b890d13723df20b5c2f108d9058e30980db162d02be00886d1000216c42628049154e2a1455780af153e058c26f8b87248a2afc383816b29da332c97a8d9f170600bc53c80e306e62604a7a869115da26fc06581ef018e53f407c9007064a53fc3e2875304d92bb61c08817101e4f7408e860e937f1b3436388c5102219e41928173064526062bd88ad137d05ae00086d1150a004402485b1098a2a9c0578a9f02c6491455f8707170e137c0c28aaf097202b4033803f0afe42349a187c502d653d43488589118a2f7c3668059027e04e4192416b8f8a15fc00084b903a21944456905b272653fc53c840107320c8a0b1c0010da22a140c285b1155e01240088aa3008e058ca76898114f2017c071862706e63af485f890d0352073c0e081b5025e53d4a7e8ee501fe18d42c88691013e0684363816b019d2606386804700021b440c285b1155e012400883991cd2547c10d835b1a6224cc49a8b2b17c624a4a7a93211d9222147418abe925312e42ba9264830b0b14a078abe82c700043688a8515461c3402385b1155e12e400880ad00ce0b0c2bc805d209a29e41cc8e692a3e0d6c9eb88ff1c6a02f4a7e81a9185d02be00086d10b622abc55384b9150a0124262801107262b049a1865d015e137c9228abf0e0e1cf40b194ed1f6e332ca7a8d9f170615ec4508a79251e204407186230f5a421c4ca8ddd077e305c0d484a705422ed20b1c011000201242d884c5015e49145c384df0da22abc5538ac12686197454280ad130224a4a7a805919b102be36880010b622abc553801115824d0c32e839309722a140248aa3015e011c38694ed1f6e53d42ba91ab24ca25f46dc8ae916562be448689e312662f9417888d115ea01940d481f303c253f45768a791dca01c40748163030a04aa5f2c00126861b445538abf0ea6516c5da8d1121f12e6e1508b2f84da53fa57ac011072612e400082f111a24a2403294ff242a53f2560c3930f8a4cf24c0c001157e0b1c3688aa70afe019c2d88aaf002219444948a79251e4bfc3e2934292531b440008aa7157e15fc383803f00ce02b400883930b622abc25c8e692a3e086c23a94ff03fe1d0484e447587260fcc190832301de1f140408fd8815f00043688a85007e02b400883930b622abc55384b900922a8c02e8579015e53d419a8a79251e) (ReplayFast.packedGroup 6 0x29fc55d8663038222945004a038022298400083eb2a022a1c05787c7185e4fc42078aa10c8e1c645528b870e262afc70e86d50e020dcc02180492906081c53b805900ce0b0c0e585030a0217742ae855b1fee0c9c1c083bf1532382c5478299053e0b442068e0f29fd191e1b98043015e004453080010092520c25d8207140629dc5ab82391266191c19380d901ea356447246478002004402494830c8e01cc0388a9da9fe0ffc53f4647877e00445308207008608e44968b4f00020124a4184bb1ba253ac5658a7f0e86191a501c3730086004453080010092520c25d820700ce0b0c0e5823929d63b9c680892d14fe03642888b4f064e0efc323c3ff1651103e000801114c202bc61793f100861f1c02494830976081c1c98ac1161e0c8c1928acb14fe0efc1f980d90ba617643a1866300e253fc00b88f120da31942b381c314ee40a455d43eb8002004454380af0b622adc5308049290612ec103871714062a841ba8ddd00864fc40798de715961f241938001002202bc2d88ab714c2377402193f101e6081c024948309761c5c1ba8de715961f24192837f15321f7c001864714ee2d5c6128aa5077e100420183eb29fe29fc54e874704c6103c49f8b0b12e22aec317847e9bcf1d0c3d789851b6d377600080110c8e29dc5ab837514c21c5c05785b1156e0124a418207047224d46318db715961f246e8807300e253fc53f840101ea0c9a6e8c0af0f9200445308207047224b45a780010092520c25d8ee701b20c9c1df84011e7e53fa6dbc89f294130960088a610e2e000405785b1156e0124a4184bb040e011c30c8ab51ebe08e43d686dd0f5e144c4968acb1dce2d3c06c8327077e1004594464786ea00445308717000202bc2d88ab70092520c25d820700ce00fc1618b5d1dce24cc496893501b230d45a78c6325a62aec5768aa50c5e4cfc3d686dd064e0efc3238b2984c653fa576c6190af23d7a501c01114c200045438717015e0124a4184bb040e280c5768b2927e23094030807329fe0fcc1728268984b004453082070e2e010c1bc8239126a318c00085b1156e1874a758ee714fe03641fa8b0f064e0dec3d68c2515312bb60088a610e2e000405785b1156e0124a4184bb040e0a8457694ff07e609ac1348afb0e6a018403b93f114fe0de4021861d01b623647e389090f5a04bc191810b06f62a62594c00100220124a41839116522c3c6acc07114fd3546484897d025e17d47164afb872203cc1904aed80920aec1518afa940700445308001150e1c5c05785b1156e0124a4184bb040e29dc033803f15da2a945018b2927e201641bc94eb1dce29fc06c83f5064e176c69c861d123a2aea69cc63f0b1219a40f88be5972213ea594c01114c20004024948309760e44079832506421eb43e483bf07e62b2ca7f87431f9d280e008800114ee02bc024850705420ae450194ff01ea0fcc040826895db00040088a8714ee00fc53080492906019c38b80af0b622adc25d820709ce18642bc8e8f00ba25f446c80d914063d7c740835106f206a419293f10ba20532501c011000229dc05780490a0e0a8415c82c7055a53fc55f8a8f07e61dd45cb8297088609a4190832702b2123404085d702f102be0088a6100020124a4184bb0a0e081c2628ab10b6602bc5f28aa11aa22ca453b8b5717fe2a9426f8b87248a332c97a8abf1706367c01787130e724fc468a8a030f762aec565869115da322a5ffc4bb040e1c640238d390b7a16ec5ff4d39840e011c38c823912662cac25d8ab5239e489a594c0010092520c25d820700ce00fc1618d39154a491455f87130e722ca42e48d149a7300fc03384bb040e1c642bc8d389aa300041a8837306b64fc47348a989a733d7c2de8ee697cb02bc2d9800100222ac40248507098a2984a4184bb040e2b04565865d0e861eec5f28a771f6e2aec6988aa509be49146658abf1b3e1c4c9f889a101c6188c4cc4d318976081c38c80470aea187c73c4be580020124a4184bb040e019c5f28aa5248a2afc389857f13ad2f9638c8aaf8af2275a057c5b3000200445588a610092520c25d8507040e2b2438b87b5015e2a841ba8aaf14ee2d5c5f28aa509be332c6cf93f10086038c5ffcd150a3e3b9a5f2c7b50e2e12ec10380470c4a2ad25abc049058a0aac57dcabf253a2a3a55acd150a223d7a557c37500022ac43da87170b660124a4184bb040e019c01f925327122d741618abb27e224cc68a8ee7165630d428887430e7216f405e91d715962afc0d48aa51c3a48a2057c01114c200045588ac90f6a1c5c2d98049290612ec2838207015e2a9426f8ab51996367c9f88043155d2ad60088a6100022ac456487b50e2e0124a4184bb040e29dc033803f03fe4fc431480e31fde279a0ffc00100222984024948314ee019c5588ac90f6a12ec2838391099203640778fdb1f8e0204a7f873507e609c2057c01114c200045588ac90f6a1c5c2d98049290612ec1038047015e29dc0ff93f1155f038c7ed94ff07e60b94553c26b04d21cd40308fc683ff0044530800115622b243da87170092520c25d83911ec6132455d80d90ca215d4acb40af800200445588ac90c4a011c53087b50e2e0124a4184bb040e019c2bc94a312fa26b446c851b01c6501c9f84011800209940008aa9002202bc1cb86d1000207fc2d887c70092)) (q (ReplayFast.packedGroup 6 0x2c9da8055157e47c439c88a901b653fc1068073057e379c56585f514fe0f4c0e08cce81b70ddc30e80af0022298400082e108ea090c1be8a9902162cf44fd89f9000a4812005c849002200045648a61015e03a422f94930b66236c9f883770c3a099428484bb154a2ca4022800b29fe08346f38acb0bea29fc06d84728beb1f2407a925a801701141bb861d0022298425d80af00020b8423a89390016143c28985750aee2aec55f8d990e9a29fc56580db07ae17d4128400b815e0b8402283770022298425d8001202e446c0058a7f0d6625fe03b8268927302bc17080450022298425d800104da09cc135806114fe0efc35980db04a2143c2fac5f515b5236e1ca8f4310ee236c4548abe9093117c0088a61097603a4057800115922a842d9838f21460bac122884b161e4fc4121870107ee0fcc53f802f159653fc06d87af1fb5117e0088a610976141407480af000216c44ec8aab10924fc456480e30f6a18a422f8aa106ee246c9da84df00aa2afc97a91f1115218cc5858bfc9237000456483770c5229843da80e30976309455280451fb653fc1708475202e143c4e54475839e07040da8abb14fe2a0c2c8809f25b5117e1c782eb12fe47920ffc71105924522074c1ff002203a40008265015e2984554949314ee4fc42d984bb007a117c3e383971fee0c8c2e980d901ea29fc0df84750e56091441282a1123615fc2be8abf119e2aea48dc00104ca2aa4033801114c212ec05e8b4b11fa08343708b6b11e353fc331921288eb000453b8067154a016c12482430e020a848a4445f8002004453080e903fe4fc453b803d0b66524c1328aa9015e2b2422f847506fa0e3c54c8aa1039627ec455862f157511d60ff800104ca2aa40749493002229849f8845f1592187453b80670b6602bc23a8aa106ee072c42583bf11e215fc2be8511157e2aec394862f048a0a8417194ff041a333a478c3bf039600f400082651552019c0088a610d6653fc106874716a5212e19185df06411ace0088a610976000420083ff159629fc3a1866320f229d22e9c5d10ba60c9223ac0010022298407481ff27e229dc01e8265155212ec2d980af161e0f1c53f8081157e036c0df857f169a2ada22fc01100022b2430e8a77007a02bc5308aa5165215e49038db9121a117c1a8837d071e2a6492a8aa088bf016c0008a6116522a945648a770d66090c55082a11eb107fe0578395002203a4000826514c22aa4a498a770b6612ec03380f3201223e41908ac90f5a1f241df8acb03fe2a8444f847508be24e455f8abb0afe195c4c5447580020994554801114c21d0c564806709762a945948619008215e4279897d16d626b4331820d153907fe00082651552004453080af11f21f2456587430ba21eb41ca9009159203cc03384bb161e12d453f94ff0cc608340ff8b1f08be2aec55f857d038e229ca6841ff954a2ca455740e9815e07fc1cb80e9002229844ec84bd0b62000413284c50a122aa453b93f1190e322c033803d01c62afc56587390afe197468887bb1f7e23dc550820d132653fc3138eb70e562a920ffc0e9002229844ec84bd000209942848aa914ee2b249f880670f6a18a401e80e303fe2a841bb81cb0266360ca3289110db6193c287865118c6405c55d8807154a1a445f78589181907fe4ec8001002229842d880e927e2038c53b803d15921ed425e80af071e132435280f90f9601bc35983c7157e47c442594ff05be09a4135816d108a129a074c1ff015e0e540088a6113b212f40008265155229dc4398067154a01042bc847515422a1c53f8081038a03a432f8b2f041a1b84a7f8ea111e20a8448d89d104d12cbe033800116963efc15082bd0e6a2cba543c00104ca2aa400880af072a21cc55285790082019c31e8a6101de102c192832115061f141df83ff03722b2ca7f8743041a2d4a23ac00104ca2aa40088a77015e0e540ff8873154a15e40338a6113b212f4560831b15962afc23a865d0e861eec38894ff11ee08344ce41ff950e2fa4057805713b207fc1ca801114c212f42d8800104ca13142848aa908be090c2a884df14ee2b245508abf05421c045ef80670e7215fc4548589130e2c2e3288aba950f00442d8800104ca3094057839514c2276425e8aa914ee2a9456485790c4a01043da84f312fa2a1c4cf8fdb0cbe53fc53f83ff1ba92a1e008800101b203a4192832114fe100c3e549d98b62502a0ffc00104ca2c2c5f480af00ae2a1c0ad8081072a16c4262801114c214245548fbd0aa229dc564865f157e1c043da87390afe27640ff4b0b815e0e540088c25161600bc7de92ac984b29840008b29992e2a92585ca8702b602040ffc0110b6202bc530800103fe083455bd27729fd2a1e05783950b62004400084c901de29fa501c1c30caa5192323c8d10e4a2092207c8a925a215ec62643eb8c4a46da057c01114c200045438049040e520c25d80af07d654043e38c2f27e2010c2078aa106e6191c3898abf14062d5c94e8a8f156e0c9c19180d901ea0e0453f8a9900e2084c9204ab7802200040248a61015e1f1c61793f1081e2a843238713157e4a745478b570e322a945c38e1d0daa1b5c1b980430b62520c25d83bf156e53fc039801114c2081c0008263128224f44728afd01b208bc7fb821307022a6255bc3bf009210041ff8d1d1596) (q (ReplayFast.packedGroup 6 0x1b4402a872b0a46091c1c582e105aa547c5448a8d02161f9c0398741079a383253fc001001621d402883a1153e090c55182e10aee24ec544497f88ea1b44000800b0b5a503443a80490e0e2a94551897f112e228c259497f8002002c2d6940d08ea1b4443a8707154a2a8c10182c5198e19044bf8a7900865014a0b94fd126a19a40f78be30d9e2ec445c875b158925fe0008049058a002c43a820306ce08c40508cc70da207d4029949526860f4439e8a0520c22a24030897e84631c1c368954d151a08c45d28ffe940b0b3c61b497f8e0e33845a486f70f1911d6000800b10ea11d4a7a88ad140a442c4bf87012a2a538c02a8523048e0d441c583a105420b54a8f93f1151e038430b81cf197d25fe000800b140a442c456857b10ea298410787390976012449d94ff05c22a2c1598a8f01420a643ac878b13c627844ce8ab70f7a29fc4bf8aca951715ec1078739097600046a987950f7a27845658ab714fe25fe202897e940b22b42bd8001001616b4a06887514c2083c39c84bb058a0d9c3898a0520ee24ec3ca8acb0006010ca7f89e1130e4fc455b864f14fe03c40f38a83880a4e9223ac001001616b4a06887514c2083c39c80490c82331c541910b1a2211d4380951529c601542918551048e14041a885d505420b845c88a8b035201cc55d44758002002c2d6940d0c82331c6888a83221621d4530820f0e7212ec0248cd127e203841b48c1f05420acc15f8a8f29fe028414c829508ea4b6c3ac840d14fe01c41e78d410902143c80a89709a23012444b88a329f22e345654c1f8002002c2d6940d10ea298425d820f1506442c66893f106d2331c39c80491a22354c49d87bd29fe2b2c17084750cce46f460f81ef079e29fa688ccc70c82298439c80490aee144ca7180550e56091c2a8850105c217545458b91079a06a46674cd1998e1ce40fa805107425254121887315960a84a7188a30f7a15dc6a94a838002002c2d6940d198e298443a8049058a1c4c5028acb118a199c8d991bd29ca1a640d493f1150604146b34a058e26083c39c84bb140932fe0858d6a988b03c40f3814c9687105c7144ae5914635ca567d10112192aee1e68cce927701cc15f874112761e52552c4af0406011c1b38c449503080c185c2c5061503de32087c30cce52542f081ef01ed28161e888a30f7a2d0c4ce850f1409081e00082072a025574000800b10ea47c41b58a9314c22a04a5e8aa29503000400591f110ea2a4c53087db06d622a402480550b1a2a0455c857b0c2a4b444fb89f9182e26ec1088e07151a53f416a80a1053203443ac8077159e2a22540c0010092163402a800b0b5a50348f88875152629843ed836b11522a7c53c861d150227dc4f78c1715ee084454682d501420a6414a80d50eb21ddc20681e3158a3b943468860953f18fc00080490b1a0154530800b10ea07d454f8aa18aba158427d85d50d8d2a7e0fa80010092163402a906101aa018415082e105aa2a245468741042224ee49d940295270dac45484bb15231ce44c24a85808a03845728e90930b083c4c242078f02002c2d6940d0002081c5429501153e2a4438e8375058a29844548203297a1f6c551821727f22ae465f93f0840f00043688a93154a54048858619154215dc39c84bb008e2d34162820695271ce4368800b0002334455d857b2a02442c4538aa115261edc5a14abb8da2000455d4cd18e7212ec3688781001616b4a068001197e4fc4a80910b00860de45508a9316ae3aba4c2c7b713092a963688001154932fe0fa8643198e5134029872f0a02140c64bc5d5172126164c2933e991707a46254c878c3237f255bc0710cb22daa103c711040e2adc7af40118e720042632c40108060212622d3d90bce0b142bb8f5e984b23646a84b5391562c2a106c20d16a52ea62f9833e96a70adc6084b4d8aee3a3a59ec8c7221d2c7e16183751a012c2e2ba8cbf1d2117462e8944095bf1c648a44ab792fa2ba44d689e31b4d2ac64488f44955f23343338552953b15e4328861f20f52a1e171875694ef028496d44bd80ce081c25e857f0e261ce47df85c11f8d29d60bb817907fe020a40ec7c5103927463478cd09317318c56f926292872b84a3749398c4e453a478c7b52779236e622812c90931c743898a648d67224c210848288e7230c81c43b58c4e54f218ec39311a227520bec34f06960ed418e817c866719ac5f7833282bb19444538bfc81d3144c28e959681c718840ae40af9156377a005c00104ca002c55440118e222ea4748400b8022298425d80af00160e5c07480010a460c645528abf0e7215dc38880e30b6240247fb884b29264fc406c80f50c36011453f84f300e225f44758b6b233a23c2071c011000202bc074800b072e148c5528a6106322afc3888577156211cc9f88c8b01c62b2a239c00100222ac42d98473154202bc074800b072e148c5528319157e15dc530873909760144652824314fe0a8417080710cbe250ca7f44738022000405780e900160e5c2918aa514c20c6455f87110aee12ec8518ac127e22b2c02280e327c227647fb884b292603641f98e9129fe23ac8ce40e3808a12ec07186270cba1eec809400b800209940058aa888bf1954ab88c8e81b71cec15491d08017212422f801114c212ec074800104ca02bc2849493159216cc46d93f106ee) (ReplayFast.packedGroup 6 0x3b920a0c00112aa06ec1aa81411dc925561638203000234044bf81a9038e06ec44288a1112a53f477293431e2e53e248ec001001616b4a06910b0eaa53b41638307095e538c286800f001212a443a82030092065c9f88059123a0db4a7a8d011a7206fca7e4755800216b4a068307095e538c2548049032e1e04285875527e22fa40298c6f0aa20e7c39747558002012400585ad281a0c1c25794e30b1a12ec53085170a1a004c00484a9221621d40cb878106da1d54a80872f0c3a2554a7a8d470c7e4d64a7c84f9111e3cd42ae90db15730a848d249558002002c53088750c3a471ca8f87db06da080c0248197154a229c772895521b6027c21f82a1052a2a323aac001001616b4a06887506da01242c681970c8a1d54a7a8d4703f2336c23a94f91e664d0c3ad890d111240523aac001001621d41b68203032e185c55291c71dca547c21f838706920d1c3f580ff29f204bc44a875b18f50c1e000800b0b5a503443a910b040601240cb8ab929da019c2bf82c7007e081c9f88b3b0eaa54041b78239125a24d455b8be314c2414c9a18a9f29ea229c30a83068eab2fa4163857f00ce0004024875529ea07dc54f85891602234c9a194f90aa61cf4444864f130d1d561cf803f058e15fc0338001001621d410187810a162cf41aa951f259a3b940dd8b4b017a039c47e94fd28b64d0c1fe86750f86231c3aa923d03d2128259ec03f058e15fc0338001001621d41018d010472071c49694fd28b62e349a1873507fa19d459e4b3b8002002c2d6940d221653b401f806710ea080ca71805d14f245244be8b2b0352236449980d904720d441b7814d0c92540255cc0010b5a50348858049032e1e042858c9103e63254a718be90b1a014c6378351070a0e7ca8f95010e5e14042a8855d0ab2175406a82a115723d34a7a4ab98fbe00040058875114e185455c8b3b29762982637c0530b1a2fa40f98c45029a482c2ee8c6e992b3344000800b10ea080c0cb8577008e3a4c4be8b2b169e2364438893329fa3254a7f82e500ee3f0a64ac2bb0e82098c181823899233344000800b0b5a503443a910b040601240cb93f101c2010c1b68c9529ea351c66394f9192218fc00b88e118c624347998cdb2a021874a864cdb83f2234c81486cd25064b24a7e81ab1dc933460008197197f0184038807329fa53fc1728fc29923065c0008c9529ea07e49f894e30aee186c6484c958002002c885887527e20db402180e1040601240cb857b0c2e2a94772809f03c232442c68c951b063b9c0e182a1057653f4069807729fd3256000819700c201cc06982e529fd3246000800b221621d49f8836d00860384101804929c6017c5a38f5f00c23ab25a3c045168e3a4a4dfc1cd1fc626fa60fc0e1007a0734ac345818e72083c8b54307858e00fc1b78dea860b229c30987db0b021ff41828307002d29fe4538a7e974b24cc4f48cda971b080c01f8067058e15fc680897f0d5b1ab45b5491d858e2472438c07110e12b2e104807311b12b163518ec49577080c0238b3295731edc8f38ab78e72083c8964aaf83e6330a552c617020a1a040db91732406244428e8b271f392a8e35191fe953f190c0fb8aae840f038410182c7040d2a4e1b78eae92ff080c163803f20ed204e2bb8d5f1d2509461b78e00840f0db4773419780025574000800b10ea065ca76857f00ce0b247ab93f1040e540440994f503a225fc12894e322162a2e1d088729027002c2d6940d0002065ca7680670afe21d41648f5727e2081ca8086490092204c88583a110e6538c25780412a2a3a4c8a48ae90352278c23a934311463e3a409c00b0b5a5034000819729da019c2bf887505923d5c9f882072a021924024825115121624a719515154909461b382c9063e45043838a60840f0004005819729da0b2443a857f23e20dac5498a610fb609441038ab884a3178c00585ad281a00040cb94ed00ce15fc43a82c91eae4fc48f88a9306d622a453093f51546204c885805717d201242c48a8904a253f433480f103d6324487b4a89809206a40dc81c51dca491ca7e48138002002c2d6940d10ea47c4549836b115229849fa8aa3032e53b4164857f0092080c01f8813282641dc55c875b0e7a12ca48ec61706da247253fc615007a07340708371222646ba53cc0411d2129de334855292ff22b4164857f095e0104759801114c11266395850088eb199c4628552863f080c1b3831e881f080c18fc03f1a0109461e780e71a91081e20792d103a2146c64a41978002081caae800108ea1b440cb95150e0e2a8c53f910a832f11d436880010016094455c88ad0af621d449d94ff032e442c170823114f20da45448499154508c602883a10485065e000800b0af622b443a893b29fe1b4402482c504060d9c18f8aa504624fc455180a1059e014c2c6829901aa243c3ac81a9032e53f2128c4750da200042d6940d0c82331c4bf910b14ee0944a8a8aa314ff148c54483a127e129de0248897114653e45c6934284a3000400585ad281a25fc8858cc708ea1b4443a804914fe29e41b48a8915462a2c25784cf008a186c15082b3057e094454694ff14ee53f2544c001001621d402a872b1512091c10482e129fd2a2e000800b0b5a503453c8cc70a162a8c26084af0aee011430d80f717561cf49a14a898002002c43a836908ea)))) (q (q (ReplayFast.packedGroup 6 0x4004800b0b5a503455f82fb29ea23546ec887506da038401f80670406190494194fd037e3ccc4868b2511c2143425784bb017a538c3928fde85f70004005887506da038401f80670406002455f80490c2e15f40e68307154a37a425d8ee505420ab4546877505f50d1600080090b5a503455f80490bc6142c70282f1167a285c1a294f511aa483c54f855f0ac21ea42368f1b0e661d5c5c6c2672311285e0f982f117d2014c6378cb701aa0e142ae812309f617740a24345801600048858b3d068a540430a887506de537c0048abf05e2012494e820329c61ccc25780470aea13cc6dc8b2b13ee24cc0cb82352686553446593ed0e6a1e8a1a2c1f30002002400585ad281a2afc024929d10ea080c2f18645073e538c64f84af008e184c2ba83bf068a1c04279897d169e21c4a7e83fd07c60fe49a194ff29a62a6c039874904c20934546434585e207cc468839f094a192450b882510461dc42ef87f7068a051a59ec0010012002c2d6940d157e012494e85e3221621d49f880e100860db459e86452a0218741289427025e2e3408294f51dca1a6490742518002002ca6f887506da010c0708203121a242469a82352a9a12ec128851f11b12e36000800b0b5a50349f885e30092002455f8b3d0c8a540430e910b29be21d41b680e11c0a080c0db81c31dca53f404f817920624d0c03b81970f6653fc4f883db19192cf600080090b5a503455f82f10092538c02f8b3d29ea317c2b0920e8c8b234470287250c8a2d1e50b855b0ee217447244b3d8002002c885887527e20db402180e10406002455f804909ce15d402f8aa5196e3b9259dc0012ab92ade1048ab6965b1f0c46190fa956f0f343e64a919156074430a82b12732105c93385f123ed247630a88ab0afa1a0448e4a7f883a062a4dfc8cf0c82206a4aac04512a925fe073917a92ab0da474d8fc8923b4ee46fe484d87a233fa409c57527fd1f362438ccf12e6144428d92488d5b0b0c6bc84e88b03190c078866903d6154c2f088cf11921f3228bc38d104913a6257857914f10c1e03381cd1b050c160f786ca832f1ecc82041798cea0ff446582f103da202425183a9086a10fc91e8159109a177c0bc41638c363092007c61702162a12004c00b0b5a5034000819710ea003c004870123e25454a8094e3073a19144398523049209149f894ed005e0b7c07080670afe53fc00a84a90a2a0c1a00ac7410002002c43a82090afe019c07080491f7e561c60f864f035249f4a7a4009801e000400585ad281a21d40cb800929da019c2bf816307360c1400a84af0a2e12eca718a6100ae2fa412181e905420b7c16994fd29fe457c5464305801e065c0b1839b0002002c2d6940d001253b42bf806710ea0124182805710e62fa4121950105420b7ca7f82090e8207a4a7e90cf07b24d0c1318a9f128253d432c852083d307a487a4305801e065c0b1839b0002002c2d6940d001253b42bf806710ea01243c094e3008229e44be8db915d223ac4fb89e309d254043968ab7048a2984150830520a62552274c0010b5a503400494ed0afe29e44be816300ce01240cb864909d253d40fb8a9f11a6154c860934289d3000400494ed0afe29e457489e311fe25f4020816300ce003c0cb850b28b64d0c46384b329fe0b043a092790d5a1e52259c39b05be0fec13484e9094d058e000800b0b5a503400494ed0afe019c00788750092065c2f193f101c200f40b184a9095e145425d94e314c20c1ca808a7f0c3a0dc425994f4860f01241ce86450e56091415089bf29ea162446984f9104a15642eb86c482c7000400585ad281a0024a7693f1007a21d40708067001e01240cb85e302c653d440995010c3a0dc42c08a61060e12ce2c4863f096627e46ca93e52a3e0e0c59644b3809248647f484b2860f0004005887527e2204ca8083710c3a0024a76857f001e065ca718307150a0e0c085951e902700042d6940d02c653d40078049032e0e7432088d3060e1cac2c488250bae17443aac5590d890c1e000800b10ea4fc4070800929da15fc033800f032e538c02d8b470486082416f94fe82c7000400593f1001253b42bf800f10ea065c53f8c1f2a0253fc1ce82df0027090c122872b00b500260078001001616b4a0688750092065c175814127e203840098009095e12eca718a6100aa091c1218c150e560d44a8f950102161f7c30e812f1222318c7f4880529f2229c6a394f482830e6c8514013801e000400585ad281a21d40248197002653d46a394f90282540430e8371111e1f5c548880514c227bc9fa895f29c6015460a8c392a3e2a34085842f1c95050600085ad281a331c0cb81f9001e0bac6688049073a190423a90290486148c9a1864f005e538c39e881280270004005887501c2003c02481970c2e004ca808371114e2a4453087db27ea2014a7189f900aa16346ca91731dca027c0f08dc6802715ec000800b10ea03840cb800f05d633441ce82430a4600bca718b471d2608244be8db929fe516c48689b92686058c1fd88c7158e53f2007c001221654ec000800b0b5a503443a910b040601240cb83070012004c007850d095e145c25d94e314c21d54a7682c7123a2e94a1681412a020dbc4bf88a711362556a7a8a9f268505060d48be9000201241cf814129ea162446985530d9a4a0c96494fd035a) (ReplayFast.packedGroup 6 0x836000800b221621d40b38b3b06ce002455f820d2a02537c30a88ab042e298425d927f130a27e439a85110e8e26ec70394ff29fa0ba403b826c842f00040b38b3b22161f6c10b420d832a0004004800b0b5a503455f8049253a3814885887502ce2cec1b38649068a083401780050006011ca7187250a0614042ee84c70ab6103c5308185151a55341d682e929fe0f3428b81a908da05342f485eb0d620e34614951e8a2f002c2d6940d0002059c59d887500122afc88583671c0a06543248345041a0014001804729c6012401787250a02156c94e840f151a0eb417494ff079a061428185db04061f3444288250f420e3439a951f28062c746ed446d835205340a2838d01fe547c20b87e7067e2efc4b386ab135d103e0008049001616b4a06910b032a0d14106804729c6002455f8e05005e192439285010ab6140c2ed8003000a4a7443a816716760d9c10186d116ae2a3c1d682e929fe0f343a38263127a255c6a686d70f7a2d249a182131186145ca8f43ad8e4a012420787a90352079c0ed888529fa11b477243458b5a5034324800100122afc02484a9095e538c02987250aa108360ca800b0b5a5034324800100122afc024929d221621d40b38b3b06ce080c10683ad05420ba4a7f8073079a1f3444288a511324d0ca7c87c30cea547c7058345151919d61c6934c875b065400585ad281a19240008009157e38140b38b3b10ea442c1018049075a298410d8933125a2cac43894fd03ce103ca7186130aea133c275440f80a61c94280855d01a90eb61068195001616b4a0686490002002455f8049253a3814885887502ce2cec1b386d1151e0eb430994e300a61c94280855d0ab6035406887a903ce076c0308674875b0004004800b0b5a503455f8049253a1b4454781671676442c5ab820d032a1924702887506ce080c1d6840f29c6014c39285010aba156c06a87a903ce076c33ac88529fa3b94073846d8cb20f3c20e8d40881f15d460843ad8002002c0b38b3b22161b445ab819500122afc702887506ce080c03880730a2653f4a7f8c11075a243a106c195001616b4a0686490002002455f8049253a442c43a816716760d9c10181a9039206f4a7e8ee501e2083417494ff00e60944a8f834514c22a34aa6821b0fce105c8b3893319a6144459580ff0bd638ec0a283ad80a6538a1a2c6d10e8e2a3c109916684a30e348ad420d800201240058167167606f4772809f039253f40d4819500122afc702910b10ea0d9c10180d501a6014c03b94e329fe184c2ba82b7041a418c7af41958002002400585ad281a2afc024929d1c0a442c43a816716760d9c10193f101c2010c0ca94f504a2233c320834505f612ec7998ae1043509462f180010016442c9f8804310ea03840b38b3b06ce54041d6861d04a2509c9f2812f036a547c07f8ee5069621b41a343458002002c2d6940d032a53d4885804310ea03840048abf1c0a059c59d836704060124467864105f63ccc4848fe710e253fca7e93d30cd207bc2b086c885f701240d481b50d9a1a6477241958002002c885804310ea03840b38b3b06ce080c0048abf039e3ccc48689091a6a086c25d8fe7032a0ba4a7f421b94c20614a0b41958002002c43a80e12216059c59d83670086073c7998911164e242430b820300122afc7f388d929fe01848ed826d114a33220b3c001001616b4a0688752216080c0048abf00920d14a768067007e0bec0ca94f51bb2190c46a81f7153e4a0c63b8553268653f42af85610d32193c07383dd1dca06b40b38917164a238428684bb017a023c55c419585f6000400585ad281a442c1a294ed007e019c43a820300122afc285857d08da5404a6f836f0c2a065415082e70472103c04189350352071c63194fd032e03c46259342832b002c2d6940d00022a54a718be90c2a21d41b794df0afa00fc033820300122afc02481950952145425d8a610436103c5fc82ad29f22a343b88301888a0a5a10dc36f038e06eca7e8ee501e24b34a8f95530f5a1ecc2f086752685065630a8001001621d41b794df0afa00fc033820300122afc0248aa514c21f6c10d840f055a2a343ba8fbb0532547c0438e890329086e1b7803f040600040d481c7037653f477292cd2a3e554c0ca821b11ca1ecc180892b2686257c46583fd214a0ce2552c6150002002c43a836f29be15f401f806700122afc02486d1154a103c1568a8f0eea3eec14c951f010e1f7c05a8bd91b592a96000800b10ea1edc30a836f29be080c0e381bb29fa3b94966951f0fbe36b44fb89f11a6a38f48cd91170e6a4d0ca7f83fd04d52396a6f820311c223944fb89331b5a2ccc5304a958c2a0004005887506de537c01f820300122afc25784e915da25f46dc82a1057221c44fb94ff29fa065c1fc8cd888db0bec00080090b5a503455f80490a162344324839f08da3874392864712ff1f0c2e8855b2acd11b617d839f001616b4a06864900020d14a76857d221600fc03388750406142ca71805d095e07a4a7e808101ce19640e3897f152a2d2c39a8b9a85f7000400585ad281a442c1a294ed007e019c43a820300122afc02493f100b203841b682fb29ea376446a846d2a02537c30e816329c618fc94194fd037e3ccc6c1890d04a212ec69a877505b63eec53081952a3d058e000800b10ea0384257816288db)) (q (ReplayFast.packedGroup 6 0x2cec0b3887500122afc024850b09ce12bc2bc84c10b0253f404080e7020a0824a7f82e304da1cd43a693430cc6378c48b8e16820b000400585ad281a21d402480e127e2002455f809b29ea142c27384c10b0253f40738083010253b42bc84af001e2cec6ec86431512019c5a58b2f05420af433194ff26861d34136409b8016000407093f1010653b4033800f1676059c43a8009157e074404d94e30e52015c43b824706a20e8415082e32a0253fc4558ab68137000407093f1010653b40078b3b02ce002455f810514c2026c19495010542088639383a10489041630984af09ce000400585ad281a020ca76857d001e2cec0e880e127e2019c0b3887500122afc3688945268603dca808b2906d62d4a07bc64928b10386000800b0b5a503404194ed00ce003c59d816710ea002455f804901c250644848cf901ee159c2be850f0a2214342bc94f5159a538ca7f82e30622221446788c92a0221349a140f781c250644868b25039600040248f57016a0a8415880872586126a041c167000200242d6940d157e01242f18e0505de4ed4a718083005e011412193f107120414005800102ce002455f82ef010600bc12387272a024ed4a71804527e2090c1c4951f0fbe18641a88701095e003c59d88750aea22ac40992d114c227dc4fc89851b7226ec28d8e7a810700042d6940d02ce002455f93b529c601241778e050bc6020c0288231048e090ca80870106a20e2407b8105a9ea190c0fa80d5013e158409186c70bb22e3a07bc4af001600040078b3b10ea15d44098ffb0f6e2982041c5e30002002c2d6940d02ce002455f93b509c6538c024929d1c0a003c59d887527e203841b4808329ea03dc5308a8d020a54049f788df036a224c77294f90d32058e04f8ca2820b0bbc0248727119e0c6432082fb0f520e2c79987712a3e241ca7c810b0442257ca3940f78002002c2d6940d02ce002455f93b529c64fc404194f50c36003c59d887506d212bc28584c105de3814024820f02c6540439388cf01ee190417d87a90f4645f42b1875727a653f2041c61b001600040078b3b10ea0da407084af039e15d47998955121a24445308db9164e083c6c288e10bda3dc2007c167000200242d6940d157e0124176800f29da019c082808329ea376446a831129c612bc2bc830727e20e6c32181f7048a154c63b87010c9e157c27487a7245e25f2183c001001616b4a06800f29da01240048abf02ce0bb4082808329ea376446a831129c615e425781952a0221d41b8861d060e2984186890d1b721c2453c43118e5218fc3d4855f26b21754362430d81c2178c00093e5025e547c07f838322310c1e00585ad281a00040048abf02ce0654a80861d10ea0dc40708105010653d446a8dd9001e53b403384bb041e058c6c194e3037e18fc94194fc820b000400794ed02ce002455f802f007a3ef41cd93f08107002c2d6940d0002002455f8167032a540430a800f29da15f417688750a16041453087db060e4fc41cd8877048a538c38084af14f225f46dc89f719264d0c46584b329fe020c1048acb10e2036464594fc860f0004005810514c2002455f8167032a540430a800f29da15f41768875009203841b881cd284e4fbc48894e3164e3874394831115624d0c8dd94f8820b002c0008009157e059c0ca95010c2a003ca76857d10ea142c36884bb0f6e083c08293f1073621dca718b2914f225f4a6989ad26861d1c465820d896653fa082c20f097603841b88306801f002c2d6940d0002002455f8167032a540443a804902824ed49f894e301c212bc30d804506e2058c53084cf0e12003c27794f51b72483c4868699025e0414772400f801600040048abf02ce0654a8093b529c621d40a093f101c20dc40b18a6127de06a4384861b095e01242ba94bf036e2a1400788911dca03fca8f94f9013e2b120b1c001001621d41b88045095e0384107871502c6147c7004195873a0c6a0b3c001001616b4a06887500122afc885820302ce2cec1b3819529da00fc161820d29ea376418f950129be2d743568933126a34d4a718c6312e218fc3178a89267e121c186942c863f000400585ad281a002455f820d29ea3764885816716760654a7682c3007e21d41018049119e1904544831f043624cca1680e101ce4fc41d694fc863f000400585ad281a0654a76816716760834a7a8009157e37643208a89119e442c161803f00ce21d41b38203009212eca2e8adf27e2538c39282170f421cd418f86d7075a4f6ca7e43ad8cd207ac2a9431f840600047738d1501ce1ef4a7e8d652685085e39286410abe4d642ea8f0c841b000400585ad281a442c0b38b3b032a53b4161803f00ce21d41018009157e07442be92d3063e23f447f94df169e2bf4a80821b09761b544388ea1280653f4327865729fe4d0c3a68b2c832b000400585ad281a442c43a816716760d9c1018009157e065410694f5042e5404a6f83452686227c1e887b3267e27dc4f88d3516f20c5c1d6800504350eb6000800b0b5a50340048abf032a0834a7a83452686442c10b950129be21d40b38b3b06ce080c25d8de6868b232433392fc842f0654000800b0b5a503410694f503ea002455f8e05221621d40b38b3b06ce01244679387292a4bf434b86992686193c33494f91dca0f4444694fd084201c407381af1a81) (q (ReplayFast.packedGroup 6 0x4fc400694ed0af2019c00b8a61292627640768047095e485c47091ab0b7616dc312895929ea3efca8083a11cd2547c0998b3b06a64f0c18b94fd07a207ac9a188c5266d04ce000800929261414555850b1e1e234c55f873d0e8208349a1409b8002002400694ed0af2005c530949313b203b402384e7024a189c02d9217041253fc0998b3b013603a2099c36921c103a616f8073848e3ea4121400d8002005c5308009292627640768047095e139c039820929fe0b8400693f100a208c412382432a021c04396835107121ee43128e052a3e243c3ee94fd0cbe40ca006c0010a0a00245558073041253fc00b8a61292627640768047095e142c313800d157e381404d8b3b06d20beca7a80e92a021ee438481330a1e26544cf8db9243904ce0008505155638142579017223606d4a7e8ee5013e4f4a074c2e10b621c9c467901f0e9a1eaa04dc0010012524c4ec8627002e29840768047095e0654a8087b90e120dc46538803206627dc28793c8801b0004004949313b2189c0238505155601cc10494ff05c2003400b8a6101da12bc2bb90b312fa36e4574890d13ee026c59d836905f640ec09994f529fa06d46638c2125b5026e00080092926276407685051556020ca7a8fb72a021ee41b88fe9133e53e43278aee8107194475d88f726861cd464240738002005c5308009292627640768047095e026c55f82ef00e64fc402880e90462090c46c950106a225f44f887b90c4a3142039c0010012026c55f8e05008e0bbc00b8a612926276407684af0c4e020c59d836905f653d403988e12b26360c28781a90382279c71194fd0f724d0c681950080e70004004949313b2189c00b8a61095e0184039851d0a2653fc9dd826d1b721d34711934281070004004949313b2189c04d8abf002e29840768047095e065404195010a1e1ee43848371194e40ca04dc001002e2984004949313b203b402384af0a0a2aac2bb809b27e203a4ac991ab0b6e1894a7a8fbf2a024c8439e88c5268503a602880010a0a2aac030807100e653f4a7f81e705c22f0a04dc0010012011ca4989d901da005c530857701062ceca8a84af06d2189c9dd911b2b2636e4a7e806100e61474a7f8e2305c24d0c202826881070004004949313b212bc0a084bb2b2a4fc200bc0010012524c4ec80ed008e12bc2828aab0a16083c3e0808301d253b4033857911c2005c4ac809b063e2afca7a81950e4e1a4431a88cf1bb22cec36286cd1202193c0d493c3165e05bca7e40e980020024a4989d901da083c3e080830da2011c0b380e9157e29ec177823081071b4400080092926276425784e72a022ca431280830a363a7a074c0010a0a00245558167157e38140748b3b292627643e0820f0da203b402384af09ce0da448d8311061a06d4a7a8ee50c6a233c9ee416780020024a4989d90f82083c36880ed008e12bca8a83070e723f6c53d808329fe189417082312a0103a60008009292627643e0820f01da011c25785051556050425d93f1002e189c183831f13ce2afca7a864f0d223e2a023c00101d2011c88540e9895e139c000850500122aac88594930406276407680e914c2059ca76805d00ce485c46c86272356189449693f129ea54049658b3b073e0cd20b3c0090002442c0748a610e1a524c4ec80ed040612bc2368b3b06ce061410d81671dce24b455f806100e6144c7b08b7929fe16ec18b82e9239111b6000850500122aac88580e914c2524c4ec80ed040612bc27384bb11b225f42368929157e53d41788f0f1f6e23540fc805f0e6647a2236c00114c21c34004949313b203b410184af0a0a2aac2bb846d27e207cc24d95931dce18941a883552a0239a4a8f44bb800232fa24dc70d040612bc2828aab00020a841578a8d01420a6414a8555087a034ca8f80611b6a2aea236c70d06da189c7af9071215e0a84546951f020b028484f40e980020024a4989d901da080c257850515561b443e0871901d253b40338579097a236400b8fc7157e25f418f8743020a53d49a18a7b1bb248a478781a9286a2cea074c001001212bc38c949313b203b43e08fdb29fe1b4410180e9157e0ba4553846d16760d9c5ab8bfe88db00041fc83fb29fa4d0c03887431f8d03a638c80010012524c4ec87c101da080c257850515561ce404d8fc71a6224d407494f5150254047db8b3a881f224c86343298e721c4c4d19024863f194430f89968623189c02284b91b0614744e54307808a12e41078306861b188c32881cf28c90c1e3e0800e85f712bc0e785750c5a25520b3c047095e15dc16293d91dce4f5c37a851f1b7d0416313893909d61b4c4bc84dc81cf0d9486340e18afe12e432888a724c1020e25d808281371ce438889a2810738f47e3851d1329003e2bb87390e22344c1da4009801600042d6940d0012012455f887502ce003c59d808329da019c04d802f000e00f402093f129c63874394887717d2091c280855106a20e8415082e30ab21754a8094ff079a0384a7a8a890d8a18bc08240e183a222ac3e6409b8002002c2d6940d010653b4033800f1676059c43a8009157e012407093f1013653d46ec86431512039ca71872900ae21dc12385010aa20d441d082a105c615642ea950129fe1b143178209079a0416464895a81cf000400585ad281a026ca7a80e127e2020ca768067001e) (ReplayFast.packedGroup 6 0x13638c804c842f168410b47a3895a2d321dac4b10769013e027893881270ac404946d386ee44fa356c2b71a8519ce06f905c8c8712ac8ee464180763bea317c0331e9505d62b981748b57184c4e645818076260a2a3c61724d5145e2589536818715a406144638c72118a274c7170b5513763149026899f16c45ed44bd8c4a4faa25dc57d274112e60e38f96895f06ec5af449b8c4241a223ac57f20b511b644f884c87931c3c47840db8e22036a1d6c61515610cd625883ea82070d74081431f8e3a2f5a188c58724350c3608d9234860f00c484c42fb8b1e48a210dc62124b9083e01c89c8841b188c80c42098e0e3ffa103c61d299d06663878198840718ec43c41858c860eb20b7c5a727a5059e2cd8ea88267190423a40ed88863caa070c1f7138101be2ef806e81631904058409b8b362c22041c0430da22992033c0672a3d01c654c80678002011e51f86d114790116a8080011445010e564800114d901063ec84311ab900fe4698edc807b01e471c40178c46280a00ac36b11524cfa006c6732249001e2b981d1000d002e1b6861d27ed00262b58e90800f22b4061400580f60b945734003800a000c000850500122aac285949313b2538c2d884b901da137c2628007001a53b4005802f007a27749f895010c761ee45ef85510ace162c2c48701157e53d432888a70c4231245fe81a906b23eb4a8f400b800214140048aab001a53b4003850b292616c426280050006538c26f89d901da12e40058abf248a3874394950109f21ee4308863317d253d49f88651039a4122005c0010a0a0024555800d29da019c003850b292616c426280050006538c26f89d900162cec164801527e2015c31d89dd17be54042c4923729e90056000850500122aac00694ed00162cec164857f00ce001c28594930b62131400289d901da000ca718369039626046f494f50c521624a80872b1705002e000850500122aac00694ed0afe001ca4980050006538c26f89d901da12e42d8800b0a160054a8087b9002e4fc402b863b073641fc5ef81170b123b94a7a86510376312200bc0010012524c4ec80050a0a2aac00a95010f720034a76857f00ce03b425c800329c618a41b880e11f4253d49a186910c66162446691d30d8a1b34a7e864f035240ba00ac0010a0a0024555800d29da001c28594930b621314002800329c6137c4ec84b9170e1cac4ee839d00ae09149f882df002a53fa006c0070a16000400494930b6213142828aab000a000ca7184df13b212e49da8ccb00aa2afc6cf8bdf09fa27749f886330e025404a7a865122d9001e282800915560004a4980050006538c26f85b10a16442c0038043007e4fc4a768ccb1b3d001e002850500122aac000910b0406142ca4985b1098a276407684b90006538c00394ed00ce2364470892d12b2003455f92452a02537c3dc836f16ba4a44ab1823916760efca7f82a1055a09ac5538a8d0e9a1dd45cb934307922a6a006c00504060004004949313b203b425c806711b224b425e8a6104361c1c59990671676081ca8f8a8d27e210f408c938e800f001428280091556000488582030a16524c2d884c50006538c26f89d901da12e46658d9f27e20db40038abf248a4a74a8094df0f7218a4006851d0a3e12ec4cf899913422cec496821a801b001410180010012524c4ec80ed097223644f3892d0a3608d47e3954c800f14140048aab0002442c002800329c6524c2d884df0a16332c6cf93f106da080c26289d901da12e43c0800716760b144c094f50c6613e4380872f1dce01c428f851329fa4f1c83b40078f0214140048aab0002001400194e31996442c101850b292616c426284df13b203b425c84bb11b227c400395010e5e21245eb84f90c6653d2003c00504060004004949313b203b425c84bb11b224b446e85051556000ca7185b109be142c6658d9f27e20db42628b831f6e1c04a7a82390af60a8415d808329fd0016005800110e9000e00680450082001c0018005005e011c25780010a0a002455594ed27e2524c0a089d91676005c55f82ef1c0a4a741108243048e54041a883890e021ee4312951f013653f448794ff079a04cc18b8a6120b22572099c6d1151e1d1c1528fce8137197c9f493c2802f000428280091556003402094ed008e01149f881411676524c01784e70f0254542bb8017127653fc170824704621cb200bc885115a4c84a7a400d808e12bc000850500122aaca4989d901da005c530800d29da15e404d93f102660824a7f8167167605bc55f82e3044254041b587b90c4a1c248ee8ffb12fa36e4a7a899f13ee1a4431b8dd90c9e303496a416f800200240b38b3b001a53b42bc801714c2524c4ec82c902de54041b58e5e82df0004282800915560034a768579002e298403384af02ce2ceca4989d9059242349a18a9d29ea545404d93f1008e0e8473488c52a3e0d4c0b78e8b11f623fc616895f15d2225c27694f9098e1bf437c87e91d963b3407f8ccd1dc905be0d481c526e24c1a0b3c0010a0a00245558133041253fc04d93f1001a53b400b8a61292627640768047095e059c55f81951e1e5404a7a87b90c4a4774328958e82cf0e6c16f824500ce000400494930b62276425784e70a0a2aac28587810e5a18f461594f50c3e151c4be945b2686231c25941338a0a002455580010136))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x29842d68a5722fe2fe404682c711da032453d8219147606fc0388381161e28925adc00104ca00e42838a530ad6545426b861b09e22ba44f18db913ee0494273878114c216b452b8b5b0e5a45fc1ce805b048603a41698a3301b628da5adc00114c216b452b8b5b008631ec1a8838f070628ec6d7804698f74abc1224b5ba2fe0e745ad4c7785860dcc30d91568d131a249b74c6d842a51ba628c3d71079312e089938298932c9c6318cbc985b444c7834c2b976a195c6aa40158f6e0052614c72b2449309615c8033042a022c6ad8fdc98430e4c64f4c1f8116356a608d187057631b252dc00114b530362bb8e7e959700ec496897d15952ffe388856b1cfd2fd61b587151fe52d2e07590cc967727dc4fc8d351b2a3fb2599c03b06692b463da8fca94ef03ac18b4a2d91520b1453b48f18b863c8a38dc205165d0c26184883c89971c6c3da8e6f11520ddc2658a608e3714e438d803900911c6e38d8a44808b1894313804491af087c5a54831806a2c12406c20b11e11e963128bfc892b1ed43ff41a3800206a431b86951b1e221424a81170a0e2aac270860f0fa62fd452281a317f216743638ef10c9e14cc298866b144a20c41f780d701a6014404e87a5101a21443688ad114c521460008a6b058a28ba3d2cfb5119e1dfc39987a4906300042838aab110a0a8440688cf05de0b7404188310da2292c5178a370e2a189401d821521e520c60008a61149228b4312870921f9203600082f714c2292453184d90eba1c142b5825d003a33b217bc0010da229bc5358a4b0f760f5c2b587372a2a33f20d1c001035218dc34a8d8f022e125428384e10c1e2fd45228aab110a02b40e28a251de2159c2cd81a30fd22034405814b005e017412282a105ee1b445388a6b14961d84a8a8b3a85ef00045308a4914c613643ae870521c5068e00086370d2a3bc429385290b36159c3368d8f022e141c270860f17ea29143e98aab110a020c17b92a110d2219402381a703460d7c0548297054220c40b4827110a229845248a6309b22ccc73e485180021b443da8a3314d61cec387902a906305140a3823b00b90bde08b87f30ef2235c41880a908aa0d1c14b83891f9a0bda418c1170d2a18dc2d890b1034e054c1a18831028e102c0b487cf10a12fd65ca92cd11a61fca24ac1170d2a18dc0d485951daa1b1c2998a25092a41846de8bf9038a291224aced5144a18dc34a81a90b2a1b1c33585330a561b3408b850717ea02745fc81c5148a2e5446a8443105a1de40d1829702ae12541dc4a25800228943688a2697f3000450d86d114392fd62ca86370b62141c054805315e2080c62c92a319cd103e1bb840e945700048e04a29800228ac3688a28948f00043688a2b14964a84863889314e129160008a470da229125edc6870d752f661bb8629194227cc77a92b897af16141da4bc7856a1d8c3c64bc3910e42f25dbc1bf1b252e964448ed697370b9c6e24b83820e00c41b2813084270d8c109913096d300c4884812a96bf0de46994b5d842a23b25abc6231c552056455862103a215c416491e314c20f2438789f911b226ec40a46bf86d622ac31086530d7e26dc4da89f319f24b54236946714c12d4e4468bb6969b18942b688051afa469a5a5c1070c4e23b44bd8d84969334bc7094b3d8ae600d459dc4cd04b92cce381875d22852cbe10c9296830f05440c34b2d843a0dcc01b8090965315bc0de8685231a26cc35d4b219f5e46b258ec8b90d264e1a48ac56912292616100856f0e262612584c35125812bbe45c887c95db027414c4ae58d1e2ae2570c90d25812b7e34f91a295a7027c34f8564959b34d45834acb958a08d2564c8a905661e32562c02b003a13ba55fc715096239fa55dc3770ce52ae60da842103152ade31489f7121a2f1c0974ab18c4a2aa63dc8e5a8d6f188435b4aa7800229343688a4e954b2da49934a9d842a08048e24a9b842a0ab489a8daa95331db454ac5690d062fc45464a8f804e062a546c61f0ad23612544c2c925f52a16311870f207e37dc8f04a81912a1d8c7094a7b811a00d405d4a798ade2b4a53bc713100e40844fb86e11ee928fe5d98e12944710f416c8294940700ec10c8d75288d279e3b0929893b315aca3e49cd8e2a2c124e5c7271ce5272665d85009383164c17887a89347073c44c8131204621824d0c7370f5e40b238dc56b0c6222a46dd871b25ce15146594999926624d46ca8c631e8d0a9e3a58671054d260e44789828e3b1c7445394b6930b1cec83b49838e1e1d843eb8dfa89ab1f6c26a86150cfa15c40e88c79115626e49bb8bf692f31ee43e08a6492bb0aac274495b8c4649ea4aac5931f19125e1738757292a125c058494585e2441249dc62103a215c4a2a8bf5243d24e61ec8dc29253233c93a491b8e2a201a085c61d02161f7c5a249179a6a505a001c6170ade19f445681cf22ba3852000c00300020992487c48512e225cc60b8c6926f6384a001c00300022aa21f3c71311460f9a106c655041a070cab448f18e6e2b92472c1f114ed238634b88b30d9519d645d867491b315bc46c48dfa24602da46ed531267d23664538cb3277921e6043829490eb1ddc590400b926624d46ca8c630015003e256800e802315dc00848718ad232b2436c6292605132e2b584ca909b0d7c85448498af23c42409c2151edd) (ReplayFast.packedGroup 6 0x5fc26784f90d8e2fe401787010cf61b24433495d8002260c52d85ad14ae2f2c2838a530502010c0048a450cca099426b8a610e2a237436386cf0cf622144338b3512ba01c246ec0010a0e294c2cd859d14d62fe401a9301160605d2433c00114b62f2c52984d70d8e1b3c3538885117a22cc4358867166a29ac53788dd00e1260e0008a5b0b5a295c5e5850714a60a040218009148a1994272826509ae29840d4898317f249d40bf859d110a292c36387150cf62cd4038895d0d4e22f4459886b10ce29ac53788dd86921ebc39b83510712214446e495d800219ec52d869b022a29c43f8834b069e1f5c1a8838906fe115459b8a2f147628dc00d895c930700040d48a610b5a295c0e281b9144a28a44c1802f006a133c5254983800216b452b86650a0e294c26b86c9149615b46c28db915d227dc4f18b630b3629ac4c182c914e206645cf88b314dd2d8e00087150b5a295c332850714a61b1c367867b0d3622146f68a710fae1d846c88a6b013629ba364c0010b5a295c332850714a6135c25f8595099e46d427c86c700ae2214380867b0d3628bc53882c306ea1f5c8dc936e850300040048a450a0e139452d8a5304ca135c53085ad14ae2e243648a21185e28ec4948281149612fc839859502fe133c27c8a6b17f2015c3808a2f040a0c2c4998935186a2f8c0ba83e7035247345374281800216b452b82650a0e294c26b8b89125219945308b6319660a046c2859b0b3a2ba45358bf911fe278c164817525f638c40e28a71145248e45124b6389ae29840d481f503be2fe4514808d0ada043c6c2897b0d162e2c5a28e1f03161f4c038840d071a0d22140c0010a0e294c8e686cf196629bc44288cf117236145358a7115d2545439b8761050124a6000866514c2141c529802f0032133c525803500762fe4517892924ea16740fa823114d622e43638cb3054229c433d92fb0ec24d3a267c507099d1b2600082650a0e296c2d68a570d9200bc01c8a4b099f12fc2ca84ce8d93000452d85ad14ae2e240048a450cca141c529826509ae2d8c5b686c70d92166c2ca859d110a22e45358a4b17f229c4a8a808d05921d846a24b6d80022d8c52d8265021216b452b8b890012291428384e514a6135c53081a9021624346dc8c1716da292c648853d1b092db600086650a0e294c25f90730b2a13e453586c50e56231451783e714dd2d8e0008a5b04ca042409285ad14ae2e240048a450a0e13945308b6d149612fc8398595099e13e453587010e560164517885106e62d8c0d480cb03c6030448186a7197f085410c8a3700e2115c14a4b6380021cac51783730b2a141c52991b5239a20445378b631f120f9a5b6c0010cf6296c1328109024a16b452b8b8900122914332850714a6135c5308c91196636146dc8ae9121a278c0858a2b039606d466a8bf9145229ac5b6869b2a2a22144628a7114de1d848004cb38002159c2b586cf119e29aa648c001024a298452d85ad14ae06a4085890d120e36e45c58b451b0e36143e9856d17f2078c514811f257e387c648410b800204c4095835106d203647fb8a3a8013000452d85ad14ae199428384e514a6099426b8a61001229ac2cd91291442042c8bf8b89032a4a148398bf9220e28bc5128a4b011a00c40d487190c3615b45b3806100d25294519410b8002296c13285ad14ae002453591291442042446a86650a0e294c26b8a61008618740858bf903f23e2c89391b50cf6292c01c8ca719661f4c3eb87df14e201c434d84411977047c1a74cb38e2a2d144bd89ef22424efa653c00106a20dc42e98a3a8217000452d85ad14ae002453591291442141c52980430c3a0994084866509ae2984018810b17de292c2b68d8512f636e44868ca703ca3d9433d869b168a32b63eb8a70994f0004510803114b6010c30e8a29023e06cc646911e821700041328a5b0b5a295c0048a6b22522884018850714a60234021861d021223542cd866509ae441c36281a903ca19ec514811f191a04c44838b8b168a042c0c58ca38fa632466918070991b010c1a8836516b7446403840098002296c2d68a570cca141c2728a5304ca135c3c08009149612fc2ca863f099e13e45ad80430e5e015402b824117f23244510808d0ae6042430e8c8d03ca2e743638a710cf61f5c7124c8d800228a408f868b223226442fc87df008d2d6e28384bf0b2a133c8bf872b11a63db402c4009800216b452b86650a0e294c13284d714c254542b58b5b14422f2c0fb8c8d14da45fc4698bf90d921b3c04680350cf614a42938c911312277c4bd80090dbe1e3c64ac2a10582324e1368a329923000452987590eca1d8451b8a71088a2e74053829e991b00042b5951509ae298430c8c8d1b0a4c0401d8bf9028228ba646c00103ee2f2c26b8a6112f636e457489f713c6260c53888c1173a1b24514867b021e2d14645c7d30fbe01c41c29010990b00042b580f307220c9457d814d0f920fcc0178a6f146613c457489e303320a8415d8245145d2d6e000850714a615aca8a85ad14ae199413284d714c2042401c861b09e236e45748b2b121a27dc4f1893316b628bc642804306f2260c8c38131025e4c5c5388a330352036451b88c1059a36c42228a25094603741f98a3a990b00045ad8a2f04ca00e42838a530ad6545426b861b09e22ba447f897b0212)) (q (ReplayFast.packedGroup 6 0x1cd44508a251476196c0e187bd076101fe0008a5b0a0e13940048a5f14d6026c529856f0cfa099426b8a610b5a295c353807f054204f45258d851b7224344dc823917f21a2451788510576291451994ab00f609a453783f911422894358c65b0d691a26000824504620d441ce86b1144108e600082a105920b1c5229489145d04f6000807f0542141c52d85ad14ae12fc5c38d6d0a52149c2cc826d17f20b04519407f8002296c2d68a5704ca141c27286a70012297c04d8a530ade19f426b8a6100fe54543898a4b145e1a2402b805514422fe40e6808d16c21e0c5ba407f8002296c2d68a5704ca141c27286a70012297c04d8a53027a4644000856f09ae29842d68a57149636144bd8db915d22cac48689e312663d7453787c300fe219c3248c2f00a208e451d4867800216b452b8a2100be04249d487d30616291446390e68617073c085407f800215bc53084d71b0a2ba44f18f5d14de2cac4998db9121a16b452b830b144201fc517824906a20e74358d11f039e291203fc0010ade135c530807f019229145608a3a861700043e18a610c9230bc51d9083047328bc102823906160d446578a448d4f00040178689149600e401d8a21210628ba344c4bf13e904f600082650b5a295c5fc813d005e00c401a8a2114961924875413d800209942838a5317f2023404d856f0cfa135c2d68a570d1236ac5b08b7511fe221445688a1112a1d643b28ae9148a29bc5388a370b561f0c2228a4b052e12fc5c384ff05a60cc4412813d00b11a26000808d0cfa135c2d68a5703a207340dd81c7148a28845148a25073e192461792cd03d228ec023811304c228bc02b824514960b4c6f68765146d098610c8bd0813700042838a530cfa099426b8a610b5a295c30885eb0c26185c5258a21097e30bc0bf8a3b17f2098427f802f00ae28bc389809a84c300046178a3b04ca29842838a530e021cac517803301370b1c102809b03a206ec0e386b1148a28a451292cd001a011c51983551309026e00082c7006602342b78dab16ea23ec47f87650ec223b457e8a3714e2086411c807106a21fac69240098002141c2728a5b14a6099426b85ad14ae002452282610c2217ac2f285e90d12292c25f8595099e13e40178701013606a43538a6b10ce1cac42888b302fe077c5fc8a29014e15cc14048b3800228bc0d4802f144201641b981e301960304514809713a2337c65f8a7090cf000445946a78002026c3448a4b0b2a0984308850709ca296c2d68a57097e13e438084cf005e17ac0048a4514a6099426b907326c6010c1ba861d144205fc09a813f17f202341618cdf043208540388a3706960d1c22b87f0813700043448a4b0b2a0984308850709ca296c2d68a57097e13e438084cf005e17ac0048a450cca294c13284d714c246d4363886714d641cc04d88bd26c6010c53787f10d4e0dd430e8db7144227dc4fc817f1a6a2fe404682c311ea3e6410a8071146e04546274867800216b452b91b5099e17a42f2878110ce22ce021872f0c3a015c510486780021e0444287010b2a29842838a53239a1cac45c880b102e29bc4288a710e6e1d84506840d08361b8e1a480708d13000452d82610bd217942f58611001229142d68a570cca141c529826509ae298430d8619144229b43448a7110ce32cc4358a6b0ef21d8444b86e325f60a84164885104622fe2371c00113d2277c2a78af7010e026443086e3146d21ae2cd88cf0d9d219e0008a5b0b5a295c132850714a6135c0048a4504c218442f585e50c36288430c8a6d0d1224a433281a903ea077c5fc8a290d4e029c2b68281059229ac2cd8f0c8d13000449486650a0e294c45c927517f215b434481a903be28a4053828105420b241618a6b0d93088451742818002023414046898002141c5298bf9011a22e43678ea70b361a6c5358a29014e0b240dc828196e22dd4206841d0eb209de14f8a3684c300040048a4514b616b452b86650a0e1394529826509ae298414080430d922884084837704c209dc52587150d1229c4433859d11ba072c5fc48678002288401c837714b6135c53088670d961a6c514811f012e06d488f8907171619ec71b8e1f19464afa433c001116622f45378a6b0f5e36ea13bc00114b6099428384e50012291414085ad14ae294c02186c904c228841bb81090cca135c53084bf0b2a18fc8da84f90d8e2214380867b25ca2cdc9b780710fa629c4435869b197509860008a2106ee29842838a530b5a295c0d48261149612fc2ca863f099e13e40178701223e24344888b2518c636dc537827717f201640ba944f14d509de02a80c71df21cba130c00103520ddc084850714a6135c53084e700721c5488f890d12224dac49f8db918c61f5c6c28d8709de36dc538856b0ada23cc25486e70dbe29bc5358bf90e9654fc77c81ef206a28cc0308a250ee60f4c1308a3704ee098a364c00114b6141c52982810086002452284e504ca135c53089830d9207d40ef8bf91452029c046810f0d16219c52580350ada36144bd8ae9171623fc0c58a7b081a10741508295146d219e000850714a602342d68a571796135c25f8595099e13e40178057026a04fc3808a2f05860dd49b78cdf14e2086410a807126aa28da364c00114b616b452b8bcb0a0e0a040218009148a1994272826514c2257452584bf0b2a) (ReplayFast.packedGroup 6 0x295c5108005000e291412d835106ee244c536425b8002073c30b850714a6099426b8a610b5a295c12d88ab14da41cc3938a4b0d4e15a488f8ae30f05096e0008a6104b6292c9da8bf90ae2151c57993ae84b700e406140078002296c5108617021219f426b8a61032a010c003809b13624ea4488897b275e2fe49da8a4b0ad21e0a04dc0010fa61f5c3ef8a7100e211046e44007800206540218a2106a20d9464683c71f7a01c408f805b087e0d244a288bf0fe100160008a5b0012297c510861704ca0424001850709ca294c26b8a610b5a295c5178037000a29b48398a4b00be15a43c1897b1b724ea448687d306162914468800706a20db451d87c70ba6207a003c617223e4ebc0d481c317f23e545124005800209945108a2f006e296c0048a5f0c2e0424001850714a619f426b8a610e2e0de40028a4511562cd40e7936f00e2447c4cc8a71122231b45938a3718f21dcc22b8bf905ba0a5a002c001144228bc1bc8a610e2e099401b8a5b0012297c30b80030a0e294c2d68a57000a22744488a6f14e2001c5fc808d0ae2204c7d88a37054201fe3b98300800f00045308a2f054e28ec10287b714420de43fc953f02f228cc51281c301ba24e2002c001144228bc1bc8a610e2e00dc52d8617021219f426b92e5166e01c43e987d714e211041a4834f06f6047c51d927f09d208144fb89f9054234d46ca8235275e08545fc8a370ee62bb2001c00114b6141c529800914be19f413284d714c229ac03f80430c2a229c8f88005144204249728071000628bc1bc803717ce4c143e98a71000e29142208349069e0dec08f8a3b09d20a8416382af17f24a9451b400786f218542b7867d039e1c744a840038002296c530804309ae2884084867d14d6229c972807123e218542b78007013629141bb81cf0006444c5f3936f146e24443e98a71275e115c5fc834f254e047a04dc3832232047c21f83490fa631fc0e68bf9001b015460a4007800228845308a4b0e5a00e406181cf148a0e0c63d4005800229ac52d850714a601fc02191f10012297c45386150cfa139413284d714c2001404d8a4b0e5a003409e8a45166a01c41c48f4304922fe40178006827b00040a082d317f233dc51b409b800247c4453850714a619f413284d714c216b452b817f00ae2fe467b8a37013629141cd8f8081370004453867d09ae33dc51b8615166a31e403889b90712305c1218dcd059628ca006c00114c2292c3968247048a00bc028839b01862fe40e88a44800b00040048a5f14d6296c2d68a570a0e294c03f8043114e18542b7867d09ca099426b8a61145e026c522813d058e0aec5fc8a3302fe00140068a4b14de289401d865b21fe361209ec00114b6099428384e50012297c2d68a5714a601fc021809b148a1cbc5178a6b23e2229c30a8a61027a292c25f8be902fe35b427f8bf90a4a14a4017808d095e13a45b08a291476071c0799257144904f600088a70c2a135c2d68a570076030c27481a914760e442e98c848137000451786150a0e294c535856f09ae29842d68a5710a20dd438e8c7917f205fc525803b29021b94516407f8002141c529800914be29ac2b78a5b0cfa139413284d714c216b452b809b00fe1c0409e8331148a22b433a8a2104b61a24517873102fe2fe4046803326fd1a260008a610ade19d451087010e561a24525425b800222b42838a530ade29846dc8ae91372278c35a86bd1eba4bec6e6864f039229bc5388a33144a1f0c457825a8d1300042b78a61260236145fc801904624d4416a8a368ceb00044568701039e1af44dc89311b7228bc3c1872b14950cc6000826514d6026c09e87010a0e294c2b7867d09ae29842d68a570d1228cc3c28885114222545378a710f862b0451d8675144204244638a2f0e6200dc1b68879097e2e1c4998db30661231e000873b0e021cac525878315d2278c3c780db0eb228dc459c44505a60a5a43cc36d230d19d6000873b0ade19f426b85ad14ae19241cf8675103e011c3e9811313624ea449a89df0f1e1d643b28a37088a0a5c1698a2f06aa461a3c2c00114c216b452b850714a619f404d87010d1228cc39d856f04ca135c3ca89e913c6277c59589bb15fa1af40d4878514421924617839f1476082c43c802f0032006c0a6854f2752177c3b087d3103e22ec5384879800230bc51d870104ca29842838a531b0a292c395817f145e2fe459784af00e2219e9668a288f0b0004530873b0a0e294c2b787010f2a27a45958265039a070c5fc8a2521d228ec3c18a4b097e2e1c395859909f628bc017836d13091e0e01c8d848d1300042838a530ade2984a558a6f1eba22844f489bb0d6a1af432d8a25001a01f41fc8a2104d207341728bf8827b00045358a610a0e294c2d68a57027a2fe416482c7058229145178a330e5603a4a558a4b005e016c537800d114228940e380c2827b000415087010a0e294c535856f0cfa135c53085ad14ae04f439582311496288408480391b0a36e4574890d1372278c1858a450d1228cc39d80db146e1e0c44a878514e2263c22288788f0700042b78a6101861e2c0db87590ec228a414b844714e11a2600094ab00f609a453783f9114237cc512413d80020a842838a5314d615bc53085ad14ae28bc3988851057605fc5228a33144252ac03d826904da29bc1df83f907e6))) (q (q (ReplayFast.packedGroup 6 0xaac2ee82e900c208141288a33008e1d1c1e6841719e24e02061c00114b616b452b8003149e14145298a19253a28dc00493b5145e08540028725170e164c0878681012a030c2f486171442285c0298c2f148a154451d81bd083a0aac2ed8367031624845c58c3b12d60cfc9ea807114e20e340af40c38002296c2d68a570006293c2828a5314324a7451b80950d02043c00493b5145e00143928b870b2609940618163005e00dc28785511442176c50b8a45037a10740c58921124e266c59387d31a0a1ae2132c00114b616b452b8003149e14145298009276a28bc0028725170e4a7451b859314322984263801f139217440298a210426291446889550c8e0e1c3b88c308427000450c821512860c2a0b1c00114b616b452b8003149e14145298a19253a28dc04a8681021e00249da8a2f000a1c945c38593018600bc01b85511442176c50b8a45037a1074640818b110a248440d87d31335030e0008a19253a28dc04a8681021e4ed451782150e4a164c2d68a5711e64cbc48689230fa6030c2ad8f8d148a06f453f40c3800227242e88053104228841a88d32801300040028a5b0006293c2828a53253a28dc50c8a611496138c26885750c2600240618163145202541098a2f032a1c9c1778a45048e06f420e802f0316462c6c2421389a200ec10a8d752299058e000850514a64a7451b85750c26030c0048a1909a205e45388163145e065439382ef06322914123838b113200bc023931d0fca2d120b1c0010a0a294c94e8a37018628642688a61229a25ec5958b4512661f4c3f2816300e105e62c987710015058e0008a19042a00ec530816306a20d2c1a48115087e2884a378a4482c7000453087191432085401d8beb046a0aac1518205148a28cc51d88d103c20e1c94440c3800228642688a610b5a295c08781090226006c5148a2100e24b34617838d148a28ec18c8a2f06ce0aac1029480800b000452d8003149e286453080430c2a001452584ad0e2a15d473f8db913ee030c0878109022617dc5148a2100e24b341538a450ff628ba061c00114b6000c527850514a6001427180090086298452587150aea286430a84ad1cfe36e4486897b09a24a7451b8593168a1f4c3eb87df14e201c43b8800b1452025404d8a2f054e288408f803906960d448c7409b80762d72005c09f1981002600085930cf61a0433f8a2902c629c2002c00114b6000c52780430c2a1414529929d146e286453093b5145e1c5c10a8005008e1fd408983630012291445584171c7d00260008a5b0fbe16b452b8003149e141452993b5145e0d8c50c929d146e085453087170c2a164c1788a17144200dc0038a3b0012084c11a82a30dca28cc40183f313f209a46ca8077223e070c5124009800200dc1b18113042a18545308933125624d46ca895f18c62d7ca398dff145229c444287711545001e38b8205165e2d646d640058002296c2d68a570006293c2828a5314324a7451b93b5145e08540218a610e2e18542c98005144200dc1bc8007148a0bc40048a3b040a08d449a800b18c603740cb8a2502f229ba004c37b161e4464425811f07e6027c0f0808501a5001e01b8215039e0aac48140058002296c2d68a570006293c2828a5314c24ed45178717253a28dc2c98a19142e2fa40298a4511560dd41558005147603cc1bf9153029a04540d48a29083a51a2002c717040a49fc5ac8b06800700042838a5314b616b452b8a6104ca135c272800914be19f40018005000e010c30a809b148a22ac59a8071018615a42b88a4b02fe2fe2061c0010c2a141c52984d714c216b452b80c317f254fc0bf8a3314960a9c5178375056e080401d9480854f0e247a140c38002141c529808d018600cc01a8a2f1496096e1c48876818700042838a5318f226e459281d1272a02d416182bd00c228bcaa78a32813700040048a5f14b6141c52984e50006001400380430c2a099426b80c302820e6c176809b17f20f1c7de82450ae2292c017870109e225ec9d480ff02262d6a061c0010b5a295c2838a53000e010c30a867d04ca135c5308a2f0186292c25f8be902fe165c7558bf9005e02342b8825b14760a9c442889d112229bc53886710e9614dc030830113ee322c6d64301964a264405b875913a50a9e0008205011a1c5c26b927f09d227dc15082ad1a6a264451b8b2f0eb23eec038425b8002141c529857114c216b452b80f307222bec1538b0f07e60c941df8a6f144a28cc3d6889d0cb6071c3a283b0818700045308a2f0e2e18542838a530cfa135c2d68a5709ce15a401d873309e236e44dc80c314760e441538b0f14de289444e86b0818700ec38b84d709e22cac4998db913ee25ec1b7820524fe52046f88885054226243ac8e76800f00042838a5304ca135c53085ad14ae41cc6178a4b147615a43098007148a0e7c0ca8a2f00761c641028d8512f62cac4998b2f00e24b345148097021e23b49d482150fa634a451b4007800216b452b90731496184c2838a530ad230bc51d826509ae29840618007145e00ec102948105860adc5fc953f1465001e00085ad14ae41cc525826514c2141c52980f70e4e0e8400340c3800216b452b907314960994530850714a60d441b38a2f01ee1c9c003c31914de1a9c5fc88a503a2030a002c0010006002452f850709ca09945298a5b0b5a) (ReplayFast.packedGroup 6 0x1b6c5258a6d145e11bc13f8a210212185c01881cd24464a1c6508a25275e042c0958351148a2c3c122848b14760b7c47e830314662d3c036826284ff015c84141118002298439c857d1432044452281d10592031c3ca85e513d226ec61a94450a3a3cda088c00104fe29b42d68a5714c21ce42be8a190222184c30b8a4b144211bc617839f0f2a28ec43989e913c628bc61a8afd006608147cd823300e2008c9668f0509ff06ec5144111800209fc53685ad14ae14145298a610e7215f450c811113d2278c59589bb186a2bf41988a4b08de122c5178009039a28846178a3b006600047b98a29259a3e6c02340098afa0022245c0010afa1cac1ce824510e60b7c5108a33039a3b1a237c00104720b1c3958a2e8663134401a8d848223000450c87950f160a8411c82c7056a1d645178a371b3a0a6414b872b1f7628a4043840d088a292c0238a7109a21f94088427f800214145298a610e7215f450c8615018e291413789f713f2305c63487950f160a8415a8759146e367414c82971452021c206810f0d0206ec0c5426f80020a0c27f8cac818f15f40e882c90f2a27a44dd8c350013476c79b40058002296c2d68a570006293c2828a5314c2001453587390af6002402188a723e2031c522827913d2278c4f089bb13e633e41378015144a28ec2fa8a6f0cae45e43d7846f1b6d09e60008330818f00040028a6b14b6000c527850514a6002402191f1114e18542bd8a610e72031c51b827f09fe27dc4fc89ef182e26ec3ca878b055e0aa413c8a2f146601540a0920d1442122c51244ff85061f4c3ef8071202213c6000835106f6201c3db8a3a8507000440287fd1b220d443d687b714de4cf451d427f800200145358a5b0006293c004804323e2229c30a857b14c21ce453887f10fae1d8c33f878b1c8a278c57b89f310c22014206842f06a21b8a063c001114e028416c8163052a1d643bb840d0f1629c44ef87d70cfe326a004c001149e29ac2bd850514a629840048a45018e09fc51b80a105b2058c14a87590eee103421e8a71008e225433f87e5169109fe0008a4f0af616b452b850514a62864530827f05ca0bac5198a2f04021c4c10a84f1261608cc499892b126a2cac4af8be30f462ed45258a6f0b1a2b0451d8283145213fc3b18a7089ff00040f0809f0eb2085445d86a3088e002c55181a7098e1f4c3f580ff11ea011c1428355067d0a0e00085ad14ae28642788215012a0a0a278c001149e14145298037007628842788a4a8507000450c810f0b5a295c527850514a629843898233126624d459588f517c61e8c2f38bb5149629bc5608a3b05062884278c39f18dd0a0e1b68f9084ff0004527857b14c21ce450c827f1496134425686132a2a30344bd8ae916562e2c4f189330f1e2ed45408a6f14e22b0451d84e9145e0e740a08243144200bc08492dd14521a0404a81b711da0a0c0c544e980760854102823284ff0004527857b0b5a295c2828a5314c21ce450c84af145e1c4c10a827f18de288430b803709d21e544f489e313762bf42459131144a0db45878a3a89d3000450c80370c2e29843898885114222545378a71158228ec1b68f91120628a40d48cb484ff0004530871314320d441cf8387072628840238a3b0c2e00dc7c88205175e240c514907701ba06a444288a1112a28945378f8314e1031e000850514a600245228a6b0af6298439c82a1018e2e1c13f8a37055e28bc257c39d0a4509fe000858d14c202840b182950eb21ddc2ad840d087a29c402388950cfe1f944308a13182e1e2c38087130a02015451740c780020a84535857b0a0a294c53087391432292c25686132a2a30344bd8ae913c609e43c58885114222545378a71018e28dc3bb8162818f00041508a6b055e0aa45178a33073a03a41fd8269018e129a13cc0011432292c26882a114d61d640b18a37055e0aa413f8279145e28cc0a080e9144200bc95a4009800229ac2bd850514a6298439c8a19115a002452584ad0c2654546068ae913c60cc63ca878b05420acc3ac8265946e058e05082988013000453588ad0af616b452b8a610e7228645c3800906a2058c0238265144230bc1d08a3b145e21441028713211109960008351115a28645308617039e0994517872b00aa0e5c1238a3b05420b541708a371466105c1e6820b09061f348ef897284cb1c4c10c82c5006e240a0b1c00106a229ac1c6838b070228845178851147600dc389820520ed00260008a6b115a15ec2d68a5714c21ce450c8523145e2144389879513d236544dd826f144a00240618a210c2e00dc18540c380a63112004c0010b5a295c07f810f021228a451081d300a64582002c00114b616b452b8003149e14145298a19000a00245c380c31452058c1808a4504ca03fc0848113144201c402981db071a052a180c7250b2623445a342658002141452993b5145e4a7451b8a1914c20994510803704250996000850514a64a7451b93b5145e0aac04f8a19042a1c945c3859314c2014c0ed8c2f0aa203540678a3b0bba176c1748061040a0d9c1288a33008e1d1c1e6841704c624f449f8c3b12e20cfc23f87d31a09058e0008003149e14145298a5b0b5a295c0618a29013e00249da8a2f000a1c945c3929d146e164c50c8a610bd617a430b8a21142e014c0ed8c2f148a154406a80cf1476)) (q (ReplayFast.packedGroup 6 0x10ec088821304be29b43f583490696103422b845901fe28dc51482b10d022dc212fc00103a215f42d68a5714c222ac12f837706ea0dac5108a2f147623e442587ad0f920efc53787430cae0ec212fc001115607442be8a6104be28bc2448911275e288443b8a4b095a1c5458544898c2a3122109c001143210ec0e8857d14c20d4410980430c2a22ac12f8a2f071228849d794cd122227e45938cbc84bf22ac0e8857d05861c5c616421380020d4450c843b0b5a295c2828a5314c222dc3f5838d0716288451781090c2e4eac1098a29091228da088c00114b6000c527850514a600145fc808f148a07440648a6b0afa2984538867f1132044424f825f06a20eb4536838d0716288451786171c310eb630a94c90759097e0008003149e14145298a5b0b5a295c0648a6b011e2914538849f113219fc50c800517f210ec12f830b0fe1127e000840d0842107c5148a370eea028c14f425f8692097c1a5443b800200d42d48a4a861700040e8857d061628bc161843b12e225cc59289bb1f821474a22443b80021214241836706070efc181430b80021c9c12282a105c60b5c5198a3700da022c05b8b2512e2120c1df83cd0607212c51d425f8002103452d8003149e29840028bf90afa0324535808f148a044444c867f03a2286407f85f3149616a412f8a2f26c621dc1228a21023e0a8417182d70c2e112c5198a370d7a31fc521824d011626e40158c0e84bf000407f88990cfe07441618b7114520454510861706e63862088c001113219fc0e88a190b5a295c3e985f70bd21f5c35e8a6d137226dc6dc8ca10662292c2d48725061628841c68c2f04fe0d2451d8a2f081a0d9c70c408f800203245358003149e296c2828a53000a2fe42be8a19022201c4181808f0fa617bc0eb8a710fae29b40ca8387145e0d24019840d087a10fc51b8a29055a3c820ebc771117e1104551834f06920e1408f408f8002296c0018a4f0a0a294c088807106060324535800517f215f450c8a6109fe29c43b885470bce28dc04782a105da0b9c5178a3300661d1c0368201184a02dc47e8b4f16d6098c12f8657077e0934537843b1485023e0008a5b0006293c2828a53019229ac0888071000a2fe418184ff14e21dc42f38a37088228642a388bf0afa29840478a210062196c5148aa30fd6010c0eb8351070628bc38b881283af00040e6857d0b5a295c252849f03ae0efc512865900d612ec05a889d11fa29bc57c848b1c9e28ea32dc1812756047c9ab408f80021dc42f38a37088228645fc8547117e0c0c53092cd070a4e3c5148349094a1a040dd87eb026a17cc021824314961854517858b0b52023a2f3c2db1f75023e0008a1904ea0ab410a808f014a2dc499788fb084e131c5c58a430aca06244378e028607000450c810f02120c0c51444ff800219fc2be850514a6286453085f31496162c2d484ff0c2a185c5368a21032a234439292cd145e320c5148a37037610cc1568b708b53000401880331442096c51744ff8002141452985ad14ae298450c857d0cfe17cc525858b09fe29b40ca88d1170e1c941c38a2f1906191c51b85d101160854263932e89ff0004530889109fe37f413783510e2e0f1c51744ff800215f450c89f713f22c944dd8f731e8a28a40e68303a59a2882088c001019229ac0018a4f14b616b452b850514a600145fc857d143229841958113022229c43fb867f0fca0c0c5178033043217cc52585e700861854448871706c616a427f8bf68be71344309937d0661179e00088d10b162e1c3928c831036208c51b85d106a2022c21784c720bd16a600087e50c2a224438b83631c7e4ca4206842f0542366c51b430380021f9433f8a19032a0bb40218891060600bc01a944f048d0c0e0008615022629841818a4b078e0e6c51081cd13f50c0e2688b45263904460008a5b0006293c2828a531432044c0648a6b000a2fe42be8a610a8e044452584d10c2600d4198897b1b722ba447689b911fe086410f8f73145e28dc51482ed108504460008003149e14145298a5b0b5a295c50c800517f2151c0648a6b117e1dc4195857d14c2044402187f50c2a1f7c5518a290d0206ec18183c7145e1c5c0198363000e2fdc51d848b113a29ba245c7c926790c0e00087df0c2a29841a893ab14420e441cd8a3b145e00cc00341118002293c2828a530b1629840ca8b870e4a28bc3d087a90066086415082e714661d5c03687c3016e191c47f8351226503260008a5b0b5a295c0018a4f0a0a294c0028bf9143229840888885115a229c4508895148a29b45378a710f862b0451d8303091628bc01982c701922e1c2a385a9008e044c7cd826106aa0864499892b0be6365461a895f275e3c1419f8a210352071c206839f09420ff451245a9870e4d322a3c001010e02240458a29146e111c29bc777053d032600085ad14ae2984517820514322fe4019857d1496017426884ad0c2603245dd8f5f144228941a8864903d1122e0008a5b0b5a295c0018a4f0a0a294c0028bf90222229c53688a114de1f0c44a8a71115a29143c0857d0d522864530848b1496138c2d484d10c2600d4198897b1b722ba44dc88ff1ee628a422389e5255628dc023808b1895122e5c38c288607000438095150e26292c5178b872449044600085ad14ae298439c8a1902221c04a8a91f10e26) (q (ReplayFast.packedGroup 6 0x36e4636820f145e1c046f2413f80021414529929d146e16b452b849f119e163c50c8a61068a5394617938714de4b2451d867b0e8622341eb8a290f7a20f40878095035e386c50440c98002130452588cf149e1414529858f061600d401c866701922fe2047c001119e16b452b8b89149e1414529858f143206544728a2f144a023c3928a4b0982084c01d8001149e141452985ad14ae233c4728a25050e292c517858f1432298409f87a70e6a0cc42bc8bf903f204cc36687570ac2317c78d8b8d00bd0cc625694d4850f163c030806b17f207e463e8f1a842700042828a5311ca193c33186cf14de07dc56087c3221904fe0008a61095a0a8417882db17f228dc0358579011602dc5818e8e811f233c10940098002001452f8003149e1414529858f14b616b452b8a190ee21a5c45e800917121b3409f8a4503f207dc5fc8a210062023c109c7a1092e1ea209fc00114b616b452b8003149e1414529800514be163c45e869700122e243628669144a175c2ea86cd23661dc450c830b011e20943d48287019608ec09f8058811f000452d85ad14ae000c527850514a6001452f87710d2e00245c488bd0b1e46cc36285d70d9a06a43348a251432023c02385470426044c5308a6f0e86176438087250e4e203c52584e3145e0c9426884ad0aca28ec04387bd040a23b4374430b800200bc14387250e4e292c01d8a2e850f00045378a61149e141452987a10f5215443ab82a114960ba47528bf88427000453788bd143229845778e8524e6207c4df882f081a29141a887250e4e11441eb8a4b145e28dc155803b2739023e3f58aef20d63a12004c001000a297c45e8003149e141452986970b1e296c2d68a571432010c0048071011e2fe421d81110bae17342ec86cd04260d441928a3b06d60dc452281f71441084e000800314b616b452b8a4f0a0a294c0028a5f0b1e1dc445e80430d2e28640048071011e2fe421d81110cce093c5308a6f0e86173436685d90bae193c109861d144207dc6d28a45147636dc5f9846c842700040018a5b0b5a295c527850514a6001452f858f0ee222f4021869714320024038808f17f210ec0888667049e298453787430b9a1b340d485d90bae193c10989f913e2365467c911f144207dc6d28a4508da28ea127c00114c21c0438b87a10f522a1c51742138f5e36dc4018a450fa6075a103c4d10e2a38b2088c001143216b452b8a610d961b140d4861117962fbc5108a4b0212329c26887151c8238b2047c0010a0a294c34b858f143216b452b8a61011e343433383451682292c4708a210c22329c2688715007229cc716408f80021414529929d146e22f434b87710b1e16b452b8a6114de1d0c3d7808f1102220c41387d302224bf47c586cb0d8a288452281ef0c222fbc653889f144a292c3318715217904460008a610f5e16b452b864f0b9a1b340fc81f5148a288444f861d06ee20cc5f98dfc811f00045308a6f0f5e22f450c85ad14ae103422c8441089a28a45228a43105e043c04a889f078a21f41a1808f0c9e1734334883d0d9a289450481a902a22492047c0011432043c2d68a5725fa1b2c3628a21035207bc3088ca70ba6239c5128a3b01ba04b2004c00114b616b452b8003149e010c0028a5f117a141452986970ee22864530832b02261f7c3fa887d1106209c206800917f24a7451b821f011e29bc93987430f5e29141af889f067e25844b48cf918c620cc103864f01934bf4510408f8d2e1dc42c78d0d0cce20ac2718f8b00161172004c001000a297c0018a4f0a0a294c34b8771117a220c43e858f14b616b452b8a19015a002452291ff1a1249cc0528d0d23d50026000840d104e1f7c08988bd0a0a294c3b888550b1e1e04530835f0012023c51b808b043e0cfc4b28961129636e467c8287051a1dbc4ed8937019229bc41787430f5e227c41a83af07aa093a064c0010a0a294c34b85ad14ae29846868b41149618442bc8330811f00042d68a570a0a294c53085f308a228a441780890372343452584d1095a00d42bc89cc8013000415082b1057a1e9c51b8a330e9a304a002c00114b6000c527850514a62864530800517f215f40648a6b011e29140e88111008e084c02186150fbe22ac1af83ad123a37f42448a71145227e448287710be626ec51b82b10011084e0008a190a0a294c109835109760c2c5388771116e151c2d48031006628841d08a2e8b53000408981d10afa141452985a9145217cc51b808b082e3c1447d88ff18762ea447645f381462b622d4c11303a21a0477745478002086410f8a2f146e1c9c16b926905310c2e00084bb022607442828a5311321f9424f830b1782121427fc02321ae25c225dc0010a0a294c15082b104be28dc510877505324eac1d8c0a314510c2e00081d1003a00c49cb825f1441084e0008a19022615f42d68a570a0a294c530821314e219fc44c87e5093e17cc1858a4b005e00cc3928249145d084e00081d10afa286453082131496184c1988db915d224344dc88ff006a00042828a530ee2074450c85ad14ae042c7b98a211452097c782808701162b6451b425f80020a8416186c88427000445b850514a61dc42d68a570b162e1c39288250f421eb43e187c70e6a29bc51d865707a222941d841118002296c0018a4f000a2fe40478a4503a20324535857d1432) (ReplayFast.packedGroup 6 0x10dc3ac840d148620a442e408f800221545358a370ef61d8c047878b077e515a0bbc001013e02845148a370d1a10cc3b1886082df00042d68a57149e14145298a6105064cfc30c861d06a2292c6378a2082d7000415082d901932ec43b18a36811f000414c826b146e28cc3b19180801300040028a5f14b616b452b8003149e14145298a190b1e0024538808f00861f5c064929d060605bc52288d505e2092c2af85610d3205ac3d48c9d1e36093c537882d0eae221c96d826702ee05542e784a314420eec1c28464849f51448cf873304822022125c58f163105de0008a4f0a0a294c5308a6f0f5e187417888d50b1e157c2b0869902d6093c64e8f1b14521d5c3fe802f04ce4b6c4fc85cf144a36541a881ab223d05be000850514a616b452b8a7106064a7451b87d70b1e2984449849f02ee28a434c809f0496288430e83771bfa27cc4b7816f14de199c46486ca82df0004198816f14660a941ea847e8663289451583d70901092e000850514a6163c2d68a5714c22f2c1a286c714de193c33487430f5e2894125818d87ae3ee20bbc0010a0a294c2d68a5714e2127c4498303253a28dc3eb8a1914c2043c3468095040e28841a28a6f105a1d0c3d7824b13ee27e44f7893f18d22bdc0c5818d10be06bc0a78829144a290c33480f1077605dc1df83ed07d201845198dcf1475092e000824b0c32292c9da8a2f0e2e33a2125c00110021ff41a883750e02092c51742078d1a224c3eb861d06ee081c55c430380024a7451b87d7143229840d481f903ea078c5228a211452224c24f81090c3a0ddc34680950316081e5f68dfc819300040048a5b0006001452f8a71011e1fc40218a1917f203245228207035207dc0f28a21023e28a4084861d0d1a022410b8047170610c46134217a23212341a742078002235453887d7149e16b452b82170cd2081a10bc00111aa1414529858f14c23b0c367867b0d322f2c5f78a291442292c26887150af22712103c0010b5a295c527850514a62894538858f14c2193c2eb85cd0bb2199c3668a6f105a19ec2af86990e861ebc443824f1452055408781ad0112056c0c4818b02a210340c9c3bd1485056e0008921123e27cc67c933f107a0d441ee80cb864a28ea064c00114b616b452b8003149e14145298bf9001229c40028a5f011e010c3eb858f14322984449849f02b6064c5128081038a032c103864f0b9a199c3668a6f0e861ebc1eb80c9107a0a8416182b1057a282c5178a37146625d43ba8299052e09b48e58799027f0d4412240cb80020714530850514a6158434c8a290112032c09f4193800200245388a5b0b5a295c0018a4f0a0a294c0028a5f011e010c3eb8a190cd2081c34c8a29037202240c9420780021414529858f14c21b2c36388c917962fbc5378a2114961ebc1bb84d10e2a15e402541938002296c2d68a57000a297c3348003149e1414529800914e2127c047804311261f5c2c78a191452043c346818b124624844938b251b7228544308759032600bc00f80310876266c51081230c2245820c9c0010a0a294c5308f0505420ac451b82990ac21b1c3088bef040e292a0adc001149e1414529849f011e010c4498bf90fae286453081a9042e056c51281eb03b2288451481090c3a0ddc0188131125e1b5c473415b8002293c5fc815b0102064a10bc0010352286453080870112022c00c8a29146e077c3ba829f14421154109c9fb008d064e00081a90a0a294c2d68a57093e224c50c8a61027e0a8415882bd146e28cc3ba8297053209b413481930e6a1d341df8a2914de043c34687af0cc6062c41e8cf9123d04fe00080c914de232409f8b2512e21214241835106d60c0a09fc0010a0a294c2c78abd1e0a15e40178033149618fc9b1830a819301ac3a187af07ae25b2047c001149e1414529858f143216b452b8a611712233c04787750ab6157c51b91b30d8a1b34537864f0baa19a43a18a25019207dc0fa8217148a2fe452582b100d6022c2568d60819300040d4850514a6163c50c8a21021203240fc81e3148a28a424f888d07ae1a3404a8b8106a20dcc18c8a2e819300045108a610e8628645fc806b0062022c0648a45032a28bc02c82ad09f63a8c52540c980021414529849f111a0f5c1588bd31e09023e00088cf0b5a295c5c48a4f0a0a294c2c78a19011e291424f80c9144a06143348a210d8a1b3c33d85610d3206a40f78a2917f200c404491fb12462c9478280cb85420ac49618a3681930004527850514a616b452b8a45093e233c2c78a19027e193c28a850f0cc61b143678a6f0cf6156434c81a91452043c06492fd01ee2fe4517803304be2dc2064c0010352056c2d68a57149e14145298a45119e163c50c8a2103f6032c52580c9050d032e392850101961ea209fc001119e293c2828a530b1e16b452b82130e4a3f843d482a1027e0c2c198805905d2032c099875686630b8c11d80b10ead0c2e28189c90baa1d5209fc0010e4a141452985ad14ae127c50c8a61185e04fc13f8a3b17f228bc1e78033038a0d9c9ce84ff08f9084e0008a190b5a295c5278a61149612b4064821317f201ac2bc81c5050e288412f91490daa3a8a143c001143213442d68a570212186c567810a842700040ad88cf0a0a294c2c78a190b5a295c530929d146e04fc5108a2b0212186c085890d1a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b343fb85570aaa308a047c0010afe1ce42828a531e6e3a8c47e8a4b19f2162441e8d2b011d028e000806b0afe1ce42828a53006206fc7518ea11e6e292c36c89050b122f8c6958795011f2224538404b800215fc2828a530b5a295c0998a6f1712298439c8a1911460b2402587950e02545438986d9149628bc2c4827f1442042401881cb011e193c3348ea100d62892047c0010aa61b1c45c867b0d3229c47798a2880970004164850514a616b452b813314de228c2bf8b89143227a460b8d95186a25c455e8a250cd2154c45c8a71011e028c5108c2f01e228ec9d18b530372106c02540a3821200c40e58f37090e04a40308f1e811f00041a8808f14420da451d80f51fed023e0008351143230bc078814d147600bc1a98e31009701c41288a28802b000452d85ad14ae000c5278a61001229ac39c800514be28648f8804b148a22a40478bf90afe0b243ca89e913c630d44f98abd002a289451d86690bea03d45378db706a20d7c1bb85d3109601c451083e903d629d40a3811502b1023e00088a923e216b452b8a4f0a0a294c53087391432028c53880cb011e03240bb8d35182e05bc017801d02b600041508bb10ec628dc16a82cf145e52b4519417780021f5c45485ad14ae293c2828a5314c227dc50980151b6e4cfc6438177147629bc3d68a4b20c203cc632832682df000445487390a0a294c60b82790aee292c029811102b730dc51b8763159104460008c171a6a0a845d88763146e0b541678a2f26ce28ca064c0010b5a295c2828a531152032c3eb859114c2288430e8dfd13ee27bc6dc8c1715ee083c0bb8a4b0c7e032449781b51456491c51440c9800200bc01b80d5145e0a8416a80c8819700043eb8a61035207d40f18a211452042430e8377125e006410340a3800214145298591143216b452b8a610d2e028c0f781f5144a28841bb80cb168229bc3d78db707ae198c7dc40cb800228642d68a570b9a2fbc36181110072292a051c0010a0a294c34b85910b5a295c530808f014617345e58bef11c228845258a6f041e35f46db40a3800229842d68a570d8e2d04327866914de28943d7818d1b6d023e000835106ee0dd41b58a21145e28ec5e5805101e60532025c001001229ac0028a5f14b616b452b8003149e1414529804b14e2023c6a38bf8811f0004460850514a61a5c2d68a57143215fc0478b0103e207dc0f28a25144228a4035861d00623ddc7bc811101b203741a885d70195023e00088c10d2e16b452b91f1143229842aa85891496134430c8035260236e448689f704de226c5378a9f1442028c88f808f03661f4c8ff8a28814700041a88371091628ea047c00114c216b452b8803223e1edc0df8a3b0bea2892025c001001229ac52d8003149e141452991f1000a297c50c8a610fae223c0478bf902de29bc02585891496134430c8d812601012e000821314b616b452b8003149e14145298a61000a297c0048a6b011e2fe40b78a6f0f5e1d4c2bf888f0fae47c439c8a19042e056c02580a30a3a05943ca902b13d2278c1a88c3513e60a0c30881930d8e093e34c8a28832700040448fd7016e288401790f682cb000415082c1246628ca051c0010afe223c3eb85ad14ae298439c8193182e0594829806100da028a0c9c0010f5e16b452b89f7140e0a0c99f883d0c3218741a883bf1496288487b884b00ae28ec93f8a2e82cb00042bf888f0e7214145298c1729162f1c829878b149628dc15087590c7e0a642b086c68097000442a8a4f0a0a294c5fc816f105a29bc2bf8a610e722864512808100d6198c0258a29032602240d68923164a49b479b80a3a00628ca025c0010b5a295c53087af0fae47c434c80a30d8e17b45e58bef1442292c653804a82b700042d68a570a0a294c530816f14de1ebc42a882d0afe223c3eb91f10e72286432785d70bb219a43608a2500d6056c0c980a30bca36444fb89f1182e33e43c588591341028e0008a2514c21ebc44791f102ca06fc51092cd008e093c52180a31052099a127c00108720ee41ef83e1147628cc1ac82c120550596000824f04ce20a4521843902c9099e5d2917710bd093e20680a302cb0ef41dc814f077e0592051c001081a290c0ab8429034a028c51b4193800228945148155021e1a3404481ad031610342158192842f00041098a5b0b5a295c0018a4f0a0a294c530800514be0024535808f17f205bc53787af111e47c439c8a19042e193c2eb85cd0bb219a43668a250cf6157c2b0869902b628a40878089035a062c206843304ed085e0008213000a297c10b86ca842700040028a5f03ca084a10bc0010006293c0048a6b14b61414529800514be023c5fc857f0fae47c450c867b0d3228a410986cf17962fbc5108a4b09a22712109c00114b6000c0028a5f0012023c5fc87f910aa1fc4535888f143229840d481f71442047c0188217042505be000857f111e1f5c8f885ad14ae14145298a610e7228643338a9f119a288430e8031050627dc6dc8c17041e2f1c3ca878b149628dc15087590b120a642b08110811f000453591f1143216b452b8a4f0a0a294c530859103f2023c3338a9f119a1b2c3678a210cf618445f78109194e292c2689304811f0004535888f0fae293c2828a5314c21ce453787530f5e05bc4fb89f113de305c67c8af702d605dc0478163052a) (ReplayFast.packedGroup 6 0xe43168130895b022c01882b50b0e02ea24fc41920c9125e9108a2880030004a27448980024d8a232c00129c1117600093188877000451a442b800229a2214c00114cd0fb60008a4c87d3000451043dd800228da1ddc00114390ebe0008a4a875b000451e4345800228e2198c00114c50ca60008a1e8607000450c4287800229ba141c00114b909de0008a5484e70004528426f800229aa133c001148509960008a4084a3000453842178002286a109c001149d081e0008a3a83ff000451941f1800228c20c9c001144d06360008a4882ef0004517416f8002297a0b5c57f0ffe40ac4fb851f21bd056e0d98a2882b307046c9413b842a4e2a04ec09d145104ce5f784fa8223074416183730c5a3c52085c6650d8902f62bd80bc81e30b241bb81cb0c52347c9c640dd97de1b12064c0cf01ae0b3c05540bf879e08143e08a768023192400840bd8f6a1c5c45393bd0e720abc62640a397e2511a038c71906ce08147af404b91262cfa023c2c91c25005614c829508ae1de2008c3a11889002604b810f0d164b7a002c59d03ea1b1a001c00114b6000c527850514a6298450c800514be0024535801514da2e2402581a9002201c45fc81f903ea29145108109008e292c256857700720a1a023c0010b2216b452b8b89143201543958523048e0c2c1a8838b05420b5444288b9008e28dc53887e50836087c5e040718002296c0018a4f000a297c004801514da2e240258011035229ac50c8a6100e228840fb81eb151629145128a4b00d612b401a81fe80e300040018a4f001229ac2bf8a5b0b5a295c0028a5f002a29b45c4804b002206a450c8125021200c40518a2503e207645228a29023e0b2471888ff1942042c2f28eef16e201c4206838b068d028e0008003149e0024535857f009606a400a8a6d14b6286403580a3121a2c946dc8f37047211bc380820f1495028e0008a5b0006293c50c8031021204940048a6b0afe001452f801514da2e2402580110352028c51d80dd176e50640958357148a179430d807103ca292c514811f08de2dc42068f00814700040358a19006204242bf85ad14ae0e5c7fb884b01b20efc095861b149611bc39580bd016223f45378af91ef5004600081a914d628642d68a57149e28bc0518bf90afe0b1c0198011148a07c40fb81e5144a2884514806b02123f5c47e88ff15f2328405f8a3b15820e4c7fb884b14de03641df8f7a817f0db45db4011800216b452b8a4f01462fe451781a914d62864008889714e202fc4518a6e817f00045278a6b0afe16b452b850514a6298451787130cce1f0c6868a4b09821cc463b85e1016204ec51040118002286401982c70afe16b452b8a610e261ce40088cb914960dcc0648a20814700045358a61145e1c4c0d48a190a0a294c2c881f903de07d40f18a45144a28845148851006e0dcc0478a6f118a46cc2af869714e2225c210848512e234d40888c6d04c9023e1b987130e72228c1eb8663222a28044b886e51599012e000800514be296c2d68a57002a29b45c48003149e14145298a61001229ac39c8a19026629bc3a9804b0b22023c0518a4511a640a49428d2b0d9a1754538855f0ac2156434c8889241628a40178011149612bc27c8a2f0e0202fc0b18a37042a1d8c219809501972ecc3c640bf80020b9416c816b146628dc54e89e2814700042828a530b2216b452b813314de286453088a3014602fc0088a4b01e228bc02a80ca81e3000453080bf0a0a294c0998a6f11461ce450c871301e228841b98159146e0b3c51983d504023044289907682b300041b98a610e261414529813314de228c98b89351a6a2f8c4b88bb1222a1d8c5128a710cd222e42a940f180021c4c4518739185e032451d850d0f7a08149f340bf80021414529813314de228c2c88739143200bc00e80bf1496032c5178037144230bc0648a3b0a1a1ef410283670651032e3958499192e1542064c001143230bc51d8a8b145e1c4c1028367211102fe0008a19095a54542bb8039007628845178c2f05c228ec4068a32814700042828a530b5a295c0998a6f1146164453080a3005e007400c80d50aba158404f80a10d9a1b1c5148a371172175420e8a7109f61d8c5258577147d028e00088a30a0a294c2c885ad14ae29840088a4b01462a8406a40a38002015451780a300a62882051c0010a0a294c2c88a610e720dcc051850f0196144c05f80c91925032e0008373024a298438988a301a601840648a3304d64b6c1df8a251456445450089710dca35ea064c3d504023042051c00106e6298438988a3232641dc4b882050402445451d8a3304e62892008c4ad0021023e000850514a616445358a610542023c5228851057e0acc1188a33146e288413680a100ee0354515802f00aa292c2568577050d023e00082a10a0a294c2c885ad14ae04cc5378a610e72234c69586cd14e2157c2b0888902c6035451b802f0ec60abc5178141095e288452584ad2a2a15dc30d8fa6809700040048a5b0b5a295c0018a4f0a0a294c0028a5f002a29b40998753171229ac5fc804b148a234c4728081192a00040018a4f14b616b452b850514a6001452f801514da2e240048a6b0096291446988e5144a01ac2a985d90bae193c0998a6f143229840518a21185e0e7c51d881f029a0f743de802f011e06b45148699259a)) (q (ReplayFast.packedGroup 6 0x12cc05b82c9148919be462866f03d63a9a361c6d100060c0c01a87110e7219f42d88add096e30344be8ae91f8a267c5b588ff03fe03ac0308a25080a09a415082df1756291444288ad1c6205bc7198a2888e71b440018303006a1ce42d88add0c9e197c32885b7144a05bc0f5869117964c1c9628885148a0b245d641df8da2000c1818035015a139c13785b115ba12dc1f4805b01ca189c5eb800f12fa082c4cf81ff0a3a03a4522836903960b2492841398da2000c10985b1098a04e45fc81df0af21a9a0efc6d1000604e45fc80dd040e0c0c10985b1098a2b7423983e901ca1af436081df0c9e197c328851d144a05bc7bb88c90d22163c77b8a288d831b440018303006216c456e80e5096e0ebc00084df248a162c27c808317de05bc32881cd10d91af636880030b622b74314862700861ac692283ae88e71b44001813917f20c0c2d88add042612dc26285e1006a11cc2db86250c3e010c0b7819504420bec52282d705c606a41ee81ff0a1a3f1447e45e180060ebc00084df0b162fa427c44738da2000c09c8bf901ba081c109867d08e62914182835106d60d4c0218e6900cd11ce368800302722fe418185b115ba084c25b88cb032a3c3c259808302de07fc55f86510bc10c163688003060600d42d88add096e0c14021822104be0b5c17183dd03fe022c3a3806d04160f345a843058da2000c18185b115ba1c5455f90c71ff625f4442816f1d721a442c78bcb03d61b14512864f01d6267a09cc6d10006037410382130cfa0c0c2d88add096e4ed417783af02720c140b786510c3e077c1f4814104423d0c522808306a2103e455871528f9077e3688003042619f418185b115ba12dc0728039132a267c6dc8909157e39fc3c180430e0200a446181de860b1b4400182130cfa037410393b5075e04e42c983030b622b7425b88c90d224c8418283e9144a039431380390cbe26544cf8db912122afc73f878300861c0401481df832a240409741398da2000c18185b115ba12dc287857502de232499083e901ca189c01c8995133e36e44848139148a3edc041871506e2429a09cc6d1000616c456e83e90c4e0da420740dd8da2000c109867d0b62131456e8473010603741378139148a077c35386250af215d45fc816f11924c841f48377081d1a9e2b386d100060ebc00093b509be13e45fc8bef0afa05ba207c6d100060fa42878567060616c456e84b7007215e42ba8bf902de23243488305144a28ac81743058cde0c1209cc2ed11960e3c1fb84c90486374c1e3813900b62b1c07c41df8da2000c2d8847301060c0c56e84b7081e0fa41ca8877075e3d0c38a86251cfe2fe46dc8ae9006a26e447f945302de0bec0d481eb03be289484b8a28881f1b4400185b108e6020c1818add06ee103c07f801b020e04040338a4706fa0d2c26f87290b1617fc27c440f86ee1b4400185b115ba18a433e8303096e05b41d78715007239fc2078ffb1b7209440b7890d0b1e19cc0988a25035219bc470416d86ee1b4400185b115ba18a418193b509be1ca42c58bf909f24d045f7891102de2c9ca2940dd8da2000c2d8821308e6020c33e84c50e7204cc06e838f072a291407883e881bb1b4400185b1098a084c099847301061c3c39c867d15ba12dc35386a908060c8406c80ef07d218a435880f1148a05b435c899313c61e5444288a702de1a442c4866f01b91ae600185b115ba193c328816f0d2216245f788cd0d8905b636882a1048601545fc82c102ca07fc422826902da129a078c70f0da2000c18185b115ba22a49c680f113ee2fe460b82788d631b4400185b101062b741f486290e1e1ce43c08303096e0ebc3968c0d048a31ec57482a1148a278c7e946a98da2000c2d884c5042604cc041870f0e721e041818add096e289432f86a9075e1cb43128249048a303401782a112fa2eac4cf88a901b21ac2354c6d10006084c2d88add144a197c262813301061c3c39c84b709be1aa45fc806b11ee2dac4da831102de1a442c48bef17be00bc02b83e901f22f64358c4c914891aa600184df042616c456e865f0b1a01546cf92f507d218445f780df132605bc4db909a82671b4400185670afe15ec2bb8bf902de0ebc26f805502651a9e38786d10006084c39c85b115ba12dc192933d064629142008403115207fc07c8a2500ea0afc32f89870ace15fc2bb8bf90d370ebc34cc4df1b3d11ce3688003060616c456e84b70f8a0e5c5608325064611cc5228401080609bc0ff80f9144a1ce415f80751516197c1d787110aee261c32d8885115a2fe4344d32102dd19f63688003060616c456e84b70f5a1b5c3da87c10b8216ec36e8043040e0e5c19283230802100c0ff80f9144a01d454583af08e609bc2bb8d5f181911ce39384728ceb18a45fe4671811600cc05b465b80d6358c55e465995d24c9a32bc72918b119262bf806d1bc518b610c835b226117e630f914e8beb1ed493145ed85560dd43108c051672498a2f0cfc512f9173e3d7889b0e6e35540cc415382a628a20f1c1e31451173637d88ec8b5b47e451445a9954628a22c3c10f0d0217e22a9c1df1451151e08793528a2b044c20b821f20bd143604582b10175076e0ed8a2889ff0b7473b44d78d3628a2260c4d70eba1c1c260898e83bb077451444d1811a00d44c644c18bca17c42f7871e8977) (q (ReplayFast.packedGroup 6 0x36419241338da2000c2d88add050e1eec1a883970266020c3e589f1113e1e9467c8d77107904e636887010e2a09141cb804282671b4400185b115ba0d441cb8ff3010503c602883950485019636880030b622b74143865d0f761d0c09980650282014452288a301ba057413c820713c20e546528cf918a2289206ec6d10e0247c4841804280cb1b4400185b115ba0a1c32e87bb0e8612dc1f48065040e039407880dd06a204e4123870102ba29141ce8083113619d20aec3d1114620f467d827882731b4400185b115ba1eec17082eb03fe29141ea820b11462c6a06ec0dd04860bac52240f18da2000c2d88add005e01541d78627207a0ed2032c6d100060fa42d88add050e19743dd8743096e05b406e8a450d4a0bac3e58243048a12bc0178811075e0ed4032862712fa289406f899e81bb1b4400185b115ba1eec3a18303096e228c07880430a460ebc31387110d85018e36880030b622b7400782870f76084c3a184c501ba0fa4031815d04de04cc09c820702db0e3c1cb8a4501e2020a0aec3510da2000c18180310b622b7435e815d040e0e3c1cb837d148a020c03381cb020e2e0c0b6890d075e36e40efc579264d057635e86d100060c0c01885b115ba19743dd84b701ca1b04711899f0af236e44848f850f05018e368800301ba0fa405682130b622b7400782870cba1d0c2628063040e04e4137885b02ba0bb40e58a4482731b4400183e90b622b7432e87bb096e1e0409981df075e137c237816f17de162427c87010e56020c44d8bfa80c71b4400180dd07d2084c2d88add001e0a1c32e8743060612dc2628063148a072c0ae826f02660b2409c865b14490576368800306060fa401880ad0b622b7425b885b05420b5c17183dd03fe022c0368ea11ac21a9a09cc6d1000603741f481cb060600c410985b115ba003c143865d0e8612dc262878102660b2423a87531d4207fc0308fe480c71b44001830301ba0fa401882130b622b7400782870cba1eec3a184b7098a1a943e5819504de1d4c099813907ea059419080d902ba06cc0e68a2902de1a7c46980630c6a493416f858903fe0ebc32486271329057623a8ea1264a07fa09cc6d100060c0c1f480310b622b7425b8a2501f206fc25a847503fd03763688003001e0a1c2d88add042612dc06e8207072a04e42bc815d04de08fc522819509923c3c74b808301b205bc51281c7093508fe3688003060600d42bc85b115ba0a1c32e8743096e08fc5128ea500d6097c47b8659010508fe36880030b622b74143865d0e8612dc0778321064a0ffc3e581ff0c7a097c036840b1d4206e4514415d8da2000c10980dd040e04e42bc83950b622b7400782870cba1d0c18184b70f021c443a9815d02e608fc52282c91d4a4d84512806d01de07fc1ff8320847f0e5405686d1000616c456e8213096e3a5c512808100d62ab44c382c103fd05ce36880030c7a0a1c2d888851142228c444816f148a0944348924d0aaa21020aec7810106226c0b94139872a1b4400185b115ba003c14387bb098a0ebc2f08a8b04de1f2c35480ef064903763688003042616c456e800f050e19743dd8743098a0bf43e880dd02de2f2c09c826f02660574041889b0e1e355c522839b02e60ebc26f80570b1213ea0b9c6d1000616c4041826f06062b7427380350c4a1cb47698bac82bb1b4400185b1098a084c007828705fa1f4406e816f027209bc0998bcb15ba19743dd874307422a2c1d787111aae2914469864d03ee207c983860d0cf24cc45cc8173047e462209cc6d100062f2c18185b115ba12dc2f08f0f0af2291409c80430e4e0e8486e41398f761c541b5889f28f903763688003042616c456e800f050e19743dd8743060612dc262857d01ba09bc2f0861f0272020c44e8715157e25f467c94d3061241d209cc6d1000606541d08e69148a019c1a9830481bb1b4400182130afa16c456e82870f761d0c18184b70f0222843a980dd00862a2c1d78711006a187c60680c7175625f452281651696289206ec8a10f021b4400185b115ba1eec3a183030ff21c3c31080c7148a0e6c06e8243048a015c39640dd91420a8416f8c2b07b607fa007c6d100060c0c2d88add042612dc26280dd040e04e413787390266003c1d784df02ba2fe423983e91516015c5f4808317be1c3c2c4816f0ca2188445380c7148a0e6c12182a105be261c03681fe88e71b4400184df02661ce433e83030b622b7425b80e5006211bc0b786910b122fbc27c872b010603c452286b9119a2b54436446f8da2000c18180310b622b7407284b70ca2188c0e68995133e21b45928909008611bc5b4415d8da2000c00783af09be04e413780dd040e084c33e85b115ba12dc262858d00aa4bd46cf89dd09fa18445f783e901061c040b780e506e20572007c6d1000616c42628213027209bc09980dd040e19f41818add096e11cc5fc84b307d203ec07286270072003c1da820b12fa07fc4cf864f0cbe1944512816f03de2a0a259c7110e7219f43688003060616c456e84b702822914259816f0c3e22b4361cc0d174e09e2259d321110a2314041836b28f911ce3688003027209bc38885b1098a084c099873901ba081c33e830315ba12dc056803503be11cc361861f0c4a05bc0218691118a19bc512806b24562dac4eb8ae911fa082ca2381ff004a) (ReplayFast.packedGroup 6 0xc1c7818807145207340e5888502de29145f793b0817b24d46318933186a2cac3688003001e05dc2d884c50426018c10380e1040207fc041813306062b7413a80bd17f2022c78281df075e04e405b806100d628941ff8269020a038c1a8837905ea3a5c1f441398da2000c26f81a917f205dc38b85b115ba1ed42b3857f0afa09bc0b7869117de4c3c27d86cd148a016444283750372510c08bc117145102f636880030606003c0bb8215126a318c4998b2b1a6a16c4262821300c6081c070820103fe020c38b8add0f6a04cc25b80bd075e1ccc3129327181a38b4287857504de00a44ca816f05d2036409c8f0f1f6a2f2c0fa8a4504a236841ba925f0fb2019a09cc3af02ee0c0c00185b115ba0fa402f83791fea2adc0d4888523d102f649a8c63126636543688003001e05dc2d880830e2e2b743da81330606084c26284df0b1a367c1f483790c52201c09c8bef02de02f46998891032e09ba09cc6d1000616c456e80830f6a05dc1bc893518c61c5c3148807110a163426f89331b2a04cc18184f90e5e04e40b78d331122065e514817904a104e63488de082671b4400183030b6200bc019803700762fe41f4879f075d041649a8c6312661b44001800f02ee16c4262821300c6081c070820103fe1b84041871715ba1ed4071826f277a05bc0828bf90b220b94522938d15a20fa4312869a820b1b440018691126a2f8c4998c3516560c0c2d88add0afe022c78293270f2a06a41d788850b122fbc36640e3986a26ec36880030b62020c1818add05ce0ba45228bf928a6022c782816f0352072c0e283e9144a0bec07783ff2aa90386368800302ee16c4041871715ba1ed418184b7020a03840718b07126624b461a89ad0e72147c3a3851104de07fc17482d117f219c41ee40e381c21b4400185b101061c5c56e87b5060612dc1a8837506c60de4522806707d2132408c83471d2e03641a5848f087a28942ff814b07ba00bc10a8233125a34d44d680e30e7205bc787826e81c31b4400185b101061c5c56e87b5060612dc0cb816d125a38f4583835106ea0d8c1bc8a4500ce0fa42648119068e3a5c06c843d144a0f74071821502de08cc01780e0820b1b4400181770b62020c38b8add0f6a12dc1508197125a05b471e810502720d441ba8379148a0fa42648f0f1d2e03640b780e31449041615086d102ee09bc4288133058e0abc522836317f20f74082806682db1b4439a874302d9065e36880030b622b743da84b7135a466c39a816d8e8e0a1c50781fe82731b44181813917f200cc16182ad046a29141ee82190eea179c03341398006164c94e83dd042a08d4017803700760fa41d784df17d213ea099c2a10da2000c0bb87170b622b743da8303096e09bc4288739058e0abc5228e3d135a2fe41ee8965125a02840b1829516621ddc206843d04a2019c3ec8f3880c71b44001800f02ee0c0c2d88add042612dc3e0820500c609bc39c87131c7a26b44fb892d0266020c1b7831f160e05bc1508851058e0abc5228bf907ba028461c8295005e10f4597806682671b4400185b115ba12dc3e0817704de1c4c1028739135a24b44ce89e3060605b458382a110a20b1c1578a4517f20f747db816302de1d643bb857b0f16225412840638da2000c0078177040a16c456e87c10606084c25b84c500c604cc0219245075e00ec38c813902da2ad456582a1135a1cd43a3851b03fe267c13580eb080a28920b6c6d100060db41aa83e902bb019403341398e321b4400183030076230c2d88add0c4e187c1f4816f00ca1a44787932105f6019c3378a4517f206a41ad8a25058615e40358d008267081436880030b622b7425b87170266184431486250c420fa41d7816f09be162c27d88c91e1e4c8417d802f148a2fe40d481eb05862894549806b0a222c7a099c36f0e2e081436880030b622b743e08303096e04cc4d687350a3e1d1c28d851103fe267c0758a25080a09c4135807705420b445fc8b0707ba00cc60f413386de1c5c10286d100060c0c2d88add125a27c45658b07166237e4a3083af054222143e9858b026605bc10d8891148a09443b8869d1a121e9c1ee874d054607fa099c00309be16c456e869117de1b3430786c509f606a409a864f09ba0fa2031c6d10006003c0bb82050b622b743e08213096e131414387430cba018c041871706de466c71e89f1140e11b4522813302de1a442c78f0f11aa49341f486111c4504ce310819680c7081436880030b622b743e08303248a0ebc01d87191c7a26b44968b2f00ce018c31383e900cb0e3473440638606000c2d88add1596388c1a880459cd20fa2007c6d100060c0c2d88add042612dc262800f050e1d0c3dd865d00c62fe4032826f276a0bbc1d78133040e01141a88139008608c41c583e900ce1af401c80e5020e407209cc6d100060a1c0228351276a0ebc2d88add0c4a1c5409c83e9028229142368bf317e904e636880030b622b7414387bb01ca2fec81992eb110a227c44387d302de29147e88250808b1b4400193b5075e0bbc2d88add0f760c0c18c8243048a020c7a18045005e1c041f48e2301ca0dc46dc899f09de24247c2413385de1b4400185b101e20fa435e8133148a0e3c35281950f9504ce17786d100064ed41d7813901e20fa42d88add050e1eec099831901061f2c44f83770f4a)))) (q (q (ReplayFast.packedGroup 6 0x18413887530f8a2b041918a4506a20e641c083e900ce041c6e0862c82e31b4400185b115ba12dc0f58a2506062dac976864f0b6e19740b782870d2218d4462866f15823bb41f48a4514520dcc7bc41118da2000c0318207014a023c0ad8bf90b621314007817702da2b7410984b7248a0ebc2bc811102e228940f5c65f00d62daa088c5790da20c0c46188cf11a205bc522811107d20e6411f41718da2000c031820707fe023c5fc8213014a16c42629245075e15e40ad800f02ee05b4099830315ba12dc0b882870cba2dac030826904e20b9c168879b148a0f74480813b12662cac61a85f9009e14340b783e903523ae20b8c3ff0e9a1f145d1827102e20c9a0adc6d104261cd439c874304de0a1c46184010f8a214c138923b064d038649688fd0da2000c18182330046086478280672536019408d815b07d1023e36880030b6213140078177014a05b40998063040e0c0c56e8213096e038404781ff0e8e08040f5826f04be144c03a8a25045226b46a9892d13c22214119878f25d208543ac816f07ba058c45682d9148908a636880030b622b743dd822908060a1a12fc2010e8e04cc3688003060616c456e84b704be3f3c1318c110f5a17043dd822912820d44290828708060c942bd80f902de2314990425f84021b440018303077e08a468a89ad06a224b419182330f8a0864143806721e20f2c3f68a4518e6099a114c6d100060c0c2d88add0f5a17242dd832307320e041f48baf00cd07ae100874702da04cc3688003060616c456e84b7253a49141ee83af042a08cc499892d16562d3c4d685bb0f7613cc8e782870aea098c4618ac102de2914974817387a628920b6c6d100061c4c38c81398d6209ba047c0e1014a1b44001800f02ee04cc03182070606084c2d88add01c62914047839900ca019c3168933125a246467c817302da07ac1918321027209a43e280d901de09bc0308287144a3b2485d81c902dd07ae36880030b622b741df8401050e1eec32e883d110a2294344417381c21b44001800f02ee04cc18185b100c6081c05280e3148a023c03280670c5a34d44b8892d19f20d6c1cc82e9059e09bc1ee841702720efc200817308fd04e6368800304261ce40528063040e0e642d88add06460c843d687c501de0a1c0b98a250cba3142047c6d1000616c40318207014a038c52280e1001e05dc09983030426131456e83e906e6023c09c82e9059e09bc1ee8713262e34d44b881eb0f8a0c9c06c80f9130242040b741eb8da209bc1438753222a09c40cbc0771449023e368800307d20dcc09983030b622b7425b840107fe0a1c5128a2b0f761974047902f0d7a09ba09cc6d10006003c0bb85b100c6081c05280e3148a0fa41b9813315ba084c25b84c504d209ac03b8a25145603e432f83270f5a1f1481786bd0ea5038e1c98ac105ca038a070c0a50da2000c0318207001e05dc2d882a103d629141c98ac101c207fc071c3f3017a0c840f681f301f1038615d82a3032e09ba05ec3f318421d4c13540a58da2000c00781770266018c10382130b621314041871701c208040ff80a5054208a405e80e303d629141f981f3072204e20f5c177055621440cbd29d07b9038e36880030b62020c56e83e901c60fcc20083ff148a0a1c3698a2481c71b4400185b101062b741f486290f6a12dc134826b00ee289407c865f01be40bc00b8327035205bc3e58845108e164478c40bd8da2000c00781770b6213141098063040e03840528229054208040ff86e101061c5c56e87b506062fe416382c3055a09bc52283dd0eea0fcc0828d9d172e0a5c134826b07d228a4133844500c21d3431482511ef20a1c2878829178502963688003001e05dc2d884c50426018c10380e1040207fc37080830e2e04cc1818add017a3e6403380e317f202940cb83e906f244c4013802303be2914166843d1f76158c14a41df8396242c95c41978da2000c5fc87170b622b743da83030426041408c837f148a0d2c967834706ea1814304825108aa224c5149443037232aa052c6d10006003c0bb8063040e16c4262821301c21b8410081ff017a038c5fc83030266020c38b8f9900ce2b7425b83dd042a08dc1a8837506f229141f483f3259a046474b8323145202941a58a2501021f2c30286090fde197c03581ad04e21d343bd8ea10ace1592071c6d1000616c4041871702660c0c07183dd042a08dc1a8837506f229141f482e507e607cc09cc26b06463c2425340e38da2000c2d8830302661c5c7cc806715ba1ed494e82cf0142058c13782950eb2156c3bb855f087a0944522889706ea1e3489889e3182e009c4f98ab7288604641f440bd8da2000c00781770b6213141098063040e038410081ff0dc2020c38b893517c602f41ee80e3253a0b3c0b1826f0eb21ddc3c6888f04a1038e3688003017a0f7449a8c63126630d4595800f02ee16c4262821300c6081c070820103fe020c0998add17f2077c1d780e30a2615fc09c826f01660b4404392c281c71b4400185b115ba084c00781770266020c4998b2b17f2077c1d784df017a0f7461a89bb098a018c10380e1040207fc18180e307d22fa40828a4528a638c455e816f145228942c4840b15be27941bf87f2820b0fcc166839104d23a5c04040e3926a318c4998d950e2e1b4400185b115ba1ed418183790c52) (ReplayFast.packedGroup 6 0xd1424883268cf329843ed861d13de25ec28383ed08ca1c0c7f4820f100a10ac0c6889b114e10a46868282861f29843ed861d08ca04244f7897b0a0e0fb4380820f100a200c0c6830f0662226c4538fe908520a0c686842a861f1eb4380892b120e1194530929d091210ec10e8037025e08dc11a80d9061e0a8c1a28da903e1017e94e843b0e02141c1f6835114c211940bb821d005e19e4194805f09ea1c940418689120e24ac319823708ba09dc1518a5903e2187488f8077144a06ac0e1824b05051a2694e843b0a0e1194530867d08ba296426d92b70fb6025469681790ed210aa33ec62901f119e6120839f00a61cca33ac0a1053215540694671881a1194530822305120a34126809505fa099230bc6230c2e197e22e8a588cbb0d941ab865b94ca2b041a2442583c2027c25081a507ca0ff40ab43f78b6a1eb43dc86a506890ee653087d30faa0d24220842a875303fc0808325068d03e64af85090a72003c53085b50b6611941a880f913ee27e469a8d9507ee05dca6f821d006e08dc15083a906f60d140728e2b025e06a4080809f06190ea62328177006e298410e8351024a1fe42da83ad07521f74083833f025e04c420680d901be06a451283f5064e128c3e5883f116a0ee4215842504c90fde1a885090a72003c530846507060e3c17583ad068a08943ee810701ca04bc096802f003e00e40d48247031a1c04000858d0dfe0cc406a875f014210ea07cc5090a72003c53080f907060e3c17583ad068a1f7455487010e12091c02a818c81f30d444af85090a72003c53085b50b6611940bb94df043a00dc07c837b068a1ee440192d50fa61f5437c888508564acc34e8d09093623b404a843a81f311940bb803714c20874a6f8351024a1fe42da83ad07521f74083833f20862014401840d121a22143d687b11a6a10a47cc83f705420c9c25181ed01f118ce1a885090a72003c530890713de18cc10b85cb06f60e3c1c883ad02ee0ca4a6f80370c52410a2e5c9ef06a21fe42848539001e29842da85b3068a1ee432d83290c52039496a88850cba0a0c45388910ca22274198842b0b9610a41788593137a46ec2558001075119762da85b303f216443488f190d9a193c5f785cb0956063232dc3510a1214e40078a610b6a16cc0a0838502ee0eb4a6f87dd0ffe200c442862126420a0a319c92b13de0d4453085b50b66196c1a287b90c660ca41cd838502ee0eb401994df13fa1f7419888031e1e188414146338f7227bc4bd89070c5200c418380e525aa190c4ad8885031a0a0c2c4863308a5196e4958a610cba0dec1c78329075a05dc31494df0cb519763688391072a39bc94581768cb70d444f789070da20e3c1c88177065200cc8214659875e1b440c6417782ee1b44732464d843e105c51f424b849e0794125464986c24eba287c10f037a107404a86811902062c287911d124d060612781808bf3076c2f9c09f01a9178630b81cf223d163e20d93808303163c84a40c9830203222e4cad31451170656f8a288b6f2bb4514417982f228a2005c00b145115962f98a288abf25145144521a7ba28a228dd00f145103b60768a28861b0c3451445119d3228a2286cedb1451102e2058a2889e7206451444dd99ea28a21a6c34d145112de9ae8a28896b4ce451444b39da228a2256d2a71451126e9508a28892b4a7c5144475a52a28a2239d23f14510a7614e8a2888df47d451440cd819a28a222dcb9d1451116676c8a2888ab270c514415583020552229ceff1451113e76a8a2888973bc451444479b3628a2221c181191110fe65b8a28833f067c514418f831e28a20fdc18103f510e62218a288807113c51441d583aa28a208fc181023d07960f28a2887b71164514411b823628a21e5c44b14510c9621f8a288343068451441a5834a28a2190c69f14510c263508a28860b1a8c514430388a628a217ec43914510bd60c08b7c83a7074c51440ab830202aa053c181014d069e0d38a2884f3116c514426388aa28a20f0c1e1145104760c0811c8247060409141d983b228a212fcb9f145108fe2238a2884531f5c3468bb8822b0454514421383e612920f5c58f27c5068e1ba88a9232505c61b38d8a813f027c514416d80660b1c898413b91aa16843d44139839a12b2099c0e51be904463da84b10076189440389f71a6a36e4562913081c3068c51440a58d2a28a2047c417043e1f7c19f4081883222b46404063915a0b142bd88e317a9013e1b187d911264e0463a8494801f1b4400185b1290e2aac2628213001e05dc0318207026602940b6808f17f204e402781ff0e8e0ae4100806d02e20382027c6d1000616c42628213014a023c5fc8139001e05dc0998063040e0c0c08881eb009e291404083f3027504e6001857f0af204e2027c9e112fa1b440018bf902ee05b409983030b622b7425b81eb148a0e4c74b83e900b2013c1d784df158249145c384fb050e09bc2c482c7176a05ba0f5c92d11fa0b0c718862d1452019c08d929a8277044449686d10006023c5fc85b1098a003c0bb80a502da04cc031820706062b7413482710542056c3a9924505ce0b443cd879d075e0f74480813a82b71f145608323148a0e04316806682231b440018063040e0294047815b17f2003c0bb8133060616c456e8213096e044413782c70afe07ac51283ff02e2)) (q (ReplayFast.packedGroup 6 0x29641808bf900b2022c18588f30506243432442ff868a23445c387010a12165c17f82171dd214b42da8d6c85ff14241398465065205dc01b8a610de21bbc38080ad011a016447985030a02243425f852b09ca180c13b86c501ca256c141429184560eb45c3835114c21bac37686f10e021194148832904fe0e640bb834501a210ec1558417068609cc2848099265a25244a58afd187625c419f83390226006c0868a592766505c34f81f105fe0a0ca9f847d03a22fe21a1c4170556298437586ed0de21c04232858b061e16c452c8113067e259469a894b265a021c00c808b012a4ecc10b81db03e2014c17480d481a31c0413f8177170e298437686f10dde1194068858b253a0c3c3ba8bf90b6200cc1618a5902260e8c961829f05a210340f8833f03fa245c4b240d18e0209fc0bb8b8714c21bb423285090b2e0d0c017801b045a00cc28182170a5e14b416e80d101ae1eac04e81a91a350d0e1a1850904e61c0413f8177170e298437586ed0de21bbc232838117f20b0c24f83ab02262964273842b0bc61a7c1418dab0ae21a0c5b9469f919e02942a98d8e8bc7117423281d101c20a0a2dac5b10b2e3c72273c8b704f2139a2d7c40d083610ac45b84e78ee60c2497143ab94c21bb437886ef0e02119482f88f5083624cc215941725f207f416881f087030d0c284859708ca298402982dd2a7e140c0f8852f079a0adc06b81a9216e076a1a1c50904e61194043808d012e085c0ed805305ba319a148c22b075a2e1c1a88a610dd61bb437886ef0e0211940838291042e4ed42d28177006e0d0c2da8e61061e09cc284838108760b7497c842b0b1e106c4b3896920be365450a80970a964b0443081cf110a14841414381882e026482f434388ca4ed40bb80370b4a2e1c53086ed0dde117413b8a590d3a4a7421d8515070202540e783428703117452c827708ca00dc0838a610dda1bc437782ab082e145419f8bc1012a02644b38aab28ee0d0e2a882828523119c3c0822b075a2e1c3fc84e706a2298437686ef08ca00c40e582910e4626ac1a185af0217042c34a843a868711940188a610dde1c042da9165011a2aac2c5830e8523119401880ad024a08ac1d68b8706a229843778701044e0d0c02c8a590b6211745bb916509be0234139422b970e0d4453086ef0e0211941c6838707160e041948e6f02ee0d1401b870706620eac52c85b108ba1fb407285e30d5a07c4115881b0fa21d3434f8bf900b22ddc30584df069e09cc284808d0b2e1e843d5829103962cb4959877e8d3f169417487aa8457039453087070662119401b88851186233c214828307a2188c0e78dc31c5608ac6e545e38f5a1efc40d88c308510eae530838b02ee1c1c1988381068a0e1c737838d06522e1c1a885e30b660d0c10b85a507561a7628484bf15e90eae2f185b308ca04245308707066200dc37686ef253a10ec15583ab012a154414186170bc2241c5a293730cf610ac45b87710d370f6c3f588828aa3233c0f1824f23b10eae2f185b308ca042453086eb0de21bbc47988f5121a25342f08159051a4aec1418a25083a10ac46785ac8687119401b8e6f06a2298437881cb064e042c161850708760fb404592b711f63c12085ce6f06a2298408583ad064e135c0c6834306621c0c38383aa89af2984384870d075729941c58e6486871dd428383ed024a02b42f185b306a21c04232858b0cce29941c58b8700b2154428085db0aba0a7c1a18263137e4eac14143278396119408480310bc616cc53086f10dde09cc28484e5011a23cc95b890d11f64d049ad81750c36299419890730319042e73781cb08ca042401885e30b660d4453086ed0de21bbc19382730a12023447992b720be243447d841908364d049d7935b02ea10ac308861b0506299419888b709ae06342d0810a864f39bc0e58465021200c409285e30b660d4453086ed0de21bbc1d1832706620b241d587770856106c44b8bc0875729843818a650e0a06345c387071cca141c1f6857f0592119437786f10dda0d4401881090746072c380829f05321034165823b067e2f0458881f10aa2259c4428787050601b4254936c864f0cac7378a610dda1bc4380877525860b5c0bb83ab0e1a06342c58b87064d0e8e04383b10832417a193c32b015a0d440bb83a300b20b0c3e385010aa215742ee829f064e10341df89628d2b022c28a466786a2298437686f10e02141c1f684650e161a443338e650506091c9da82a105c60bb416b8bf903e239bc21d857d00da07445488f37075a23fc1c48ca1275e0ca2348ca610e1639949da8bf90de21c042c5835108ca2fbc18785b114b2199c123830b0aa2140415082e305da0b5c44288c9117a17540f88e6f087610a42158b9107aa022c0d48f27090d199e530870b1cca4ed45fc86f108ca00bc11d80570652012c95b808701164b0c21d430f8a0e16cc262922c8097241c1a8846514c2178c084861d0b66012c3858e65276a2fe401893af2682447c1418e6f0366092a025c5e30b6629843ed861d13de241c1a88465100a221402582831c5e22449d78e6f0856085c3b8830f1381012e1a88a610fb6200c3d68805110a178c2d9858b17de1a44215804b110e39bc21488e5049651443338155091a12441db93108d232fbc3d688850d2e34348ec86c50852176444f87b31cde) (q (ReplayFast.packedGroup 6 0x3d4010810b0126298437586ed0e0208bc1a4834b081a067c148817729be1c1c386837314ca0cc40c68b87104622dc467842b0506185c4d186870cfe046c52c419f812608bc1a5834901ea119453081a90396073c0e081b5042e0a0c5128263033e046c21d85b3013219a455585910d8e18fc5c4818d0e12020a117c0930e02298411781a90396073c0e081b5042e0a0c51282531cca091419c824884a72984a6f87070e1a2994198818d0fda2e1c66a85a70b661544284422f81ea1194530829102ee537c383870d06e62994198818d0fda1fac1c985b314b210ac4868ca11a6a252c4b7822f04a610ec04c808b012a0aac20f8aab042e12142c5855111320a0a129c08708ca0a549618263012e09ca117ca6101ea0a440bb870706620dcc043810b0de21194150822f04a610ec16e8bf901120c9c13182898eea0a7a129c2a114c21bac37884650116107c10b828908fa0ba412981f08523024c380846514c2091412482910876022c10b833985de0154185c3310e0a0632148c0930e0209141508a610dd6119416a82d705962fe419881f1011a0224381948704c629941f692ab0afe01b43a0842b1e6e225c3c840f58216024c53086f10dde1c042328339075a0a441b9837706d239945328345048a0cf415088f5129a0c2c1a492ab0fda10ac2d992bb1fee10ec07a82d5059628945fc81f103823bf2185c46514c21bc408586ef01260ce41d6829106ee299419e88f5129a23b447d870106e6399412282a10dd61034146843b05aa0b5c1318bf9066206d4185429186720eb4085809314c21bc43778465052205dca6f87070e1a2994198818d067a23cc486839308ba1fb4596834b036a046a1c9cb870216024c38084650b6629642f08283119e168441285d70bb6174436285591ad90cf607f810906961fb452c429186720eb4085809314c21bac3788701048a0a8419e843b07560a3495d840d08560d1c95580ff01061c0c1c982908757119453086ef0de21bac08580930e020914150833d08760e0419c83ad0dda25344a48d9511ea27cc07f810906960d1c52c83db08ba1fb4215808311261c0c82783938662072c17782168703040420e834391ea50ca19ec0930e0209141508339075a298437886ef08ca0b5416b82cb17f20cc40f881cb0e06299419e840d04c6115c710842b12d64d2a19ec1cb06720eb4085809314c21bc4377846506920d1c3f680ff14b22e14193806d0a0e0fb219cc10b0126298437686f10dde1c04232835d020e127c476905f11f6103420d8417085610ec1158e65048a12b415082d717f20cc40e5830b82ea0c06782829da90e0fb2115ca6129be1c1c3868a65066206343b984e70aca16cc27290730a11042e049870108ca00bc01b82491cc9024e53086ed0de21bbc232835101260634384870d09ae299473283ad073a0e847378329020e00e408582170456127c82f840d082e12b421d422b94c2024c0c6870d1cca1c14198810b042e0bbc232870914ca0e84194803909ae0eb40838397068a0e7473783510dda1bc4043822b0876105c04c8095067e2aac4b3895f0b2636544b58159144a0754069807703e20f341528ddb08fe073c44282831712093c366422b810e2984049818d0e1a399438283310216085c17784650e1229941d083290072135c1d68107072e0d141ce8e6f06a21bb4378929d052a09cc284840d012e167c19f89671b2a0564512807903aa034a085ca61012606343848a650e1a39941d08329073a39bc26b83ad0e0a0cc43808465015a042c02d808b048e0b5c21d409386a2298437684650456020c38587031cca0cc49da8bf901260eb41c4838306fa0ca473783450062072c17f8291010e02340458089155610ec3ba829c85ff1194084810114b2126c22e91c308550a4653086f10dde11944798091121a0bfa049ca610456020c38183310e1639949da8bf906a21bb437886ef0e0211940498e6f071e0bb41cd8345048e0ca40178107052223cc82f890d12ca10345db833d144a0be413283e3076e054c0d9830705ff4d6c32f429188ca02340458089155610ec21c84468127298411580830e060cc43858e65276a2fe41a887010126141c2c586910cce0fb41418a59115615f40e885b108ba137c18784c517d213f4194802f1ecd024e530822b01061c0c198870b1cca4ed45fc83510dd61c0423282730a1202342cb810b06522fa41ca8057068a195c12385010a560a8416b82e309ca10ec0f8841701260f344a5897124ce46fc141410b88ce0d4453086ef08ca00c408581cb14b2459422e422b86a2298437886ef08ca08ac1d6829106621c1c7328a8b073a0ca4737810705fe09cc1808bf90062072c0468b6f02e90c0653086eb0dda1bc4380846500aa091c15082d50876105c04c8c5b067d0bfe11583ad08ca298414883310e0e39945458329020e0e5c1a2839d1cde2e1c1a886ed0de21c0417f821700aa1634123830f05420b8416a81f108760f3420b8bbf110a22b4185828285ff141c1f68a6105220cc43838e65072e0d141ce8e6f15160ca411583ad170e0d4438084650062042c52c85b108ba0c3c07289810b120a0a085c465006239bc1a88a610dda1bbc085429184560eb45c3835114c21bc4377870108ca0a44737839d11a20e4c1cf8177065200dc08382ff0b160c3c64185b10876) (ReplayFast.packedGroup 6 0x2994198818d170e234432388231c3a056402c81dd0302141c13f85b3022e18243f4931f09f201bc29684a10f4210e43bf427f8b62176c6b6418194c21c1c198870d031a387404980b11cde537c5328b870c8e2344380850912fe0c3a085c187016239bc049870114c20604085817700b2537c383870d14ca0cc40c68b8711a2191c70e8159970e140c23185db0b65042e0c08329030e2fe40d98a610de2056423281010dde042c47688fb016239bc0498701048a0a841768fd71e0a0cc40cfc5730539061e0588e6f01261c040c38e6505d609120c3c0b11cde024c3808a6129be1c1c3868a650662063446882f1162e2e1c32385a510461ea40c384f90ab6182457a41878bb639620c0c0b11cde024c530819f14ca03dc198831b02ee1c340c68b870c8e060410b81f300a6327c037814c8303067c532822d0302103438080b11cde03dc19888d10126298418d81770e1a06345c3882302b21bac37686f10dde1194019827f11e610ec4918445087a10dc3fb83ad04ca183482f8355068a3b8c51281ad030d08b6232810d021e0eb40328a588303067c53280b11cde024c07b8331063605dc468815914c21bac37886ef08ca0604116843b04262fe413f80ff021a4e3c1d6421385e2084a13fc033055a0d0a116c2db094a0a5414b81f30457158c053418181ee0cc40588e6f03020eb42168431087610ac16d8773052d060638080b11cde067c53280f7066223440498a61063605dc386818d170e208c06887eb087610cc21540f7833e29943808a610e0a1c1c0c6827f1cc9034646882db0bce129414a877503e6029a058c09301620ca40cf8a6501a2103407b841908420eb4954842a81ef02c4194819f14ca298407b81770e1a06345c387070662024c380830101a2103453080f702ee1c1c19884650302021c046808b15560a2421d418181ee05dc16184650066024c0588329033e29945308707066203440c0870d031a1bc43778b6f02bd0606206846501fe0d1c1d68417022610ec2d78a5882bf08bc5c381811e0a0a4414183ed0b66154c46791b481a302c4194819f14ca298407b81770e1a06345c387070662024c37586f108ca03441d680650b6630bc1a2836702be0454129834717f2098c1e582c3045e10ec132808b051a2dfc995415f81620ca40cf8a6501a20eb40328a5901ee05dc53086f10dde11940ac810f02be2fe401982c3037223cc476892311f6062c782868b0539057e0588329033e299406883ad00ca2964232810f02b203dc0bb85b3185e0d141b38a610e1a06345c387070662024c38080530b4a1a7406189c90a0628942ac85db0baa06bc1e78f0d104a057c141888508561a1c5c040d181620ca40cf8a6514c203dc0bb870d031a2e1c383833101261bac37686f10dde1c04232835b01a20cfc4b2895f129625ac115815911e600bc1168033265a085c21d85a505ba4a74280850909ca4be4101842b27aa0a0a115c0b10652067c5328a6101ee05dc386818d170e1c1c19880930e0208ac180c21700a616940ed82530a06053408b92928457034407b817706b60cac0588329033e2994530870d031a2e1c383833101261bb437886ef0e02119401982c3045e417c5e0808d01162214555843b1046162c115830f0b621fda068c0f702ee0d6c0588329033e2994530870d031a2e1c383833101261c0423280ff0042006c089810d14b2094c5fc822f06020b0c21d822b01a210ac1a28291164a25c42428885111a20943e28428852308bc148430181620ca40cf8a6514c203dc0bb8707066208bc386818d170e1bac37882ab051a253461a829183023c14141869f07d9094e02981db02950606232822f1b560c0207bc0b10652067c532809314c21bac37886ef0e02119454582450492094c0c682a1005e2fe4382833105ae10ec045829111f60c2c146894d11ea03dc1d6810d045e060405d8583050503de2328a610de2024c3808249005e02c4194819f14ca094c5fc824515160634382833105ae10ec04586ef05421bac185828d129a23d407f894f142a1bb4032834b0b6629643f580f70be210ac214888d10c10c2e2068417083e0eb4955842a852311940588329033e29941298bf901261c041228a6115160634382833105ae10ec0458249005e0a8437586f10dde302c476932d051a03fca0083ac830311940cf8a6504a62fe40498701048a2984545818d0e0a0cc416b843b0116092401782a10dd61bbc5e58553119e060413985090ada43b46c7422f835207440e28283144a2f2caa381810a11067e0498a610e161c0c3848e65066203d643b818c8163024c3808a6101ea056405881cb042e067c041870b0e1239941d3818c833f2984376819f075a0d7423280f500421bc40ac822f067e259c6ca80b1039e0a0c0e582171712094c0bb87070e1a0cc40c688cf0b4214841c9425381261c0453082450a460bbc1854159812611945308089012a025c10b843b15564a7419887030e0a1c1c5328129831a148c73240b1833e0eb41ae846501ea0084085809314c21bb43788701045e0cfc4b3895f1b2a25ac96081310252117413b86110c2e036452c828326b629940588ff708520d140ac83d109022894442888d0b5a10aa117c19f075a03d40438465081a106c20b842b08760a54115829f1cca1ddc16a81c184e602345fc419f88ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac1a7832b06731f4c9a3400b864a00fc2328a6114b2097c9a38759065610ac19c843b0ed61d7c55583310b26002c178843f117e138c27a87a886730b647dd432b94c21d9c3b4875b15560c6e21d929d0661097e53087d30fb60d241c38a648207119405888f513d2253449988f31246024c10b803f14c2061c73281030de60c6c215825f08760e04146932d06160eb4041849b0fb6296218dca610de600fc3f187e10faa0eb452c8a65033a0e2c08d831915722b941988857290e2ec41f6425f8fa62434092831b0eee09cc19381b50602097c1d6834f0692047c1a8832a84bf29841ae87e704bd0c060da8923121a103422b92bf06020eb2195d2c108b90c9e13c84ac86370b54491890d15ae058c144840d04f209cc1d681b5257e0c061ae825fa582197a081c03f08ca02c447a8933030e3994476897b129a23cc4b28093042e29849a3875904be10ac17f843b15ae0a2413c810307590bfe01f846514c21dac3af948706620fb49da818d1c5a083c313865e8513115c56b425f8eb2298495d876708762aac076c2d502c502c60498217007e119453080ff00520424080810714b20eb4959842b01da39bc05881871cca067409c843b0303098c25641398ed23c9495d40b1807e2984495893518164aec21d8263013a0a7c1a78759016103b6232810914b24acc2158107075a040401480ff007e29841d4832506a20e0c1a781770fa6181467180ed0ed210ea049c03f08ca024c07f802902120404083818114b20eb4737845d07520c9424a838306f60d441a7808302ee0d143e981388127024c2328a6104be521c26c88ed170a23ec0d481cb039a06fc05b8e6f050628942b9856d0cda0cc40c68bef220d097e049846514c20fb412f818d09a615e47a9425f87da1424049846504be39bc14492bd11da2e1447d81a9039a02dc141857f17de093c987833085130fb428480ad024a00fc2328a61098e1be426d8a590b6211742628289035207340df81b3050628941908bef0b12114c8e9930f09f613e444288d308521f2c19880590482020c3d886a502d60dc41a2428994c2119426d8a590b62131422e86f507da142405988ff120a32845f192c106a20a241989245078e020c1bc8176851300fc2bf878f0e6a1cf43a0842903e20fec13582df02ee0de41b6865a84bf0fb42848093007e119453081cb170a02cc37a84db11fe241452c8ca115fa2f8c2d8845d030e13149608e6506a20ddc1ae8a65075a2e1c92287ed0e56208c0efc331110a2ec2049c03f08ca29840498e6f0396097c37a802909a6136426d818d1556521c52c83ed0b6211740ef851f0a263c142628377120a29945f192450f1e0cc212fc0931cde072c0308125007e1194530818111e623d44768923126623ec0c38f05017639941f68567290e05d46d5853d0a7e15b41988283268e0634aa78bef03e201a4512866d060210ac45e825f05fe062c144841907590c0653087e115ca113c52c42ff917a097c3628607023d0a263e9819d069e10ac206818b07b506060e5803f08ca03fc0848101020e29641d692b3085606040c38e6505120d441bb833d14c90a26232810914b24acc215845d020e0eb408080ff007e298413f833d068e020c131862911262bac21d427f81fe119408383ad02122964959842b033a0e2c1be808305fe0d120ceca610fa61f541a5838b14c9061e1b98236830300fc5308933125624d461a8c0b1e0a4aec1f6843b290e098c3b3834f01631f4c4bb4093807e119453080b101260424080810714b20eb422e92b307520dec24a842b06a20e0c1a280830faa05dc09cc7b90c523e1a058c061007e119453086f509a6136426d818d1556521c52c83ed00da01ac28f851303e228941fc827104d20b7c173817706621d4c61f878f064227a461a924b050616248e94093807e119453088ed11f625ec09c948701260d44a358e65073a0e0c04183ad033a39440c6853f016104e6030803f0a120fb40368f0500d6144c28c81f1039a06cc51284ed07f20a0c0c6827104d22fbc12782e7258a1d4a049c46511da25ec01f8a61290e024c0c6856d2636042e31380f78c36197a049d48708ca23b447d80ad024a00fc5308093016215cc2b8833105060f1c46a817700b251ac26783790b66118c53240b188ca29847eb80bb035207340df8283144a2fbc66b844f11aa234c4608a590662020c8b4842a8127159c2ca80bb039a0a0a01fc46514c21c0437786f1012602c4737818717f20604122824905420bb416982df005e0cc421d81f10e061c1407b808b14ca06341948b870216159c13f88ed11f602dc09c926f00da0a0c512803f07d909fe0c080b11cde024c380824505da0cc407b832908ca041c1d483ac821729840c080b11cde024c380824505da0cc4382818d0e0629945c380f7065211940c38bf905a610ec04582df03e2092401782a10de2042c28483ed061e15fc03685b1016e296495b88fa821729840c080b11cde024c380824505da0cc4382818d0e0629945c38507021616cc25f8d6c8217061c5fc8181016239bc0498701048a0bb419894870ae60b4c283877d01ee0ca4530870314ca119421d808b05be07c4124802f0542042c37586f10dde12541d6810711ea4b844a6867b051a19c47d2842f085506060858187016239bc049870114c205dca6f87070e1a) (ReplayFast.packedGroup 6 0x2dc6dc8ae90a3e27dc4f1833914ca0a4433783311faa10a219cc7dd15610a2622e8a6108ca089400a8329007e2f8c475828908660634545808306be0ce43ee849e886715e425584ec86732c9c475845d14c2514c3218283031a015c2794289807e119453086f509a6063443b8a8b0662020c4548bb081eb2fe400a8329007e11945308389051239bc19c834b068e1f4c219826307b610ec215822302724aec26c84db129a253ca438a5916562f8c07a83ec88670054194838906720d1c206834b007e119453081b9075623ec47f890517162ba45f1843314b201943f78083085603d41f6948709b245143478a8e81eb0194041845d0712298422483310c8603d2219c46514c2136c2194449807e298403287ef010610ac454907c88672e2c206846514c2043c0c588ed0d1a088c215845708750ce600a8329071200fc2328a6101fe045408c81b914b2136c1d588fb11fe24144768ae917c61bdc111843b06722aaca4383ed08660cc45d88897115210ac1808a648867298423284db007e21dc3ba82d7031a0a5c2bc8e2d081a4e9a19cca6108ca136c3458989033e0ce21d5c01506523c1405d83ed033e521c19cc3310ada03d2144c01506520e245fc803f08ca298443380930876088c144948707da0ce49c7834901fe04643e98a5909b623a49a388ff0ed21d7c782842b066206a445f912e86730a24a4383ed14c2119411180150652219c206844108561da4146894d129e30d478281a903760a0c5e5833901fe046447a84db14b10ce61c4803f08ca29840a5819d00ae25dc269818c851329842328223002a0ca41c4803f09b21dac115840d08820a34215894d129223d44d280ff033908ae9c7834901fe0ce2049c43d05a63eec1158294802b1194530812501260894111821d075a10ec7328015070610f41698fbb275a0d2414a860d0ac6047c256818f10b612944328778802b29842328093043a3994111843b044a0eb401386fd0dee1bec0928e6f002a29641448181023e0eac2198a6502060c041988897085510ce1bb861d115238dc198929d15550eae0c081b508ca29841d3808306ee066a1d3c18107160c04291834708560634206868d0c3633ba144c01514b239bc5308465012608747328223087608941d686f7007e2fe40e581df06620a2453283010856225c6b7819f8afe067a180c45725550a261bb88a90335077e5fc81cb024a119453082d710b60d441c580830336224c21581878ee6115c14b40159cde29842328093043a3994111843b044a0eb401386fb024a00fc22e801517f2061c19882d710b60d441c5837d2572020c1a289110c521ee482b4187839611745308465043a3994111843b044a0eb401386fd0dee1bec01f818714ca0e2c3f6834908ae10ac0ef8897031a161412e41df94c21194111843b044a0eb410e8e6507160d242248265081a00fc5c3872b1046091444282cb03e20f0c2418971164a3a740ba829c830f0ddc4548629188e4ae200ac45d1cde29842328093043a3994111843b044a0eb401386fb007e0b540c081b5002a063402a93b518a6090c198872b06a2020c96088a90c52311a00aca6108ca024c11283ad044610ec10e8e6503021bdc37e8e6f0162521c22e80270df600fc313801501f210ac57281031242020c4f9837726bd040e1c5831881f31dcc144401588ba189c53080930dee1bf42328225075a088c21d821d1cca39bc05894870a0e0b54013803f06620054265856b013a299412e849307161fb444b8db906920c0421540b185aa11742d8803f0a120fb4262816319324a742ad842b06620e4c44b818d0aee0972049c03f08ca298404982170162040c26386f509a6136426d818d1556521c52c858d07da16c422e84c501f239bc1c9817706e6061c49989351b2a2f8c96081a9039e06d414183210b922fbc18786cd0f2e077a1c9ca6100aa4ed497a89dd06622fbc041828306ee22a40e7857b1ecd03e6530846509b6296422e84d9290e0fb455584d3031a1bd437c839308560e9c73282eb095e015404182430c5203e431943a78b62131422e83ed007e10cc53292451f6e1fa419882830af60e9c49a8be3176a1e3c21487350e8238240f843a7807e29841d382368727119453084d9290e136c52c85b1098a11741f68aab09a6063437a86f9007e0e4c0bb843314ca49147db83ab06620a0c4f489e30c2e194444a89bb15fa47bc4e38495075910ce01f83791a6e10ca1c9ca6108ca136c52c85b109b22aac269818d098e01549da800d25ea0cc41c983ac886718a4092803f06f208dc401892b0cfa0fda1d5c03f248a3edc1988283112a2ec21c9c46514c21364a4383ed09b62964269818d0c222fbc31c8283010615ec1b2930c820702c401f846514c223d44a681031cde0e4c9a387d3075610ac3f187d5075a29941c38349081a10f41e543ab94c200fc058846507264d1c3e981031cde23b44bd88f5129a24cc04982170756399417583d11b920eb472887e714ca2964257819526ca11740c6833103f2189c798828287a3103422283cb851a10ea1d5c03f08ca2984a3583a7938e0d4480883ac8727040c7378465016223b44bd88f51266024c10b803f14c20cac215838102ee51ac4e3837906a20eb4532844125510e06195842b0eb20bfc21d844515ad002e01f846514c20c94005849b0236)) (q (ReplayFast.packedGroup 6 0x8bc53283a3185e23441d6834510ce07f40d681f117362892117c35106c60dbc1d6834510ce3a5c0d68a2482a30eac0b58e6f02be521c1f68aab14c2119407a8177043a2fe400a8329007e16c422e8f0f098a0a0c0a888f5005a23b44fc88eb11f610cc782818d0376491408b822f0105054678782830b620d440bb8bf901fe1124041836306de0eb41a2834710ce26f42648e97086a10ac06c8a2504ca22443438151097111262328065248a18f41d6805d08910eae0b58e6f02be521c1f68aab14c2119407a8177043a2fe400a8329007e08dc4998935165630d46318f05049e337c07f829114b216c422e84c5045e10cc53282fba48a0632148c4650226043c43383ac845f093c01f85b304ee3c3c2198283031a06ec0e3862117d2137c43385c1144a0eb43e9822e849f00fc2328a610df2134c26d818d14b22fa42c585b108ba3c3c18782830e4a06ec0e3808310ce045c5128621075a08be7718aa9068905ae0af948707da2aac07a817717f20054194803f08ca29840b586f909a6136c0c68a5917d2162c2d8845d061e1c94041928b06ea24cc49a89bb186a318ca298f05050606a417d824f1d7105ae0af948707da298423280f502ee08745fc8015065200fc0b588ed19be23ec1ba8f0514ca06e4117416b81ea05dc07f816b0b660a441b3835b06ea0d141d6929b14c90a4613b85b302be521c1f68aab01ea05dc5fc8015065200fc2328a610c5e24cc49a8b2b186a318c2198f05031a06a40e881b9045e2fa426f82830106170417d8eb90fa6093e21488851d7d05ae0af948707da2aac07a817717f20054194803f08ca29842d8832114b218bc08785eb1266160461a818d1e0a06a40e881c50506289412786691e9d057e530846501ea05dc10e8bf9002a0ca401f850509b20fb40af83ad02d616cc52c82911cde0c8466f862f0bee24cc49a8977186a1d9c29f842b017607440e28283144a22f4789432186ce0dd414dc345185e2992148c15f075a05ac52c85b30a0a0fb42328a6109b203d40bb821d17f2005419488672252043c14188ed0ae206ec9a4416b88ca298426c80f502ee087400a8329007e019408c808302d639bc1c2938f07721034220843d085610ec3b38e5c82d7005419480650106046428283ed08ca298426c80f502ee08745fc928b06ea24cc4958f69186a302c2158291259e126c29f8f0b0875057e28283ed08ca298426c80f502ee08745fc8015065200fc0b58a6507460a6c737835b0642337c317818d021a24cc61a815e87470054194803f08ca16cc52c8c2f022609841a2429b82d62994468801506520e7c28283ed08ca298426c80f502ee087422e863d05361f4c3f189d50856063402e8b9508920a0c01688eb12290a6e0b58a6505360054194863d073e14141f6846514c2136407a8177043a2fe401f828906aa0d1474b8a25268e34b408688fb0d3e0a0c0e38daa853714e453087670ed610ac21d84e7014e0a6a144c46514c2136410e803f19be338c9fe810d0ece10ec273842a82d714141f6846514c2136407a8177043a2fe401f87dd1f320d8c9fe893319be338c7b4843b186a043408987590a7e10ac52c829104f239bc16d829681eb2fe400a8329007e119453080f5075a0894144835107420e6c1ca80831cde0d143ee83a314b211744bc816b06620eac282853909b20fb424f8321031a000402b8e1d048e195c16b852b087611cc3b582830c424ac21d5c45d0b6229843ee803f1556521c26284530672086c554818d00020a0c30883aa88a716c4a4384c507da2aac22e8a6113ee27e46dc89bb0c86514c0c6800105062fa41d5c4df0b1213e20b5c03f14c222a469d816b05390e8e5308465044a00fc26d81130d2a417c9a3843b081a1d6414f829707460b5c139875d06610a265308465044a0054194803f051216cc52c84db02261f9c47a802d11da4d1c4f488eb11f60eac0d48185066221dc0c684530af215b414e4453802a0ca401f84650b560a0c5e58a61016e3a4498d85190c320fb4532866510d506163ac8015065200fc530819f0eba1d6c3af80b71556521c215843b07da1594035851f037628943ca8283110a0612144ca6108ca089400a8329007e11741448e6f08a60634269849708c61f4c3ee87e314ca10ac31e819511760cc4738819f22b225ec60588ed07a2043422481dd1ae1125e5308465051239bc229818d09a611741128015065200fc24a810d005a23b447588fb08660eac1f681bb035a521c1418a250eba4244198449594c207742338aab092e10ec3af8769066210ac17688bf047e1292233c75914c21d743b3876b066210ac21d82ed047e0a5a231ca6108ca0a247378453031a134c22e8225002a0ca401f93471a5a043447d897b075610cc1f6948701c215b4141861f2635114e5308465044a0054194803f17d2015c1e38a8b04860cc404182df05a6067c3ee81f108761d7c224934709b2521c1f6806d0e82237a224c0ff021a07740a5428994c211941128015065200fc144948709b20c840c6887715160cc4041875d033e22a43ee8cec86431194530948709b2117401f856d052223fc57485b926350a4600a832908ca02ec71885e28513117400a8329007e1194530850907da0a244828f05035207440dc81c50506045c1908a251796052c23a8057068a063426985790866) (q (ReplayFast.packedGroup 6 0x1d7c3b5841106622aac0f8859305d21e9c3a68429113e0f1424181a9037a4764141436f81fe043c1a587ef14b108ae05b80f5065610ac53086f70dea1d6400a8329007e11941a8822b02ee08dc66f89331a6a03fc595897106de0eb41c2838d1cde020c1e5843b0ebe1dac1988aab07a2043c6028a591f6a0a0a1e8c1db07b60c1404f81a6879703fc967845714b20a7c087809c86df03fc195842b08ca044c0868a5903b60dbc0af843a86df1174195842b08ca29843af876b06622aaca438fb502f20fb414184df031a187c85a422b86a202dc07a832b0856298437986f70dea00541948465028201441c48e6f075a127c0ed832708761d7c3b5833115560bbc2c985f281eb02dc00a8329007e119453080f51cca0cdc1158a5909b60dbc1c48293075a044c9a3436f94c2119400a8329016e03d473283370456296426d85b3028239bc028803f04860b5421d836f11ea4d1c4a687db051a0c2c532436f81fe043c0ed8cc2866f01442328a61044a088c1d6843b07120b54121422b802a0ca405b85b1051203d473281411cde01442328a6104561f4c18882d508760a4c4f683ad0fba4cb4532894d11ea03fc08681db18b90a4e53083a105250c460288a610462090c149c08307121f741d6422b802a0ca405b85b10512117407a8e65028239bc01f846514c24d1c37f8d2d12ee03fc4fb89df129e060c1d083950712020c1a283ad12f24cb40868d3d08760c9c449842a830716c414481411cde014401f8a61048647f416a82ef050610ec19888ad0422349c14e40f5816e0054194803f08ca298410e80f50106060c52c85b105120a4c1a8837506c639bc1d683b9045625dc206843d129e0f2a149c015065202dc0c18a590b620a2407a808314c2119410e803f046e338c66f892b0fa61f543ee80ff181610ac1d6834f259e10341e5418381ea020c5308465043a0054194803f09b61f6c671934706ea0a4473740f594c2119410e8015065200fc07a8e6f073e060c52c84db05220e8c47a9347075a25343f0822b07a210aa0c1c183002a0ca407a8e6f073e02dc0f98a6108ca087401f85b108ba01941d68355068a2b0474b82890622277c4bd832f0a0a0fb414985990b3a0cdc0c642938a0a0fb431e845d073e07cc113846514c21124178829318ce034c029853306dd112628283ed085200fc19883ab050615bc77043ab873e234c10193870e6251d2149c50507da14e42328a6105e2234425282931f1a1e9c392853106df06348148337922a0a0a197cac1085216c401f8aab290e3edc1f680e305061d5c0428bb506620bc42c988d101a6158c3d3428988ca0cbc530418381ea39bc05b801506521194530818314b216c403283ad05120cbe26384d309b2063455594870b1a367a144c18314b200fc5308465043a08dc4958c0b016e00541948ce319be1f8c19b810d08560a3422c809d0875060e5308465043a0054194803f09b60a4466f40f594c2119410e8015065200fc07a818314b2136c67185f719bd060e01f8a6108ca087400a832901ea08dc4958c0b016e019431e83ad265a10ec0c18331253a09cc26c828919be1f8c07f810d085608b60ed815e830700fc5308465043a08dc4958c0b265a10ec49a8be3016e0054194815117620fb4a4384d9235a338c66f82830fc603fc08681f50856057e04e851082a3221444b88ad08560a0c0fa93210d263baa07ac35b0642060c1d640b7802a0ca407a817702be39bc0a880b7030b0d6c1ba8321075a29940c1c0650b6505460af8e6f17f20544198819f14c2119407a8177043a005419487590dea1d743ad875f155610ac21d85651c6223ec47f88ed15fa08b4945808282bf2fe40a88331033e298423280f502ee087401f815f046e24cc49a8c3517c602ec0d480b70dea1d743ad875f030a337c555842b087616cc07f851b259e05ae08683ac816f2fe40a88331033e00fc530846501ea05dc10e8237126630d405b80bb126a2f8c57e8015065255fc3c7851f07da521c26c854f0982337c3558a5903060a0c070845c82bf2fe40a88331033e298423280f502ee087400a8329007e057c532816b07da0cbc1a28355075a019443385b314b208b426d88f511da27a447d8f05016e06145b2432f82d60fb40af8a6506a22fe40a88331033e0054194803f14c22b046178e97085216cc512873d00d602dc4828be30f1e2ed43ac875b05062104215416b82be29941a88bf902a20cc40cf8a6108ca03d40bb821d002a0ca401f948709b21d740b583ad07460d5422e83451d2e2894117831111f602ec07081c705050c4619788ec845f04340d68cdc82d7298426c806510ce002452c415f86a22fe40a88331033e298423280f502ee087400a8329007e1fe41b1836f045e1cbc1d6834501760ee447d88ff120a2ba45f18b2702be0fb4a4384d90eba34b20afce97144a067c01f8a610a16414c2848429091616cc13b81190c860c441a5818d050617fc2c4830e82a303d40bb8bf9002a0ca42328a6102be2aaca4383ed02d639bc1d5835102a21be437a84d309b6063452c8be90b1616c4787830f05061c940418363045e0eb4782811910ce26f447d834708562bdc2068891200905461d5835102d639bc0af948707da298423280f502ee08745fc8015065200fc0a885b314b20a4447a88ed126623ec1198f050352) (ReplayFast.packedGroup 6 0x1d64195842b137a22fc52c811f03ae1ea41a387eb0e66012c532410b87da1f4c12f834914b20e1c1bd845d0b96020a07cc12514c2119405b8177043a0054150803f01f2065c04e810102160a5c3ac93470fa609841d6834f0692047c1a8838706f611740418345064203948a8426194c200fc2328101043a005415082970eb24d1c1b08e510fc61f9c532842b14b222ec3b9845d0662459415d81a9035607c425183f91449042e5308465043a00fc2068445087a10ac1d6832b0215065e5308465043a00fc14c82950eb21034222843d087210ac1d6810102170d843f18e2881f32984232821d05421be401484d909b62aac52c80a1253a117414a8331081a10f421c82bb075a07c41b0833f12ce365496081a90356065c33a40b7802a0a842328a61016e10ec07c84c709a6136426d818d1556521c52c8055014216341f685b108ba090c14a80d5051213142468329072639ba07cc0b708760054150846501f20ca40a08051066e0c44737824306a20e241d6849f03b60274633829901aa155428440f9816e10ec00a82a108ca298409280f914ca0cf40c6832f1cde0654198836f075a0894083802d11d6042c130436f84fa0602197c015054203e4532833d031a00fc2328a61065e0eb4112810706ba23cc016890d11d6171c07b845d0262296423587e720bd0cf6395919881ef171c07b432f81f2299405b843b08ca0e2c0c0810306020cf42918331085606340858015057e07c40da82a104c225ec6dc8b8b121a2b9455c812b15561a3434380a102c6155452c828325b6117406f8a2484c300fc2328a611c5a08ac98d40f9824a02dc21d803f08ca298419082610df6089401383ad030209f47378377036a04c44888c63100a224c454842b01f20cc213ed3ad087a047c3068dc884c30c8413e82611cdd0c86314861d0cbd09f613e818d007e1194530800d075a041c728802d11d60e0213ec03f08ca298431882611cde09f4215832b0faa39449a383ad07060ea213ec0b708760054150803f08ca2984193844502020a5c01687770ee623ac13983310ad64c6a130c0b7087611941bb80f508560c9c08088ee81eb00fc530832b112644aa05bc015054200fc2328a61044602dc19480f50486091402a818d09a609f41d682610632020c318832107da38b44bd88ed01fe04041d483471cde0ddc19783db08550cbe4498aea864329842328223002a00fca43953f0ed607c41528e6f07720ea49a3426194c211940c684d30652088c00a803f06621cb43af82b3067a4d1c737802d0fa6002c475834b04c2047a13eca6108ca005415080f5048601540c684d3016e0ca4111803f020e00b447582ff1ca24d1c53287e706322964198826188ba189c859849304570fb42b5948681eb02dc1948015007e1194530835101ea0cc41598e6f07060e741c783ad010603c426c84db290e29641f6845d0cfa172a07ac351016e0ca45308465044600fc9da818d09a603d41d6810711e600b448688eb0b8e0bfc22e93470fce296207aca6108ca4ed40c684d306a202dc1948223002a00fc1c58383010639bc31882a503e254fc1f68e2d12f64adc4768a5904fe4acc23d8aeb085503c611181070fba394413e905e816f29842328223002a0a840a08051062239bc121824705660a941a88389066207c41d680012a7e134c284849f013e164c0ed80d4802b298400a8329016e03d411580f11cca014412182d505de10ec11bc75f066103c61b783ad08ca03c40868a6101ea1bdc37986f5046e103482f88f513d224cc11580b7065610ac00a8329007e09841ad8f99068a39bc5328e9703e611141d1843b0ed60cba11bc46514c203d437b86f506de0eb4078810d11ea24cc3ac80b7007e0c8421d8ad7052e05dc16c823706b639ba190c46514c203d437b86f506de0eb4078810d11ea24cc11580b7065610ac379801506521d7c216833120be0c84732805105de090a190c03f08ca0d6c7cc8e6f14ca22ec10940f186de0eb405b80f5065610ac53086f30dea1d6400a832908ca10441e281170b662964078829f08761d7c3b583311556521c2c9817909c6285c9da8e6f02ee0c8428a40f1802a0ca41e281170b6603fc1b783ad016e03d4195842b14c21bcc37b86f508ca103411f827920be39bc21d832106a61d7c732834506620bbc07843c5816e03d420880150652076c1b783ad04560cac215846514c20f1422e8309034e116428884b7060639bc21d81570ebe1dac1988aab290e3ed40bc83ed050617f426f814b08ea063402883450c3e05dc1a985808823298404f809d04e61dac21d43c586de0eb41158a6101ea1bdc37a80b7002a0ca401f84650b662964661811300a223d40bb893307463e64041436f845602dc07a832b08560054194836f022a0f6c1a3436f845602dc07a832b0856298437b86f5002a0ca401f846506de23d44798933129a25cc50483c5023216cc52c841114ca1fac1a4844108ae39bc21d875f0662040c0bb8321046d1046195842b14c21bcc37a846508220a0c22485050eba0fb419888bd24e911260fa8bcb1556521c1f686970b220f2c5a08b010d8e0cc42148e6f0c9e17642eb873d08da36941a244118c2a161a1e5c593179607d434b90d0878b0cac2158a610dee1d641a583470fde1fac434887b081a110422b844d0b66020c737843b04ca)))) (q (q (ReplayFast.packedGroup 6 0x24005809301d21194194810117f20a8401f8a61016e2434483891111e6257c95b8c630df2134c26c8a59031a2aaca4385b108ba131492280830642200c1fb8979068a0dec1c783ad02ee0cfc156840d01a210ea05bc0150012002c04980e908ca0ca40808bf9007e2984183810508ba296426d92b7268e25ec3ac80b681d30ca45fc82a106a2216c0bb82ad06c210ec07483ac820b06cc2328101060e04c422e85e914b102de5fc83290366119408082a1007e02dc0988617064203dc1418a65031a1c9409d40b786522fe4150835110b605dc156836108763eec1d64093801600245fc8015054200fc2328a6101260eb411281051cca08840148083031a1f742698135021a23b44bd824f016e2962127ca6108ca134c01f8619268a38b414e413594c2119400a82a1020a3994014818d09a6024c1d6800b0442020c3ee822500122fe409a948707da15e41278a5905221864476897b234d093e530846509a60e6c01f845d092a05ae8cb8432826b298423284d3007e119c2b68d2d09a225ec52c931b0c4a1172082ca6108ca024c1d68225001600245fc8015054200fc15682b9087607c403f842b0fc6041421c8297088e1d64139850909b203e41f7874f1f461bfc148826d04d628949278a0714b20efc1f983fb07c2117423983450852099433082831052222c3df8836820b024c1d68a61002a0a84005800917f20ab421d807f08561f8c15c81f108ca089401f810d086203e45559487020a0d141aa905f067e136c4b3896914b231a46318f0f049e0a0c343818a81f313648a340d181a20a5a049c00b00122fe400a82a110ce024c0bb82ad087603a67dd843d01a31dd405382948127219c1c2800b00120054150846514c221dc11082430126063421d822301a21dac3b48aab085622fc4de8441094a04d488c40d181060ee4530846509a600245fc803f268e34b407f897b223202de22e84330c4a01de1f691a70ada521a005c00917f2005419882c7056a0b24732843b1cde01dc00583ad0126219a005ca6108ca0054150800917f20cc41638e65059239bc03b8029031a134c005842b0eb6067c01f82250fc64d1c696829112f629648ac845c80ef00540048bf906620b2473782c71cca0a8403b8a65073a004a03bc015054200245fc8331058e399415a843b059239bc00580b7075a0ca4530842b0eb600fc2328321111e1f54728836509b2136c4028aab14b227e422e8d95060e10e403b40b79f7610f413e877900ef0ec414a400b80122fe400a8331058207c41648e6f056a10ec1638e65054200fc2328a61088a0a5c14a87590eee029c139850909b20fbc0058029065202dc03b8013048a020c27b83211ca2116c1d6828307520ee424d81cd114e4e6c52c4077802a00245fc82c91cde0b1c732803f08ca29841ce838300ed02de00a800917f20b2473782b508760b1c73282a1007e119453082431f560e7403bc3ad1ca2020a014c39b00ae090a005c0e900b60e6c0ee824526ca1cb2004c015054200fc2328a61016e05dc10e804b1cde00a419481f300ee521c26c800b06620aec157875d03e210ec03d8ae707de09a41368429077e0fe41f987350a4e28941a280d701a6014c04e818d0ad6002452c845d0cc21efc068842b18c20a0c342861f1ad1034644489e713fe20f2005c077002a02dc0bb804b1cde00a419482a108ca54fc0f882a3087601fc215800b01a210f40b5843881a303fc2328295271e05ac04e400b802a02dc0bb80772a7e07c4151843b08ca2984a4384d9009639bc0148329043a00fc19593470fc61f541d68a65070a10f4068800a80ef02dc0bb80150a1201dc0f882a305760c6a03bc509002a02dc0bb804b1cde00a419481f314c2119410e82a1007e03e419882af087619d4050816300ee0a543ac87770aaa482c21e84390856014c1d6818d021a1f8c269934681f30fb42848015016e05dc0258e6f00520ca45308465043a00fc2c980f90b66296450b84db05220634476897b1c5a184c2f48283268e0f2c195842a81f314242c983ed002a02dc0bb804b1cde00a419481f314c2119410e803f0b62117478782890506075c0c684ab0c3e13bc4bd88ed01f203fc532931f073e23440718b9b01f9075e2d8869881f3005405b8177009639bc01483290b620a245308465043a00fc47680f908560cac83740f981fe11944de816b0a19012e15582c5056e10ec19881f1253a54fc2844029824a298423280b702ee087400a803f01f210ec15782a3066207c4a9f85090096131c37c802909a6136c0c68a590b621174262924501060de419081090d120fdc40189f91b2a04bc06c80e509920d12084c3ed007e11944f7863307ee200a025c015016e05dc07c843b055e0cc415181f12a7e14245308465043a00fc08483ad00960c942208101085623b41958907268e1f543f08a6514b216c422e8fb701c60a0c1a281b716ad042600a80b702ee03e421d82af06620a8c0f8953f07da14245308465043a00fc083836111da03c4483897b14ca027c2d8845d098a171c17d409f807e11942d98a59041e19140c6404b802a02dc0bb80f908760abc19882a303e254fc2848a6108ca087402581e10016027c084810b861a2962025c015016e05dc07c843b055e0cc415181f12a7e14242c9812514c2119410e82a1007e0404476810b268e) (ReplayFast.packedGroup 6 0xd3421d8377081a06d46a58e4c81e31fe405b806b005e03c407c81050c163ecc8fe81f3050622ac737410597d216c43fc92f516ee142439782031d560a0c29788ab1bde39ba07cc0f102ee03e41d683630ff202dc035809317d216c4232801d003e006c017803f14c220144e789ef0eb20cac4af842b067e103408281170c16181c306841916ee220c73788bf0e5d04165f482531f6610640f98e6e81f303c40bb87f9016e2fa40358465003a007c017811913da300c3f78e6f08560dd407a40f18ff202dc035809317d2119400e801f005e00fc53093b504860bac19882a105aa39bc21d81510ebe273c696835f13be0eb408c8182816f11940c6803900760ca47a18e6480d7298452c87db0b6600bc0358283015e0ca40788331016e221445588911cde10ac5578213088244e205bc0f106624ed40bb8e1d14c229643ed80af06522fa42d980c3144a01ac1418465003a006c017803f016e03e412981db0822045406a83ad05ba0bc41b18e3f0876105c73740f988ca007c00d8681036226a463f83ed0a7e521a078ca6114b21f6c057832917d216cc0618a2500d60a0c232801f0036229c05b875906561d7c3ae842b08762aaca43856507da1a040d889a8816f298452c87db015e0ca45f4806b050616cc232801d003e00bc01f89a71a5a151c4f7825303b604540a683ad01e62f341a240af88ca007400f802f007e298401b8e65276a090c17582d5066239bc21d88a906ee42e2035ca6114b21f6c2d98465003a007c017803f17de133c28483ed002a0ca401b8e65276a090c17582d506620a84737843b11522f2200ac5a303ea01aa005c009005e18441908329002a085c00585b314b2186430a818d0506168c26781f50a1201ae0a685d90bba2f92005c45d0c4a18840c682830b46002a00ac01506620c84194861108ca002400e801f005e00fc5308033006a067c732818d04860a84035845d0c420a0c03b94870eba024c4d38ced0a9e2214454867b1b1e07dc737409394c21f4c3ee89ed075901de2d88509098a137c2c492d880d700bc23280331cca090c1508035031a067c19083290c22007400f803f14c216cc52c87db0c2a45a4141842b21ee133c512850907da1624686806b0852433c44d905309522d544f492d90ebe30d42ae843b157a21d47374015801200bc232801517f200cc01a8e650002092200ac009002a0a84190832908ca007400f802f007e298416e82ef05e210ec0bb8e6f0076063470e800b0b6629643ed861502720a0c21584cf0796142200ac321065218440178465048605dc01d8033031a085c70e800b0b66296430a8283099e07d4284814d01aa15842ec8f4c80170c8419485b108ba188414191fd0406182c6cf4009802a0a840048bf90016024c73782c31cca02dc1a8885b048a0884000808300ee189430c865e80ef00245fc8015012639bc1618e65057a07c405b835100160a8442d822101060dac1a280f114c20ac421d80af075a061c21587d508f211dc01f8077024d03c63d688f9064609dc20087b1085102de00a82a1001600245fc80931cde0ac421d80af075a061c21582c31cca119453080b710b6091411080010106134c44980e90faa06e421080f114b21864087822881e300fc2328a6108ba18945a68453100903a61318115068d01de00a82a100122fe40498e6f05863994005885b0442020c1228001007e11945308db9109201da05bc0af075a00245fc8015012639bc158843b05863994005803f08ca29841c4838b06fa0ca404183450396077c13f832114b2368c22e8907122225e463188030df21732057c00917f200540498e6f057a07c4158843b0586399400582a108ca298405781b90832043405b8aab290e1dd41f680e901e223ec4b589ff016a0184035851f0a3a09a451283ff080a0d14214835308da4edc53282830e4e07aa078c22512be23b437c84d3067e000409f40e9816e2aac00a82a1001600245fc80931cde0ac421d92c30aae521c1f68775015e06e41618e6508ca29842bc857d031a00041418245048e1ea45f781eb06a2015c442830f01060ca40cd85b114b102de23280af021a024c737841900122fe40dc8a61044a005415e81f105863994005850509b20fb447688f32a9e23ec491806126ea02d2057ca6108ca08940048bf9002a024c73782bd03e20ac421d82c31cca002c15080b704e614241f7954f0e9e018403e852904d628941df80af01d21f8c3f387dd085629642738a64815f071401f8465020e044c1948a5904421174239808305060d7c2b8903f015d03a62328a61002a0a84005800917f2024c73782b1087602dc13984d9007e03e49a3842b0eb209e414b40b787624b0a049c00b00122fe400a82a1007e11945308093065202dc07483ad020e041421d82ad1cca216c0ca838f06a2020c1a283210fba03c426d8a5908ba03946cb8aa8820b024c1948465002a002400580b701d20eb408382a1020a00fc530807f0872111c21582730fc603e2074c2a1020a0ca45fc803f08ca298419280e902ee0ab415c843b03e201fc7dd8295088e10ac3ac82730a1213643a7826b07e60fec1a2842906da04d453288d1070e12940c78346826b298419087d50b8904162328a61044a08741d68e6501d30e0c42d40b78126119453080b7044a088c10e83ad087609f473240b7802a)) (q (ReplayFast.packedGroup 6 0x269c37f854f12ca15bc2c78331020a39ba061c507024d00560578465007606343088113065201ac10b801d003e00bc01f8a610a1204a42d98a59018630bc00a8c6f0bd228941a282831cde34b40e48367079e012c44c9194817300240058a6502260ca40368177015e01ac10b84650076063466580770c22007400f802f007e29840878331017214241f681290b662964061801518de17a451282831cde30744d340b988ca00240058a6502260ca403681770076063403582170a0e02e4093c5b309ca05fa05cc507024e0024017800b14ca1194089832900da05dc01d818d00d6085c665810f066201dc30885b10fd2207c05c8e6f03e6301c0a6860b022e01bc66284a7026b0b6405540b988ca00240058a6502260ca4036817700760634035821704060a0c22e9487015e01dc308801f012602e2093c009005e002c532846502260ca403681770076063403582171996043c19880af00ee184400f8885117622e473782830096049c2f48a5908ba04a4a4380b981722ca412941299996075c284412788ca007400f803f14c2349c5aa829c815f01ac10b8465007606346658113065200bc057411380d6085c2328037007204a203bc009001629940358217005e11940368177007606346658077015f0cac21580af0662043e45b810e815f01ac10b832b08562984379875908ca00ec0c68ccb170e006c017875d0ebe2aaca43843b03ae02840b185650b660a7c15082d9002a115c7378283075a024c0de8d1680ef00240058a6500d6085c232806d02ee00ec0c68ccb170e006c0178a6100ee0cc439285030a020414737804b021e221445b88c3085602bc41085db0fa216cc65280650c1628941d68253035e1f8c68b40af80ee0cc40058a65001200bc232806d02ee00ec0c6806b042e332c08788cf050622dc0828e6f00962e1c3928501003a007c01f8a610fa602bc30487f7134e10ec52c854701d1043e3928b8702b22092082c725170e23440ac864680ef002c5328465001201b40bb803b031a2e1c0358217005e01dc21d81051cde07cc16c80c6820b01dc21d800900162994035821708ca01b40bb803b031a332c5c3801f005e024c07c814b018e0b3c05c850903ae02842d980cf0186021205cc00b14ca0024035821708ca01b40bb803b031a024c025801d003e00bc01f9487017203c65308d270ade46b44f489df0a9e46342f780f081f3012c01f846514c207d40ed81e70506289407c83ed290e15bc59040f98af62ec460c8e06818f332c0a580b781ae035405085090a5e13ec30584e481272e1c45688a302a20a0c21485b30b4607d4a4a407780162994232800900da05dc01d818d170e01ac10b802f04ea0abc04980c71cde02bc05b888500ee207a063c06d02ee0abc13a800b14ca1194004803b031a2e1c0358217003a007c017803f14c207cc07c80c7110a01dc252881f081a1f4c72e40c7855e09d401f8a6104121e4c06383ed0ace07c4283807b15e103e60058a6508ca002400e801f007e29844f189df134a302c3e9828d081a12941a488bb075a1f8c215409380da05dc157800b14ca1194004803b031a2e1c0358217003a007c017803f14c2024c05b8e6f03e60b940a581f1018e278c4ef89a518161f4c146867106920eb421687e701e3045c52c40c7855e00fc53082090f1a0fb439f9487085229e4a4e8282816f01b40bb82af08ca002401d818d001629940358217005e298405b894f17c608241f69487235a02e61418203099e16ca05bc00b14ca02bc2328009003a2984146932d081a0d241d640af88ca002400e801f007e29843e989a502722524215932d0fd60eb2049c06d02ee0abc13a800b14ca1194004803b031a2e1c0358217003a007c017803f14c2221403b881f0fa6269c4d28949051a0a2c20680931cde4cb420e83ad022a094a049c7d3110a01ac10b8465003e006c01781f305ca052c0a684a103e2183412685b314b209942ec89af07ca19ec2148ea711420a0a03bcb8700ee39bc0f9814b029a177c2d981170c164bd428480ab0b32331203bc8a302a249c4214406d8012002c532806b042e119400e801f005e00fc530824305d60c6429182a105aa39bc198818d08761d7c185828d1292253c4d28be30fa601b444288ad11460a0c2148bcb02a249c440f406d807e1e4c5d8822a80d711940188033006a0ca47328a8b0319002e2328009003a007c0178a61001601ac5fc8031006600d41948e65031a090c43b82a10662067c03b8a5922d210ac0498e6f115232a43ac875d0ebe2aaca43843b07da159416581b903e201b43a081910171024e5308009001601ac5fc807714b21f6c2d9846500620ca401a818d0066399443b8331033e00bc12182a117d2007400f801b007e0b4c16f81e9087607c4512875f134e33b461a89af110a226c453926d0cf610a414181a922c501de2328031065200d40c680331cca21dc198819f005e090c1508be9003a007c01f8a61012602bc73782d308761d7c67688851136229c4478429050610ac1998076815f067c1508465006a0634018832917d200cc732801d003e00fc53088a919da1d743af948708760fb403b82cb050607c43a080c680d7002c3fc8465001200740178a61016e01ac0788329006e02bc73287d30de61f743ea93b504860bac1d6842b06620a8416a8e6f0692) (q (ReplayFast.packedGroup 6 0x2400e801f005e00fc53080830fb634b44d289ef125627fc4a492d1160e0a0c0798345074a07f422481f108564aec502843a81e729640508e6f007e002c1a88a610fb6018c2328009003e007469689ef25a20a0c4d289490b6601b4284802f06fe03cc1d68b8f002a4cb40918105885603e621d80c38eee1592050c06300da002c1a884650012007400f803f14c2028415082e505d607c40bb803b006e0634194812907220e7c52c834501061f6c0fe833a8143018c036850900160d442328009003a007c00d802f007e298405085630aaa03540f9848d03c207b42488329052a055401b803908760edc732818d04ca00342578427075a020c3ee8e288143018c036850900160d442328009003a007c00d802f007e2984047843b014205040f9839f070a05dc04183ad00761f740c68e29199610b42f940a180da1424047843b00c6002c1a884650012007400f801b007e29841948037007239940c6800d095e01dc1d6808308561f741908be11a5a38a40848885085a11743fa85a880c701b4284800b001211945308759065610ac0318e6f011e10ec3af83310b260bc445f87a901420ca401b803909120632050c5090b2605041cf87330252285c2d9408f85b2058a031c32b08562984379875900da0fb4284800b06a21194004801d003600fc0618177007600dc025818d0652332c09485b3011e10ec94e80a102c61594198829f059e103422b845103e20eb413287410786018c5df8283110a07d434b91d8811f119400480c302ee00dc194806d007606340948a591996012c195842b14c21bcc3ac83ed0a12002c1a8801d003600bc01f875f06620f2c14180f905d207c40478a65071a0e641d68345082e07f4679408f88ca002401b832900160d4400d803f25a227dc4f78d3512be2c1c04781fd075a0dfc1a240f981e2020c45586150a1e17e2078c8b70e4a1ea2061c32b08562984379875900da1424005835108ca002400e801b005e00fc076843b0ebe0cc49da82ef031a091c01c87270652020c1e582830c5638bc15389ef075a257c061833e80db002c1a884650012007400f801b005e00fc530948700da063401c803b065239940a08389052639bc1d680150856030c714833f0eba1dac2a48967066210ec634859f05de0c9c0c581a9035e035c03c8a248187105c20c8327087501b6a43850700160d44004802f08ca2984665806d065200dc73293b506621d74061838b170e0cf4257872b072e0eb424c82a105aa0b847378503068a139421d81f1265a14ac18583cd129625c423f91bf115a0a0a061c06d0652521c5308465001200dc73293b506621d7403b842b00160d4400e801f007e020c1908093139e22a444d88a71cde10a41418bef2939024e041832108ca002401b8e6500160d4400d802f007e29843ee87db075a296460a849b06fa117473781b5068a25e407288db25cd01de2328009006e39949da833100160d4400e801f007e298403b808306421f54591407780160e2c25783ad002a39ba036d48700160d442328009003a007c01f8a6101861174036808300ee10ec3b580f108564514057892b06624ed4a9f817703e2024c1518e6f160e0e440fe834481e3521c530807708761dac0368083018611742d88be91996141c0058009005e03c49da953f1f6a05dc0f882830546188407c88ab1cde0bc40f98cb10722035403c80ab01fa045c0a240f981061174005835108ca002400e801f007e29844e787d30fba0eb408c8c0906fe0d3c7378345081a25e461940f1a90e298403b843b0ed601b404180c308ba2fa4665800b06a21194004801d003e00bc01f833101720a0c31088a7139e1f4c3ee83ad0232126c6048b291cdd01de0368083018611745f48ccb290e002c1a884650012007400f802f007e298403b83310eba02bc21580b90506188445389cf0fba0eb408c92ce817307d43498f4d0a5614cc2818ce501ad02be447947f0faa273c4fb928c80ef01b404180c308ba16c45f48ccb290e002c004802f276a0b740bb80770856024c73781f319620e4405b80791fe1024e19584650012007400f803f14c251fc4fb87d500160d4407a88930b7633a203bc2dd08ca29847da8773030e01fc14185b7075a39bc0de8685109901b6a43800b14c20e341cf83ad1cde0054215806d0eb21d743b5833108761c9445b84fe80db002c1a883a102ee0e7c7378399068a332c061838d075a00542158b1d050601dc5f480af00da012c22e948708ca002400e801f007e0a3421d80b90662024c07c8b2901e2057a05cc725292d01de0259487007e11945308949129e2bf45f18b07235a07f403b40af80160e341d6839f1cde00542158b1d050601b41d081770096521c1a8800908ca298405c811703b602bc3b584110a2210ea05cc01f037a1a1461e8dd70de6248c5c5899112d61abc24240af88ba16f42dd800b071a0eb41cf8e6f002a10ac1d0817700960e641a285b1290e00240178a61022e076c26e92a3050601e4067809d08764cb44a4894f12ae2f8c6a691ad00ef07c4a9f833080db105c20c843b022e08b200ac00b06a21194004801d003e006c01f8a6106561f8c20d8e2880171194004801d003e006c017803f14c2002c532806b042e044c194806d00ee05dc01d818d199602bc05c842b002a521c061806504060eb414187e30d06) (ReplayFast.packedGroup 6 0x22dc0bc80d505de05dc758892b12be4e0434d83ac80d7298400886f300da01dc035401180da141c1f6846500120064043803f14c2030c008843b253a1ddc19880ed053205dc15080a1a1b2412a008c0c300da141c1f6801514ca11940048019007e298404a809305060284198821121b60acc60b8e6512e20c2c24281a9039e07241948a2500a20044078c46f0b65028600a8a6500da0024232809501260a0c1828023004a006401f8a61116e05e43b880d505420bbc174817703e23ac4671892b0fa6302c441840d0606028206ac06d0ee2005453288b70b26141c1f684650012008c012803f01e21ea40c684e30e4e15d422e81770c3e012c5f540c380da141c1f6801514ca11940048023004a00fc4428077087602540498283115a229419884290b2605e43b880c301e21e9c3d4818d09c61d34393857508ba07c40bb861f05462faa061c06d002a2994004846500ee10ec04a8093050622b41988771114a10a418288850046009400c803f14c20a8417782e902ee07c47588ce312561f4c605887d110620ac20680a19c8e0992049cb890b22078c26e4077910a01b400a8a6508ca002400c808714c24a743bb833101da0a6414f88ad02ee0a84167840d08a20a0c82581f104ca2e242c886971a6a0f0c32586cc80db005453284650012008c00c8087007e09cc284854d011a026404b8541042e10ec13c8327053e0a540bb877305420cc4abf8885114622b42148283171216740f18d0e802b119400480230032021c01f80150a0e521c2a6808d0132025c2a0854b042e10ec0368279064e0a7c14a81770ee60a8419888a92afd01b6232800900460094043803f14c210ac449947f0faa284c430840d053e0a5416e8778802b11940048023004a29842848015042e018c036807708560cac07a8321065201440298177031a012c32040778a12018c00a82170012119403b809508764a7403588a9066101de2848063002a085c03b809300d610ea049c509002a085c03b806d00c611940048023004a00fc530809314b202840c684e30c3205e411b89ce81431194004801914c20154029817706520c848554077860a030a036c015042e1424004846500da10ec04a807708560c1405080c3910a22a445583310506164c0bc81e323b2315c36640a180ee10ac004846500da10ec04a850900c6005410b83ed004600940108019007e29840498a590142273c40290ab050a27dc7328e3f1b720bfc057c3ad065204541e840a18012119404a806300460094043803f14c20c8430c86150652063414181db19960f2c06a833105422f22049c00908ca02540118021007e117424d83ad082e0cfc4b48c6317b901de004846500da10ec04a850900c6005410b8023004a008400c803f14c20cac07a889328fe107c69686110642284c714886112560ca41d685e51d62076c52c8f291cc901b62848063002a085c1f684650012008c012803f14c24a7419888a900d610ac19580f5015e51fc5aa832108ba27dc150832914b230dc968828280d7119400480230042021c3bb8299053e0a84167840d08ae11440f883ad04ca0f0c5df40638012021c2328a610fba1f543ed83ad0856296424d80950876115c29b40158a1200242328a610112022c21d80150faa018a00ac4650012022c21d80890a1200840438a61002a1d640058565053e05dc215826325160eb4495895f0b1d00562328009011610ec04483ed0a12008c0128087007e298400a83ad04c60a7c14a87770eea0a84215833111262d5200ac4650012008c0128021010e00fc5308e29081a106c14f87770855002e2328009011610ec044808714c21d6414c856505ae10ac3ad8330801300fc2328009005e006c00e800b06a200545fc8031006600d403583291cca0634041839b05260e241ca8be91cde0eb41a280770b6211740498aab290e01b426f8bdf067e16244b4828318c6086a049c00b0012119400a8bf900620ca40198e65072a0d14035807708ba25e41c483ad073639bc1498083006a0d4400e801f003600bc01f8a611a760cc4000824705ae10ec3b58b4280ef0024232801517f200c4194800b006639941cd8e6f00d6020c01a818d06a200bc53085b314b201dc139850909aa133c141407794b216cc005800908ca00545fc8031065200cc7328395068a0e241d6839b1cde0a4c0358083006a06341a8801d003e006c017803f14c201b4714833f12d2318c968828300ee10a4686842b0eb61da4198843b05ae00041234077913e3482036c00b0012119400a8bf900620ca40198e6507120eb41cd8e6f082e106420d810480c7030c215401580160d442328009003a007c01f8a6100da142403180f3065200dc01c8e65031a4ed403b8331085602842d98a59002a0eb41c58083012634b433c40a181e60ca40318465001200e40c68077085600dc73293b50662332c0508e6f00da14240058351003a007c017803f14c216c426f84c517be2774308808301262b0a079c06300da002c2328009003a007c01f8a6101e61174094818d007639941498389072a0e8469683ad068a020c4f7833881e7002c52c8015075a0e241c680f302ed00560508e6f00c601b4284800b06a21194004801d003e006c01f8a61002a1f9c714842b082e106407c40f3814239bc025822714b216cc031806d0a1214e4005835108ca))))) (q (q (q (ReplayFast.packedGroup 6 0xd442328009004a00840438a610112025404b821708762aac195929d0662012c1d68a231cde225c02f8e6505aa090c122805100aa0ca4396806314b2047c3f083a680c7002404384650112085c04a843b00960eb45118e6f0022017c73282d506a2090c028832906d20d1404b8aab253a0cc4a4383ed00aa06342bb80150856225c1958025003200fc22e80b10956189c15f8fa703e21cd439e826d04d63194214405f80220dcc19481850021012e00a842b08ca002404482170656025ca438aab012a10ec0088351004600940108087007e29843f184310dfe25941a0804b1cde0b6414a843704ca0be41a2805f02ee065c1b1832914ca07cc74b8ac10cea02f4042405f8012119404a843b0112085c0258e6f05b200542158a610fc6025c555929d0662521c1f6832b00220d440118025007e0504121832900aa19740c684290aee222402f404b88ca00240128a61007e00542158089042e0cac01187e30dfe259404a843b002200842c7835d06be39941948a6505aa08c200ac0110012021c23280150876012c0448097042e2aac3bb808f053e03b4737845702ee0d6c1d6404b802a10ec00883510012021c2328279053e0a543bb8273011a085c16c84ad1cde05dc1b9835b065203a41d6401580220d4400484650116025410b80151cde012c5328063075a0d741ad8353065239941a281db00a230bc078406387b64aa2025c0151cde002423280991556022c10b809500220ddc1af80ae802b00242328099290e0fb4555808b042e025400883510046009401f8a61002a0cc43af804b110a22ec46088b501060a0c21480630af6017e39e8cea8097298400883510012119404a808b042e0054198875f047e021c04c8aab060a07840d381a5290e0fb40118025007e129421284a1054210a41d9888110fe1f4c3068b550b66228414185551601005611f88bf0abd0046004808708ca29840088e6f009610ec04580950132085c0f08aab00d600543ac832b0ebe10ac198843f0b260bc445f80d30f52157c120805e802b01ac0048465009610ec04c948715560044737808b042e02540f08015004600940108019010e00fc5308d2d0dfe2594036842b060a069c03b83ad067e09ec6718e6502820bac194812126ca11740418321021101de036842b14c200542328009004a00fc0118d2d13de269c595804b08760264a4383ed15560044737808b042e02540f080210032021c433830d065216cc52c820f031a332c0068b0102ee0a0c4a3861728ee0cc4402809f14c901b62328009004a298401f801500461bfc4b28d2d13de269c595804b08760264a4383ed15560044737808b042e02540f080210032021ca3883ad10ce0c3419485b314b2083c0c6800d02ee251c198824b013e0a0c04188910c2e2012035c00908ca012c21d8095002a00447378023004a008401f8a61081a08fc192842b27be0eb2025c015002239bc2328009004600940108019010e00fc530804b081a111421e843908560eb40448e290656085a025c29f052a1d6415082d319c605da00ac0111cde0024043846514c200541d687e30856012c21d8445053e0a543bb82d90381012e0088e6f14c200541d687e308561f7453288bb0fce296437987d30012021c232808b012a026410b81e1061208fc5559487034a21fc7db931507da0a0c198857b009643bc58984a2809700242328099290e0fb40458217002239bc00c803f05420b9417581f102ee1d048b79316802b00240438465002a10ec04580950132085c0f083251556097c08540158fa600240438465087a0a541a7825f05b229645fc808902350046004846514c20044215801504e6026404b843b00961f4c3f187e1075a2964131811b069d012e0048465002a09cc04c843b012e0044215806b042e0cac0118025004200fc53086ff12ca012c7328181095a389c1d6404b802210ac0358217065611940048023004a006401f8a610096338a00ac011085601ac10b832b002a29942328009004600940108019007e2984036843b083e01dc19880931a5a38a449583ad1d62040c732409380ee0cc4036843b0a0e01ac10b8011085600545328465001200940108019007e29843f187e1075a296408180650b6211740bb8329098a3ac49228933031a365459585c680ef0024232806d0876025428383ed002210ac03582170656008c012803f14c20acc44b807716aa39943f187e1075a296408d819c80db141c1f68011085601ac10b832b002a29942328009004600940108019007e298494e833100ee399416a833d046206341948577012603b44d3855b00d9024e5308d95165603dc2494077802210ac44b806b042e0cac2328009003200fc530804b014101b62838a61002210ac3f08a590b62131400a8a650fc60eb4032832908ba01ac10b929d06620fb42328009004200640c08393036a4f2c0c6406b802210ac00a8a6508ca002401180250032021c01f8a61011a022c555843b00d60a7c14a87590eea0a84198819f112e33b4abf87d30fc6399472983ac80d71194004808b087602345558089002210ac0118025004200fc530840d04c60eb43f1833f1c5225940058d350c5e05da008c00908ca01b40088bf90112022c07c401180da005453284650012008400c803f14c200443ac86f300d610ec04a82850ebe0c1404983310506) (ReplayFast.packedGroup 6 0x16543b0808302ca19648f88b3c814306a4001800b00121b440248509015e18043058607023a02845fc8035037606b432c816f0326165476040a1805e000c2d880490a1205040bb803b0cb2332c27d8cc50a5e0282057c02f0352002436880030b62012405780b10776027c0c9803d01f60fa401b8177071e0bac121403d80121b442848079196209bc01e81ff0006002c033845d009205047c98bbd172605dc0b7820701060d8c8c38b59063d02c601781a900121b440248003036600cc0dd83e902ee05bc31b8b98815f00bc0d480090da201240578bf9036600cc1f481770736050a057c1a900121b44284809f032601e417a8525019e028609a80d6813f002436880030a1206ac0d883e91f2605ba04dc10d0432337a04ac1b30ada101c095409386ca0102047c71506ea0442045c03712e225cc69a8d95218a44c2044c107043e105c9608091121a151469f40858072133404c88d680ef323c07583cf136e117c4ab953480eb0b0c019862d15fe36aa036c571006a133453d8b031519018e2b98a8880bf068425a815680870dd40414011802222b445281d100061194004845d006a1b4400784b10c3e0a1c1378505099a02342758aa715d21d2c47f80b514f6018415082bd004b09b40ff401183a2000c232800908ba00d4368800f0962187c282808d10e22a9c05d8175016a0b0c15e826f00c205dcaa781fe8007000c3688008801b10e4252400b801600240078505154e16c4368846515ba025c008805f068e0d2c206843d088210d43e987ed0bfe18141ee825104ce010c3b6868f001a05dc10a8019051a25344a78b2b142a2ccc431886127221964414888502de0a1c2ca8c6a801b002c004800f0da21194008805f068e1104128868f087a0f743b6834b0fda010c29c80ab0c0a17fc04b85b115ba1414553800d17f200941f4806300ae0ebc38a86251bd9018e121848f173100960058009001e1b44232801100be0d1c22082510d1e0d2c3f680430a7210f405583dd0c0a17fc20680970b622b742828aa707520094314803103660dc40c5820712421324650915480bf002400584650022003c04b86d10b622b742828aa70a7203fc30381190c1a18041f48349081a10f422083dd015609443b6868f004a017c0bb800d17f200c40d9818b12462c94204826f05da216a02fc00f0eda1b442d88add06f208541b68043040e2b04143804b0cb20c741378713055e222439b80ca809700dc25884cd0e32189c04d897b277d003600786d100190096007868f0eda025c368802102ee00fc1dd800d801a30541d7802f099a009201fc1b3184e0c1a012c00f0da20bac00683af152a05bc2ce81f926f21b1a011d53f10b500863688037042a005c00cc2a3055e0ab40ff826f2a7e0eea00bcc712261004636885b115ba003c29c835107060e141c3837b02ee0fa40218207040a537c01b862902021ed40728df5025e0efc48689111a6a36e46318b07046a2ccc27894610542085432c88850fa60f7421e829509460d3c05381ed018207e406284430c16064c0b784fb0952005a005c5b100121b44192811b00320d441c18385070e0deca06808302ee11941f48207069e0814a6f80370c5203943e98b3b28c1002600883510042002c737804b00120eb400cc325002b046c1a34009809600640bb800b1cde008400a80110012021c1b0832903ba045c011843b08720a7c14a851b05b61de2011c00b1cde004400c817706c629941aa8345158210a41b0832906a23a5c512804b0c7a008408b8015085629843f1845d0b6211940048023004a00fc04580990ed2085c5559487134a094c7db80e307da063414181f100ea1d242ba922a809700640bb800b1cde008400885b300960ca443383ad06c60d5414d404b94b216cc00c8177001639bc0108015085600441a88009010e29841b0837906da0eb45328345064a2b0458787c70ba6212c2148a25077e0fcc1ef81f104ca20a402f948707da012c3ac8769053e10ea02fc00b1cde00240438465011a026410b8a230875012e530801508561f842328009004a00fc0118d2d13fe269c595800b1cde00640bb801106f229941b68345158210a41a886630e92083c41c818d1112191c1984019801639bc0108015085600441a884650012008c00c8087007e2984025843b011602643b48217290e050417583ed0652090c02a818d00be29643f08a7c80bf119400480870042002c737804b0876022c10b801106a20bac1218055031a05041948099290e0fb40f08aab002a10ac53087690046009400c803f08ba0c3431383ad1c5a1f8c8cb404b88720b4c14a400b80420054215801108ca00240118025003200fc530805f1cca012c1948063075a1f8c1af835314ca0d146178a8b0b6609dc0c6806b17f202345559487001605ac1f6406b83b60144237406380960ca402f8e65004200441a8800908ca03a408a843b0696022c10b81db00a2330c0a585ff0b65012e02f8e6500420054215801106a211940048023004a00fc530812506ba0ddc1d68a6500962fe4009808d01160a8455594870876002c1f6826305ae0d2419887d3112e2d52025c01106ee29941ae83ad00be3994010801508560d4423280090046009400c803f14c20cac0c081030a4610ec198818d01320acc44b948707da15dc12e8d190cbd008600a842b0022)) (q (ReplayFast.packedGroup 6 0x7fa048c0090da22aac34782510d0a05bc45e85090b3619ec0148a450092000c5f7833321a61b14143866d0a5628941eb809102ee02dc5fc8033012502de00486d10006117402485092a7e3ed40ff83e9056e0dcc045847c812700243688aab0d1e094429e8543005229140248097014e2fe41618e3111f623b410a821907ba019c22b93fa81234ed432b805703f500a60248aab012e0024368800308ba14240058067021a024c01480c301a202dc2a185490a7a1a14347816f04a22e5403f83e907ba087c042834301221964150801906a2031c42d8176816f2aac001800b00ce00a406880c3012601240868097016e062c32c80c51245034600486d1086210b412880cb87ba01fe16d807e818b2aac02484cd0006002c033845d001236e447983350432020c0ca8176816f00a40248aab0006002c033810d012e0024368845d016e05dc06093b505da0f1c02b8bf901a20d4401f83e8816f030c014809300922aac001800b00ce043404b80090da2086406580d3077602dc1f480bd120e2e2c062818b07ba10c403f825081a7012455580030016019c10c80cb018600a4049810d012e00243688509015a03440c58923164a23cc29d80bb016a0ae40308f6b03fd034600486d1081a10b406883dc8197030c014809300922aac001800b00ce043404b80090da20a8417882db17f20f74216818b16e2248c29d88f2818700a400486d1009200bc0158659018200dc01983e907760bc405b40c182ee1224559402b80121b440248039007600d41f480c102ed00a60248aab0006002c033810d012e0024368845d04de00a432c84cd096215ac5018177005602ac04f8039006a0fa4060c141077502ae00486d115561d643b2876107ba22cc128402b95560024368826f005219642b584e101260124001800b00ce043422e85090d0a1a3c0b78251172a04741f48ecb00720ed40418db906ca2b82014c0090da209bc02480030a122aac01580290d0a1a3c0b78251172a031c1f480a180622fe2014c049003e00bc00486d10006142455580a117f200c401983e902ee03745458029010604f4453888f02de2e5412840a1805e024c02480030016019c08680090da211742848ccb01420b6405b83e9006e05dc19e82470486020c3808351071e18a410380e5025a24446318c0107920a1cab2816e8143012400e801f005e024c55580030016019c086809700121b4405583dd085a1d940c5892312962644146856f054248440b7402b80121b4413780491556000c0058067021a025c284802b0a7614fc29e85730ade0eec0b79565050e028415082d907ba10b410f83428143024c0248aab0006002c033810d012e0024368845d016e0fa405e890d120e24444798b8b18c608640c58177065a0cf402a824701061c043148c0080570024368826f1556000c00580670092025c28480c104a2030c0538bf90056150c2a4868502de3b7c51280a107ba111414a82a105a608bc10c817681430434216821f056a0d0a015c0090da209bc0498aab0006002c0338049012e00ac1ee877d085a0282015c0090da201245558445052a0a7c15082d3059a1d645ba817703fe00ac98540c38126012455580030016019c086809700121b4422e80c307d202f44838909171633e406283dd088a031c0c581890846053c13383b707c20ef41df83df07c60f940ff8827040e2894143873b0f82198441d40c780121b442848aab0cf61a140b781f917de23046c740c59716043404b842d270a150c0c540c39556000c005806700121b440248141016e05dc16c82e504320f7417981fe81830024368826f0126012455580030016019c08680970b62215434784310ec21de40c589231242264465084c701420eec66580bd07d22fa40f98053016e04d466240b780a607cc28480b70156319a05ec0030016019c22e92c106ca0d8404184af02ed02de66580030b622fa40f98053016e031c057c03d25e502860248aab012e000c0058067021a024c0c58923164a002436880ad1b122dc405383dd05420a62049caab0006002c0338049012e0024368845d0a120284057809317f206cc0dd81ad07d205bc0c98637172a3b8c8488251040e09bc34787610f8215cc04f86591dba2214469808323e20d64020409f899a12c40514093814206a40248aab0006002c033810d012e0024368845d0b6214240498659099a12c404f83e9028202f40bb85fb0c0a086401688eb097a2a34041816f294e0e7c4698ba1103e03f403780b1239a30841d5409f812619640508aab0006002c03380090da2117428481ab036e064c0b79091174209bc44288d30ad6039c04140939556000c005806700121b4422e8509013e0fa40d581b7032605bcab2909117423b7c143826f110a234c12887bb01061a3c3b091f10125027e05781a900121b44029809f007a064a057c0a10352012455580030016019c086809700121b442d886010c16181c08e80af077605040bb80b1017a19640298cc501560b6405b40bd9556000c0058067028205dc058804904320024368845d099a12c401688eb097a2a34041816f11a64e1a058c0090da2000c22e80490a122aac2b385990b3e196413784cd0962280a057c00300160474303860103520024368845d0092142455581bb035a05bc0c990910cda2e546c7826f0d8e094444288d30a4e) (q (ReplayFast.packedGroup 6 0x20c449803f0842009c22e81b90086196412d817705862a5a021c56d218d00fe004800308ba2aac03280830f6a0d441ba834b02ee1f4c43b8659066a189438a8d7e804700a452280491556025c00486d100061424048809304a21084011804317f206e40c58b8b12d601140bb803f0d6611f4241808306a2223444c8727050e05bc2cd89ea807f01140bb80491556025c0488029148a0024368809304a210840218bf90372062c5c5896b0046000c22e8509077e03140ff83d507a60f341438193040e2f3c0418893007e12141f483511ba900fe1bb803e818b1d3c171826a808b01245558097012200a452280090da2024c128842100862fe40dc818b171625ac4918db91a6a2c940118033008a38c43168dab01660efc2b3853b00ce05bc03088f3016e08541ee80c503fe0b4413440c581860efc00486d1000614241ea83c307a60f3414382670326081c464874b0d8a214c42786070c0a05f2021c0230052291400486d101260944210809100922aac04b800308ba1424a9f81ff018a05bc0de88990316249c5c58b2712d62f6c9ea84830ad20f541e983cd0cb20a1c0c98207276a2f3c0218176818b002436885092a7e07fc0118029148a024c1288421012201245558097000603540c58923171636e44b580c502ee01141ea83d3050e064c4648ba0808b00a4522842100121b4400186b308fa020c1a8835b06e6011403340c5800616c49da82ef018a130c1a880d308f9035600486d10a1254fc0ff859f004600a4522809304a210840248003035206d40d790c907d2064c143863700f2335444683d5010602540bb80511e5d025638b8375215a4612011c029148a002436885090542008c0d481b5037a06e40d783e902de0eec0c9859b2a7e01e40ff80d7056e01440bb402380121b440148a4501a20f74150809304a2108404880491556025c00185090316248c4938b8b1b722c9c50a896b012a05bc06a80a717f20a6416182bd0eb205dc0ff874f12a609ac04183bf11261204430835106be1f4c01189ed00cd0356284859b0542002436880030b6254fc0ff82b702ee4ed426180c506a2034c24088851126223404182870e4e3a32069c0090da21424a9f81ff07aa0f4c143819300f23be2062c009000611749da865909622aac1218319005e0fac04140958052291400486d1000611742848aab11322f6c2b485710cb20eec9da953f02ee0adc0ff4093812200a452280491556025c00486d1012605bc0de8095054203441ee8773018a0a5c4b9840d1c35034600486d10a120ac415280c7877654fc0ff40c5854200a452281bd00121b442848773030e0a5c14c8067081a114405380c504ce167ca9f81ff056e0f0c0bb8481110a22ac3d48727010502560148a4500121b44049816f037a02440248aab012e000c22e8095110a22c445b82870106194c3108b0d136e26cc59389f3171625d42fa818b1a0e05dc20e806707ba0b5c0c340958052291400486d1012605bc0de809100922aac04b80030a1202541ee80c70c0e4b3c0338419018a062c5c5896b08fa12141df80c311560352063c0090da202541ee877300522914049816f037a02440248aab012e000c28490d500ce1064062818b171625ac23e8485077e030c45588a501060a1c971874b10a611443e280d2812b00a452280090da2024c0b781bd0122012455580970006117420e818b124e2e2c593896b01a2031c1a880c500ce1fbc04a89ed08e20fa435d83730ad215c40bb8659276a0eea063c029148a06f420e80c700121b44284847d180a12141df80d581062294143874b10a6213c3e2882b01a7081c995826681a301245558097012200a452280090da2024c0b781bd083a062c5c5896b1242328400180d1180a020c31e8b8707d212ec32c40d1800617fc3008351018a0d2c03340c78006030c068847d00ce0d443f78e6b0129030e28485310a66002436883bf04e207fc1e983d5032619dc143409580121b44001847d09060d4445580d2812702440148a4500922aac04b80090da2000c284859b117a1a4c04980950316248c5c58db912d602dc362866d0a6219ac512828707ae030c1ee80d100ce1fbc063847d09060d4444f80d393da020c1f489cb06e605da063c0090da2142415082a5018d034600486d10a12031423e8ddb0542031e1f781fe818b0024368800306be0d741ad808307d24b1c0bb40c380061dcc86a80670f4e0a8416b847d06b605da05bc0090da2000c22e8049155618d45f78bcb010619641f48039066902560018693117a00a452280090da20252048c029148a002436880030a122aac33d86850d1e05bc128859b117a024c04880958832107403391a107b9024e00486d1035206d43668bcb07d1024600486d115561a3c128868502de22f4284859b0a7a150c33d8029148a012404b800308ba16c40488659098612c40498177016e2fe401a8095032619b40b386c503fe18d415e89cd010502560248aab0a8614f400486d10d0a05bc3478251016e2fe401a88bd0a12166c33d80970006117404a83e90c6e4b1c36280830a662a94aa7806903fd025606f8627012902de004800308ba12c445e86d1009214247da8ba107d2289401c80df0c4e45d427540938122196400486d115561a3c128868502de22f40148a450092000c284803b012654fc5d080b702e6) (ReplayFast.packedGroup 6 0x2dc447f89050a8a32845f18e1308d20c1a020c01d00121b44011826f005229140248aab012e000c2d880450cb2332c0208055008e020c19e85230e562e1c15082d507162ddc1ee8067098e180c3b293510c9a007c0b74047808a1964020803f00aa332c0148a4500121b4400b83e9036a0124080802304de000c22e850915561ed48f88161150a18a49c681ff02de27e403d8d9501922aec0f78192807f0024368801707d200a4522835106ee00fa020c029148a0024368801707d206d40248101004609bc001845d155605dc428871306e600dc9608041121a24cc4f481a302e246141f38083040e07fc143840102b5011600e8029148a0024368801707d206d40248101004609bc55580970006117426684b10072511c04f897b1b721d643b28b8b121a0f740c592c1081a0dcc56b8176803b0024368802304de00a45228509155619ec2a4868502de00741dd859d003e011470982a1057e21440ff807b04da1cd4296878b0e025454a918658808b00243688aab0d0a05bc284801d0776167434782510cf6005c1f4802304de00a4522800308ba01244f489e3165627cc05b8041005e00dc01c81770cb2010c04187b523e24e32021c8b90e561b142958c5880832cac6ca8029148a0024368801707d206d40248101004609bc001845d25820ed41a8837306ee19640bb803f8a46020a00fc0090da2008c1378029148a142444288a91146020c1438b8918d5007600486d115561a3c128868502de152400b83e9004609bc0148a45000611740248509059200c47eb88ff120a2ba45f183b5008e196444288a306660a1a00bc0090da2008c1378029148a01245558097002e019c0868419003a05dc428871306b6007c5fc81b90ae600cc04d854316e1007e00180410c7a2aac00b80670052291400e817706b60024368802304de1c4c42884190092043404b850901620114021801f0a7614fc2b7856b0136243c0b78659035e080c01f8193102e2e82021c0090da2000c4568897008501160248aab012e005c033810d003a05dc058804100121b4400186850d1e010e0b78b1d04a1007e0248aab012e005c033810d003a05dc0588041043200a4522835b00121b44011826f0e262144001845d008605bc58e82510ec24becabf89e9003e153a021c1bd17aa2f1435d404180922aac00b8067003a05dc10c8029148a0d6c00486d1004609bc38988510832043404b800308ba142404188a9009e010c128865917d201141dd804102de1a142b78621190101160dc8573006644442a48b708083014c040401d9556005c03380090da2008c1378029148a000c22e80490a120104128801d010647c41af88a9008619645f48057008a15cc2b783bb010205ba022caab00920024001845d0da2008c137801d010647c40148a45002e019c1af88a90086196402b8be90082094420c810d012e1424022806302de02045fc81b91d0e243c4b985491c35020666580b90405018e34286210101011655580490012000c22e86d1004609bc00e808323e200a4522801700ce0d7c45480430cb2015c5f487b50082094428482a105920afc12183bb03fe0e54665807b062609b410380b903521d440b786bf050d010e3da84b113b1007600486d1008209440148a451556005c0338419004609bc1d08a8b0cb2010c00e876507ba018c02282a1059208c41dd406380121b44024802f006a090c16a83ba808b010c55580090da2008c137856b000611742588049099a00a4522801700ce106408680970a12511c4bd8ae9171623fc0c58e31037a0eec0b7859d1639010e55580090da2008c137856b2a2a000c22e84b10092133431e8029148a025c284867b0d0a05bc45c8d8f035207d45fc82c91061007655580090da2008c137856b0092133404b800308ba027c2a7802f003a00d44a6824307760a8416a828d07b90106555801700ce0024368802304de00a45228049012e000c22e868f0ec2010404183a11516196426695150ad6279c04f89df005e363415082428083225c3da91f106be010200bc0090da2008c1378029148a000c22e85091556019408c80830f6a47c4454801707120d2c1a387d30fde1034128868f0ec221845098a11182e27cc03187fd07761884153820302dd005e00486d1004609bc0148a451556000c0328083115247c422e87b5009205dc428872f06ea023c32c801704a21d8446c816f0086014c5fc81b92799010e284859517d201240018aab18b2140429586030d8e00140d493cd17f100fe2ca8049005e006c62c8501121e14ac3019280802f0124001845d001200a452286d1004609bc5558065010622a44288177011e19645f4837523e21ed408c80970a124b3c3f783dd13da10743b282150bda444400b8a3f02de0eec01785670171008e0148a4500121b44001845d0092142401180ff0202009c00d810d07d2019c03280830f6a00fc12892cf0fde0f741a789ed083a0344226835106fe0e24133820702ee0f042f6939d02de06a42cd863721a500fe00180090da20124011810107d2043403380650106006c07f8029148a14242108893007e010c1dd953f03fe01140bb93b5054d0116004800308ba1ed436880490a120adc38b8201012a408458a83d50c4206a414390c902dd010e0148a45004603fc024801b00121b4408083e915560434033800300ca)))) (q (q (ReplayFast.packedGroup 6 0x1b4400083bb003e07240c980790022005c0ed8003022e0074024870129be1b5c36d87130e32020c137865900ca432c70e953f00a6094c033820703fe051406b80cf18b20d4410c83cd01b20b74043852d062e0f744ac8957082e252c4b7828d08fe1d648f9401f8022005c00486d100020eec0ed8003022e007422e85b10092142400f865900a6332c129814506a203640118177004a020c03283992546019c103807904321f0410280d7019e021c04e83dd082e00ec583871304de0ba40ff83cd2306353201dc009000611743e0801d0da21424555892d12562de46058d4d051a07fc3b2953f04dd009601181770022005c001811700121b4400083bb003e1964129835103b6014c0a2801d08ba16c40248aab0c4222ac38b85f5131627e449a89bb160e323c102819301de081a011c011002e000c08b80090da200041dd801f0cb2094c1a8805303b61424555806b06260e549da808303fe081c13788ab0e760f3406e8d4e803f004400b80090da200041dd81db0006045c22e8049155612c42b4801f02960d44011817700d6020c3da840e8047005c00486d100020eec0ed80110006045c00f814b155615a422e861f09620074024803b0e4201c40418399040d007e55585690092133400486d100020eec00e800308ba00bc0288a8d02ee2cac3908933010618b40ae401180121b4400083bb003a000c22e8049155618f431d80830cb21ed438a88ab096215a4a3e808f06a23d0c0bb4001803a0024368800308ba01245558001179618ec0b7865903a201b2000c01f000205dc00e801700121b44001845d009214240118351004a05bc07080a50022363c32c88850b2a11cc327866b01860a1c24387bb006b28044b886d50dc22b32012c1d1009200040bb8033003a00243688003155601d46d5806711fe01941bf8afd0106081c38b81708047007c024800102ee00cc05680170006045c00486d10a122aac0a5805d004a064c227847502de081c0e8807506ce019c54d8022804b012400081770066007400b80090da2000c2848aab038a0094041806500ce18b403a893302de30d434f802982ea09ba012c1c5003e012400081770066007400486d1000611742848aab06ea1c5c0128933126a34d461a8df712e205d40b7923104de43241434025801200040bb871706ea0124019801d002e1b443168eb100ce008e07483dc803f012400081770066007400b80090da2000c22e8aab0352154c0e9816f144a15c403a8dab00ce241424d8065164e094404186830d6d000600b8003022e007400486d108ba0124555801f02de07442b8806d0cb22a2c5f4805701061ed431088ab000221dc1248fb3029209bc38081d301b2289422f8c8f0dbe306a000c0090da2007400f816f15560124001845d03a201b432c8a8b010622ac31087b500ae2fa42b88001015a005c08b85b10a120d441c48395047a205403382070f9e2ddc137893b00ee1afc30182d71c3a195c1288193050e02a4295852d03a622c4429845502d2051200fc0170006045c2d885090c6e154c008865900ae113c7964011800618dc00b8509009211740708aab011a002436884cd096215b401a8b052a2a1c54137869f010500065558049011a007400b80090da2000c22e8509000200bc02b8659099a12c42b6801102de038458287010e2a09141d080828003005c001811700121b4422e85b10a122aac121824706a20e541d08701040e020c3e0801f0cb200045f4826f102a05bc2a9844f1fe1007e5558049011a007400b80090da2000c22e8509099a12c42b68035160a430c070816e803b005c00486d10006142455582a10046007400f826f07d203441ee802517f20af40ff954f07de14bc294847302de15c4008865900ae195a012c1db013a0144633402380121b44284817710a20b0c15b80c6803f049415080090da2000c22e80490a12089c00e826f01a20f7400f8bf910b6072c01882bd06a207fcaa7874f00c214a403e8a25004612243d580250c52188c041895302dd0096442800308ba037c00486d115564034106890902de2be446490bb050d008e0248bf900622aac04681250006117432c805b099a15b431382470e022d9a00fc01700121b44001845d00921424555953f276a12b40c0832703fe1964201806704a200e43138267020e0d741e1801f01060c641cb82070f82082c099401f8962224c25e87151b722ada00ec2a1002e0024368878105920acc1dd83dd013a0c9c3bc8298802f0024368800308ba01242848aab00522914011826f002e0fa400e85670ae615bc2b583bb02de196400f82a1057e21443c4833d03fe0154041807b0f6a18a4064938d03de27e45128d951575007e01f801f15560024368802304de00742b586590ade05bc5f78573077614f429f85670052291400b83e9036a0124080809700061174284890f081a10642098421083a019c133825107ba4b3c305804102ee015418082d509f6020c297852d02c20092020c1b5020200dc04592c1090e241c1df8b8b076e053c0c4403f95560024368802304de00742b586590ae60eec00b83e9005229141b9803f02ed007e00486d11556008c137801d0ade05bc2b38029148a000c44b801f0d26094200ec029148a0024368801707d206d40248101004609bc001845d1556007402080a717f20b240188fd70502) (ReplayFast.packedGroup 6 0x140b781cd077600441ee821f003a0bc417582e504de05dc0ff8765006e15bc985401d95560124004800308ba0004522800b00ce1b44002816f002e00441ee801f0cb20054284807901ae00bc02a801d02ed007e2b48084803b01245558003000229140058067043e026422e80090da200140b78623020e142400c8361226224cc6ca89bb11ea04bc2a285430a7603942e180210d6a081c206888507ea128a00ac0090da2005c0008a4500220f7455580030016019c22e80490a12159c2cc80850cb1004621c82d9013a0a52002caab00060004522800b00ce01240838125002e0024368845d0a124244227826f0cb215ac26684b1010a0f740028bf900b60234501817705a601ca002c2d90b3a0274708400180121b44001850900020fa400f816f000a06a451581cb002219b41dd88850b3a3c62002c0090da2007c0b7800107d201240028177006e005400e80170006117428480252582009c0118193089e196438c8ff480470054002817700121b4400083e9009200dc00e800308ba00949608027226224b45bc80170046019c08d80bf2036081c94d8082804b005c0018aab0092002422e801d0da200041f48015000a05dc01180670236007c0b780a5006e16c448689111a6a36e46318c6d016e0f74259826317f201641a7804d0fa618243f6865916ee020c38087b50c52200a011c0370045007e00486d100020fa4024800502ee00dc00a801d002e000c22e81cf003e094424d80670047041c805862c803f0024368801f07760124001845d00020fa400a801d000a05dc0e7808b0c4600dc00b8509155622641068487090a064c1df80c3082a01e40ea8024803f0024368800107d2073c024800502ee00dc00e801700061174555808d00ea15c409b80671132126c1284005802a0024368800107d2007400b800308ba01242848aab000a221400f816f039e22ac4568899114a020c1378251050e1c9c273849b0e960f740338c5501320284044401f800a221400486d100020fa40018509003e28ac0e58ba10775007e00486d100020fa4001845d003e196431380490072005c0528005110a0054284803b121a19cc0118131032603fc08381d900ce363c2ff834a803f005c00180a5000a221400486d10a1216545f786c50a6219ac143888d1146227c128826f01061fa402187270f5608ec4ea400580121b4400083e9002e000c22e850900220014061801f0c2218a43118627010605bc32c80a50b2a113c3628a25118a0f5c143401f8022005400486d100020fa4001845d00922aac014816f003e196426680390ad22a347fc8db911e22c3200fc0090da200a40b78011009200fc48689b913ee00d400d801e807f004400486d100020fa400e801700922aac5928c17007e0eec9da826f0ade385497d83dd064e094201fc0311b5500a6008800501860efc00a80090da200041f480170006117402485091556029401f86590b2a113c5f786c7144a078c33983d317f224340ff8031164a0314014403f80220024368800107d2012401c803b121a27dc00f403b80121b4400083e9009200e4001845d09622aac266801d002e2c946dc80b70f060cd45ff92590ace020c13783bb119e1482008c01500121b4400083e9002e000c22e8509035228ac0e781cb02de0eec052859d0cda113c36386590c2202dc5c48db9010627dc3da891a800b0024368800107d2005c001845d009200444b9896f1b2a26ec4f9801f003600e401880050cb20eec66580350c22188c0b780a503c61b1a01ac01500121b4400083e9002e000c22e80490a122aac339812d0326170c2278b0d02dd007e00a80090da200041f4800308ba0124960810700ce008c07f801e80470024368800107d2012400a800308ba4b04083806706fa0e2c103808301ca1182002c5090a4a14ac2998973137625c460b80090da200041f4801d000611740248aab005e00e4018865907764ed462c826f000a1c040b786231f3d007e00a80090da200041f4800308ba0d2c3e987ed010618a46fe401580121b4400083e9002e000c1a8837706ba020c033811b1ccd004600486d100020fa400e80170006121c241835106ba103400a8066800b002436885090cd60a1c3368a250a56193c00e800308ba2aac13782f70b9e548c39580828003007400b80090da2000c22e80490a12045c00083bb03b600440b780e1014a18dc0028d8f0cda030c442801f004605dc028839523f9008e004800308ba1b44284801102de005c052863700020eec002866b050e1eec0ed8d8f110a030c327804901c20074011835b06ea019c0328082804700d4243401f944a000c31b80090da211742d8820701fa48240a3805106a205dc2438b7b017d004600b80090da200041dd81db0006045c00e845d0a12004400f81c9032601e4011817700d601441898f29019a020c0a5814503fe019c1ee87b511560d441ca80d9082e081c01d820b1a15008e00486d1007e081c1b38022807f0024368801f0392064c008801700020eec0ed8003022e007422e8049219603bc04181451156014c04786588047008c28480090da200041dd801f0392064c03c8011002e076c0018117003a11740248aab0f8208145838933125a2cac5bc803b062e03640a2802f00a6145c32c403b802e002436883bf01860f04012c17b02a6099a011c5090012)) (q (ReplayFast.packedGroup 6 0x4522801700121b440248003005e00ac32c801917f200c41f4811703ba0e6c7d9401980121b440008a45005e001c0158659018209bc024801b02ee001400b800308ba14240f0801102820bac2578ccb18820f741f48243048e020c030807900f60d441c787010f6a18a451281ff040e037c10582a90e760f6456d85bf1f9d001e0008a45002e002436880030b620124003802f005600dc019865907d20eec5f4811703ba00f4978400780060004522800b00ce0024368845d0a12001c499892d186a2de400c8bf9004a07fc00f8021077e0fcc1fc8207144a1f04102835514ed007e5558049011a00140008a4500121b4415082e7017615cc1374019804e000452280090da200a400c82e5003e07fa013c0090da20124001845d15560004522800b00ce001400389331b2a00b41f48b2b016e18ec0134025800e24cc61a8b2b05720092016c10706c24b02014c00712662cac00486d1000611742848aab0b321674013c6590a2e05ba00cc0090da2142400b8001148a00441ee80191556012404c8007126a2f8c4998b2b1b2a24ac001800b00ce0864002845d004e05bc28b8659005223b405e84c707d2014c578852f09f500a60008a45002e0784001800b00ce002436885b1009203fc08383e900a602bc12940278002291400b80090da2000c2848aab0a42559446988d5050e020c0cc826e803f001c49a8be3126630d459580491556000c0008a450016019c10c801700121b4415080250776004400f82f107ba0fa413787650e264c2c06d873b0ace15bc32c878d02de2fa44428520804b001400b80090da201240018509155602346d580b3017605bc0348567014a02dc2258192800f01240018001148a002c0338219002e002436880250106001c308802722620d441b0835507d2081c08b81dd028e2b048658287005207fc10082330e021c4c38c826f0cb22344129864728ea01bc02f84a1094e0a3c0544029800a0004522801700121b44001850915560fcc01082e705ca0b341378bf901520f74a5c845911120942013c0250106000c0008a450016019c00b80090da2012428482a100320f740088bf905720b1c0ff826f11a21d3c136826b0a520fcc3d582070e021c6a012c04900060004522800b00ce086400486d10a121c5c1b18f99046a0a841028201040e07fc1f9802184d214d413540078002291400b80090da2000c284800702de02940f2863511a6363a003c0050002291400b80090da2000c22e85091556001c150801907ba10e4008829517f2021c2b882b9058e07fc1378fa300fe1d3c512825104da195434180612665001e02480030002291400580670432005c00486d108ba44c41a8836106aa0fa4103811703ba18f42058ac11ffa2e4c512828701b219543dd80070dce1b641194007800a0024368800308ba01245558997133e24144be8dab0a2e0eec0298658800b2aac0018001148a002c033801700121b4422e80490a1206a400283e9022e03840b7802102ee08640038659096200ac30f87190a2e25f45958933004a020c5c9931f00ba036400883dd003213a411982070dca2b044cf8653050d00960048001148a001c32c802b004205dc36880170a120124001845d000a0fa4070816f1556145c59589331b7227dc38c861f0016019c3da8363277a51547cc826f04a200640654007802e000c00486d1000a0fa408b81a9000229142d88be900520e44016814501fa06a400486d1000a0fa45f480170006045c016814501b21424024845d01c205bc0008a4500520e7c0418621004205dc1c88207040a0d440058067007a2fe40198027000e24b43ec8b7904a208fc012402d801200840bb86d1000a0fa40008a4500520e7c0418717002e1424024800308ba03840b786210722081c10283510016019c10c802f00a6001c11a87d9126a09446318459063e02a403f826e80530024368800507d22fa40108177002e1424024800308ba03840b7811703520004522800b00ce3ecc1298147005e2fe406c81c703263a5c10387c1040a0d54013892d16f20c5401282f905fa099a013c04900060004522800b00ce086400486d10a1244c40b682b904de3e8c0ff40258012000c22e87c1000229140058067002e1b4418b8315077e0be41338153076d008600b800300121b4400283e9022e06a40008a450736008432c802380ae3eca010c0090da2005c28480490006117400283e901c205bc0008a4502822fe40e38193155615c41cd81a9096200ac30f802107ba10e41698297048a129424e87590e021e5c44283fd04de3e9c39b828680430004522802b155601242668bf9011a002436880170a12000c22e800507d203840b782750152116454c8250800b06a45558003000229140058067002e0024368845d009214240838005144a06fc0e180df077605bcab28011014a0a1c1ee87bb0cc2026410f802102ee008c32c84cd0962189c4cb802b0059008e2ce8bef00aa1b1c2998c42804301245558003000229140058067043e026400b80a5020e0024368845d0a1200641b080372262012c49986591b2a2fbc0978d8f0c52234c041401f80922aac0018001148a002c03380090da2005c00883dd043e026408382a105e20bac172826f02ee07fc3b2871306c200dc66f853b261500160d48aab00060004522800b00ce005c00486d10092) (q (ReplayFast.packedGroup 4 0x23400c800508ba0a8416982df01760f743be81ff11f623fc482821f29721cec6058ca117c6221414692c10f1e1034217836506ae1c041288083040e2074a3a8fa480432aac0018001148a002c033804900121b4400683e9020e023400c800508ba0d44960890d164a36e401180bb05420082011c001148a005c00486d10006142455585730ae209bc0b780a503ca02dc46a8d8e8043001400c800308ba2aac0008a450016019c02480090da200341f4810706a24b044888c63121a2c940038177071e081c072839d010618a43da808d0a1202d405d806104ae07fcaa78ae704de0a1c8f88c00803f0024001845d0f6a000452280170da214248f893bd100e05bc44281e5016e363a00dcaab00060004522800b00ce012400486d117f200341f481070032001c0bb800508ba196402d84cd0c4e15b40428d8507ba36e4169890d1612090a006caab0092023400c800702ee00140008a45002e0024368800308ba045c0ee839b0046196427084cd096215b400d81950c7a09bc055951501462c1433d82a1056a08e430783dd1016003200dcaab0006001c0bb8017022e000452281dd0736008c32c856d001211742588049099a023400c80050da2142404187b50e2a0cd45528b0512fa018415082450e5a553c0ff825504b226b200cc00702ee) (ReplayFast.packedGroup 3 0x8539001e0022000caab0a12000c024800908ba1b4400b8001148a002c0338005000e05dc00c800d03c200440a082eb07ba0fa404c821f020e005400e8a2501be004c32c8055017a4ed41238c41121a09bc380807b182e23cc05581ff0a760aa49844013899a189c8b8400d8032001c0bb80051556000c0008a450016019c00b80090da211740248bf9001a0fa400d8021078e09bc2b98023048a004c38080830c520d945c183f1121a24440b78db918c6029400f402395562fe400486d10002291400d800702ee00841e3826f0ae602ac001800b00ce012400683e9020e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok71717 : (runProg 6 (evenMask 217) (s71717,get4 s71717 0) p71717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3900 := (m.shareC 4 0 16 1 (by decide))
  have Z3902 := (m.shareC 4 1 16 1 (by decide))
  have Z3916 := (m.shareC 8 0 16 1 (by decide))
  have Z3933 := (m.shareC 16 1 44 0 (by decide))
  have Z3934 := (m.shareC 16 1 44 1 (by decide))
  have Z3937 := (m.shareC 16 1 52 0 (by decide))
  have Z3941 := (m.shareC 16 1 56 0 (by decide))
  have Z3972 := (m.outerC [1, 2, 49] (by decide))
  have Z3973 := (m.outerC [1, 2, 50] (by decide))
  have Z3994 := (m.outerC [1, 7, 49] (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4015 := (m.outerC [1, 11, 49] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4018 := (m.outerC [1, 11, 59] (by decide))
  have Z4035 := (m.outerC [1, 13, 49] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4054 := (m.outerC [1, 14, 49] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
  have Z4072 := (m.outerC [1, 19, 49] (by decide))
  have Z4073 := (m.outerC [1, 19, 50] (by decide))
  have Z4089 := (m.outerC [1, 21, 49] (by decide))
  have Z4090 := (m.outerC [1, 21, 50] (by decide))
  have Z4105 := (m.outerC [1, 22, 49] (by decide))
  have Z4106 := (m.outerC [1, 22, 50] (by decide))
  have Z4120 := (m.outerC [1, 25, 49] (by decide))
  have Z4121 := (m.outerC [1, 25, 50] (by decide))
  have Z4134 := (m.outerC [1, 26, 49] (by decide))
  have Z4135 := (m.outerC [1, 26, 50] (by decide))
  have Z4147 := (m.outerC [1, 28, 49] (by decide))
  have Z4148 := (m.outerC [1, 28, 50] (by decide))
  have Z4159 := (m.outerC [1, 31, 49] (by decide))
  have Z4160 := (m.outerC [1, 31, 50] (by decide))
  have Z4170 := (m.outerC [1, 35, 49] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4180 := (m.outerC [1, 37, 49] (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4197 := (m.outerC [1, 41, 49] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4210 := (m.outerC [1, 47, 49] (by decide))
  have Z4211 := (m.outerC [1, 47, 50] (by decide))
  have Z4216 := (m.outerC [1, 49, 50] (by decide))
  have Z4217 := (m.outerC [1, 49, 55] (by decide))
  have Z4218 := (m.outerC [1, 49, 59] (by decide))
  have Z4219 := (m.outerC [1, 49, 61] (by decide))
  have Z4220 := (m.outerC [1, 49, 62] (by decide))
  have Z4221 := (m.outerC [1, 50, 55] (by decide))
  have Z4222 := (m.outerC [1, 50, 59] (by decide))
  have Z4223 := (m.outerC [1, 50, 61] (by decide))
  have Z4224 := (m.outerC [1, 50, 62] (by decide))
  have Z4246 := (m.outerC [2, 7, 47] (by decide))
  have Z4247 := (m.outerC [2, 7, 49] (by decide))
  have Z4248 := (m.outerC [2, 7, 50] (by decide))
  have Z4268 := (m.outerC [2, 11, 49] (by decide))
  have Z4269 := (m.outerC [2, 11, 50] (by decide))
  have Z4288 := (m.outerC [2, 13, 49] (by decide))
  have Z4289 := (m.outerC [2, 13, 50] (by decide))
  have Z4307 := (m.outerC [2, 14, 49] (by decide))
  have Z4308 := (m.outerC [2, 14, 50] (by decide))
  have Z4325 := (m.outerC [2, 19, 49] (by decide))
  have Z4326 := (m.outerC [2, 19, 50] (by decide))
  have Z4342 := (m.outerC [2, 21, 49] (by decide))
  have Z4343 := (m.outerC [2, 21, 50] (by decide))
  have Z4358 := (m.outerC [2, 22, 49] (by decide))
  have Z4359 := (m.outerC [2, 22, 50] (by decide))
  have Z4373 := (m.outerC [2, 25, 49] (by decide))
  have Z4374 := (m.outerC [2, 25, 50] (by decide))
  have Z4385 := (m.outerC [2, 26, 42] (by decide))
  have Z4387 := (m.outerC [2, 26, 49] (by decide))
  have Z4388 := (m.outerC [2, 26, 50] (by decide))
  have Z4400 := (m.outerC [2, 28, 49] (by decide))
  have Z4401 := (m.outerC [2, 28, 50] (by decide))
  have Z4412 := (m.outerC [2, 31, 49] (by decide))
  have Z4413 := (m.outerC [2, 31, 50] (by decide))
  have Z4423 := (m.outerC [2, 35, 49] (by decide))
  have Z4424 := (m.outerC [2, 35, 50] (by decide))
  have Z4433 := (m.outerC [2, 37, 49] (by decide))
  have Z4434 := (m.outerC [2, 37, 50] (by decide))
  have Z4442 := (m.outerC [2, 38, 49] (by decide))
  have Z4443 := (m.outerC [2, 38, 50] (by decide))
  have Z4450 := (m.outerC [2, 41, 49] (by decide))
  have Z4451 := (m.outerC [2, 41, 50] (by decide))
  have Z4456 := (m.outerC [2, 42, 47] (by decide))
  have Z4457 := (m.outerC [2, 42, 49] (by decide))
  have Z4458 := (m.outerC [2, 42, 50] (by decide))
  have Z4463 := (m.outerC [2, 47, 49] (by decide))
  have Z4464 := (m.outerC [2, 47, 50] (by decide))
  have Z4469 := (m.outerC [2, 49, 50] (by decide))
  have Z4470 := (m.outerC [2, 49, 55] (by decide))
  have Z4471 := (m.outerC [2, 49, 59] (by decide))
  have Z4472 := (m.outerC [2, 49, 61] (by decide))
  have Z4473 := (m.outerC [2, 49, 62] (by decide))
  have Z4474 := (m.outerC [2, 50, 55] (by decide))
  have Z4475 := (m.outerC [2, 50, 59] (by decide))
  have Z4476 := (m.outerC [2, 50, 61] (by decide))
  have Z4477 := (m.outerC [2, 50, 62] (by decide))
  have Z4481 := (m.outerC [2, 59, 61] (by decide))
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5503 := (m.outerC [21, 31, 49] (by decide))
  have Z5623 := (m.outerC [22, 31, 49] (by decide))
  intro h73 h81 h117 h121
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u17 := (R u81 Z830 81)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u33 := Z3893
  have u97 := Z3894
  have u5 := (R u81 Z3900 81)
  have u69 := (R u81 Z3902 81)
  have u9 := (R u81 Z3916 81)
  have u45 := (R u81 Z3933 81)
  have u109 := (R u81 Z3934 81)
  have u53 := (R u81 Z3937 81)
  have u57 := (R u81 Z3941 81)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s71717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3075,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z896,Z3874,Z896,Z896⟩,Z1563,(R u105 Z2200 105)⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3261,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1159,(R (R Z4307 u67 67) u114 114),Z1159,Z1159⟩,Z1648,Z2389⟩,⟨⟨Z517,Z3395,Z517,Z517⟩,Z1317,Z1888,Z2628⟩,⟨⟨Z724,Z3656,Z724,Z724⟩,Z1443,Z2047,Z2840⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3102,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z954,(R (R Z4016 u66 66) u115 115),Z954,Z954⟩,Z1582,Z2235⟩,⟨⟨Z336,Z3278,Z336,Z336⟩,⟨Z1201,(R (R Z4413 u67 67) u115 115),Z1201,Z1201⟩,Z1674,Z2427⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3463,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R Z1354 u82 82) u89 89),Z1950,Z2648⟩,⟨⟨Z772,Z3710,Z772,Z772⟩,Z1459,Z2073,Z2887⟩⟩,⟨⟨⟨Z154,Z3190,Z154,Z154⟩,⟨Z1035,(R (R Z4147 u66 66) u114 114),Z1035,Z1035⟩,Z1605,Z2261⟩,⟨⟨Z384,Z3300,Z384,Z384⟩,⟨Z1217,(R (R Z4471 u67 67) u114 114),Z1217,Z1217⟩,(R (R (R Z1780 u66 66) u97 97) u114 114),Z2464⟩,⟨⟨Z609,Z3533,Z609,Z609⟩,Z1386,(R u37 Z1981 37),Z2750⟩,⟨⟨Z789,Z3767,Z789,Z789⟩,Z1520,(R u41 Z2123 41),Z2966⟩⟩,⟨⟨⟨Z247,Z3236,Z247,Z247⟩,⟨Z1120,(R (R (R Z4216 u66 66) u114 114) u115 115),Z1120,Z1120⟩,Z1622,Z2348⟩,⟨⟨Z473,Z3334,Z473,Z473⟩,Z1239,(R (R (R Z1833 u67 67) u97 97) u115 115),(R u49 Z2529 49)⟩,⟨⟨Z692,Z3574,Z692,Z692⟩,Z1421,(R u101 Z2018 101),Z2795⟩,⟨⟨Z811,Z3827,Z811,Z811⟩,Z1547,Z2169,Z3016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3080,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z900,Z3878,Z900,Z900⟩,Z1567,(R u105 Z2210 105)⟩,⟨⟨Z305,Z3266,Z305,Z305⟩,⟨Z1170,(R (R Z4342 u67 67) u114 114),Z1170,Z1170⟩,Z1654,Z2399⟩,⟨⟨Z521,Z3433,Z521,Z521⟩,Z1324,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2636⟩,⟨⟨Z746,Z3674,Z746,Z746⟩,Z1447,Z2061,Z2859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3109,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1000,(R (R Z4054 u66 66) u114 114),Z1000,Z1000⟩,Z1587,Z2239⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3282,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1205,(R (R Z4434 u67 67) u115 115),Z1205,Z1205⟩,Z1731,Z2435⟩,⟨⟨Z586,Z3491,Z586,Z586⟩,(R Z1359 u82 82),(R u101 Z1954 101),Z2673⟩,⟨⟨Z777,Z3716,Z777,Z777⟩,Z1463,Z2081,Z2891⟩⟩,⟨⟨⟨Z158,Z3203,Z158,Z158⟩,⟨(R (R Z1039 u82 82) u83 83),(R (R Z4170 u66 66) u114 114),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,Z1609,Z2265⟩,⟨⟨Z393,Z3304,Z393,Z393⟩,⟨Z1221,(R (R Z4475 u67 67) u115 115),Z1221,Z1221⟩,Z1789,Z2484⟩,⟨⟨Z615,Z3539,Z615,Z615⟩,(R (R Z1408 u83 83) u89 89),(R u37 Z1991 37),Z2754⟩,⟨⟨Z793,Z3780,Z793,Z793⟩,Z1526,(R u41 Z2127 41),Z2991⟩⟩,⟨⟨⟨Z261,Z3244,Z261,Z261⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4220 u66 66) u114 114),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z1632,Z2368⟩,⟨⟨Z477,Z3338,Z477,Z477⟩,Z1243,Z1858,Z2548⟩,⟨⟨Z703,Z3579,Z703,Z703⟩,Z1425,Z2035,Z2805⟩,⟨⟨Z815,Z3831,Z815,Z815⟩,Z1551,(R u41 Z2173 41),Z3031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3089,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u17 17),Z3883,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1574,Z2223⟩,⟨⟨Z309,Z3270,Z309,Z309⟩,⟨Z1183,(R (R Z4373 u67 67) u114 114),Z1183,Z1183⟩,Z1663,Z2413⟩,⟨⟨Z531,Z3439,Z531,Z531⟩,Z1328,(R u37 Z1927 37),Z2640⟩,⟨⟨Z757,Z3680,Z757,Z757⟩,Z1451,Z2065,Z2864⟩⟩,⟨⟨⟨Z146,(R (R (R Z3157 u109 109) u117 117) u121 121),Z146,Z146⟩,⟨Z1011,(R (R Z4089 u66 66) u114 114),Z1011,Z1011⟩,Z1591,Z2243⟩,⟨⟨Z367,Z3292,Z367,Z367⟩,⟨Z1209,(R (R Z4451 u67 67) u115 115),Z1209,Z1209⟩,Z1745,Z2454⟩,⟨⟨Z590,Z3512,Z590,Z590⟩,Z1371,(R u101 Z1958 101),(R (R Z2677 u114 114) u115 115)⟩,⟨⟨Z781,Z3724,Z781,Z781⟩,Z1477,(R u105 Z2101 105),Z2958⟩⟩,⟨⟨⟨Z184,Z3209,Z184,Z184⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z4189 u66 66) u114 114),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1613,Z2340⟩,⟨⟨Z402,Z3308,Z402,Z402⟩,⟨Z1231,(R Z5449 u114 114),Z1231,Z1231⟩,Z1793,(R u49 Z2490 49)⟩,⟨⟨Z621,Z3559,Z621,Z621⟩,Z1413,(R u101 Z2004 101),Z2780⟩,⟨⟨Z797,Z3787,Z797,Z797⟩,Z1532,(R u105 Z2146 105),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨⟨Z265,Z3250,Z265,Z265⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4224 u66 66) u115 115),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z1638,Z2372⟩,⟨⟨Z498,Z3343,Z498,Z498⟩,Z1247,Z1862,(R u49 Z2579 49)⟩,⟨⟨Z715,Z3617,Z715,Z715⟩,Z1429,Z2039,Z2821⟩,⟨⟨Z819,Z3859,Z819,Z819⟩,Z1555,(R u41 Z2183 41),(R (R Z3046 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3097,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z944,(R (R (R Z3973 u66 66) u67 67) u115 115),Z944,Z944⟩,Z1578,Z2231⟩,⟨⟨Z319,Z3274,Z319,Z319⟩,⟨(R (R Z1197 u83 83) u85 85),(R (R Z4388 u67 67) u115 115),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z1669,Z2417⟩,⟨⟨Z548,Z3456,Z548,Z548⟩,Z1345,(R u37 Z1931 37),Z2644⟩,⟨⟨Z762,Z3688,Z762,Z762⟩,Z1455,Z2069,Z2877⟩⟩,⟨⟨⟨Z150,Z3182,Z150,Z150⟩,⟨Z1015,(R (R Z4120 u66 66) u114 114),Z1015,Z1015⟩,Z1601,Z2257⟩,⟨⟨Z377,Z3296,Z377,Z377⟩,⟨Z1213,(R (R Z4463 u67 67) u114 114),Z1213,Z1213⟩,Z1749,Z2458⟩,⟨⟨Z602,Z3522,Z602,Z602⟩,Z1382,Z1977,Z2746⟩,⟨⟨Z785,Z3761,Z785,Z785⟩,(R (R Z1514 u85 85) u89 89),(R u41 Z2119 41),Z2962⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3225,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1111,(R (R Z4204 u66 66) u114 114),Z1111,Z1111⟩,Z1617,Z2344⟩,⟨⟨Z459,Z3330,Z459,Z459⟩,Z1235,Z1803,(R u49 Z2525 49)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3568,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1417,(R u101 Z2014 101),Z2787⟩,⟨⟨Z807,Z3797,Z807,Z807⟩,Z1536,(R u105 Z2150 105),Z3006⟩⟩,⟨⟨⟨Z288,Z3255,Z288,Z288⟩,⟨Z1155,(R (R Z4268 u67 67) u114 114),Z1155,Z1155⟩,Z1643,(R Z2380 u109 109)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3385,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1255,Z1884,(R u49 Z2589 49)⟩,⟨⟨Z720,Z3644,Z720,Z720⟩,Z1433,Z2043,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨Z823,Z3863,Z823,Z823⟩,Z1559,Z2195,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z3875,Z897,Z897⟩,Z1564,(R u105 Z2207 105)⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3262,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1166,(R (R Z4308 u67 67) u115 115),Z1166,Z1166⟩,Z1649,Z2390⟩,⟨⟨Z518,Z3397,Z518,Z518⟩,Z1319,Z1889,Z2633⟩,⟨⟨Z731,Z3658,Z731,Z731⟩,Z1444,Z2048,Z2845⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3103,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z955,(R Z4018 u66 66),Z955,Z955⟩,Z1584,Z2236⟩,⟨⟨Z346,Z3279,Z346,Z346⟩,⟨Z1202,(R (R Z4423 u67 67) u114 114),Z1202,Z1202⟩,Z1675,Z2428⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3464,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1355 u82 82) u89 89),(R u101 Z1951 101),Z2654⟩,⟨⟨Z773,Z3712,Z773,Z773⟩,Z1460,Z2074,Z2888⟩⟩,⟨⟨⟨Z155,Z3193,Z155,Z155⟩,⟨(R (R Z1036 u82 82) u83 83),(R (R Z4148 u66 66) u115 115),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z1606,Z2262⟩,⟨⟨Z385,Z3301,Z385,Z385⟩,⟨Z1218,(R (R Z4472 u67 67) u114 114),Z1218,Z1218⟩,(R (R (R Z1781 u66 66) u97 97) u114 114),Z2480⟩,⟨⟨Z612,Z3534,Z612,Z612⟩,Z1393,(R u37 Z1988 37),Z2751⟩,⟨⟨Z790,Z3775,Z790,Z790⟩,Z1521,(R u41 Z2124 41),Z2984⟩⟩,⟨⟨⟨Z258,Z3237,Z258,Z258⟩,⟨Z1121,(R (R Z4217 u66 66) u114 114),Z1121,Z1121⟩,Z1623,Z2349⟩,⟨⟨Z474,Z3335,Z474,Z474⟩,Z1240,(R (R (R Z1834 u67 67) u97 97) u115 115),(R u49 Z2530 49)⟩,⟨⟨Z693,Z3575,Z693,Z693⟩,Z1422,(R u101 Z2019 101),Z2796⟩,⟨⟨Z812,Z3828,Z812,Z812⟩,Z1548,Z2170,Z3017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,Z3879,Z901,Z901⟩,Z1570,(R u105 Z2211 105)⟩,⟨⟨Z306,Z3267,Z306,Z306⟩,⟨Z1171,(R (R Z4343 u67 67) u115 115),Z1171,Z1171⟩,Z1655,Z2400⟩,⟨⟨Z522,Z3434,Z522,Z522⟩,Z1325,Z1924,Z2637⟩,⟨⟨Z749,Z3675,Z749,Z749⟩,Z1448,Z2062,Z2861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3135,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1002,(R (R Z4055 u66 66) u115 115),Z1002,Z1002⟩,Z1588,Z2240⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3283,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1206,(R (R Z4442 u67 67) u114 114),Z1206,Z1206⟩,Z1742,Z2445⟩,⟨⟨Z587,Z3508,Z587,Z587⟩,Z1360,(R u101 Z1955 101),Z2674⟩,⟨⟨Z778,Z3719,Z778,Z778⟩,Z1464,Z2082,Z2892⟩⟩,⟨⟨⟨Z159,Z3205,Z159,Z159⟩,⟨(R Z1040 u83 83),(R (R Z4171 u66 66) u115 115),(R Z1040 u83 83),(R Z1040 u83 83)⟩,Z1610,Z2267⟩,⟨⟨Z396,Z3305,Z396,Z396⟩,⟨Z1228,(R (R Z4476 u67 67) u115 115),Z1228,Z1228⟩,Z1790,Z2485⟩,⟨⟨Z616,Z3540,Z616,Z616⟩,(R (R Z1410 u83 83) u89 89),(R u37 Z1992 37),Z2774⟩,⟨⟨Z794,Z3782,Z794,Z794⟩,Z1528,Z2143,(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨⟨Z262,Z3247,Z262,Z262⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4221 u66 66) u115 115),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z1633,Z2369⟩,⟨⟨Z478,Z3339,Z478,Z478⟩,Z1244,Z1859,(R u49 Z2576 49)⟩,⟨⟨Z706,Z3614,Z706,Z706⟩,Z1426,Z2036,Z2806⟩,⟨⟨Z816,Z3832,Z816,Z816⟩,Z1552,(R u41 Z2174 41),Z3032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3091,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,Z3884,Z941,Z941⟩,Z1575,Z2228⟩,⟨⟨Z310,Z3271,Z310,Z310⟩,⟨Z1194,(R (R Z4374 u67 67) u115 115),Z1194,Z1194⟩,Z1665,Z2414⟩,⟨⟨Z532,Z3452,Z532,Z532⟩,Z1330,(R u37 Z1928 37),Z2641⟩,⟨⟨Z758,Z3683,Z758,Z758⟩,Z1452,Z2066,Z2865⟩⟩,⟨⟨⟨Z147,Z3179,Z147,Z147⟩,⟨Z1012,(R (R Z4090 u66 66) u115 115),Z1012,Z1012⟩,Z1592,Z2254⟩,⟨⟨Z374,Z3293,Z374,Z374⟩,⟨Z1210,(R Z4456 u67 67),Z1210,Z1210⟩,Z1746,Z2455⟩,⟨⟨Z591,Z3514,Z591,Z591⟩,Z1372,(R u101 Z1959 101),(R (R Z2678 u114 114) u115 115)⟩,⟨⟨Z782,Z3758,Z782,Z782⟩,Z1502,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2959⟩⟩,⟨⟨⟨Z185,Z3210,Z185,Z185⟩,⟨Z1100,(R (R Z4190 u66 66) u115 115),Z1100,Z1100⟩,Z1614,Z2341⟩,⟨⟨Z403,Z3309,Z403,Z403⟩,⟨Z1232,(R Z5503 u114 114),Z1232,Z1232⟩,Z1794,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57)⟩,⟨⟨Z647,Z3563,Z647,Z647⟩,Z1414,(R u101 Z2005 101),(R (R Z2781 u114 114) u117 117)⟩,⟨⟨Z804,Z3789,Z804,Z804⟩,Z1533,(R u105 Z2147 105),Z2999⟩⟩,⟨⟨⟨Z266,Z3251,Z266,Z266⟩,⟨(R Z1147 u82 82),(R Z4246 u67 67),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z1640,Z2373⟩,⟨⟨Z501,Z3345,Z501,Z501⟩,Z1248,Z1863,(R u49 Z2586 49)⟩,⟨⟨Z716,Z3618,Z716,Z716⟩,Z1430,Z2040,Z2822⟩,⟨⟨Z820,Z3860,Z820,Z820⟩,Z1556,(R u41 Z2184 41),(R (R Z3047 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3099,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z945,(R (R Z3994 u66 66) u114 114),Z945,Z945⟩,Z1579,Z2232⟩,⟨⟨(R Z326 u5 5),Z3275,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1198 u85 85),(R (R Z4400 u67 67) u114 114),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z1670,Z2418⟩,⟨⟨Z557,Z3458,Z557,Z557⟩,Z1346,(R u37 Z1932 37),Z2645⟩,⟨⟨Z763,Z3703,Z763,Z763⟩,Z1456,Z2070,Z2879⟩⟩,⟨⟨⟨Z151,Z3183,Z151,Z151⟩,⟨Z1032,(R (R Z4121 u66 66) u115 115),Z1032,Z1032⟩,Z1602,Z2258⟩,⟨⟨Z378,Z3297,Z378,Z378⟩,⟨Z1214,(R (R Z4464 u67 67) u115 115),Z1214,Z1214⟩,Z1750,Z2459⟩,⟨⟨Z603,Z3528,Z603,Z603⟩,Z1383,(R u37 Z1978 37),Z2747⟩,⟨⟨Z786,Z3762,Z786,Z786⟩,(R (R Z1517 u85 85) u89 89),(R u41 Z2120 41),Z2963⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3232,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1115,(R (R Z4205 u66 66) u115 115),Z1115,Z1115⟩,Z1618,Z2345⟩,⟨⟨Z470,Z3331,Z470,Z470⟩,Z1236,Z1804,(R u49 Z2526 49)⟩,⟨⟨Z671,Z3569,Z671,Z671⟩,Z1418,(R u101 Z2015 101),Z2792⟩,⟨⟨Z808,Z3820,Z808,Z808⟩,Z1537,(R u105 Z2151 105),Z3007⟩⟩,⟨⟨⟨Z289,Z3256,Z289,Z289⟩,⟨Z1156,(R (R Z4269 u67 67) u115 115),Z1156,Z1156⟩,Z1645,Z2382⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3392,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),Z1885,(R u49 Z2590 49)⟩,⟨⟨Z721,Z3652,Z721,Z721⟩,Z1440,Z2044,(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z824,Z3864,Z824,Z824⟩,Z1560,(R u105 Z2197 105),Z3065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3077,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z898,Z3876,Z898,Z898⟩,Z1565,(R u105 Z2208 105)⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3264,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1168,(R (R Z4325 u67 67) u114 114),Z1168,Z1168⟩,Z1650,Z2391⟩,⟨⟨Z519,Z3399,Z519,Z519⟩,Z1322,(R u37 Z1892 37),Z2634⟩,⟨⟨Z737,Z3660,Z737,Z737⟩,Z1445,Z2049,Z2849⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3104,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z956,(R (R Z4035 u66 66) u114 114),Z956,Z956⟩,Z1585,Z2237⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3280,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1203,(R (R Z4424 u67 67) u115 115),Z1203,Z1203⟩,Z1676,(R Z2429 u109 109)⟩,⟨⟨Z565,Z3465,Z565,Z565⟩,(R (R Z1357 u82 82) u89 89),(R u101 Z1952 101),Z2671⟩,⟨⟨Z774,Z3713,Z774,Z774⟩,Z1461,Z2075,Z2889⟩⟩,⟨⟨⟨Z156,Z3195,Z156,Z156⟩,⟨(R (R Z1037 u82 82) u83 83),(R (R Z4159 u66 66) u114 114),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z1607,Z2263⟩,⟨⟨Z388,Z3302,Z388,Z388⟩,⟨Z1219,(R (R Z4473 u67 67) u114 114),Z1219,Z1219⟩,(R (R (R Z1782 u66 66) u97 97) u114 114),Z2482⟩,⟨⟨Z613,Z3536,Z613,Z613⟩,Z1405,(R u37 Z1989 37),Z2752⟩,⟨⟨Z791,Z3776,Z791,Z791⟩,Z1523,(R u41 Z2125 41),Z2985⟩⟩,⟨⟨⟨Z259,Z3242,Z259,Z259⟩,⟨Z1135,(R (R Z4218 u66 66) u114 114),Z1135,Z1135⟩,Z1624,Z2366⟩,⟨⟨Z475,Z3336,Z475,Z475⟩,Z1241,(R (R (R Z1836 u67 67) u97 97) u115 115),(R u49 Z2531 49)⟩,⟨⟨Z695,Z3577,Z695,Z695⟩,Z1423,Z2028,Z2797⟩,⟨⟨Z813,Z3829,Z813,Z813⟩,Z1549,(R u41 Z2171 41),Z3018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3085,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z902,Z3880,Z902,Z902⟩,Z1572,(R u105 Z2212 105)⟩,⟨⟨Z307,Z3268,Z307,Z307⟩,⟨Z1173,(R (R Z4358 u67 67) u114 114),Z1173,Z1173⟩,Z1657,Z2401⟩,⟨⟨Z529,Z3436,Z529,Z529⟩,Z1326,(R u37 Z1925 37),Z2638⟩,⟨⟨Z750,Z3677,Z750,Z750⟩,Z1449,Z2063,Z2862⟩⟩,⟨⟨⟨Z113,(R (R (R Z3152 u109 109) u117 117) u121 121),Z113,Z113⟩,⟨Z1008,(R (R Z4072 u66 66) u114 114),Z1008,Z1008⟩,Z1589,Z2241⟩,⟨⟨Z353,Z3284,Z353,Z353⟩,⟨Z1207,(R (R Z4443 u67 67) u115 115),Z1207,Z1207⟩,Z1743,Z2451⟩,⟨⟨Z588,Z3509,Z588,Z588⟩,Z1365,(R u101 Z1956 101),(R (R Z2675 u114 114) u115 115)⟩,⟨⟨Z779,Z3721,Z779,Z779⟩,Z1465,(R u41 Z2085 41),Z2946⟩⟩,⟨⟨⟨Z160,Z3207,Z160,Z160⟩,⟨Z1044,(R (R Z4180 u66 66) u114 114),Z1044,Z1044⟩,Z1611,Z2268⟩,⟨⟨Z400,Z3306,Z400,Z400⟩,⟨Z1229,(R (R Z4477 u67 67) u115 115),Z1229,Z1229⟩,Z1791,Z2486⟩,⟨⟨Z617,Z3542,Z617,Z617⟩,(R Z1411 u83 83),(R u37 Z1993 37),Z2775⟩,⟨⟨Z795,Z3783,Z795,Z795⟩,Z1530,(R u105 Z2144 105),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨⟨Z263,Z3248,Z263,Z263⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4222 u66 66) u115 115),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z1635,Z2370⟩,⟨⟨Z479,Z3340,Z479,Z479⟩,Z1245,Z1860,(R u49 Z2577 49)⟩,⟨⟨Z708,Z3615,Z708,Z708⟩,Z1427,Z2037,Z2807⟩,⟨⟨Z817,Z3854,Z817,Z817⟩,Z1553,(R u41 Z2181 41),Z3035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3093,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,Z3886,Z942,Z942⟩,Z1576,Z2229⟩,⟨⟨Z317,Z3272,Z317,Z317⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z4385 u67 67),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z1666,Z2415⟩,⟨⟨Z544,Z3454,Z544,Z544⟩,Z1331,(R u37 Z1929 37),Z2642⟩,⟨⟨Z760,Z3684,Z760,Z760⟩,Z1453,Z2067,Z2866⟩⟩,⟨⟨⟨Z148,Z3180,Z148,Z148⟩,⟨Z1013,(R (R Z4105 u66 66) u114 114),Z1013,Z1013⟩,Z1599,Z2255⟩,⟨⟨Z375,Z3294,Z375,Z375⟩,⟨Z1211,(R (R Z4457 u67 67) u114 114),Z1211,Z1211⟩,Z1747,Z2456⟩,⟨⟨Z596,Z3515,Z596,Z596⟩,Z1374,(R u101 Z1960 101),Z2734⟩,⟨⟨Z783,Z3759,Z783,Z783⟩,Z1508,Z2117,Z2960⟩⟩,⟨⟨⟨Z186,Z3211,Z186,Z186⟩,⟨Z1107,(R (R Z4197 u66 66) u114 114),Z1107,Z1107⟩,Z1615,Z2342⟩,⟨⟨Z404,Z3310,Z404,Z404⟩,⟨Z1233,(R Z5623 u114 114),Z1233,Z1233⟩,Z1801,(R u49 Z2523 49)⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z3564,(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1415,(R u101 Z2006 101),(R (R Z2783 u114 114) u117 117)⟩,⟨⟨Z805,Z3791,Z805,Z805⟩,Z1534,(R u105 Z2148 105),Z3004⟩⟩,⟨⟨⟨Z267,Z3252,Z267,Z267⟩,⟨Z1148,(R (R Z4247 u67 67) u114 114),Z1148,Z1148⟩,Z1641,Z2374⟩,⟨⟨Z504,Z3347,Z504,Z504⟩,Z1252,Z1873,(R u49 Z2587 49)⟩,⟨⟨Z718,Z3619,Z718,Z718⟩,Z1431,Z2041,Z2823⟩,⟨⟨Z821,Z3861,Z821,Z821⟩,Z1557,(R u41 Z2185 41),(R (R Z3049 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z946,(R (R Z3995 u66 66) u115 115),Z946,Z946⟩,Z1580,Z2233⟩,⟨⟨Z334,Z3276,Z334,Z334⟩,⟨(R Z1199 u83 83),(R (R Z4401 u67 67) u115 115),(R Z1199 u83 83),(R Z1199 u83 83)⟩,Z1672,Z2425⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3460,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1349,(R u37 Z1933 37),Z2646⟩,⟨⟨Z766,Z3707,Z766,Z766⟩,Z1457,Z2071,Z2881⟩⟩,⟨⟨⟨Z152,Z3184,Z152,Z152⟩,⟨Z1033,(R (R Z4134 u66 66) u114 114),Z1033,Z1033⟩,Z1603,Z2259⟩,⟨⟨Z379,Z3298,Z379,Z379⟩,⟨Z1215,(R (R (R Z4469 u67 67) u114 114) u115 115),Z1215,Z1215⟩,Z1751,Z2460⟩,⟨⟨Z605,Z3530,Z605,Z605⟩,Z1384,(R u37 Z1979 37),Z2748⟩,⟨⟨Z787,Z3763,Z787,Z787⟩,(R (R Z1518 u85 85) u89 89),(R u41 Z2121 41),Z2964⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3233,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1117,(R (R Z4210 u66 66) u114 114),Z1117,Z1117⟩,Z1619,Z2346⟩,⟨⟨Z471,Z3332,Z471,Z471⟩,Z1237,(R Z1810 u33 33),(R u49 Z2527 49)⟩,⟨⟨Z686,Z3570,Z686,Z686⟩,Z1419,(R u101 Z2016 101),Z2793⟩,⟨⟨Z809,Z3823,Z809,Z809⟩,Z1538,(R u105 Z2152 105),Z3008⟩⟩,⟨⟨⟨Z293,Z3258,Z293,Z293⟩,⟨Z1157,(R (R Z4288 u67 67) u114 114),Z1157,Z1157⟩,Z1646,Z2387⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3393,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1307,Z1886,(R u49 Z2591 49)⟩,⟨⟨Z722,Z3653,Z722,Z722⟩,Z1441,Z2045,(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z894,Z3868,Z894,Z894⟩,Z1561,(R u105 Z2198 105),Z3073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3078,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z3877,Z899,Z899⟩,Z1566,(R u105 Z2209 105)⟩,⟨⟨Z300,Z3265,Z300,Z300⟩,⟨Z1169,(R (R Z4326 u67 67) u115 115),Z1169,Z1169⟩,Z1651,Z2392⟩,⟨⟨Z520,Z3432,Z520,Z520⟩,Z1323,(R u101 Z1908 101),Z2635⟩,⟨⟨Z745,Z3672,Z745,Z745⟩,Z1446,Z2050,Z2851⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3105,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,(R (R Z4036 u66 66) u115 115),Z989,Z989⟩,Z1586,Z2238⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3281,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1204,(R (R Z4433 u67 67) u114 114),Z1204,Z1204⟩,Z1677,(R Z2434 u109 109)⟩,⟨⟨Z571,Z3467,Z571,Z571⟩,(R (R Z1358 u82 82) u89 89),(R u101 Z1953 101),Z2672⟩,⟨⟨Z775,Z3715,Z775,Z775⟩,Z1462,Z2076,Z2890⟩⟩,⟨⟨⟨Z157,Z3201,Z157,Z157⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R Z4160 u66 66) u115 115),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,Z1608,Z2264⟩,⟨⟨Z390,Z3303,Z390,Z390⟩,⟨Z1220,(R (R Z4474 u67 67) u115 115),Z1220,Z1220⟩,Z1784,Z2483⟩,⟨⟨Z614,Z3538,Z614,Z614⟩,(R (R Z1407 u83 83) u89 89),(R u37 Z1990 37),Z2753⟩,⟨⟨Z792,Z3778,Z792,Z792⟩,Z1524,(R u41 Z2126 41),Z2988⟩⟩,⟨⟨⟨Z260,Z3243,Z260,Z260⟩,⟨Z1141,(R (R Z4219 u66 66) u114 114),Z1141,Z1141⟩,Z1625,Z2367⟩,⟨⟨Z476,Z3337,Z476,Z476⟩,Z1242,Z1837,(R u49 Z2532 49)⟩,⟨⟨Z697,Z3578,Z697,Z697⟩,Z1424,Z2030,Z2804⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,Z1550,(R u41 Z2172 41),Z3019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3087,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z903,Z3881,Z903,Z903⟩,Z1573,Z2221⟩,⟨⟨Z308,Z3269,Z308,Z308⟩,⟨Z1182,(R (R Z4359 u67 67) u115 115),Z1182,Z1182⟩,Z1659,Z2402⟩,⟨⟨Z530,Z3437,Z530,Z530⟩,Z1327,(R u37 Z1926 37),Z2639⟩,⟨⟨Z755,Z3679,Z755,Z755⟩,Z1450,Z2064,Z2863⟩⟩,⟨⟨⟨Z141,(R (R (R Z3156 u109 109) u117 117) u121 121),Z141,Z141⟩,⟨Z1010,(R (R Z4073 u66 66) u115 115),Z1010,Z1010⟩,Z1590,Z2242⟩,⟨⟨Z361,Z3291,Z361,Z361⟩,⟨Z1208,(R (R Z4450 u67 67) u114 114),Z1208,Z1208⟩,Z1744,Z2452⟩,⟨⟨Z589,Z3510,Z589,Z589⟩,Z1370,(R u101 Z1957 101),(R (R Z2676 u114 114) u115 115)⟩,⟨⟨Z780,Z3722,Z780,Z780⟩,Z1466,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),Z2957⟩⟩,⟨⟨⟨Z161,Z3208,Z161,Z161⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z4181 u66 66) u115 115),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1612,Z2329⟩,⟨⟨Z401,Z3307,Z401,Z401⟩,⟨Z1230,(R Z4481 u67 67),Z1230,Z1230⟩,Z1792,Z2487⟩,⟨⟨Z618,Z3543,Z618,Z618⟩,(R (R Z1412 u83 83) u89 89),Z2002,Z2776⟩,⟨⟨Z796,Z3784,Z796,Z796⟩,Z1531,(R u105 Z2145 105),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨⟨Z264,Z3249,Z264,Z264⟩,⟨(R Z1145 u85 85),(R (R Z4223 u66 66) u115 115),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z1637,Z2371⟩,⟨⟨Z497,Z3341,Z497,Z497⟩,Z1246,Z1861,(R u49 Z2578 49)⟩,⟨⟨Z712,Z3616,Z712,Z712⟩,Z1428,Z2038,(R Z2808 u53 53)⟩,⟨⟨Z818,Z3858,Z818,Z818⟩,Z1554,(R u41 Z2182 41),Z3044⟩⟩⟩,⟨⟨⟨⟨Z61,Z3096,Z61,Z61⟩,⟨Z943,(R (R (R Z3972 u66 66) u67 67) u114 114),Z943,Z943⟩,Z1577,Z2230⟩,⟨⟨Z318,Z3273,Z318,Z318⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R Z4387 u67 67) u114 114),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z1668,Z2416⟩,⟨⟨Z545,Z3455,Z545,Z545⟩,Z1333,(R u37 Z1930 37),Z2643⟩,⟨⟨Z761,Z3686,Z761,Z761⟩,Z1454,Z2068,Z2871⟩⟩,⟨⟨⟨Z149,Z3181,Z149,Z149⟩,⟨Z1014,(R (R Z4106 u66 66) u115 115),Z1014,Z1014⟩,Z1600,Z2256⟩,⟨⟨Z376,Z3295,Z376,Z376⟩,⟨Z1212,(R (R Z4458 u67 67) u115 115),Z1212,Z1212⟩,Z1748,Z2457⟩,⟨⟨Z597,Z3519,Z597,Z597⟩,Z1379,Z1976,Z2745⟩,⟨⟨Z784,Z3760,Z784,Z784⟩,(R (R Z1513 u85 85) u89 89),(R u41 Z2118 41),Z2961⟩⟩,⟨⟨⟨Z187,Z3217,Z187,Z187⟩,⟨Z1109,(R (R Z4198 u66 66) u115 115),Z1109,Z1109⟩,Z1616,Z2343⟩,⟨⟨Z405,Z3312,Z405,Z405⟩,Z1234,Z1802,(R u49 Z2524 49)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3566,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1416,(R u101 Z2007 101),(R (R Z2785 u114 114) u117 117)⟩,⟨⟨Z806,Z3792,Z806,Z806⟩,Z1535,(R u105 Z2149 105),Z3005⟩⟩,⟨⟨⟨Z287,Z3253,Z287,Z287⟩,⟨Z1149,(R (R Z4248 u67 67) u115 115),Z1149,Z1149⟩,Z1642,Z2375⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3349,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1253,Z1883,(R u49 Z2588 49)⟩,⟨⟨Z719,Z3620,Z719,Z719⟩,Z1432,Z2042,Z2833⟩,⟨⟨Z822,Z3862,Z822,Z822⟩,Z1558,(R u41 Z2186 41),(R (R Z3051 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3101,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z953,(R (R Z4015 u66 66) u114 114),Z953,Z953⟩,Z1581,Z2234⟩,⟨⟨Z335,Z3277,Z335,Z335⟩,⟨(R (R Z1200 u83 83) u85 85),(R (R Z4412 u67 67) u114 114),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z1673,Z2426⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3462,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1352,(R u37 Z1934 37),Z2647⟩,⟨⟨Z769,Z3708,Z769,Z769⟩,Z1458,Z2072,Z2884⟩⟩,⟨⟨⟨Z153,Z3185,Z153,Z153⟩,⟨Z1034,(R (R Z4135 u66 66) u115 115),Z1034,Z1034⟩,Z1604,Z2260⟩,⟨⟨Z380,Z3299,Z380,Z380⟩,⟨Z1216,(R (R Z4470 u67 67) u114 114),Z1216,Z1216⟩,Z1768,Z2461⟩,⟨⟨Z608,Z3531,Z608,Z608⟩,Z1385,(R u37 Z1980 37),Z2749⟩,⟨⟨Z788,Z3764,Z788,Z788⟩,Z1519,(R u41 Z2122 41),Z2965⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3234,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1118,(R (R Z4211 u66 66) u115 115),Z1118,Z1118⟩,Z1620,Z2347⟩,⟨⟨Z472,Z3333,Z472,Z472⟩,Z1238,Z1815,(R u49 Z2528 49)⟩,⟨⟨Z691,Z3572,Z691,Z691⟩,Z1420,(R u101 Z2017 101),Z2794⟩,⟨⟨Z810,Z3826,Z810,Z810⟩,Z1546,(R u105 Z2153 105),Z3009⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3260,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1158,(R (R Z4289 u67 67) u115 115),Z1158,Z1158⟩,Z1647,Z2388⟩,⟨⟨Z512,Z3394,Z512,Z512⟩,Z1312,Z1887,Z2600⟩,⟨⟨Z723,Z3654,Z723,Z723⟩,Z1442,Z2046,(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z895,Z3873,Z895,Z895⟩,Z1562,(R u105 Z2199 105),Z3074⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p71717 ok71717)
