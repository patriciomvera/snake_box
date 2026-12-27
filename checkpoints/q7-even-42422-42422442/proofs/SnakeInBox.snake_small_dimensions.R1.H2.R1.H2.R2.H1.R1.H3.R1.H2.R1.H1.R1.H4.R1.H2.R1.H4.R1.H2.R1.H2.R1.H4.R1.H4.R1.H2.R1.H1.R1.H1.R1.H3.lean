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
private def s38580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 15302492357) (lf 132506789404841)) (node (node (lf 112161729937549) (lf 3473785) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766673) (lf 6375989263) (lf 70926083956785)) (node (lf 119309428007049) (lf 136901614297257) (lf 66526426865689) (lf 140204713140411)) (node (lf 123708011454623) (lf 69823216705567) (lf 1884388) (lf 141303956250849))) (node (node (node (lf 2617368583) (lf 3408201) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486564) (lf 99135754527527676485877768) (lf 68727060930661)) (node (node (lf 113811198828687) (lf 10200743940) (lf 113811198828687) (lf 113811198828687)) (lf 103366442524836) (lf 62127843434569) (lf 68727597867061)) (node (lf 120958896832669) (lf 138001528610987) (lf 53332555767837) (lf 9445872513900345131196)) (node (lf 55528894308389) (lf 105015911243935) (lf 16443613413) (lf 3383707))) (node (node (node (lf 22541666164741) (lf 3424597) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622125) (lf 1679437) (lf 139104127590605)) (node (node (lf 97317584773257) (lf 15435874308) (lf 97317584773257) (lf 97317584773257)) (lf 135252279746726) (lf 132505178595529) (lf 2023543)) (node (lf 999903581619609742) (lf 33538661785629) (lf 69825498701903) (lf 70927023841377)) (node (lf 30239724216359) (lf 96716463925156082222497824) (lf 6912794663) (lf 3490073))) (node (node (node (lf 15944059559941) (lf 3359079) (lf 15944059559941) (lf 15944059559941)) (lf 62126769446953) (lf 14832738501) (lf 69826438094895)) (node (node (lf 17044108140551) (lf 12885426182) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023605) (lf 5973385285) (lf 113643749955258445950812216)) (node (lf 35736342732817) (lf 103915996946589) (lf 106390194929471084095537184) (lf 70926620958785)) (node (lf 126456052383911) (lf 9445602264933595480224) (lf 62129454243881) (lf 3506473)))) (node (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 56629748359175) (lf 136905372803301)) (node (node (lf 25839664226311) (lf 3219847) (lf 25839664226311) (lf 25839664226311)) (lf 132504104607913) (lf 14966989007) (lf 111225898279995991998988336)) (node (lf 118759605084296) (lf 136902151184565) (lf 66526426767385) (lf 2072701)) (node (lf 106113677893777) (lf 69823216607263) (lf 7047258181) (lf 9482770506747171569856))) (node (node (node (lf 4765048839) (lf 3539273) (lf 4765048839) (lf 4765048839)) (lf 91276186993368266130636814) (lf 119311039013001) (lf 68727060930605)) (node (node (lf 113261375897743) (lf 11543085060) (lf 113261375897743) (lf 113261375897743)) (lf 1098981675520925860) (lf 62127843434513) (lf 68727329300565)) (node (lf 1302559) (lf 1548349) (lf 68725718556749) (lf 70927023792191)) (node (lf 55528357404677) (lf 140200551833759) (lf 16443547813) (lf 3522823))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (lf 26941189333009) (lf 5436448781) (lf 1135039063399366860)) (node (node (lf 7674638256168252850312) (lf 17046683652) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737953558581) (lf 132505178595473) (lf 69826975162423)) (node (lf 18144022470673) (lf 106115557187757) (lf 140202833862863) (lf 70927023808577)) (node (lf 56628540153895) (lf 96718788228421268019740704) (lf 15638257863) (lf 3473693))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783085) (lf 14832738445) (lf 140203907735759)) (node (node (lf 1252030385236410391) (lf 688134) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 35737953443865) (lf 7852499029) (lf 136905775554777)) (node (lf 53328528744465) (lf 9298010295745849426076) (lf 141302345490649) (lf 141304358969585)) (node (lf 89462576903014139050622984) (lf 46734412161093) (lf 66528037642341) (lf 3457325)))) (node (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (lf 12483657899) (lf 13826064583) (lf 136904835899561)) (node (node (lf 43433863553039) (lf 3473789) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 16040714439) (lf 9445818464107210014896)) (node (lf 51131384602653) (lf 106115288604825) (lf 136903761928345) (lf 114852675792889672658288700)) (node (lf 123705863905425) (lf 140200686117051) (lf 7315693605) (lf 3449251))) (node (node (node (lf 22541129293831) (lf 3457357) (lf 22541129293831) (lf 22541129293831)) (lf 131403384971407) (lf 8560226109437932765320) (lf 59930162339885)) (node (node (lf 82209907356971112272592904) (lf 12482723844) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 93696104730989123407855654) (lf 62128917192781) (lf 139104933028069)) (node (lf 86441664234464075638292494) (lf 68723570860085) (lf 139103322218701) (lf 140204578889919)) (node (lf 125905692598437) (lf 9371810785588751548574) (lf 7986815079) (lf 3457297))) (node (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688721) (lf 7315628109) (lf 62129856897103)) (node (node (lf 46731190542357) (lf 1035913683047514118) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558569) (lf 132506252353741) (lf 140204310323383)) (node (lf 35736342749209) (lf 103916399599773) (lf 139653010940110) (lf 70926889590897)) (node (lf 56628003266567) (lf 106115557171377) (lf 16040911015) (lf 3440927))) (node (node (node (lf 42334217674757) (lf 3482023) (lf 42334217674757) (lf 42334217674757)) (lf 97318524493969) (lf 5436465223) (lf 140203773452463)) (node (node (lf 84626873552489231146975240) (lf 16107044870) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288719541) (lf 7852433429) (lf 141303956054201)) (node (lf 88521357631633) (lf 35738356211759) (lf 9445746397716005191888) (lf 141304358904001)) (node (lf 89464347826477860678582280) (lf 46734143692805) (lf 66527500738601) (lf 3440943)))) (node (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (lf 90673421238059478307602444) (lf 99135754527527676485877828) (lf 132506789159081)) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (lf 93091568025198314593337364) (lf 16040714383) (lf 9445818463007429755056)) (node (lf 85837127663781805736280084) (lf 9150449853405433594024) (lf 136354006106264) (lf 139105067180221)) (node (lf 29140078370853) (lf 106115691307167) (lf 15906709733) (lf 3514795))) (node (node (node (lf 40134925950983) (lf 3457359) (lf 40134925950983) (lf 40134925950983)) (lf 8781505959783715618958) (lf 647245) (lf 132507057823917)) (node (node (lf 82209907429036952849055752) (lf 13825064964) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 135802505322663) (lf 53331750363153) (lf 138555110105316)) (node (lf 122608365609119) (lf 68723839311925) (lf 138553499295948) (lf 9445881518900173848766)) (node (lf 125355869667493) (lf 70922862583857) (lf 7449927751) (lf 3375385))) (node (node (node (lf 109961364504713) (lf 3391845) (lf 109961364504713) (lf 109961364504713)) (lf 35737416605713) (lf 14027432133) (lf 62129856700463)) (node (node (lf 29139004465157) (lf 11677319174) (lf 29139004465157) (lf 29139004465157)) (lf 66524279136297) (lf 123709085524113) (lf 139654554501302)) (node (lf 53330676293663) (lf 139101174472885) (lf 1843297) (lf 70926889525313)) (node (lf 127005875314855) (lf 106115288670369) (lf 9076870068535266164902) (lf 3375401))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849681) (lf 6375989319) (lf 1974385)) (node (lf 84628054252200188107210760) (lf 106115288719529) (lf 66526963769429) (lf 9445854497302006923448)) (node (lf 106113677910169) (lf 69823350956079) (lf 9445746396616225063072) (lf 141304224751809)) (node (lf 97318121808009) (lf 55531042021381) (lf 62129453998121) (lf 3391797))))) (node (node (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (lf 8560081976655523119240) (lf 1630279) (lf 136904835915977)) (node (node (lf 112161730035853) (lf 3506553) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607917) (lf 7449731087) (lf 111225898279995991999184976)) (node (lf 101165808427144) (lf 136901614297241) (lf 66526963769417) (lf 17047716091)) (node (lf 88521223381137) (lf 34638307647519) (lf 1876069) (lf 141303956250817))) (node (node (node (lf 4764852231) (lf 3424585) (lf 4764852231) (lf 4764852231)) (lf 8707655931444491223180) (lf 99135754527527676485861384) (lf 62129722662989)) (node (node (lf 95668115996815) (lf 10469212164) (lf 95668115996815) (lf 95668115996815)) (lf 134153036562613) (lf 44535523123217) (lf 66528306045013)) (node (lf 990895282853224588) (lf 104466222637226) (lf 68725987057741) (lf 9445872513900345000124)) (node (lf 55528088969221) (lf 140200551866527) (lf 15906676933) (lf 3424519))) (node (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (lf 26941189365777) (lf 5436448837) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 16107044868) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1107989974287311014) (lf 114912858284177) (lf 69827109511271)) (node (lf 122058542669966) (lf 68723570810925) (lf 53332689936415) (lf 70927023841345)) (node (lf 25841275035655) (lf 96718788228421268288241712) (lf 108203214782563847118569510) (lf 3522841))) (node (node (node (lf 24740152582149) (lf 3457383) (lf 24740152582149) (lf 24740152582149)) (lf 62125695639569) (lf 15906480325) (lf 140203907735783)) (node (node (lf 30238650343447) (lf 13422362630) (lf 30238650343447) (lf 30238650343447)) (lf 31339638497305) (lf 7852466261) (lf 113643491687329514818043960)) (node (lf 53328528777233) (lf 139100905971885) (lf 106390194929471084095471648) (lf 70926084087873)) (node (lf 126456052433063) (lf 9445602264933327044768) (lf 66527500755017) (lf 3522857)))) (node (node (node (node (lf 1409392645) (lf 3522871) (lf 1409392645) (lf 1409392645)) (lf 32438747504683) (lf 56630151012359) (lf 132506789388489)) (node (node (lf 43431850270727) (lf 3391869) (lf 43431850270727) (lf 43431850270727)) (lf 132503030800529) (lf 16040730831) (lf 111225898279995991730552880)) (node (lf 32437673631771) (lf 101716973658265) (lf 136904298930377) (lf 68727732019261)) (node (lf 123705863938193) (lf 106115691405495) (lf 7047258149) (lf 3391749))) (node (node (node (lf 79187223900077411688054791) (lf 3244363) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 91277957880799342247591950) (lf 128107668906121) (lf 62129722466349)) (node (node (lf 1187857) (lf 11677319172) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 53331750395977) (lf 68727329300533)) (node (lf 52229017165847) (lf 35738222026781) (lf 51132995575837) (lf 115457138711704186634747998)) (node (lf 55528894275589) (lf 140200551768223) (lf 15369543845) (lf 3375377))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 6241755205) (lf 1135037413527748780)) (node (node (lf 7674638256168252833928) (lf 9663807494) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772813353) (lf 123709085556937) (lf 140204444672231)) (node (lf 35736342749213) (lf 106115557187741) (lf 123710025097375) (lf 70927023743073)) (node (lf 56627600613383) (lf 96718788228420168508112928) (lf 15638257831) (lf 3490077))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (lf 97318524526737) (lf 15906480269) (lf 140203907735727)) (node (node (lf 1253401) (lf 15033171974) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 6241820693) (lf 136905775325369)) (node (lf 53330676293657) (lf 1564735) (lf 141302345490593) (lf 141304358969569)) (node (lf 89464347826477860678582308) (lf 55530505183301) (lf 62129454227529) (lf 3522861)))) (node (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (lf 12483674283) (lf 15436677319) (lf 128108474212521)) (node (node (lf 25840603750407) (lf 3506557) (lf 25840603750407) (lf 25840603750407)) (lf 1482805) (lf 13893165199) (lf 8892402629997261095088)) (node (lf 51131384569869) (lf 136902151184553) (lf 136354476007624) (lf 114852565098911132447113276)) (node (lf 123708011454617) (lf 106115691372719) (lf 7852564517) (lf 3457285))) (node (node (node (lf 40133315338247) (lf 3490125) (lf 40133315338247) (lf 40133315338247)) (lf 131404458745999) (lf 8560262138234951729288) (lf 68726792233005)) (node (node (lf 82209907429028706310520840) (lf 12885426180) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 93696104703966975552176150) (lf 53331750395921) (lf 139104933028021)) (node (lf 86441664369572614550798358) (lf 68723570860061) (lf 123709890863261) (lf 9445881521099734106334)) (node (lf 125906229469349) (lf 9371806279240076607646) (lf 7047274567) (lf 3490065))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (lf 35737416605737) (lf 6241755149) (lf 62129856897071)) (node (node (lf 29138736029701) (lf 10603446278) (lf 29138736029701) (lf 29138736029701)) (lf 35737953558553) (lf 123709085556881) (lf 139654621749478)) (node (lf 53328528793625) (lf 139100906021021) (lf 123160269275294) (lf 70926889590881)) (node (lf 56628540137479) (lf 141300197728441) (lf 16577781959) (lf 3473695))) (node (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849705) (lf 6376005711) (lf 131407143362735)) (node (node (lf 84628054144109948558278664) (lf 16643981318) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107974313) (lf 102762974726248130400518164) (lf 9445854497302812360920)) (node (lf 106113677910173) (lf 35738356211743) (lf 9445746397716005191840) (lf 141304358772929)) (node (lf 89464347826477860678565896) (lf 55531042086981) (lf 57731139051561) (lf 3457327)))) (node (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (lf 130303739125901) (lf 99135164195684672269221896) (lf 9150666052579047833768)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (lf 93091568025198314593222676) (lf 8781650092566125265038) (lf 2007157)) (node (lf 85837127663781805736230924) (lf 9150418326558640242840) (lf 1810525) (lf 141304224719069)) (node (lf 24741763391493) (lf 140200686117039) (lf 16443580645) (lf 3522821))) (node (node (node (lf 13745036271621) (lf 3490127) (lf 13745036271621) (lf 13745036271621)) (lf 8781505959233624260750) (lf 22146564172) (lf 139104396091597)) (node (node (lf 97316511015049) (lf 688132) (lf 97316511015049) (lf 97316511015049)) (lf 104465954168998) (lf 62127843385361) (lf 138555110105268)) (node (lf 104464343359630) (lf 35738221912093) (lf 123160135041180) (lf 2105473)) (node (lf 125356406538405) (lf 35738222010417) (lf 7449927719) (lf 3408153))) (node (node (node (lf 109962438246537) (lf 3457381) (lf 109962438246537) (lf 109962438246537)) (lf 62126769446957) (lf 14832771277) (lf 69826438291535)) (node (node (lf 46731190509573) (lf 12080021510) (lf 46731190509573) (lf 46731190509573)) (lf 66524279136281) (lf 132505178546321) (lf 2039929)) (node (lf 18143888220177) (lf 106115557073053) (lf 70925010329633) (lf 70926889394241)) (node (lf 127005875364007) (lf 141300197695649) (lf 1908841) (lf 3408169))) (node (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 7449731143) (lf 70926084202545)) (node (lf 84628054252200188107194376) (lf 106115288719513) (lf 53332287332377) (lf 9445854496202495295672)) (node (lf 123705863954585) (lf 69823350956063) (lf 843877) (lf 141304224686305)) (node (lf 101716168319113) (lf 125907840344261) (lf 66527500509225) (lf 3424565))))) (node (node (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (lf 8560118005452542083208) (lf 56630151028807) (lf 136904835915945)) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (lf 132503030833297) (lf 100949364644900102929432590) (lf 111225898279995991999184944)) (node (lf 118757994471560) (lf 106115288703145) (lf 53332287234073) (lf 16913490106)) (node (lf 106113677893785) (lf 69823216672815) (lf 7315726437) (lf 141303956119745))) (node (node (node (lf 2617434119) (lf 3457353) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 119310502125705) (lf 62129722662957)) (node (node (lf 113260302041231) (lf 10603446276) (lf 113260302041231) (lf 113260302041231)) (lf 134152768102564) (lf 62128917192783) (lf 66528306044981)) (node (lf 120958896808076) (lf 137451705696443) (lf 53332555702301) (lf 9445872510601273245884)) (node (lf 29140078338053) (lf 105015642808479) (lf 15906676901) (lf 3457287))) (node (node (node (lf 40134925950981) (lf 3490133) (lf 40134925950981) (lf 40134925950981)) (lf 62125695688749) (lf 6241787981) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 16643981316) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 135252682399910) (lf 132506252353743) (lf 69827109511223)) (node (lf 1318945) (lf 68723570810909) (lf 69825498701855) (lf 70927023808625)) (node (lf 56628003282983) (lf 96718788228421268288241696) (lf 16040927463) (lf 3391773))) (node (node (node (lf 42332338626565) (lf 3506535) (lf 42332338626565) (lf 42332338626565)) (lf 62126769446929) (lf 13758931085) (lf 132507192058063)) (node (node (lf 30238247673863) (lf 13690830854) (lf 30238247673863) (lf 30238247673863)) (lf 66524279119913) (lf 5973385237) (lf 113643749955258445145505848)) (node (lf 53330676293661) (lf 139100905971869) (lf 106390194929471083827036192) (lf 141304359002353)) (node (lf 1384489) (lf 9445602263833815416992) (lf 66527500754985) (lf 3391789)))) (node (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (lf 102816082665643) (lf 1468229558850871302) (lf 132506789388457)) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607889) (lf 14027448463) (lf 111225898279994892218925104)) (node (lf 1286173) (lf 136901614280873) (lf 123709622395033) (lf 70926889492573)) (node (lf 123708011454621) (lf 106115691405487) (lf 7852630117) (lf 3416479))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (lf 91277957943850287122137102) (lf 8560262142083443769540) (lf 68726792429645)) (node (node (lf 26940249612301) (lf 12080021508) (lf 26940249612301) (lf 26940249612301)) (lf 34638307680279) (lf 62127843418185) (lf 68727329169461)) (node (lf 52229017165839) (lf 68723839311931) (lf 68725718556701) (lf 115457138711701987074490430)) (node (lf 10773348927599370608644) (lf 7084410014100092207262) (lf 9003074085041038983332) (lf 3408145))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622097) (lf 7315497029) (lf 1957999)) (node (node (lf 15944596496389) (lf 10200743942) (lf 15944596496389) (lf 15944596496389)) (lf 31339772813337) (lf 132505178579145) (lf 140204444672183)) (node (lf 53328528793629) (lf 139101174472891) (lf 140202833862815) (lf 70927023743041)) (node (lf 30239724199943) (lf 141300197744829) (lf 16577847527) (lf 3522845))) (node (node (node (lf 24740957888517) (lf 3441009) (lf 24740957888517) (lf 24740957888517)) (lf 132503030849709) (lf 8707854109071898083468) (lf 132507191861423)) (node (node (lf 31338296188951) (lf 15301640198) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023577) (lf 7852433477) (lf 141303956283609)) (node (lf 53330676293649) (lf 35738356244535) (lf 141302345474265) (lf 141304358969537)) (node (lf 89464347790445215167578120) (lf 42336097181701) (lf 62129454227497) (lf 3359023)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506497) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416781) (lf 15436726471) (lf 136905372803273)) (node (node (lf 43432789794823) (lf 3539325) (lf 43432789794823) (lf 43432789794823)) (lf 64325524299813) (lf 16040845519) (lf 9445818464107209818288)) (node (lf 85835946946058649289785356) (lf 136902151184537) (lf 123159866572952) (lf 114852675792886373586534460)) (node (lf 123708011454609) (lf 106115691372703) (lf 6778560549) (lf 3482023))) (node (node (node (lf 22541666164743) (lf 3539277) (lf 22541666164743) (lf 22541666164743)) (lf 8781442908838841073806) (lf 8560262142083443769480) (lf 139104396091621)) (node (node (lf 82209907429036952849072140) (lf 13422362628) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 93696104730989123407757334) (lf 62127843418129) (lf 136905641205941)) (node (lf 86441664369572614550765582) (lf 35738221977645) (lf 139103322218653) (lf 9445881521099734106302)) (node (lf 125906229502117) (lf 1581121) (lf 7047274535) (lf 3522833))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (lf 26941055115281) (lf 7315496973) (lf 69826572574799)) (node (node (lf 46730922074117) (lf 11274616838) (lf 46730922074117) (lf 46730922074117)) (lf 66524816023607) (lf 132505178579089) (lf 139654621749430)) (node (lf 35736342749201) (lf 106115557138605) (lf 139653010940062) (lf 70926889590849)) (node (lf 100617059377319) (lf 106115557105825) (lf 16577781927) (lf 3490079))) (node (node (node (lf 95118293082253) (lf 3539313) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 7449747535) (lf 140203773255855)) (node (node (lf 84628054252200188107210772) (lf 16912449542) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974297) (lf 1777753) (lf 9445854497302812360888)) (node (lf 123705863954589) (lf 69823350956087) (lf 9445746397716005126304) (lf 141304224751857)) (node (lf 97318121824393) (lf 46734412128261) (lf 66528037642313) (lf 3506479)))) (node (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (lf 97318390243469) (lf 99135754491495030974873608) (lf 9150666052578913616040)) (node (node (lf 113810124972175) (lf 49156) (lf 113810124972175) (lf 113810124972175)) (lf 134702591025317) (lf 1712209) (lf 68727597867109)) (node (lf 103364831715468) (lf 34638710399003) (lf 53332555767885) (lf 139104664527069)) (node (lf 55528357437477) (lf 140200686117023) (lf 15638241477) (lf 3547567))) (node (node (node (lf 22541129293829) (lf 3539279) (lf 22541129293829) (lf 22541129293829)) (lf 1450033) (lf 1695949) (lf 139104396091565)) (node (node (lf 97317584773263) (lf 15033171972) (lf 97317584773263) (lf 97317584773263)) (lf 1107989974287311014) (lf 62128917192721) (lf 136355885383860)) (node (lf 122056529404046) (lf 68723839311917) (lf 138553297830044) (lf 70927023841401)) (node (lf 125356406571173) (lf 70922862567473) (lf 7986798663) (lf 3424537))) (node (node (node (lf 109962438312073) (lf 3506533) (lf 109962438312073) (lf 109962438312073)) (lf 62125695672337) (lf 15906513101) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 12214255622) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542185) (lf 132506252353681) (lf 113643749955258445950943320)) (node (lf 35736342732825) (lf 139101174472877) (lf 106390194929471084095537232) (lf 70926621089889)) (node (lf 100067236446375) (lf 9445602264933595545776) (lf 66528037642343) (lf 3424553))) (node (node (node (lf 94568470151309) (lf 3424633) (lf 94568470151309) (lf 94568470151309)) (lf 97318390276241) (lf 5302181903) (lf 70926084186161)) (node (lf 119307817394313) (lf 136902151184567) (lf 66526426865737) (lf 2056315)) (node (lf 106113677910161) (lf 34638576148511) (lf 23757373540) (lf 141304224686273)) (node (lf 101716705222793) (lf 13691846853) (lf 136905372803303) (lf 3473717))))) (node (node (node (node (node (lf 2483101701) (lf 3473719) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 43435608825863) (lf 128108608430249)) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (lf 106114751733905) (lf 14027448519) (lf 111225344864161882050265136)) (node (lf 118759605141657) (lf 106115288703129) (lf 66526963769369) (lf 17047707834)) (node (lf 123705863938201) (lf 69823216672799) (lf 7852597349) (lf 141303419248833))) (node (node (node (lf 4764917767) (lf 3490121) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 119310502109321) (lf 68727060930637)) (node (node (lf 113261375783055) (lf 11274616836) (lf 113261375783055) (lf 113261375783055)) (lf 134153036538020) (lf 53331750412305) (lf 66528305913909)) (node (lf 990895282853224588) (lf 137451705688234) (lf 68725987057693) (lf 2089087)) (node (lf 55528894341157) (lf 140200551833775) (lf 16443547845) (lf 3490055))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622121) (lf 7315529805) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 16912449540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1515577) (lf 123709085573265) (lf 66528440279095)) (node (lf 18144022470681) (lf 106115557187765) (lf 69825364353055) (lf 70927023808609)) (node (lf 30239321546759) (lf 96718788228421268288176160) (lf 16577798375) (lf 3440925))) (node (node (node (lf 24740957921293) (lf 3539303) (lf 24740957921293) (lf 24740957921293)) (lf 97318524526761) (lf 15906611405) (lf 132507192058031)) (node (node (lf 30238650327047) (lf 13825064966) (lf 30238650327047) (lf 30238650327047)) (lf 66524279119897) (lf 6241820741) (lf 113643749955257345633878072)) (node (lf 35736342700049) (lf 139100905906333) (lf 106390194929469984315408416) (lf 141304359002305)) (node (lf 31339370061861) (lf 1613893) (lf 57731273269289) (lf 3440941)))) (node (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (lf 11678351531) (lf 127007486189767) (lf 136904835899593)) (node (node (lf 43432789811215) (lf 3441021) (lf 43432789811215) (lf 43432789811215)) (lf 7084346957107568115856) (lf 14966972615) (lf 9445818464107210014928)) (node (lf 51129505521677) (lf 136901614280857) (lf 136904298930329) (lf 114852675792889672658419804)) (node (lf 106113677861009) (lf 106115691405471) (lf 7315693637) (lf 3424517))) (node (node (node (lf 13745036271623) (lf 3440973) (lf 13745036271623) (lf 13745036271623)) (lf 105015105904807) (lf 7969930299079227113608) (lf 68726792429613)) (node (node (lf 82208726765350394861289480) (lf 12214255620) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 93694038668630720082395158) (lf 44535388905489) (lf 64328208916533)) (node (lf 86440483642843358226989070) (lf 33539064504349) (lf 68725718491165) (lf 141304358756543)) (node (lf 99517413531813) (lf 9371810785588751548590) (lf 7449944167) (lf 3440913))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 5167947789) (lf 69826572574823)) (node (node (lf 29139004497941) (lf 10469212166) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136309) (lf 114912724066449) (lf 136905775440055)) (node (lf 18144022437905) (lf 103916399665325) (lf 140202699514015) (lf 70927023611969)) (node (lf 56628540203047) (lf 141300197744825) (lf 16040911047) (lf 3359007))) (node (node (node (lf 42333143932933) (lf 3457393) (lf 42333143932933) (lf 42333143932933)) (lf 106114751783081) (lf 1695823) (lf 140203773452495)) (node (node (lf 31338296188949) (lf 15435874310) (lf 31338296188949) (lf 31338296188949)) (lf 66524279021593) (lf 5704818709) (lf 136905641107641)) (node (lf 88521357631641) (lf 35738356244527) (lf 141302345441441) (lf 141304358904033)) (node (lf 89464347826474012186542088) (lf 55531042054213) (lf 66527500738633) (lf 3408175)))) (node (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (lf 59927477723149) (lf 1646665) (lf 136905372803241)) (node (node (lf 43433863536647) (lf 3359103) (lf 43433863536647) (lf 43433863536647)) (lf 93089501971846011145191444) (lf 14966972559) (lf 9445818464106941382832)) (node (lf 85837127537679366701088780) (lf 136901614182553) (lf 136354476007576) (lf 139105067245805)) (node (lf 1351717) (lf 140200686117047) (lf 107598678076773038304034852) (lf 3490053))) (node (node (node (lf 40133852209159) (lf 3359055) (lf 40133852209159) (lf 40133852209159)) (lf 8781505959783715651726) (lf 8560262142083443753096) (lf 132507057823949)) (node (node (lf 82209907429036952849072136) (lf 13690830852) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 135802102669479) (lf 62128917192777) (lf 139104664461493)) (node (lf 86441664369572064459407374) (lf 35738221977629) (lf 139103053652125) (lf 9445881521099197104318)) (node (lf 98967590600869) (lf 35738356228129) (lf 7986864231) (lf 3162391))) (node (node (node (lf 92369178460297) (lf 3195235) (lf 92369178460297) (lf 92369178460297)) (lf 62125695672361) (lf 100344827939109294114897932) (lf 69826572574767)) (node (node (lf 46732801155093) (lf 11543085062) (lf 46732801155093) (lf 46732801155093)) (lf 31339772715033) (lf 132506252353737) (lf 136356019617974)) (node (lf 53328528793617) (lf 106115557138589) (lf 139652943691934) (lf 70926889525345)) (node (lf 127005338443943) (lf 141300197728433) (lf 15503777959) (lf 3178789))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 5436465167) (lf 1144045712428351662)) (node (node (lf 84628054252196339615170568) (lf 17046683654) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297269) (lf 53332287332425) (lf 9187586568371679461560)) (node (lf 88521357598865) (lf 35738356146207) (lf 9445746397715736690848) (lf 141304224751841)) (node (lf 101716705222821) (lf 55530505150469) (lf 66528037642281) (lf 3522863)))) (node (node (node (node (lf 1543626759) (lf 3375433) (lf 1543626759) (lf 1543626759)) (lf 130304812884133) (lf 99135754527523827993837576) (lf 1941613)) (node (node (lf 113811198713999) (lf 9663807492) (lf 113811198713999) (lf 113811198713999)) (lf 134702859460773) (lf 53331750412361) (lf 68727597867093)) (node (lf 120957017759884) (lf 138001394393259) (lf 68725987057749) (lf 9445872513900345131228)) (node (lf 29139809902597) (lf 105015911309487) (lf 15638241445) (lf 3358983))) (node (node (node (lf 40133315338245) (lf 3391829) (lf 40133315338245) (lf 40133315338245)) (lf 26941189365801) (lf 1687756) (lf 132507057627309)) (node (node (lf 97316510998665) (lf 15301640196) (lf 97316510998665) (lf 97316510998665)) (lf 135252682408119) (lf 123709085573321) (lf 138554908639412)) (node (lf 122058542678175) (lf 68723839311901) (lf 1826911) (lf 70927023841393)) (node (lf 1368103) (lf 35737953509409) (lf 7986798631) (lf 3473689))) (node (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 14027432077) (lf 61029808201775)) (node (node (lf 46732801122309) (lf 12482723846) (lf 46732801122309) (lf 46732801122309)) (lf 35737953542169) (lf 6241853525) (lf 113643749955258445950943288)) (node (lf 53328528777241) (lf 139101174472861) (lf 106389051217826615441096736) (lf 70926621089857)) (node (lf 126455515512999) (lf 9445602264933595545760) (lf 62129454243913) (lf 3457321))) (node (node (node (lf 112160656195725) (lf 3449251) (lf 112160656195725) (lf 112160656195725)) (lf 132503030833321) (lf 7449862223) (lf 70926084153393)) (node (lf 119309428072601) (lf 101717107875993) (lf 48933972287513) (lf 69827377979451)) (node (lf 123705863954577) (lf 34638576082975) (lf 1892581) (lf 141304224555201)) (node (lf 6789194545579406164104) (lf 15302459589) (lf 132506789404873) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p38580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c45814b07802a259c3ed4885910a03e4582c79d0f852c0e35286e29603022c05b4aff880210b257ec355054d2bee0b380f895f301ac04480b295ef289407b47c190a61f02543c4d1150d2bd63a686550d152bce0d081f295e310842c4841a95df00544b387ba95b7115c56d882095db1b74575c97110492ba64ac81f295cf0ca41534a9180562a4440f4ae5813601e40634ae38d16287405b4a41948208b2570c41508592a8e49b87bc91171c5444583ca9283165c55189288ff327643fc488b9282222a56fc45715bb1eb456dc88d10592b6636f872d15af246443c4a9b95361c5256ac68d15a7165c550886a95a3066419a829a935726ac3ee4acf883a2b364d6868a95971fe444687da95930cdc563c373158b046c3e283c495871fcc1164abf84ca2afa560c6c705aa1b7a55fc5dd0ca212a453886de957b28fc36f4abb8bca1b1c0e486df157325cc0f84ab790e21f7a55ac1f1000e07aa3d0c7a110c2170a559c773156315242bb4aaf894a194454949b9888e1a2a44bc9b9112d2ab61b582c495571e1c2bc4aa9879624e40f44aa786e626f2552c1f30b2e2a8e3ed8aa1911a216254fc5310af12a7605a8003016d1ece1b982d507911e663d981f30f321f8254dca4711152a66446888a8f3f1e7c0154a978ed615342bb4989810e04d44c480b6952b25cc36f49bd937a0ad250cc1d306e60ad450c81349527170c34589b910c12a3654681f0952322643cf4a8f83e2170c3ec889910c12a363f087a780561e643d34a8b924602e2544c4cb150f14cc2bc4a858e5a24644064a838986133c21f4a8190061f6253fc4c709a610fa53ec93903e529ee31c869294f3153c24d4a7782fa295a53ac6650c721602539c30d035e0822538c88113ea1a2a537c07914d929a65348a6d851a13540654a6b947e1b9a534c4690af1299e235869894cb1ad437d4a638b7e1b92530c90d0831297e145820694bb03d43c8c7910f79296e3be869894b325542b24a57851a13240644a55886216ac2004a53862e0422528c9610dcd07fe2e581fe85870e4c1614a4f8f1a1884526c8590b2d292e336869694931de43e7c6b10df518763e788991091186e30e857f0c35291e446886a948b1e1c2bb4a4390f2200e44c8802939717fc4e54a418fda1f623eac7990fa920fe3c6883f09e528fe3ce8884947b14d43924a3b832a131c0644a398792258436f4a37882a10c251aca0901e928ce31d89508f971e643e54a3185161a62517c27103aa080a4ccc999078928b637389dd0acd28ae506868c945307540ff4a2781c61b1c07a86e5144b1f0442988829447181c30985809443065450fc287019528763d9885310e5286e2638191142528663e88a1790fe201250ac4c7032a284e04f80c894231e643d94a0f90ea1a2a506c87d10d9282e3f687aa9413266c3dc4a078866121c21b4a058c0a18442c04a038ec21b9a500c611041127fe34589fd93ea204a4fdc09f018927e62b3868d13ef213c4fac87110dd27ce04f8673093527c6301860f0b0127be27c875d0ace13a437347f38f2a1fca3f6c8990fd9226e3ce889a93db1d841bb83c893d71d4434f86e693d30d643b383dc93cf031424c869293cb14844f1c6e709e6278643d888d107d277e2b386e513bb21f442649db91162766446887a93af083411b42a98d660aa24eac75d0d19274e34688758f3a21d24e6c89910f110be4e6842e93a310bc2ce8434939f0d5415449cd886a167420049cb8c1616024e4c4f90eba1a9c37349c7822e246c3dd49a98c7614dc4d449c586ba0f924e1c4f10dcd270636086f2937f159c40a885190a6214243ec87f10f926f61e48997932e200a3e2c9410f8926ee3f689b9913221a24dbc1c701ca26d60f789b381ee240e48187de93630fbc25d85eb135f108c34689ad904626ae43f886c93530d943598724934f15342b949a58c0218342c049a38bfa18242c049a1899a0fec218499f8512081a4cec60706df1004218422986de082c114499b91321f3a4ccc7cf132f226440649958d96180c37c4993866e0f144c8c29b101e263e44687f8931b1164200498b816e12143d58899106d26263e788990f55261e05889230841261605784770171260e0c681269303175c103497f8aca24cc05b497d85d600f40f9497b83e624e41e5497991d225de00088ba92eb1b944b9c7df12e321c4440496f84c223f23f2c88d0fc925b6031896b817225a600a87ad12cf22343c5495d92ba1a8c4b2c00111d1258e0ec820692c324dc43e495f83ae080a4aec6a31175256e012801903dd25663f0895790a6209a4aac79d10a9254e48f80b692a3198c4a7c7650d1d253643887b092971f14446884a9293140c24f8422928f1804333894584e61a4a4a1c7e512832234407493f819a03ea49ec1f312770f2449cc7dd126f21fc4084935816e159c499c7b110e2213a498c79910a224be2b084730acd24b60b282eb079524ae3bd8578925307ac00d81f2924f02dc491841c924b02dc491c823124321fc3d7491f8f5e247643f87dc923722343e249199132225a3f4c7950fd1245e3f4891590e21f22489c7bd10fe2132488c1770151243e211890d909a242e43f88228b8b1a642e2869492130d8c11249078c8e0892482c825120721c43df490180f2089247fc25b11fb1a3423a868491f7093c47cc6590d15) (ReplayFast.packedGroup 6 0x1ebc43f87dd104607cc009842297d700340078be983e625642114be78c421a324ddc9bb04591e9643887a5005526664cc813497cb076c2ec48299052165a3c9c79300292f8e226868c97c3005c05a4bdf88422bac3724bdd8cc616023dec7bd10fe1ebc5dd4bdb8bbe102425b842097b328cc2c04bd78c7628c25eac07b024d2c163c08a8690ab215458280fa97a70ffc2364bd18b4a16025e7c5c70b012f361af8537024d2f2e39d8560979313740634bc781c203e25e2c6b10b592f0e0f8802908412f062878570977f021c05b4bbd83e200845ddc0b7089202ba5dcc02103e11f7e427885510e220643ef87c303e2009407c4bb7816e007c07c4bb5934a1a625d9c2f903aa0aea44ac81911292ec6298863b08d92496013801f124a10822b9c577170615ca5d7c7830d312eb63ed81f2975700340f94ba9830a041a544c18d151105061ce8140974f204c1e44ba5934a2e8e144820097431ad42d6486f90de1a2a5cfc7af10fe208c20d4b9d86ae04825cdc4b90abd2e662f88aa48ff721fc3fd4b978f96224a5cac50f0ae52e4e1ca813e932f0ad44cb83c2965f0c0c5974b9186ea0b241e2452f8c5a14bc034816100662e3e25783eb171b2b7c05c4b8b8f02268c34c49d98c8627625c4c76302da2e1e346845501712446062891101952e163b4866b0d212e0e22d843e9703269413f820896f71dac39c4b798846007420c4a8b951610825b9c41909da1b72518c4d514612d7613988318cce1176348845d0d2d121e453800111a90eee45f82c711660eec24382ed05aa0bac2c088a7116e22bc45083f30d4607645ba8401113e227416086c10ba61b44464874916ba00b402a88b50bde13f4257883096e32bac2114b5d887222e41f98207047a09fc13988a9115618c4035808916f210c45b888b4890f22dc21c848711712cbe36786f895db25640f644878af60b1c44e88c51182199457688a1090e229c16e82d1115a22bc36786f90dea0b0427a85110a1e1acc0ed88b5117a231c455851d09561d6c49a8b73113d121e2bd88c115da228433283f3058e2dfc45782c9115a2d7444f8487047a09fc13988a9115618c4035808916f21a3c32586b30df614442878b2e96f313042628b2f916a22f428e8adc890f19945ae889f0d221a5c30f849d090e130426288b5117a147427b816d16f217543658201119206bc3a788a90ace01ac5974b798dea176435981d7118e22ac3ad893496bb13245adc28b0d2d2bb616382e905a6229c5bf88ae877722cc45f82c7000216041dd88cd05d20bb416988d511e62dfc46e43bb8b02100416383bb05aa0bac00088e511ba235421c81d911ce2dd446582c10d82174c36888f70e922bb44718055098210c2576c6a307f217bc27e84af007e20c65768422877700042c083f9058e2394479843911ce19945bc88cb00ca2dec46a8b7f11ba0eec16488da87772dec46a82c707761bd437d82a50d9613d4288850f035e23dc47188eb11ae12bc28e816d0e9e18c45ad43bb96f62354163869b0d6623d4316852916ba1be408481070d9600b402a814511ee238c3a184af08ae20b4418888d10e21eb444880b907761c525aec4f50a22143c4718b5d11d52dfe3678b7d83b20b025bdc2c705ba0b4446d88dd0d9e1be437a84f50a22143c35988e311d623d45aec4af02da1d6c5ae4b7991ca10e447382c709921a5c347828b050a23540dc864b05ba236c35982a48f2b1c5422b879511212dde2118aa18b2e2a844104b75809e297a5b9c4c90d2e1a3c142864a95bb12bc019845715ba02ca5b8c4af0bde13f40198b71016524d6126808902da00cc49a4b719246108a48ac88d105a115a459c8e1000222ca3d8c7b1067e14b448a811a966f101c59b48bf91da000445f4805856a08b4402887f0fe12dbe0b7810296c324cc05c4807856a170c5b088068c3b056430e8564939b10840048418819f033c08d48618b861b944e68860912f1cb444b868496db241407c4b6b90fe21342b34b6983e225642104b678ec21b925b2c1f1104f1f84429882716c7107c221842096c321c443149718cba1cb2437c86f12e21b924fcc6270a4627e24fbc9f70acd2cd659a8484959b2b3421043c7867a0f1a5afc253067a0f2a5aec5230c5a2d6e597856696b309f453940c384e2030a5abc4cd098210fa5aac9ab03e52d4e32c88fb16a3161434440c38136030a49bc805126e0f024a1c94304312d3e1b881c1048e07a449c83c0969b2a8c07c4b4b83e6240c07d4b498a4a159a5a3c4c909aa10fa5a2c16b07952d0e37285870dc12d062f886a505ca1b9a59fc7151532212a59ecb0d01ed0e0e1c181349677022405b4b3982be149c2b04b37811600cc2428421166b20dc44c881e93b30d7411248598b2e1b9c414c9d910b11e763ce882896670a6c2cb87fd10b721c442d4b3181f602e4490c9210f792c6e58d80fa965f213c596c4570f2b1e544184967802a259c4104b2b90061ee2594c395057d252e4a5811a8c3b187409a4b279096159a592c37107812c8e26284d1087d2c865048134963f03e458ec01702692c6e482842296330d641f24b17814205023fcc7f905352c5655183ca9627065414380c896231b8c4b981ee961f0d6c1f24b0d8536263c3dd4b0b82960cdc1e5478d920a03ea3c5c78d0f160052584caeb0841209643888249607)) (q (ReplayFast.packedGroup 6 0x28e2091c535024534063138751105933fe3bb872499e70cfc6794c93992602e23e6c52d0f9933f650880ae99f7108c57586e699f3140417780fa99ef1ab441b4ce981aa13fc63787bf156e20941f884ff0bce33a40f84c0589a2301267ac3fb187930161448c0499e714b408d4c058c6e3012678c1d301ce0dcc3cd85bd056933be31b827f176933b61f484090bce107a4a9c1f1003e254a675ca11016d24e649c83c299d3170420f4ce789de107a672c79110fa270a671c32906d60f82670c2891769337e2dc868697e300bc0a7808717e203ca66ec0870f3d29961848a6499b7021c03480b099b313fc2d94cd786c2048266ac07104b618ac669c91510d6334634686898b5e1a22667c3110c26306a3f5c7a30fd52e5e5cb811a993f13dc64f4ccd906a223c38a4ccb901e0f02664c19b188a1f6c0f44cc3998607ca663c23d0e762ed2662c76304ca2d82661c9d30fc5330621189ad0d0d32fe28f869f107d1f3634f833f0f9932f60c7830716331df458c4c69920607c23f3cc69106d1e3e3c787e699771e4c3e4811a9973147c34f8b26975f18245d7412d90aa1592095c12d02561e7a3efc2e904c21f7a65bc4f1196b006407a4cb383661adc31a85ac9963136c02980c4995f01ac3158b8c995b25344fa885690bf1ac442f4be197c202e25c0c1b1170132ae0198ca29953159c426879110fa32942d889c2994f06c44ec49c3938603ea652c0fb09e21b82651c3e90b6528b627c8a2c994309840f84c9f8ace24342d9485385ae214a64dc35f193528b627384ed145932761468bae993714dc3924c998bc6213c426882510fa10642de86e4992f1d8427c84eb09e2159c4ee8a02974306cc5d04c95923e07c2649c9230b65324627988830dc5323e0688c7918c51f3641c87cd02352eb63c58bac991b18fc14185c499171894644c1a91075321e0ca87850af124f63a6837b1279321663c80f499071f8c0f54c818306040a63fc6e718fb25cc0f94c7b8c5e20ea63cc83f0f7531de2808c6298eb199c3494c73837a080a5cbcb970e2931c611e85c498df010407d4b1b80860bb458d4c6d899a272c5194c6b860a081a634c8250845319e3d780b698cb07cc2c8868c98c7034407d4c6180be1e2a62fc4d30ae9317618987850df1316e0b3806304b22cc262cc77f09a20a2462bc63b1769315649980b098a7108c5758a0298a31484593c83f164d313e1758a02989b1d543734c4b88a230aa624c121023e0d9c0404c478d861b92622c07103361e2a621c0550865185626b87810c2a1a3a620c1a90c6230aa61fc14f016d30f626b89cb085930ee3318732987314d41b38124986f0a2c4d28c358ef61a62619c5970fd60862618c2c7185f1d7c37345b3884616cc20d4c2d8c32014c21b4c2b8f2e20ea5efc9cb09b610c25c4c06b0c6224525a5c36102392986139866703ae08d2526c11f023a0d9429c48998be221da446c16d04be02e243bc2eb10ed22263c787a8910f0ba4130816b169521fe13081f290ef25f44b98a0290e31e4c41b48678f2203ea432c003000e218e22b883a90bf1dd437d485d8652046a42bc2651711214e0e481f0908f0d5c08e48458812177c5308566908310243638bde903b21dc40e457d911215f23dbc8870f6d206640c88408b2f20642cb4839903220e2417c819105d1e8e40c87a289e7214c279448590a6121222bc85308ad1e5e42987968b8721c42e1483390e220ca3c9c8710f2520d643f88348f3721fc3cd478f90fe1e3a421c88d149920ae44c882a8f3f22643cf45c390c6170a420c8670b8520f643285c28b2f217c2cb483b90ba165a2bec8570af913ce42284f29073211c2794837908613ca41ac84109e5121641d8484906720e4242482f907a1212415c8370909115e41984568f5320bc22b47a3906a115a21dc82b087500ae3d4802a8f371e8c01540158f3600523cbc79700291e3e3c78014933f0a244cf4a1981ce28623efc0350fbd249600c8924926b12e449a49f9896227e255fc75f157d26de01a89b693c314044f04b4f85a22d3a5a9c24f16a527b60ac89ec93cf13244f3492d8ec224b24bec25f12f926762bf899c95a30b745684229848208a2608c27b18212ffe0ca8bfe94530be45144bb189a22ec25d4c30717512e4e0bc8b9296ff0c045bf4b5d8c022d7253bc09d14ed285613a8a149343182c4d04c2986b6047260fc51d0c46216e279859710b6210a4f0c6a705ce307c4f086e6984f14743118c168457276c38a420b841608aa490c92101f52bbe57780fa984b0e6409d4b6196c2159a611c921016d305e2798457182e2102610c6330e29307e35380d709e530764118422983709ec0d8820898331e7421148b991ce000445c4c15982a1a0a523c1a71679289e16d8a26905b115c3468a471059305e43f882e982b21cc4ab842298270d6c03d8224982306bc1aa822497a3146c236499f934a267c3c382090d2e1a642e88bd096d7216c2cb482396d6208a607c9dd0ab907fe0ff8208981b212c2b14c0b838e0b640f84a878f0e2a1a604c39d027d023604680b4980f036408d4c058f0e2ed2601c6270d1930063c1869697ff1e1c26e857497fb1f044394bfb8a6215d25fcc2bf0baa0aea5fbc07701952fd61378bf383ae081a514c26f14512fc649080b097df01a405c4bed8d862a3a3eecbeb0166) (q (ReplayFast.packedGroup 6 0x64c28781069b271db46c94e558eda0e741f180bb0275125e09f813b092e1542729c371039e08b2522cb2314892ae655c86e49ca317bc2114e4f8bc638d2726c7831919392e0e28e498bce07c2723c07b1c8b14dc0924b87929a27d45c348f9849623e270ec28d1c3904ce0998481025d390e21e88b89c830d7c0904e3f8622013c0c781029c7b10242104c478e8a311a71dc1c3049607c271cc5bf03dd38ce3368e329c6f128c02584209c6b012428484209943072c6504bb78f8228445db4e3384ee1e1c190479b8f3604c2718c9a30f021bcc2d0868e9bc70ea46f14b5196a21a2a717c6f50b4236d2716c6550e8a1a2a57ac74d0caa2bd205ac65504ca1d3405a87b510ea2bd65a88af48c3b1d3c1bd861c9c571da4714c66b08b9389e345868d08fe187c5e8855c9c4b10f4261842e9c4714741f989149c4315fc2e3845d1c3f192c3484bcf86422f3c34b4e1d968e1a5270dc2ed185d374e2bb8dd30ae12c7e2b0884d10921e444cd8b1e9c33129c27b85211736213c41288330b5e108270bc75d09e213ac37389dd1ac938560c58075018d384e32d85411055384634f8755107e278c43d8e0f8b621b82706c4b300ca2232705c2790cda08d23cdc79b0fa1382607c84e501e12c7600c8b1c9c0f0de432e822c9c0b059c07884e515f5380e3d088790dc5380620581d1012e1e7a344c1690ec633141328d9708aa213c4fa868919591f7e3b187df1b2d37fe1cd87389bfb13bc07d49f98eae27e24bac97503d537ee27686e68a4b14940348b609bf3198c6f64127830a049a6fbc73b0e4937d60b480fa9be7213c2b34df1895e01ac05c4def84f606bc0ff489b8e5a226c3fb45238966148a6f6c7330e720e443824deb934a0a2459187870cca1a5a0a0c181028137a60ad80670169379e299811e9bcb140c2b249fd93fa0f2a6f1c76f0e7137863a486e09bbf075c2ec4ddd8d4e0b845014ddb8946106c23e80b68e470e443b3834d0e020f7c390872303260614320853a9bb302145dd4da786b2369a3e7c7770f9d375e3088313149133ae67587f492ff023c2a1897e9bab1a9c16786e6811b055c0464dd182d237426e9c18d0a79374602380b694b718d452d49458cda25126e7c5711b9b12543474dcb84fe36d26d2c16d0ec236926e4c74f13a9371e28f8dba93ab15042b2470784d227521c5c38b072e1c1a690c6b71a4137162168dc389221a3a5e2c6091789033e0ad80ce9b8314ac1f487a89b7f1d4434645238a46159a6dec84d0f5e05a46c280b89b7715043a0855c9b731244349412786b6049a6dbc6350efa36d634c848b0d2136ce2a087470ac936c63b983e29b5f14840b18d649b5b1d4435086e69b5713a45014da981c60dcc09a4d878192060c04149d5871a275a397c675074e361a157c803055d16662cc82348ad7076c1d28238827304e42b5872f0aa9166611c838d04210c8634a85990d2d084e11083e10e420c8410945f58bea27526d3c6b70e4930061468c009b3f12c46cf4da58a3a159a6d1c0c50312020a6d0c39d0e71367e3f087e310a221d42b384510d1936763ad82e902d62d7a6cdc54502a615826ccc5490ae9365e0b58566941f283c3f14d95832a2aca6c9c39b07c53646101820905f2078a6c7c20304120c040f14d8d8c6a1dd43474d8b85fe040a161c1db058536261468d529b0f09c411c4d858892114c2b34d83836208926c0c95903dd35fe3bf85350ae935f625086590d0d35ee224844f084535e631e85c4979306545e44d778ebe0bb41e44d75851a35ce3c385c49ae32adc0f7495f84e2257a6b7c7770af11d963b286969adb11c420f4d6b8fc21f8c4288a3f13dd08ee11c823b04d208424b1c2f912c535a63b8866308ba1a5c264843e9acf175c2e482029acb13e43ae85669a07092c6814d6386be0d740414d6187ee01c40d480149abf18b434e88429abb174c3794c65956e27d46324d5b872a04ea547c653038a2a3a6acc5ed04ae355e0ce89289aab13541468637175d354e31d877d0b8935461cd86710471353e48280f29a9b1efc0794d4b85ce291a555c1c903dd135e26b8aaa828315340a049a78ee6269a5dcc03110e621b4508891d177202ca6a4c51b023d351e3c880f2939f06d44e74d4584862d826a1c289134a11726a0c5cf0d1d34fe50286cb0df134f63c189a30df217343484d3b8be6108a56fcadf016134e61ad89829a6f1b9469aca0d137134ce131803d034617b43cc4237873608da5dec0310f6a1f8c5de4d3194222f82697c7af123a34b60f8858b03d134ae0f785930dc508de33582369a5309540f94d27860a06bc4e74cfd99fa1f82692c6470e492f764d18b8b08ba18dc5ee4a5f934a297a691c329079534164d18d049a430d943924d1f8e4a1c7c1a6870696ab2d543454d1d89a22aaa68dc5790ae206042ab47998f3202e25eac35b17a93466486855c8def1b3c37b49ff93fe0f2a68bc63f128d34561ce854d0e6e0f7c1a5835f0e09344e322827b0362304a069c0d305ce03ea688c205040e09ec0de490f921e157a687c6a713c5343634f89e294030c4c500478d8f1a3362685c5291a0134263c382830c72341e4e584d70d3115ce0a28572922f245c08d4d058f021bea1d6c7330e721c041d64d038bc2071432981f1135626e64dc868497930a345e44b15962a03ea51cc6c306f6) (ReplayFast.packedGroup 6 0x30b602a8cce89b7136c6164f21872e3c82761c17f1d853e9621e88e49f4715ec20f8d3b08e2103267dc5ef07de1a8c67d4fa189fa1b9c5758b789f3f00dc71e4f9d89f21d4c6664f9b880a07245b44f998d7e1bd27cbc6f90de60c2435f4f95870a0ad25f2c6cf17c93e4e17482471a591d9633487649c1f383c3734767872e1d9c13d83dc9b9726946e54f918b0a16345014c7998f203ea5cbc4e509c62e5a7c7c60d1e553e360af893e9f1717c435186e29f13141c16d8f7e9f0f13e45b34f85851236da672c56719ca21327c1c7530a45253e31a894e9f031da469f4f7f8e8e1b143704da589f236927bec50d0ae136962598da49ef7186426d8f2a9ef3075c13382029eef035c1738c849eeb10e445c400f807e12a432885df080a1a2c5678873001e28444c24f738bd61072783c7b510ea1ebc48585df1e0d3dc60b6856297231d745c84a3d8c861ddc51e4c138506304a7b7c19f04be25aa5b8c3ed0a0617ec5b84f179e2e1efa7b6c7f504593dae0b7813c9ed305142ba4b998d4a2e627accf590f7d3d9e17180fa96e32dc477f4b9185ce05a45c84ad78dca2b5c3954f658cd21dc41904bc18f022f027b1c93315393d861e58813102225343fd829b000a002c4c24f59956e25f25c8c03b1eb12a165c886c906ea2a12096c50502593d7e3c98f5d8ffa0a6a7adc485107937e63b88df8981b1e2c6064f598a0e034c51286e0982718fc60943d79eae1a3c34983d708d3047423481209eaf11ac233811e9eab17c435286970d261cec30f882916813a0e1888e829ea719943338663014e154409e4f4d8a263d327a8c35b00f604727a7c9cb0f0e064c286857908c2119c6a08e729a9335243d44f4d820a041c188805a9b730c4402a82090b4a36e452a4f4b897e1e1428586fb0aee169c247842c9e930c5428881069e8f0b747a2c1e90b6a07ca7a1c57f0c722e040d8827f128a3d0617f81e304053ca60d28f289e7f18e479ec26d0d253cee31c894496ab067c16e803d0bc22d5279cc06304b2261279bca2300aa3ad279ac63d1b693cce030808f0f161eb40584f31820a041c18b805a9e5f0b742f9825f0f313bae2bf8eea9e5b18d43ba86989acf15fc541805305163cac31f8463037a359c7374f2b85161a4a794c33504313c9e53f87811ddd3c961b5822c9cd7062c7354d6f8a6235ba791c3151db93a664f88a83087a0a1c18980531d3231ac5fa846502fa02a40624f218d9a3a9278fc28702fa0e547518496869307641a44d5d9e321afc6ae4f1d9102209420f4db1832a0bec78d8ed5057e077c36982751b613c6e1c9839703be1b4c1604f1993e2142c2164f17904a16ca4a1c94307953c5633483209e2715bc28b4f11940a0c5c1044f0f850a29d253dc28514f53a9e0c48ea69e1b013c7604f0b851619943c0869698c3065c6304f099932159a783c41d0b721a2a782c2851c293c0e4ac841c9e03194413087630d153be62f38405008a127c3b08503139a20944ab88810fc23be277fc5fb0dc53bf64c780d89df71efc3e18ab7147e3be63728e398b6238e206cc33701b20a6a77bcd6d084504b6021849f02593bd648989d49de71dbc5da4ef1880a177c25089cc9ddf18dc1458bb49ddb2a0c7374eeb87f62b82774c39305893b9e37982fd0db1109655985490cea109424d4ee593e2142c57f4ee38d9e3a925d9cb570d310e361c98bb2852f0a5c2c9829886930be415d4323869208341c683228e031c0419241198a7e050a08ac11508a60462770c5a308593b7e19c87590795263621a898d08653b76288805102113afe1d48ebe9cbf397c1e04edb849a08b276cc5490db13b5e32f87a09d030144740472d8e8e15043964ed585f60aea769c2491da3012c0f84ecf8a1e15da766c093039a1e7a765c1c705a20ad21d3c3a71d7d3b2602a851114a53b1e3c08b5c8e5f07543974ec595d61b8a761c09d0a9604f2760c50f14a53afe3668303057d3af63b486f89d771cec6da4ca18bc23282536c7870a2d299e3c3828d14ce29b275cc79f0f71356e0be8d5a9d6f14d46244e999c7e0a1c0298a23086e145c1898e989b2313640298a23050e3ad421e8d909d6b39fc21f4c3f810e30fa6c8c4bf00a6285451d849314aa3642635c57f00a6032c23280790862359c2eb8c6b03793ace299807b023d3ac628681069d5f153409f4ead82d2157a57fc57f087a103c57f4eab8212040c0c985129d530b1c152495b956e256a53ac69714ea36d2753c07518513a9617e82be9d470c4c3b683e29d43153c0a14e9f82ee3a7602881029d371d743734e998a2a014c4c08e6e9d2f06245e64e9585460a941b181b89d27014c4d04e6782ee399a748c17702793a3e0d982a686df15fc207836e9d1b12fc248842c9d1727c42c08781164634142d385a1187a370c5704e898a1e1f3a743c0550a1a0422742c1b305493a0e02a81029d0314340c881049cff16041fd8a369cc7076c7314e7d836639ee35a82a49cf320441e04e7790e61a2a62bc28b18ad39d611e83209ce7143461e481985f22df2015c819005539c60be809b184939be5118e6d80a610c2735c5331cd301dc08f4e67874a04ea732c02f15f5398e1d386d10589398633189a50bb1397e4098ab71a5931f65a081a118f925d61728257033225d272ec193020d396e0da85ac9cb331542af4e57862a)))) (q (q (ReplayFast.packedGroup 6 0x66c02085e503e61f843e08fd398de05747e8c1671f0b233c77cce6b1195248649087cd113935b6317884297af17bc6b68e5094a310142f1841e8f9b035428088bf134a0fe40d487cd1196018c01d816715dd1f3606a85011cd6233c036815d0f9a23d43bd8bd69243140445c857f113a035420a8a51119609644904a5181aa14042688e6b1dde3a4c467877b11c601b40ae88f507e21f32496ca5107852486031803b02ce24844c24877858e10fc7c288e911e60b1c77c88bf11d622741fc81a90d4613e43b08bd911aa094c2f88877189e232c440887d16d62044317892d079623d446781451f9b14dc7344bd989f21a8c1fc82c706160bfc46d88dd01be0a6c3ff880109e628fc28f8a031efe23d42f788f711c613345ec4ef9917215fc7e688eb11de235444e819b1df2238c26689cb1cfe04047754fcd8afe0b1c18588eb11de236c44e84f90ec23f2a498c8830a4205944984f8591d223344798f8512f722744bd88d504a63f324bdc57f11d6121c477876112f53e1644e8fcf1f0a3f3645f8fcd11d53e1606a82590482160445f88eb119623641fc86a309aa251c30f863b1f0a23d27e7c0d50a0222e42bf88eb082a23bc7368b1b11963a4c4714fcd83521d8427c80d502d60f2c40a88110f8221f407d8f910006250a7e5c0df034a1a9c3fc8e0e92f7094c0cd85e512f52c6e0b580d507e2127c2f18b1a9cdb129c62d4b4d87f63c6259ccb4d079525ee0b5804112f5252e30c8e6c8a4f01b429380cd12962ce27a2c19b04a636740208f4510252b2e5658f469f9324145784fc78946316a7e2c041019a2eb27a2cab71e892f664d28bd88d5718b435588429f87177c022826103920b4420e89591569394627e83ef1ca13f0617380d716613efe4d18c9c95d3013417183ef034217cc5748fbd809a34ea088c0d10d5e068417181f30fc21f6c3e084f3131e03ec088829a97cf1d5c5f34b0d961a03ea7ddc35d120d3ee651689e29ebf012c69d492b8a6224aa6e7c73b079535be3b586cd06021be2443c4fb110d315628f871493531dd44d44b9784f238aa54bcc550ac9239e27a81068f6313d47618107087e0c3c73588db119e0cdc3848d6f11e91c2647484e509c6137c27084f5113a1c244658fb314fe06444798105020e3c3401682c7061e0c0c46a88db11ba067c06c87fd10021fec3c988951022017c036806f11ae23943d8814b11a6239c38a861f152e23dc1ba83c3047a09845c588f091cf1cec3a185770a9a23da3d8ca7f169e236413580c70136234c1b983c50eb21d0c4788bdd11ed1c2608688e909ca138427a889d0e1201840b08cf30f9225347af88d5007a1ec412f879311ce02e40cd81a3087a3e9424e8447095e12d446b88bf0a7a2e5c47188f10c721cec4e58dce9ebf227403088e909ca058467987c70ff6138c27a8f5f005a001c08482c70616036446d4f5f913a018447484e502c233cc3e4894d1ebe239c7d28fb90172111c2578b9711c61d5476488f29f73058444e806111d208f41328259049a23c446b88d9164626944a28a750c3e1cec5cb4f5f91d2227421c846f1e72261447288d7047a099412688f111b2134431f894717163cdc47984fd11c51ec627a8fb9113a018447484e5007a3d7c459825f02c21ec44c24f5f91d2139427184e109ea22740c98107058e0c1c46d819f1ebd3ee619f834511c2236c72ec3071cb93ede44e803d094e05140c2816f1166234c3ad825f011e150c05b89331ee13ed635a8fb09f6723a428084fd119a3a0447147958c4e1d643ca4fb1836a0a9a7d6c1671f5a232a7d7c0d50082017c21e807b11ce235c79c819b0f5a1ebc3c5879109c231ba7d6c15d02d6054446788eb11a601dc4728ec31ee93eae06a8c6f0f76246c020833b0336046c2738aee9f530b1c17482ed05be0b4c46a88f311b623745bf81af1cf616027d3c76304ca15947d1c481016d2c961208b249c4f12947134f5583423d526b3c6191acd38662028e18963f038458f4f9d8be63e8a7cdc5e71f353dbe01e8f6e96e301145b84f438c1a3d0a635c60718d53cbe0d08f2e96ab09945aa4689897a1a223efc16b0fbd32962808ca49637142458d4a398e9228e24e1c50113852f763c08bdc9083178c42047dd807e1f72629c50318a53e1628f8f9c98fb0b9463e4b978a5a2e5a7bbc6a71eed2e660d08b989df30bac77c4425897e109277dc5e51df52e1e25a8b86816b12a405a4e5582fa395270bc4f91c2d25d62fb8974976f00bc5db452582c614926dec4b31b7925fe253897e9ad30a346b44a8f8bc22a3a632c5ed18c933c650b8cf0998b05b46624cb98ea632e2657c25d195d33a60268ce898b700ec62d4c4180e231025f5c04517d52196004886490af12c442b4cfb89fa33ea7a5c60f1e953c2e26e8f0a86df10f41b74f01894a3c0230ec5450c3939fe21e8e7e9c5f18247174bf181c22fc268ac1751a2932b625e8cac99db00e46764b3789462cda55dc2d9157526de16b89b68ecf0be43b34ecd81ce3b3261fc02f187d2c0e1728b029c4317347104c478bba311a6f1c54d1bc5383601e8e0c8beb12dc2fa4cbf89f232fa796c60d1f093a5e3048f2c9c1701dc74b4def813e382a6bfc3051bdd2f1631a8bc4974318445d04d75831a35fa4d3c181134d08de13b8236999f13746ba4ca784f6329a65ec28d1979) (ReplayFast.packedGroup 6 0x23cc35185011e26238c1ff85ef08da146c4f14f1380a6263478980ca84471fa47d5863f058e22e42bf81b10c1a23bc11188cb11d222747f7830d062e236c46680df02ce00ec7f888e3094613fc1f88f179e2e03ea7f8c57f099a0fec57086ef0b593fbe44e88e90446232c2bf88ef058e22e44798fd7119a0c2c17f88db11ba1a9c3638feb11c6101401f84fd0bc60fc4762841e9fd7133479b4fd791e62274474857f11de22e407580d502ce00ec28080fb0f7e1f0c4128a3f1fae3fac4718fed87e229427f5c60d0afe18fc26683fb15c233bc236856d0a2d3f5e30681b10c7e117c2328cef0b5a08c639d869b1c1d088e2bf88ef082a18340d8863f04fe0b1c45c84d500f23a4c7778f2b0446238c474873b113a08c446680d5163623cc793876911d623dc2a0816b025908c602780c50462244258dc4fd07e2010c58d8a5111d6209473587bf18b6233a71ac5e3094638d27d5c8b90872239277cc06102c226126c0cd81083d316e0ae893e8fd31fa446b497b8ec625ea621c65109fe1284202804d159907ae32886c7039207ac3ec87e30f4221d42388c7296ab18940d48b32964b14043af825b0c4a1a8c59288fc968b12944ff4ad38ebe1a8c2f48ad311f925ee0b584fb094a0f2c40a881110a21fec6cb84e9053523fe32883f1094210140228ace90ef12a45aa47e990ee0b1c45c843f11e2096c474889d12f623cc62188bf07f218940d487e91666236c186830f11aa23347f380d500823eac47f8bad119e1d8c0318ef911d52cce1fc80df0d5e2cca3f4c1a90c4a096c16385ed0b0e2354186831711b6233406f829b0ffa1fec3f488110432018c03688cb119e39ac47587631689310e12d82c7117215fc20a88ef18b6310c46a819b1fae2334187830311b6237406f81c903d61f843ed87e312ae263c43a829b1e02138c4758ef111c63fa61fd84cb1e313f5e0cd825b008207cc3f087e3142221d478088eb1f56233c73588cb02ce3ce27d5c19b00da05747e284e11f55310e62d825b058e0c3418b88db119a037c0d28c430afe23bc12d8fdb11c60fc4250804319b239bc41087630f1623ac0368fd69fb70fec4d54e6f8ca213fc2508043080a2b3262dc57f11de096c16385e10bbe2354471830d062e0fec46d88cd01be06944d58c43919612a403181670076316c270896a9357133c737497b91722274474875f12f622fc1fc862503521a8c2f48ad311fd25ee3af88b9087e2274474825b058e15fc20a88ef0bba310c46a819b12f623347ed88cb095226ac4be4fdb8ca2096c7ed88eb094a3c044ff8fe7028a059431488cf1f9a23d27e9c537023d25ee44e88d5033623a4280897b01aa010477d8fd298873fa427a850109fa233447183fb0c26310a7f4c57f11de17741638fcb11b60bcc46e86c70dca220441289f51de231cc471849d09520fec73788ca9fcf066c436886b123a1f940f98003043126ae4d58c729fcb27d4639c6510bba1a2a592ca0d1c3521de46b82c7117221dc21f8c73062e0c3c1818b249fc73e6c6e7c7e109c2255c20e4b2591d2227446a88db11ba06dc59288cb00c600f46e787ad1e7205140b6816111d6233c2878b049b9f037c0cd898f0f1613b45684b259346037c0cd825309aa2c940a28dcf117e16041fc86af15a21ff455b8fe103d21e4c0e0806d11b2233c13c86671eae1a4a7f0c02d008a041428888e29b9f037c0cd82530afe18dc4778cbb1e8e1f843ed898f15a21a6c27685ad0f2e1184232806d172f047c4674b259346037c0cd82531b9e22fc3578ad10ff620441e08b2506ea23645cb88f69b9f13542bf863711de32ec5a78f4711b22adc13c88131b9e1a6265dc02d008a39fc47149bf8eb6147c4df83ca91a30354020819b04a631bc3df8ab703e607a42da88d100da3eaa639c43f10ee0b1c45c88e9119a227406a89a31fc223ac2688c7311960964031803b02ce26143d687af0f2203ec27a84ff09c2238c3c58eeb035222fa639c781113a03541638e6b119e01b40ae8c7311aa066c0208fab09c2137c65d4c73934631cc51884f509fe118c26d88e29fc3268c44e80d5058e05ac27d8e6d1196135463988d504a6066c0208c6f0f7e1e4455b881103e607a46ce83cb0b6a23d43a788ef1fbf28cc47b4c7389aa268c44e80d5058e0c3414588db034a31cc58686af0d5a23b46b3ce9711e931ce14584d5113a00b402188e31cfe359c2bf85d118e53f560368aee9a83011469d487791e621dc21f82c71faa23a46a0889d11aa094c0cd8fdd0afe22fc1fc86a30be23f6c4658063007a30cc5d6862f01be036c47a88db119e14c41b2818702413f760cd82531172105447785e51fb6232c01e897d0fc2255c5088f39028a05844678533023e119473988e307e213f45284fdb83363a0473588e3119e0fc4022806d01b62eb26a0c8e91faa10fc43b82c706160bfc6a04fd9828a3d826a0c4d1113a236c46e89a501be0694353829b0ffa1ffc40087e9147e3f642bf81bd117e0fe47ed88cb04b2018c79487970c3e18bc016803f11ea238c3bd850d1a8226327edc4d1009e06441458203019617442358f2a9fb323bc79b86c711c613f42f186e29fab10fc43b82c711d223344908fd5113a235406a825300823e160cd88bf07f217c45d6806300da3e127ebce6b119d3f56280857f113a035446a88ef04a6)) (q (ReplayFast.packedGroup 6 0x1fec46688db01aa1abc14d47dd8e7618fc12f84a70eb61d3c47a88f70cc628cc3488b5704da238c46c85f309ee02443ee480f834600f412f83cb10262044407894d156e1fec54c8ef9130a07cc467805f001616142c3829b11b626a41b088f5024a146c38a49ff858e1fa47d5822311722354474859d0ffe23cc44e88cb007a097c2bf8645082a23bc4ff873b170a23c425485e10eb21d8c47a88eb0a621ac4392836706c6233c5ec88da970b15fc4778645113a2354465803d04be0b1c4d18efd119a0c3c18188db11ba067c5a78f4711b22adc1368813170a0f041ba88f693ff15fc477889d11aa232c01e825f058e27fc1e588f110263bf44a68ab7119a2614187800d1e8e236a3ffc89d11aa232c01e825f1172402c47681a30be225f43ff87e10ec21d5450888eb11ea3be44c288cf00be30e2805c89d11aa232c01e825f117215fc20a88ef0bca1ffc3b0875f0eaa23ac47888f51dfa23348068bb118720fec46788e300c2402a806c05f08ca39cc471900b880a128c27e8a8a9dfb15fc477889d11aa03ac6748057156b2684471459d9f5622e43f4822311aa227447482c700f22ad42ce88ed0b02068c80588f104c217b44bd873b0ec61d643a688eb11ea23dc73584d30c8e14c436588cf08da0ffc4f88e810a16233437980410d361acc0f988db1dfa1f6a4bdc5ed04c2068c16383cb12f6204c46d8ab7061e07cc02088cca01701e445c863f050a13544d18b8b0d26171447586670e761dd446c88f5048e147c1e5881510a224bc27d84f7119a238c02889108b3b2ad43f48fab00f222e411188d5113a23a4163857f0c8a105447786f111e209842f089ff0e761d8c3ac88eb11ea134c29886b10e4a11b41b183e70b3a0fec46d8cbb11c6067c25084051e063d1a4ffc57f11de1784328826111fe27fc471849d094a0fec78c88ea8de315fc477864511720a1426a89a31d2e2e2c34c8cbb11ea23ac39d86f10a3e3bac47183f1093e327a55ac7e91f5601e445c822311aa227447482c711e6400447882610ebe17dc1e5881310222adc4fa887d156a402c477857f11da1a8c7ff86e71f6623aa805c5f70ebe3c042df88eb1f661b92800c8f300f2227447482c7117218fc14284d5200223b42c083f90d4617c42e2873b1ffe40264758fb31cd61dec37388cf11ea21ec803c0db200b14b441f4fff89f21b9c44187c110a224bc28d84eb0a4231bc4678fff1199400626a88f32002400e39d87610eaa1a6447588f50b3a2ec2800c8f30afe23bc2f284d5113a23a416388b9200223ac7d9856d11c6101402283f11636107c4668825032222040658e0f02021a7c49588f48adb15fc4e583fb1a0e2b842b6846ca00315fc47788f311d20b1c45c855909f23fec4668ffd11062144497851b0a42233c7ffc183023d3ff627c82c71f0e383c36386a711ba0bd446d4ffb8afe23bc26a88f3113a23a445c80eb1636145c47189cb1dd53fe605b81f308fa165420e4fd9919a05744674f6191d605ac4664bd980c2067c3cc497b833e09841e5881310222adc4fa87fb03e625bc002858d05351ffe01e825f0796204c4a68ab7130a00344be42239f561fa416388b9044623c45ec88ed11d222743ff88cd062e0c2c17f88f311b62374351875f0bd2037c0d5829b100228fc6ea84f509f213f447588e31f660154465810504ca3f623ffc3f9058e03543ff88cb095209940b3803b162a23cc18688db03561abc7b0897b12d61d646d4c8eb00be018447a8c39119d2c563af850116291ffe06a83f9058e01e413e8f7911e60c3418088db11ba06ac357829b0ffa1ffc3fd88250faa20446d488e3094213fc0218ff78bd6108a6d4c053099e032c0628145010a3fdc39d87630eb223ac47a850b02fe14c42b888d30a7e36a27fbc3cb078a093c1b988d91fe7026c4694f7981aa15ec47786a30ebe14042f48e1b110621ec43e87c1131e20447bc88e30942010c67d4f7984fa01e43038053099e032c0a280fb0796001c127829b11b2236c0d78f7897b3088c4788fab0fd20b1c45c857f082a23bc474889d17b2233418b830b05fe23cc46d88dd0ebe177406f86a70d8e2b0455f888110f6232c412898f1fb60a6c4718013000e1284202841c97b315fc47786510362191416389cd119612a4132816700762f64479830d0c22236c7f9873b0ec61d6447588f50d6214c439285ad06ce0fec46788e300c2177c20284ff15153fce132857f11de003c1e588e310260fec4a685ad130a1a6c0068f60939b03542bf88ef1fb6238c25085df080a13fc02189cd104a1efc07d8c5b02d6233c73588ea9e27165414d4bd98ebe17744ff42239f561fa4163827f0c7e088c476857b11de23a444e8f13119a0c5c18582ff11e6236c46e86a301be06ac5ec829b11d620043fd84d1147e20444a385c511b21cec3b7837111ee0f0c362824d16863ecc4654f13913a23a4476857b11de18fc13f82c701aa3c4c465816700763fd4479830d11b61abc0d5829b161a1fec27d881111d613447f94ff582ce15ec477850101f61efc3c8882510223fcc24e8b571ca2238a7f9c9470b8a236439d824d07953c4e474889d01aa23b41fc857b11de180431f827f058e135403c8a311e56173c789830d17161dd446d88eb11ea1abc0d584fb0a3e3fc614d883910013c4e39d88e9113a035407588ed07f2) (q (ReplayFast.packedGroup 6 0x3abc47b4fb78c6e1e1c1468d069f5f179436387bf0f862adc51f85370dc6065c34d869f054e0d6447a420b8afe23bc45c8415134223c432883fb0bca072436380410a02035456980f7028a038c4698f61119e057c0ad88eb1196132c7388a3711b2167c2cd824b054e214c547834706aa1f6423e88df11ae1fb41054f6186ae11a27aec7c301ed149e0af85269a5306646944f5985123bf65ab8d5296132c243714eb38d8e2372722c0fb0a0e23aa6c1c5f70f7e1f0c55b8b6b147e07cc33e86e6960f203c29b84ed160d252610a81f2901f1b1c2f2853712e61b8a29bc1c90bca07ba156c6b9054d088e45c8223087e0ab44bc8329113a2f4c46d830b061e2354479853711ae360c47a8cff11da0fe40d18e47119e036c40788cb007a3aca407c8b9044610fc156897917a6236c18588d5061e23cc194889d0a6e235c6c188f519fe23b42f886a30c8e0b1c03c880f200223c43af8fff129223aa6c1c329067e233c03d8125023a146c299818311d63edc465453786520cec19e82531c8a233c47a88cb0a6e00f4090814502de061c46988eb0ec213e44bf4cff8d6e3ec22cec4f9164d0ab621f822317a6236c2ce843f04460ca416388b9055a360c67f88d71dfa233c03d8125023a146c2998537028a23d447488bf0d52233444e88eb07f2035425384fb0eb62c9a77ec8e9117e233446a889d07f2068c01d80d11d67097c4b44d838156015c194857f19fe235c32281b51f621adc2cd88f5067e233c03d8125044a047422d823d028a3ad447488cd11aa22744778ce911c533fe194833b067a233c47a8537024a04840a288e9119a23547d7889c97a70ca419b8339066a0ef646788f51c8e235a156c59d087e088c194830d055a2f4c46b81af054e1ae41de8e47119d0ef6111832917a6235c0d782a70d361674156830d058e22e40b088e9117e2334479889d0076140463b8bd900c21efc3e1858b129a28fc4c283bd0dcd2f4e2ce82ad061a10fc1118329058e0cec19e88cf11ea14dc092812100be051447488bf119a23cc44e83f9035200ec28080d515dd0ab618682f3087e088c19482c7117215fc0d982a70d361adc47a833d11ae3fbc47888ef11ba0ab447949078be2313a2cec43f04460ca416388b911d22334465889d1c8a235c03c859d117e1bc446a80410346241c4678337067e2f4c0ae88db11ea23ac5ec86470a6223cc3598cfe920f22741fc80d51cd6049408e88eb0a3614dc0a284fb11ea1aa463c46f19c8a235c03c832904fa1bc44678337067e236c47a81af120d1bc6194812508ce14dc11288f5035e0ce446d459d887e088c72288d700f2227419482c7117215fc47786451b0623542ce86f111e209846328ce911d6238c73584d307f6233c236833f0a6223d2378c223087e391446b83291b06167446a889d0de240026c1c07904fa360a722c32906760cf44678e4511e9360e3228d829c8b01dc7224123830e048a6d5c1a302ce2b4c2f88f5892d301844b48ef89b53059c06a84a709f62e143df8c6e9a6717c44ff4c658bc203540b584fb1e022ff46374bd987f2035428086a315de044c6474bd383460fe40ae804101aa13ec7c685210f7e1f0c63c8ab712aa161c49783bd03e52afe4a689551f4d0ab63638abe85331efc3fe881301e203ec1e082ad09c60a625d5c63f04fe185c26887810d312e1601e825f129a2adc5c2888d0b6a2eaa5c2c03d04be253455b888d001a07a25a7c4a30096253455b88251ff12d162688cee967f134c31f82850f021712569c0d50a0231ba4ffc4f90ec2255451f8dab125d25ee250804519f51fa627b849f1a751ec63b18b44875f38e477f4351894a147c27d826d967e159a111c7e91f5609b40a28223119605b40b088eb1d66233a111c26d028a3eac45c87e90446235444e88e9058e1674476858103460fe440788f306a223c413085ed075e23ac73584d3119e036c0a5815d11a623343d88e811fc2238c5d684a117d50ebe13081a3028a0b1c3b184a502d623341878fe111b6319406f86af1eb90d4603c8145076a18fc14284d5134617140638b8b0d261da447586670aa205ac0b280a9027e23344678303023a0d441d7480f913a23a447683f90346160403c81450be2203c478826115a6187c31088f51fa6233c0b2815d11d623344a4c4d30a623a045e9480f8d460fe403c81450c7e0a1426a85c501961cec804802d02d6233402888e30fff127c67d459d80f2227446a88b90afe23bc2ce88f30fba23c413085e10ffe238c250840507e223fc7e187590ec6237447a88eb060630e47ec47ff8afe10544f884cf07f62b8478c85111ec11f76322857f00f2051414284d51346031c5c58a7b0d3223ac3b481591fe619da2cec57f11de227446a88b90bca167447882610ebe23fc47187dd11d639ac7408fd88fbb1d7c2f2816b1e022334436887d1ff916763228079050a135480184d5028a032c016857f11de23542f2889d058e22e42ce88eb1f6615b4471805d07e2294408088251256220447a869f1c1d1676016816b119a01447fe88e311020fc4412894884db3eac45c87e90446235444e88e9058e167446587ff11e627fc476858104da23c4254897b0eb21d8c6d48d3284db068c01e825f058e18fc4d1880f0e761f7447584d117161a3c136866311b223dc1bc8b4f07822374408830305ee) (ReplayFast.packedGroup 6 0x20dc48085211e9a061446749e5807a067c55b87931a52018446b8c13119d240627c8881106e3dfc28f88f718da23d20f5c57f082a25e447988db11ba2ad4477819f0d4e203c27a84f909fa23ac67a88e2822722e47d581110446238418888d5060e0c54163818f03d6240444e88f311b623c4476819f0bda1a944bc83f901be357446789e511d63a047d988e3008a128469d8821131e20fc3c58113053527963ae84f913c924060f5811104463eac470818f062223541838315058e135414681bb113a32ec6a9897911ea22fc47988db035617c46ae88cf068a2ccc30f862f0b8a235c1e98900997716040f5cfab0222088c470831111aa0bec1838315058e15fc20a81eb09a63abc74089790c3623cc46d88dd11de22747d9819f0d4e32ec4074eaf8afe25e444e88f311b623744778ab51f66067c353880e83d715fc20a81111172088c7d588e1031e0c4446a82fb060e0c541639001113a23c44bc88f311b6237447788eb1d6617940cf86a7039219443ae84f903d6380c4078405005a3abc47150018afe22744bc88db11ba23bc475819f156a23cc35384f9101d2ad601680451569044608888cc9fff0654269877f153d25260cd804118de2bbc3df8ab712922daa7fcc9031c1107ee280851f0ea63392088c223087e2384163889d12f207ec47982fd06120c4c46e88db11aa01040cf821511da0fe43578bb300ba238c27f85f31b0205146ae88cf02be04440ad814711d608f446588d309a6032c738807911b208fc46b4d5d88d20ca41ad835f1666235c31788f4976723b41fc858111b623540cf804101aa27c45d984f509f623ac3c284cb1512233c6ae88cb00ae01844c684371fe6173c231861511e13fce2f6826317593576265878513e216040ca8c87153e11846ae4bb38d5e0fe40cf8041176623c42f68d81028a2d547c6c8cf02b6051c08888cb11a6092c73888d896ab11a4194835b16a9360606a8c7915de2c3428d805f0652044c7f94bb38f062d5c64688d717663604465816902b623ac467850b151136060a28b5713e23efc60084631eae173c4678f1902be23aa5d9c0d518f22bbc586851b00be01b41948ff2842b235402088b90afe23bc0e4821511c60fc427f85e7080a360210ac8d50afe23bc0e484150082035445c83fb13e208543f087e30f8221d41e888f1176613d427d8f8d15c12ece46a88ef0bc219444f8804101ee31bc07188d31766232c02b81691cfe3e3626588ea976701042678e711e322364475824b1f1a1294467868b1c162e5e3ab88f487a326846aa8056842b07bc0f485e1047a23c43c18637176507ee44e843f12f2035445c822311c20b1c36d8501042a236c35381fb0b0223b41fc81ab1ff2235418d804117b205141e888e317ae208441f878b0a362e5a1e8c2c700822f640a285f103563ffc465816902b623ac467853308d23d5c5ea832907a20f4c68388d7166618944784fff81aa140435381ab00822f647fe86c1028a17c41fc84cf1ffe233c0a3811111a608f41ca8e71058a23642e585d104963d544784fff8356382c2348ea711ea0ca446b862f16653ff60a285f107f23e2c64888810a361e4c5cbc05f021e2e5a7fcc1ab07f21a9c28080d5058e0be446e83af17b205147d788e317ae20844c7883f0f160a6c02f810f065204744674bd983560fe4353850101aa2c3463c8aef06522f6428d805f1fe704944674faf828a3ddc47885e91f5e232c0b4815b11d6233c299846917aa0ca45aacb5511ad3ebe14384cf18d53dde0a2828916ae31ac465816902b623ac46787871eae341a1d7c5010076010c46588e3050e133c6358145031206540be88cf11d6234c29080e31eed07ee4bc821511b61a9c28086db113a035445c8223087e2384163857f082a23bc0fd88d5063601040cf8fef15a63ebc47183f114a220944ab88810fc20eba7f7c5e50f7e1f0c55b8a3f1fb338e43714faf8afe23bc46a85e5028a3b1402b8ed70dc6383c3608e390d861cec3ed88f7131e0e5c14d82c50652077c13a83e09daf0514440887b156e263c0f7829b038a0ca446c84691ce2233c0a388d29d8b15fc47785e5134223c475781f30fb61f8c4c78a3f053636b4707832911ea1cec3ae864111d6132c2988e7f0b361c92757c23d04c6095c46588d7099e1aee03c80ca83f715fc47788db0d4e140406a82c705f23acc38681fb11c60fc42f18ec514a107ee2bf88ef05f23acc36d82c71fb6232c0fd80fb0f8628fc3718e0f0bba1cec478863705122d5c5da41fb87f6288c2bf814502d2056c47588cf099611a47ab8e7f06be07ec35d85ac8e1b00ec02188cb1fb6238a10ac9790a02227406a8223087e2384163830505e2235446e8041041623b41fc86a3034617c471687bf0f761f0c55b8b6b0f2620fc51f81f30c3e017c10a851b0dce08f446b873b0e1a0d5447a8725053a0892716c0410a02035456980f7028a038c7b088d3119e056c4658e7111b207040f787e109e6043c3cb420b91aa010428080d5117215fc47786c7039217947d78ad301ee05140718f6111a6233c105815b11c6232c1f884051ce2107c46c8ed7103d082e46a8501008215fc4778faf15a605147b088cf02be23ac06a80f701c6234c2f281c90d8e22e410580571ce2236432f8fb711e2092c4298a8f0fb21f8c23e84710fda21d41168e2d06d6))))) (q (q (q (ReplayFast.packedGroup 6 0x236c322851511c6292477883f111ea209428f8cf68c8b2814474889d01aa1c3427d84a507f63f6c4658169201a03ec46b87c30c8a344c0d88955119e16b429086b1172e24ba3c6c8b91f56233447688eb07a223a444e80d509f615fc47788f10a2e23cc63288e30f1a2afc7784c658afe22e47d588ef0bba23a444e80d5082a1c3427d84a507f6288c7ed8ae11196117c0b481fb201a23d465388d687a315fc20a8fab119a23b475788d518ca0b8c17788f30f060f44304851514ca236a632cfab11da22e44668eaf0afe10546328d5507a225e4477889d1cda232a632c8b9119a3abc46a857f022223bc474889d11e613ec02085e518ca272c2cf859b11c60a947f688db104a255c0cf86a711021f847ec4f178b3e166c1524eaf9f5618dc4768111051226947578d550f062ebc26685a98a2a016437d85a914013abe47682891f56269445c8111119a15fc20a889d0e1a3abc47484fb01aa23bc479851705ce26a446d88e3203a3fb41f888f5197e2082757cfab113a23a42bf88ef0c6e22e446688ed18ca35545d788cb099a39b60b4878d11c5319645c8fab119a23a427d889d01aa15fc47788ed11e6145c4d488e30f1a3fb455fc3f102be05a44108cbf156b233c4658e0b11e926a65ab8eea91db22e47d588e10222233455a8abf113a26a447588f111e623b42c0816b094a1d8c47480d509f6221c46a8a0516fe2374169812d1b52238c63288ca910f035402085ed0346221a6d4c03b04ca3c5c07d4c658de2240446c824f13fa2d4a4d4cfab1172233455f889d022223cc476858113520ba416988d516fe23724d4c8eb119a23a427d83f901aa05ac4d18c6511aa01040d18c6f0f7e20943f488e316ae26a46b3c75b0e9e34a67ef88f4935323a406a84fb02d631bc3e18955008224bc69484e90a4223d46c088cf1352236a632c8eb11d213ec06a816b134631945ab894b119600ec2538e6d01f6235c3e1863f04fe25545da873b0ed2275447b4c6591d623a427d80d502d6238c28a812d1f02297e3a788f6929713540298a5f0ba2175c795846312952afe45c8fab119a0bb444e8abf11d623c4476816b094a17a44748c65164a35ac46588d710fe235465dc6f11ef12afe7d5889d1172233417686db022223ac47685810ec205ac283851711d2035409688e3139631944658abf19762352632c8e90d460fe406a850702d61d84176803b094e39b45ec8ff318a2235c46d88f5119e0d8c7234abf8516014c10385d713192ad645c8fab119a2384088857f082a3f3c55f88d505d23194174857f11d223ac477889d156a23cc0b584fb1b52035446580fb09aa1efc3dd8ab7131e3abc46d819f17a63d1c14d823d0d5a359a757c4fb02d615fc47782e90d6a0a940da88d711a23d144d488f4957f15fc20a8fab022222e4757897911e223ac44e870d11e605ac27d84a501aa39f446d82df01f627343df87c3157e232a757c97911d622744798eaf05be3fee73e88da9d5f1c340b58eaf1196035427d857f11de269431b878d1cda238c46b83fb16ae10b40d88cef0dda16b2757c57f11de269431b8fdb09aa0a2c51888e31d2e1cec1f8849f1d5e23d27e7c57f1172233447082ed1f9e3fec46a8c6591e223a447588ef18ca22727fdc8b91f562334176857f082a3fec478875f11d21404477889d119619442ee901f81aa2ff27f2cfe5109d3fee46682ed11e222744e688e89f9f22e47d588e1119a0bb42bf84151f9e3fec02b89a111d223ac477889d1196238c0b6878c9ff73eac46682ed0db63fea7e7c8cd11c2407c4748fab05da1b6c44e88cb1fae3f3c46b501f9f561b6c47088cd05da3fea80ec6b71d09406e02284fd0fcd25b60d4825d12d940660ca828707c9405e4b385b2a02b16cc809c825106d40460c3853c9f4721445088fa30ac5038e07182b4a01f097403181a512d5403601d825d00c62cc254bc4a70a86023c54b4a0f941e07c23c6c4fb01aa0fc4021849f0f19402e2f5849f007e099421184831216213c3d78fa698a3036c62850098bbe098447f400f84ca003a801c83f10952e9e1328483174d400619a8fca9fe71aa428f8b26825b127c021812d01f611e47e44f1789061efa757c51f193d34ce0b5849f1e2d34a617480d502d613ec28f8c6f19eb244c497487f8082068c43f4bfd82ce00ec13284a901f62ff43454cbb95a634cc3e14b338d2e2c4e34782830c952c2625482510cb2024405b8a1d16a1136602984d9162509c60278270890712a44a689f509062a72480c1d7120128363b4899493cb1dac69f448389062d42480c05304e309c4103480f93e21bea352c6cd0ed21bd22fbc75d09f21b9a10bc98f10861e2c10b829a877b1d7427c8c73141a383a111c5e509fa012c25184051611044e28f855c8223044411182c71f5623841888315060e0bec46a81131202227440788f311b623c447688cb0bee067c13186a5007a07cc4bc87db0fc60fe406f898f1fe6165c14d806300c2188419483bc901f15fc478897911e6236c46e88cb11de067c353803d04c6203c55d84f509f213f439d875111d6238c47a819309962a7a480c1131f56044411188e10622235417d8307062a0b1c44e81eb037623cc46d88dd11da232c2c0819f0be21a944bc83f901be27943fe829b1202064c26887871aba3234467834111ad240647988eb09f2) (ReplayFast.packedGroup 6 0x3142293c14502c6149a1eac1b31d060154511820907aa0a8238fc18f1d39116646985431bc9003e2bf81131f56044445c87b1113a003c39d87630eb61d3c47888f50c6e1824358885f0dea13d428886c111c6127c22c88d5008a25e41f888ef11ee16cc20285e70d4a255c46e82d103923e6c41e823d0c9a1a4222cc49f0c12217c27a8637113a15fc4bc8a3107e2232c477816d007e16cc48587af1e72235c0d88cef08b22f12007c89d0afe3eac08888b9001e235451b88e3093e011447484f707e223bc2d985e7201220944ab88f1109e1f8431b871f028a05940b68159119e232c46980770fba047c7e988d70a3623d4129819b1b7607b447b81c91d7e237238fc6090aca24bc4ea853f0a86146c28f852111ee234c47a88cf0ed21ac438f816f0dea1cc409f4a3791723eac088800f11aa15fc28889f1020e04244d48eeb028a00b402888f1093a09844bc88ef11961784780887310a228447d184df1f4d003e007814502da040c02788ca801f25e476488e309ee127c2bf88ef113a28dc478800f1de2232c412804f109e040c2b281770a86234a51bc89d12f23b2447183f109ee127c2bf88ef0c6e28dc465803f193e16cc28d851f0a42242c47a88cf0f5e1ac43ba8f390e4a29ae1b388d6946f227476488e307e213dc73e88db009e0a2c26a81031d2e060c47a88cf0d5a31423d8c7b10ec223ca3d8c57f0226044445c88f3113a1ec446a82eb146e144c47181070212127c281814500b6060c46788e907e214844778c99125d28de1758fab113a15fc20a8113022222e41fd88e911de179453588cb099e3a7c0288a3711a6040c4d0859f0b3605640c188f1054a27fc467826111b6205c5854a6b8bca13e417584a702da2e144278881125e13a462747b1913a23cc2bf8113022222e43d88513020e04240a2802d11c6127c47483f111de178c64f851f09d223d4629901d05c2236a3d8cfab0afe105408888b91e6e0fec02a8feb144626ac24e8103021223c40a284f514d623bc46588db0bba194413282e117a61ec2535c57f203a06cc47a8209047a23a428f88ef1fca24ba30bc617174525b63c1828d07c923b641288811c1d1c3628380fb19ca1f0c2748a6a8c8b1ae415143af8c6e182c2d6412d945a326420c8aeb13dd044e4768fab022222e44668113113a160447588bf11d20fe427d80d5025a0ebc479870d11aa01040d1864511b61abc4b6464591d213ec32289e911ea147c3a086a918f223dc16b8ad39e422372386c73b11d623a427d889d07f216045bf88dd157e23d44f488db0e1a1abc0d582cd11e21d2c47b8d3f0a2a3a64465803b02d2360255fc73b0eae1d0447888f70fff198c6a143af8e7623a406a84fb07f21d4c3a3875d11ea23dc47883510cc631b44658d4311c600ec253816911aa3d7c4828cf8825b233444e88e901aa23ac27d88bf07f216041d788f30ffe236c35781ab025a2354020896d85c636045d9814502be238c46785f31ab904b647588e9113a0fe406a87ff11b616045bf88dd059a1c34478812d028a057c0b488cf11962d5474c85eb11c504b65bf88dd059a06ac47486af01aa23ac27d83f91b0204b401d88e31d32232a386c5810f061c346a181bd0ba22e923ffc4fb0c8a27a447a851f0d52400c49743af919a23a406a84fb07f21a8c1d788d50082068c17785f113c61b9c28d85210a3e220446788f50f260d7c02f8124875f23a41fc896d11b60b9c3ff88e314463ebc5ec802d00760ebc46588dd050e258a3ffc0430ffd25b647486a301aa13ec1fc8645157e23c42528cb918a223d446783591c16391c46588d7007625b255fc8e901aa13ec1fc89a505122afc471849f025a32e416d88f511ba0d4402c8962957f26944748f59129623d446584a71fe527a6359878d86b20a8a386c783050618fc6468d3d099a1452322c14502be149e7b088ce87a31e0c4d186f486a313546c4421586ae0a82089c8b9119a23b408888eb07a223c41a888d511d2227427d8113042a0b8c16b88db11ba1ad415189cf1e420ca41ac835711ae23dc47a88cf0a821d2c293421582263eac08888cd11aa227447486450eae1d2c47a88f70d623c8446e8215032e067c385c2a511b5191608988b91f56233408888d511d2227406a804109f615fc47785e10ca2129432288db033e085446e8f2111ee1c2c47a86410ef21ac464d88cf02be3bd4631470b8a82178432884a50a3e1ab46dd884f109a212455b89f50ff6246471c868305361c2c39546458d6a0a8c4e7832906b2235c47a82570c523f9c345411391723eac46688d511d2227406a804109f615fc47785e1094a23cc177875d0226236c0cf86a71df617dc1de8ad304c63b5c4654113917204447d588cd11aa23cc3ae82ef113a010447484fb0afe23bc2f08651094a082c46e8f1b05760afc0df86c10da6283c372823d1102220c4f485c310a223d423c811286a322e47d588eb07a223b447884a50afe1054466811111de23a444e865109f619141a888f31cfa236c16688dd1e420e3447b88d90a821c344658fdb1e3e238c4698ef1080a026459a470d8e9612940b4809104a23d8c4ea435191d21d7417388db03660a94150901d0d360ca41aa835711ea235c467862902be0d42322c8b91f56233447688eb07a20444474889d01aa13ec2bf88ef11e210543c68a051cfa)) (q (ReplayFast.packedGroup 6 0x3cca1eac295113a160445f8459119623a41fc848311c613dc1ea814502c6149c46788db08d20d6c1af80df0d5e0ca446b88f50c5e147c66643d591962274471803f11d213dc25388bf07f216041ea810300b62dfc1a388f1161217ac46c842304de209442789d511ee0e6c75143478b021e0c1448d4316ba0f8c1f285cd0cc63d4c1d983d1069a0d1c35f4483894e23a41fc8f491d9205140c2817911aa233c46981a3007a036c29080610a86303222cc8e907f238fc0c7871f11aa041c4718fe10fd213d4410882512162a64427886d08b2120c478875711ea27a470588db119e037c3578521106d120e4d183511ad223d43a088f688b31c7c471849f031e041c27a85f311d228dc22c88f111f2236473888d30a8605342ae88cf0a3639a222cc9a309aa0d444b68c9d11ea0ca430f86a918a90a562c0889d11e609c446588bf11d2129c1fc84f90d46116446780db02c611f465c873b0e8e1d7447a829511ed1166479818508b23d3223ec16318a1116647481851d063d8446a88db034617c41728d5c852b23c43318c6d1a86016c7554271831e1c7c289810680173eac0048581113a044c08888b908b222fc47483f904e2232c0b6800b11e21d8c14a88e309ee402a14ac16d0ec60994241884f094e23a4764851111aa041c01e829509be3dc47d1847f10e62d4214ac8e912fe24bc469852102de233a005c16d1172129c47483f91f5604444d1800b0e761d6c3a788f511ee28cc365866318da2e0c22f86f508ba238c359823d007e236c06f81ab12d225ac467806314d60492005cfab134605b445c84a711d20fe408887110822238c27b803f11f6213c4a68825052a106c6ed88d508fa093405888d900162d747f9877511e923ee47484f70aca24bc51885430a36148422f88d3119e05bc08f471182da129c47483f91d92144446a8107141a068c01e825f11ee150438884df09ca3dc44b4884f119e25340b780b71133023c469471182da129c4ea897f109e226446942719f56227447488bf07f2160408888b91dba238c1ff849f09ee1c4447887630bd62a5c427882513ea108c47d804511b223540eb8a0504e12a5e3b188e909ee127c51b814502ca040c467802d009e01dc21188d5023e242c130845b10da389a51bc8e90aca24bc2a1851f0a42234c47a88cf02ee3f32388c1111dba238c47483f91f5622e44d184d50f1a235402287e91042209454c884f1ace13544d188e909ee127c518814502ca233c03b8469023e3f4c194851b11ea15743548dbb0a7e1c4447b86fd0d961da461d4a3191d213dc24f892f13aa147c6944899929a05bc77c88ce8f1b3eac26a8111009e0a2c5ba85d103ae3cac235891088b3160444e88f30ec222fc47483f909f21a8c3c688cb094e05b462888cf1132235422c88f12016238c02a8607146122660d1889888b305b4479876111d20fe427c86a3094e31444678601146200b402a88e30a262f5c083882502de213c22c4a3182da129c081816f11a6150c0478565109e253454e823d049a081c0eb88d88f1b23cc47486a309f20fe43b08a3111aa013c3c6810311e205140c184a518a2233a518c8e90d4613e41fc87610be2313c4408883104a214451888e3093e3502518c8e91d3e0144469810302b2150c0c185610a42233a3c6c04f0c0204244a58512852b097c02585f3129a2d3c05b82d10122237446c866717c907ae3658ebc801f27d447e400982263eac08888b90afe003c470889d001207ac47488ef0f1a238c24f83f109ee0a5446a80450bce16cc4128957109e1f8451888f11aaa232c02d8103028a06140bc88cf11a614842a18b9a946322743ab874b11ea23dc4f48f2111b623740cf88ff85962aaa14ac8e909ee22741f8857f11de38fc73e88cb11b600fc06f85b310421ec446b8d13119e058c48d80df0a420184603883f052a1e2a3c6c1eb02223eac28889f1135229245cb88f083d722e40888fab0afe227447488ef03d6238c24f83f109ee28c446a80450bce16cc485886d0f1a0514081805b1aaa23c447f88f904ae236446b8e711d4e234c0a688ce8f1b227447483f1093e327c3c6851f0a422ad2518c8e909ee22741f8849f0afe23bc71f8e7d1196236c01f80df0b6620843c68163119e344c3eec8d70f630694031878a8f1b227401f88e909ee0fc424f8c9f07aa147c29088f5119e182e1af846883d722e40888fab11d222747a48ec90a2227c47918145030a05e446a810913523bac46588cf11a600b4478849d0a4201842a1808f04c6158c49980b2801322e40888fab022615fc00788e1113a23cc004873b0ea61d7447a88f10c821cc44bc84f911de236c35380df03d63aac4718513005a0fc40838fed030a20844678521107d07ae46d88f3113a15fc7d581110c163fac5ab869911aa09dc17281df03d63c6c76a47318d6e1e32004c8f3113a23a427c80091d56144c0168107028a063c1ea88ca801323a427c857f11de227438f88cb001205140b18e83119e1ec446a40098e3e232c47484f90afe23bc44e800911aa00f41ea8731119e1ec67b0846911b60ca41ad82e51f96235a398c03d094e1484030892f16c22a5c427824911a6253446c80b1010a30921eac18502f2233c4698061152d002638f88cb094e23a427c889d1d0630b41ea818502f2235c46d88cf11a6018c3538a970012) (q (ReplayFast.packedGroup 6 0x237416c85371dfe065c0cf820b8d361c2a066c8b902223eac0048415078e004c47188ef113a00b406688cd0416016c47488cb07e2128c11088f30a1e184473e81070f9e236c0c388f501be2f4c35688cf0e1214b480a42218946227447483f1080a00b42f184fd1fda20844128881044223c4328875f04ca2b32110c02d0c6e134411082e105aa236c46e8e85203a1a6c47a87550dba1b0436182c111ee07d4779422191d2088446d80df0d4e1ec437388d70e762d12110ce85203a1a6c62688f4841722e47d58111001210541e388ef0026033446688e3113a013c0c888d5020e143c47988e9041623c43af9008841722e40888fab00120f1c20a88ef0026238c06688cd009e23540c888e7020e143c479889d1cd6233c474802d1fda20844c7822111b6209444082eb09a618dc7ee88d7050a082a110c2eb0d4e067c06c420b9e2e06d434c823105490336471889d01d6017402c88e907aa23cc2418e7d11e2236c16f89cc8027044400488ef0a4e238400988cd03263ac2009c01311723eac0888009082a0f1c477852711c2132c1fd8f1911e6227401680eb00ae301430988f115c219442ee84f5119612a411080cd05ce0b6c46d88dd03660e3415088d906aa0d5c128809111ae233c3458a1d1bd1033625488e901aa033446d86a70415088660288f10e761d443a288f511ee1904298846d0e2201f40d8827b06ba0804110876707ba08bc0f14711831a3902105c4a90bba1b9c440888313ea1f0463980d304ba056c46b8d13119d03360d982a106aa0d5c46b88cf02b64032009cfab0222002420a83c711de149c47084cb07f63c64479889d005a065438f80531cd63edc46688d5119e23c417780cd11d23ecc009873b0ea223d432085310e6211b446d805f017e067c58383e31e362372009c00902223eac20a83c709960fec78c88f311de149c470871f119a014c46a8fb311d2227473588cf019a0bbc2f2802d0026236c353819f0dce3fbc76b8cf8802700240888fab082a0f1c26583fb1e3223cc477852711c21c7c466805311aa3ecc474889d1cd6233c06682ef0bca00b4105873111ba23d478d869f0a5a0aec37389e3037e22040098d708a4f22e40888fab0012105426583fb1e3223cc44e85270e2223347398e870a1a23c446a8eeb0ca21d7c78b88cb10ee236a388c52711723eac0048415078e132c1fd8f1911e6227407582ed00ae184c57084f50e2223c432885dd0ebe23a480f88ca8e2323cc17680091f5623a446589211fae235a293c1111f56002420a83c709960fec78c88f3113a00b402880531cd6233446a88cf05de0574066852711e209843af88e91f6633e458a8efb06522f4c0cb856d8542236a293cfab078e01444668009082a39ac467815d09960fec78c88f300a62354177889d0c6e30f427a88e911a2235c03c82850ad90f1e20a80091f56044445c897911de227429388cd01aa0f1c4708711119600ec47c88e307e2128c66c88211216255c43687e111f61e143ee88d50bce25a4478865104c639bc34388530c3e237479088f70e7e23d429886b11a3d25a64bc88b902223eac004841511de227429388cd0e22232c01d88f911c603541e388e107e2128c66c882111f61f7446a85e70f0a255c3f0863709a218245d7868f047a09dc4298ad30ced1f763088e7d18361f7446d48fb913a149c466803b11c6128c1f88cd9121621b441288810f7e13fc06a88f30a3225a446a82ef19f223ec0a2815b11e22a1c46749698bc6301447888fb05ce0b6c46d88dd1e2e1cc40d98a29183623d410488d911ae08f43148d7c91f7227401d80fb188e056c0a788f7119e234c29989a691f3227406a88ef07f6132c4e88e7f1e3213d45118f1711e6235446d82ef0d4e067c7628fef028a33e2388c8ef113a149c46683c711c203542698e6b119e1c4447183f109fe010c3f48d5511e23bc4410882512ae1e743df87e111f2235447d82e311b61ad415289cf032e235c036801491f703ec0a388d31ce223641258e4a91f318441438a2118c208223f4c89d11c60fc4479851914a23ffc41288f50a5a1a7c41b471189a6065444e80d507f636444e88e7f1e32235427a8f1711e6010417788db0d4e067c7624527820604240a2818702f6064427a850f0a1a233c46988cb11e6238c030808f0bc6101401f84a3130d0f1e44e88ef01aa0f1c46581670076149c47183f109fe128c66c882512161efc3d780fb1e723ea446b4527913a0fec26589a113a239fc78c88f109ea176c47986510ebe0bb45fe43c7913a23bc73588cf078e238c27f804307aa23cc24188f11de220943df8c5b05d20b7c7fd88d4890739ac467815d09a6227431b8f271716235411e845985d233a21eac89d05da2c6a1e3ce6b119e0574269889d01aa0fec4d089ab1cfe3c6447888d51e2e23cc174804104c2236c5e98b14868f036c4b4429589d2314a089c259078d002e709881e801323ac0898fab022222e4004889d0b02002c4708295117e116446584a707aa120c1a3814502c6040c467805b08d22afc1af88f4868f232c44e88e3007e23a427b873b094e22fc1fc85810a4e040c02d8abf16fe23d41a389e911e2236c06f900f11ae09ec4e24527894e23a40c28179119e234c29080610a86023c72c448391d20fe47a48ec9028a06140bc88d5119e234c0d1803d01b6) (ReplayFast.packedGroup 6 0x16c2508bd709a639ac4108957119e210c64580db0c3e235c80d807917a1043e2f888e90d46068c1fc80d500820bbc2808d8319f205147fe86c1021e236c6ae8f8c821f23a406a804119f20bbc0478e2d119e23740a382bf072a234a048c57f117e23cc2f888e90d4622740d183f90f0e134464688d70372036446d80df05ca024447184fd008a2f5c10b8820812313443c38c8d11ae23a42bf889d1e9e17fc46680411f0a08f411f845d0cce236203dc0130afe22e40888fab001201b447088bf113a23a41fc807b1cae2dfc46688dd01aa0244478829f11c613fc02185eb0942108c410895707aa20fc645851b11ae02d446d81ab059a1e2c6c0805f021e34e446743d591d21aa435788f507a327a446d429f8c0a1e14265850b13ca1be42e98f1908c2346a048c6050f0a15fc268822f1756267c1448c591a8601647108f990ba240641e8829f0c2d01ee2bf88bf113a23a41fc88f30d4601ec47185ef09fa024446681931d5638fc01688cb17ae20844ab83d511e2322c46b80b511b6037c0d5883f0f16146c0308bd5119d0f563c384d119c2323430f8c8911ad024647488f311c613f445f85ef0d4622741fc80eb01aa010c28c8bd701222084412895711e2263c41f88811916128428d88d7016a1af446d81ab05ce0a6c6d6884319f60ca447a861f1bed01ee2bf88bf11d21a8c44e83f91d0e01ec46688cb01aa00ec1ea88f10bd2119c46b80b511b60b9c7d78bd888cf06a4031862518550f5644e807b119600ec474850101aa132c1fc8787051231647bb8d43191a38842e888d7058206a403188dd05b62bba1a3c7850afe132c28586030df2174c4c68f1900ae11846434123832a0a041f240d9854a0a841ac86b8816b0d540d782a081231e1c268899f19c2016423381951a39023e0c68f6080f7132c0ca828718d501b6009857f1f5622740048111117222fc47483f900f601b446a81a3011e233409183c6811f15fc45f889d034623a41fc80d500820ba404788e30be613fc05a88cb1cd6024446788f118b6240c43f40b585d20104251825f02ce2fac4b54091913a39ac59f88cf0122235a047c2e90afe227402088e901aa22fc0d183f90a16180c11788f104c217b443f8bad0fc21f6c02f87c11422023c4678e6b0a66047c465814502ea12a444c8a9c811f263c47483f918b6138c06c884311b6188447a87770d661bea036c57f117e227447483f900da2334743850f1e1a3b0447189e5020e232c01688f7028a061c0bd84a3119e234c06d8061011e02c405a87ad11e21e2c5d581a911ad01b65bf88dd0afe22fc44e88e907f20354169834711e201b447184ff008612842f58423104a1efc62d8fd101f501b61a388f116fe2374169857f117e2274285848313ca23dc3a6837500da232c0b38ba680db2dfc46e850b13ca23dc1ba82d311d215fc44e80d50c0a39ac3788053119e0f0c4c6815d102a174c2eb87cb0df2081c3bb827d11ea235c0368cf2868f2dfc46e82d311d215fc44e80d5117e0fe41178bab11c6235c27f8043035202444678e6b1f8e232a048c15d1fa901ee009857f117e3eac44e88e907f2002408888b911e601ec46a81a305d60244478875f068e2334091897b11c50d1e2f882eb0d46140470d897310fd02462bf88bf0be20bac44e81a311d21a8c1fc84d10122233409188e309fa01145eb8821104a255c42188810fc2187c37381f30e7631c2091c8e91d0214344658107007a097c1a38187119d02462f882eb034623a435183f901aa01042808dab119639ac4678c5b02ba323c3df89490a5a20945b588d711ea2f5c30f82850ef6341c471407b91e6004c2bf88bf1f56227447483f90012044445c83d511c60ffc27e809111e212843af8527119a14dc465803f04ca33ec4d882e10b22189431088db068e235c47a88cf06c201ec0914537809e0644081452780860bb467d409191d213f4009857f117e3eac44e83f9001222e426886010a4e23343c688cb007e128c5eb890b0f5e14dc77c88cf0a66061c08f8f5700be251c059809111b114de12c824d11ae345c46c452789a223a427e86a307f2035402182ed17ae1f34410882511ae20fc3df863f0a3603ec7d6846c87ab23cc474857f117e227474388cd01aa0bb428083d511e217a43af8b2511ae149c46581671b51149e1768cba8907181c132824f1196240446c43d591e60bb447480d50c0e15fc3e6894b11ae232c31f827f0076059c6838ff517b21dec194864511b50f1e28781070212064402d4231835e075c100422f8c06142c26587810df217342e9861508c63c62110c6210ea223f2009c0130b01073e310896e819b134c0ca8a6681330b740f9401380123eac08888b9078e00b444e88ef0026238c06688e10132016402d81931cae041c60288f309ea23c4778882111d2232c1f881cf11b6037c35387b1107e235c689827b119e14b447a877f1389073e44e87311d0a3d8447a869b200e233a04cc8ef11c6101444e802d032a39ac46788e9044223cc3c28e571aaa233402e88f109fe0a1c73e86510942177c77883e311b6207c41289570f7e073c4698147127e0b3446e8f21071a23dc46c8547013220aa0e7ce71072a0e7446c88dd11ee073c364883c844339ac467889d11d2036c47188ef005a1b6c7d98fed0fd220944ab804f11021f8446a8db11d66)))) (q (q (ReplayFast.packedGroup 6 0x2f1e0138e08977f035c07b4bb38a3a05ac64f4ba78a521ab45d2c62706722a6c6684aa980722aa25d1c169096600bc27d80bf1b7a2e8c5dd4a59902a222c3e08a5896570dd415a8b2b1c092da613184b50bc2072c01a816705d232844e687e109ca1f045088b6901e128a613181cb0bc228a40f849cd806a27340f84903806a07c448189d097471e4400f8e049743220443d894d0fe62a645dd822d0e2a05146714b9b806a02241248c951ba12e5e2808ca894bb147428089f719ca385c52e4b858bba072c131803114612e0e61f8a1d13712da600f8bba96cb112400f8cfc96ab072c12f81f0969f140440a88110f8221f46528cb71c1d2d2629a8d2094bb213400c8a5c968b1f843f187c1147e270a59ac5dd0c9e34d46234b258bba193c5388c468e6f09e439b4aa389fa2a8a4fdc17b152d1c9613c89fa889f00cc4a6844f164914ee29d8724964b25344128bbb0046106a58dc5e7133d282e0e5825f006202245dd8a0b1c0d2c5e0358be0889f113c5f0483d8cda1b0c41e4b078ec213e464b8fb8960b070c12381f084d309a411c4aed8066021c0ab892695c313f41f486270ea21a7c2dbcc150b6e1b7255ec6a705ca07c450787e30b6e2af255ac5df15692b4e2b3884f104a27d420c85b913712b3613083e90bbe1d7c27e82eb156b2ad420c8825121622044368abf8dca16dc4dc4ab58b7216f469b4aab859e1b8a554c5f908123c0c65047c582da072c2f0803104ca1f140f84aa38bc600e4175899e953b194c4dc49f78a3a3592225c44d089627dc6684a97874a2c5a547c16117dd2a360aa8bbe951711546684a0d909e21344fa887d14192a1e06b8f6694d71ab406b883694cf00bc0708cdc94b313c407d495382ce00bc0e585e50862097c4a94a5181c2051c0794a378b72283a518cab90b6e283a514c9690fc211546984a218bba09940e5803105d6328450787e30b6e28fc42bc85709c62ae2506c5dd04c20bac4dc85b71f0d27f628189d59a3238f2480c4bf12023c62433c69b10cd274e31a8db48163007c05849d182a62f1a4e7c66d0982272c79f49cd976e1f824e2cbb7110526a64d187cc934f0cf4445499f839610245b2497b8cea37fa43bca7f032a21da4b7c6a10e29234601c85f9095a10240e581f10fc21f8c4ab887511a210724b6c9fd0d19215e17586de8f8b2ef43f088751422215a08ac3cb0f8a04524b4c4b513a62ef24b3c25b1059252e0b5803504c2367c650494989ba1dbc190472f813e1cba4a3c4c51c6523a625788e8927f14fc2ae49218f6a3c1c43a8be29203123c2bb47e982c21fa247ec085093523ee01c8b6891f30b2c54648e982c601a454548e789621d5c60148d1889a334205ec76f0a9219a444c8577017a126a44cc76f1e2921fe0cb85ac90ef1dcc6cc465d8cba2182433c61f0b5920f6412895711021f8437281f10e7639d23f4c06917c11f7653f809f09351f365a38c008f1b098c0f8431f84962a3a11bc669129d078e2bf81e30db219b47b28489091a078c36c839b063e08da3b3c1cb0bce2bb438447378cda0c82384c5e71c790c7e39b83dd063e0842378c9551f051bbe25c85b28d93177c71e462582be2d22307c54f0cea0eac39c446d84b237c2218c25f18d22bea0dbc4c1139610c205dc009000222840b588bb0afe230472184150c1e185c05d88c3094a1d8c32880bf0182227c7ed88a7039617841308a0e8183022c13280b6817f13ec0b587af0f6a1e444aa80fb09d6365a05dc00900022284307861707f622ec27d816b0afe230472184150c6e0a7c4d08b57017618944538057039606dc39d875b0d32231c11e80c1017e2f147e98197114607a44818c62836f15fc00088c1114e072c3078617081605ac45d86c901ca038445788a508da06da364c4fb1c1218643e1848114b118965ab863707f613ec2bf80011182102c7ed8ba1113e22b404580d701f61efc3dc894d1c2602dc464823d0ed22ed205dcb57134218dc30786170afe0004460840b02d622ec23b84a7113e3f6c45381cb0c32039407088af114a11b40db873b0e9e1a6446480c101760ea409d446d8dde1ba415f82c1074a077a0dbcb570c6e0fec27d816b075e189445681b701ae01e407d846d0f86146c4aa892e8c4b065c0da82f711520a8c12983291551186675c8e088c2f15fc000802d005e39fc267889e8c27072c2f381ee8c23120c27584e71a65120e24f84fb125e327c42684ef10cd0d1e65a80fa842f0024000821711660bb445042178db600241a385170002390c2bf88b3117a230445088bb0ec205ac24188c3053e085c45a448382d613e43b084a50bba325c4ff870d0f8632d21a3c001117210e445b429f939626a210bc49f0bc600dc102cc970e19044664c8d96821f0694438409186aa0a8203dc6a7033e3fba036c1871609018e1e48aa31c11018656784e11599004e30c8055040900260048fab022222e4009857f113a01b447088bf11d20fe403d88d50346024472b83d5119a0d1c02e80d50082238c1ff85f309fe018c47884a11f7a20844ab88430f1620fc645861f00be146c46b8d3908da233c26980611195018e47484ff008203543c281a307f217f42688c8d019a235c46584a300c6259c7de40918afe22fc44e81a311d20fe447986a30be20244478810f119a064c0818107005a13d428688e307fe) (q (ReplayFast.packedGroup 6 0x15fc27d88c5116e230c17785e50a3a12cc5cd8ce5139a07ec455873b0e8e08f412a88c70cda232445486350d2a0e6c191835d0912123411d83dd12f60adc0f044318002228445d81cb0062000446288b711660bbc28085e504be254c0b3843116ca2d524c3c57f118125de00088bb039600c400088c5117a22dc46182ef0a0217944a388ab049202240f887e10fc61f045088a3f189a325c5dd88af114a05141ca854b027d208e21580010afe10e4237808b1046156425389770a2e231445388c1114222dc461821709f200c4177840b039617940b4829f1aba2e6c0fd89cd116a232445588c7047a09544c387710cd622a402f845d0b3e3eea411c46f087210ac0558057000215fc20a8977118a229c45e88c1114222dc46182ef0816072c2f285011646268445a84a3194a38dc47d88b3103e08f4124878718c20c84455866b119110ae000842b14ae390c45c88a7104622ec000857f118a230445088b7118622cc0e5803517fa05ac45a8d711293091c12989489047000445d80010afe231444f88c11142230c27c82ef051a072c2f28035168e3d9446486c30e8e1b9455c88830f822f8c4e888a3114a3a9c738882294af10ac2ac800108de25dc52b8a69842e231252bc5590a2e11bc21c80010afe2314453889f1182228445b88c309f20bbc20581cb0bca00d414f8ad1116a0174452849f02fa39c447d8a6f104722ac11f88a88857000445d80010afe208c72188b9114e231444f88bd1182228445b88c305de3b0c0e585e50a0200d445280e1085622cc0a880f90f7e2adc41281f119da091c12988b5129322ac4e788a8885723142bf88c10bca131c45082ef128e065414687871156226419088c9092a12643618a4514ae14642158d0914b622a4463823f0e7a2ae2411c0010afe10e441188c5114e227c45e88c1114222dc46188b305de102c0e585e50a0200d473588a317de1efc3dc8ab718c207c4464823d048e252433588aa9047000444f88bd116e230c2698fb7032a1e1c28c805d14d11cae2a086550e5516763ae859c8d9313dc41186c890ab21546cb49fd84ca177c2ad47d785c21a9c2ee8b06890705ac69984e70905108627b85fb08422bac6ee47b7894e2c02309c5e31c7906b62a1855e81d313e42f2876105d6102c0e5849f196e1c246438a2d1082056440f88250c26094c4408ddd189e06b427487d713fa1edc24080e90f3d35c6174876119c526fe19c89be924b097c0e585e7124a1c226b4c2cf1081359e2a1898a9acb150c70c4d5d8a82196c3618f5a9a8319ac05349c985ca2722633c5210abd2f6e1668d368ab7022c20584a90ca213dc5ed8cfd166e242c2ad8c669a7b13ec2a180e102a603cc275855e9a73150c04a882a99331d7464c4ad1812a03840a98618924b24945484acb89fe128c05b87af0f22242c07d84ef0b65249e0cc8acb15a103b640f892701da1e7a678c37319e239e269bc1d301ca1862634c0e51c0117e62fc826318d2373c0f84aa98bbe072c1308aa89a6b072c7244bd9934a15fc5da869304021dbc0ea867689db178c70187a109da2f62694c0e11a5134c602f845f1ed2261a476c69f11d934a675c80f68f1b072c3c648ed89421d4447686c898c3196c630457398e602dc39d857296e7101c5b94d218cd6252268fc50117de28946034bed8bca196c5f64c7782b631da611c15b184631da68dca110f4e03b405b4bb789521d7c1328167176e31ca65acbef02ba32d268bc4a90062283a689c3a9027d2dce251825f11f5299e27f803701c2053c53387b9103e03cc2778cd88b8713f42e187a11102207c5b94cfd80660182638c2ed18e11e6e0af8543012a0384085879a95771a9c55d49ff806205b45aa89ff0fc533de0b28521125d33be4828c6299cf13fc71e88fb103e1e7c076892499c7179465d4c1d8ca20182516c2eb190e07c2102c2ed04090a5660e8a2d0529337636181c515712f46426879109fe00dc6fe8bd0949709dc5254cbb968a07c25dbcbb710e52f1e01a8bc699430ba401a80e5038e10c25e3c1f10fc21f045e38ca0997300947044c1d89ee28b460e4bc380722f0c3d780b70046008447d4bc38072242c48e8bc2996f13dc01c87610bf628b47d0842309d2208a654c0390bf209843b184b700c200a45074c3b8a12178c2048e4f120a30ea50cc6c7143132960b380370812179c1748ca10fc22d52650c4ff0f82255c67380fa993b072c25d82650bbe1024554caa909c223ea64dc15f0a42359264cce170e1931c62808c990f7e1f0c4128c709933140407d89c309de3c72102c76102d6081264bc0e1029e3822518c5e514613226329825100c1321e27e87e10fc6255c638ca3f1bf6107a635c0331c7a248c5464c6984c612ec47d4a3d838a3b4a1b3c36714790446176876102212e7e1238e4a889f13fc1f48033095e113c3df8b9f1c11319633682730641318636187a098b71a7c3a98fa098ab189c6df4c4d81ca1b1c07b84f10dc530f62ef864f0e8a0182058c90b0f5e20943df80d100d2056c05880f2973f007c0138b9f177530ee019892501f130561f484fd0ebe2ad2606c7530dcd301e34f8c4c980714a45354bd189fe00dc5e84bfd8ec22eca5f7c15d18c52fae07c89131b2d2f8e0af8c6297b3207c20f4bd38ca6092c4dc4bb387d212ac5d94bd1909e213441287910836) (ReplayFast.packedGroup 6 0x10f447283f505d608cc6bd8ca316c611142e085bd0022384464888f50d361a9c31a877b11b61cdc5a488d9119e091c0a58e4b03d21f840cb87cb10ba0a9a008c01109e22c42119c00111e60bac10988eb09fa15bc26480450afe23bc2f3882512ae22043f08c0711ea1dec39b8b9f11b107860c88ec3099210f42bf828d0f0e251c6d888990642125424c8bff148a28ec5e4810103c20f8c1f2853d06960eca109c00111e613f42b78045082e07942bf88ef087a23942558233104a1efc2cd88cd00ba03541098cf91166054c53b88d28b37000447984fd008a10f447284ab0466209444084170ab2144c2b7857f11de179c2cd88b305d6208c6ee8f87028a236c75982f5020d166e2ac800111e613242bf88ef051a09c47b2830711ee236c353859a8adf10f420b83fd03ca000447283f50afe23bc02d88cb00ca12bc2b78609111a23ac4d388cd01aa13fc4e9819b033e235c57588da934f000446581e5078e143c72b830f1e6222cc46d814501be3dba446c001087a23942578065008a0fd427b851d0912208448589150f5e187c44689a7116605140b488cd062a040a2b7c0011196011421e88e507ea15fc47788f3056e255c3f0856f11d62a3c4598947147a236446682ef0cd52a3e00088cb07ea011415b890b0f5e209444084fd095e179c12f82eb14d22a3c6038145119e3adc47a4a3d9196079420b805b0bce251c75588d9058e28f22b7c001087a23942bf88ef11960fd402288f3056e242c3d788250f7e12bc03281e5082e016c44688b30ade233406a816919f115be00088f309fa105c75582c7060e15bc0cf88da95d718e45754b01851a3efc063861f00be2452575c6b51cb5208e17585fb10452b4625784ff166107a63cb87e103d129be28e84b302da1d845b049df8d861d1c4ef456f807e274c278856e8b5b0fc40cb80110b5a1a6c80d4a69895e00fc0328c9294af13c45d64a2589563c224e9c03f07e2019425780150f3a328a4d3c0b9193e08f475d4977929e40424a9c73b047a274a45dc5291c21208e3b082948f43190c2d646ef848e0de41e4466b8bce12bc51e895919b1166e36187470db915be25984f909122dc44ab87e11c71136e0e2824903e112261f886ee886313e43a98d0c856f13f415b43af810a126473a80b2856f12bc2d9423387e217ec211411982322272109c51d0a020fa4255811083fb18e46e541e18f0e18d46db8d751ac6167c2cd82130105046600081e10232390c45c88a1116e07f411985590a2e22ec00089870a3a231446188b302d61d8417682b7116a0e6c44f802f09662e5a1cdc9a5168e014c71284db0922168c79542b7806e2ff2119c1fd000222844c3823312f2000446288bd118622cc59189a505da059c15b88c90cd222643b7894f047a09fc34788c71152187c294869f0eaa269a15bc16705da00bc00087490d862d3c1cd88af075e22b40d982f3056d0ebe176850101ae1a9c07d8a251bc10e6e01781d301ca2caa15bc9a5054a0a842d08329128a0f2c12688aa8467000445089871176000446288bd118622cc44f8501164626941768ec30516226445288c901c205441bd87490d862d3c1e283290466378444188790f82200c07c80f5005a006c06b82b5115a22bc0d982f3041108ce34d86a71d1e22b20fec0011142261c0fe8233005e25e4259816909f6147446288c31e5a231c3a9869f0a462e5c42582c705ce2a6445681b3054202d41948c21115108ce000898712f213ec28e88c51186227c7968b47134a0a244638f650ea61a7c46486c30466383c36e82c705ce178c45688b50366014c104423391921564441887910a224646cd88a5013a05f47388497027a22ac1b5853f12e107f600088a1130e25e446288bd118607f428087871e5a2c8c4a389a5051200bc6da8321118e22644558a750c3e16842d2864d0a521a7c46481d1011222a439e82431742383c16382e7054a22b20fec57f113e22f446184c7051606543c38d910642146424a85768233078400082b7046607f40008439116e156428b88a1130e25e44628507005e102c253808b015611bc00088c3053e22d42f18e35103e209470987bf109e232469e8771114a350c1ce864d0cd62cdc053811884670adc21c81e1000222dc11d81fd918a000421c88b71142261c2378217117600bc205808b08de00042bf88c311662c8c4d2863705da059c69b88af073616d42f18619116a038475a829f114a08cc0fe81f505760b041d486d2846715fc68386930ade1dbc2b4813d027e08cc33b439b800200bc20582ed0116059c69b88af0c6e2694591850108de15fc1cd88b507f63ad4218827303f207f40fa88ab075e0b0432f81d10d361b04701443185da140401780011a0e1a4c3bd876f0c9a231c4648c070d86220c43c87a10f8210ae0128e048737059c176802f0816128c6388cc718750ade23781e100020adc2ac88a114d200044c389790afe11bc20a8439000213ec462889f116e230c1458fdb09aa269445a8eef14b6127c01b85e30e761dc446388c90a3e15044ea42b788de10e40f080010afe105445082b7117600044c388c5113e22f445b88c31166134c74982ed1dde22d43bd80370bc639ac4638d1f11450ade237843f047722f460288c283c3000421588231c8622e44538987114210c44bb88bb02d2000445381cb0062))) (q (ReplayFast.packedGroup 6 0x11f61948343054e236a218c3f5007e12bc56d82b6821f000421e88e50022235479688f50a520a2430683f506261e0c73e8db511b616942d0863901be1ab410486fb11ae00b427a8071021d0c862ac8001087a239400888d51e5a23d429483f50afe23bc479869f0ea613e40f28e3f119a145c06a839b197e238c41084ab0086328a0f2c00111e613e42ac83f5119612cc23e88cf038a23340c2807b1e99071606a8169164d01ee0c28e828023000421e88e507ea15fc477801111c6272c5ab807b064222cc0f28431119a035402082e90dde23ac3c0873711b207141238f0f1992235a377c3211166000421888cd05d2010406a81e50022238c5ab89cb087a23941fa84fb02d603ec3dd8791188a204446b863914f6273c22c866911b21bbc47b443183ca0c84459807b000200444718b57139610f44728e8100a23b7428888eb058e0c0c1878e25086e041428e88dd11b612442d18145030605dc06f8a7b08b2233c46988d700de0d0456341e5864222cc03d80010022238c5ab89cb03ca10f447288cb00ca00f412f8431119a015c06a816705d21704475850b086e10bc369c5a3092218522e0c4b309f62cc2218c07b000200444718b57139615fc288843111d61e042b78e8b06061b642dec6f31c62169c7464431864222cc12f803d000210f4472806500f600444718b5713960fd428e816d1c1a12cc3d6894d171a204c30f843108b22d841e584e506523dbc62288db1f6a235a22cc73b0e9e1a3c33488f688630b1c16e885f11b623d435a8633054a06d446b432180f6000400888e316ae272c21e88e507ea15fc4778783149623640e2832111960a347df8f230f9a3a5c53a85a50b42168c466849111ea235c06a8041085a14a40cd8071047e13d43c981e914d60b1c3854321800215fc477801111c62d5c4e5807b0f06292c46c81c5087a23941fa8065007a092419088cd01aa082c475850b1a123a2c46b82c7033607a2105c0d5007a01941fa80010a3a12cc0b484fb017225ac59887ad032e067c163820b107d0c8601e806507ea00047a48e570a2205140c288eb14ca233c25988db01b6067c4b5407b800200444718b57139610f447283f50afe23bc47985e5064222cc175843111d601ec4658ec31f663a0446988cd02a2035402080fb0f761f0c6228a3f11ae301c1428639186a23d203dc00111e60c8445982eb087a23941fa857f11de019401e825f08b2233406a850102ce33e45988aef0f8601ec2228197033620e446d8e1111ae1a6c153836311e9116619088b304be00f4000843111d623cc175857f11de179400888e316ae10f4472850d08b215bc47b86d30d861d242de84e314721b7c469888102f6152c09e894d1bb116f617585e50dca2ae443e81bf0392204446e8aad079115be2868b57139610f43b785490cd215dc4bb8f7c88b30bac2f2814502aa234c2a58577027a1cec3bd876f014223d447b88d90d3e1b0c54a84da88630004479832111660bac2bf88ef0bca156427c8431119a0354020816b1c8a15bc3e188f7147e1b0c5b34431800210f447288f3064222cc1e688cb09f21d8428e82eb0afe23bc2f2801111c62d5c4e583f500a216f40b2815908b2233c4698005013a10c44f18e9111ea1a6c353848f11b629541b282a68b7b000421e88e511e60c8445983cd119613e43b0851d05d615fc47785e50ade23dc3618f87110621442b0853f0a8a234c2cdc09d1d2115be000843d11ca23cc19088b3079a232c3b0851d05d600444718b57139619a44a78a7b11ea235c34f833d0c66094c44544598ec20bac2f2814502b2234c04e8e910192153c11e827911ee337446c43cd89f2019401e825f14dd0c86000857f11de23cc2f2801111c62d5c4e581e5087a23941fa83cd0642232c1468f6514b623dc47a86c30a521a7c22c88eb1f66078464880d51199116600088f50ab210c429c80d501b6037c46688cf11b6063c5ce4321800215fc47785e50022238c21e88e507ea019401e832111d6251c68488d911ae136c0cd87db0f16035406d80df119a233c46d850d17510c8601e8001087a2394032857f11de179400888e307ea12cc28e84f9064211644ef88f6879b23cc17783cd119911665ab89cb0ee219a47b2868f047a187c5c643cd91e6079416382d911ba0ece78d8ed5057e077c36983af8ee2292a190c001087a239428e84b30ab200f4032857f11de179400888e316ae272c1fa814502ae058c46988cf046e0c843b8877d092e14e41e68120864310f44728a4b11b2136c3f08a1108ae0ebc30f8dcd027908de16382e511b6052e39883570a720482008c1e5000215fc4778417008a15bc26480110c12052c459823311d61e04761873711a6236412380bd119a054422c40bd8f0213242bf8413078e06442878303017a15dc36c84951c6108ce2648001087a23941fa857f11de13dc28e84ab0b6620944278213193e1d3c3ad88f7046e23d2109c14502b2234c04e813d0a7e153c52f855c82970044304856f09920114000857f11de179c21e88e507ea0a347df878314963a5c53a861f11b223d446b81c50a52066c038823f03da1f8422b8797095603544758e57119900462b784c9082e0794000821311d60044459828d032a1e1c0f083210a3212545224011800215bc10988eb1d86234c47984fd099201142bf88ef0bce) (q (ReplayFast.packedGroup 6 0x1d8428e89870bca0bac0a584c90cd229ec4a788a9118e1a7c603833d0c6608aa26dc6c30cb912e600881e11166227421e88b7118a108445a8949139613e43b089870bca0bac0e5814b099207c455c87e30d8628fc4648c070cd2253c4634421930e1794175840907d22a8c01c84ab18a6316c12984210d36231c45488ad06c63ec20f0c14b099200444628679023210f445b8987113a38fc0c7828d114e07847b285e5117a09c446484f9058e0bec3618747115e1b944408879104a246467688b500a229dc06488a5013e15141c389711155052e00888c50cf204644c3889d113e052c45984db117a2c8c25c84870c1a19ac37888b50a1a3a1c2b78055058e0bfc4648105115e1b0c3a4814502f6074c1ba89bd01ce2292378c43d116e00cc27e85e3095e328c40f890b0fda1ebc63588a502f6152c09e8085014202cc455806b03a2381c45488c904fe1dbc53a466b8c1a093412c88ab1e7622a225cc01109b622f40a588b3113e231433c8119087a22dc4c3889d039600c412f82eb0bca12e455187e3116a28fc2b788c90d861d2442b44db829622cc008889f118a19e408c843d116e261c44e84b302da13e46d2884f129a2adc41284b9090e32ac45a8b5700aa3d0c4548259162d12e601882eb0bca2d520a5c011113e231433c8119087a22dc4c3889d029618341448f2d118e14a425c88b507d2136c45e8b23128e1e1c53a88ab176a22a404482430c3e01ac56e44db8a521d4c1d944b98512183421e8b571b710ece2598559082e00cc1f48f4d028a327a0a5c011113e231433c8119087a22dc4c3889d114e00c40a588bd1646251c3c381931156092411988b5139614345228495091e3b843474233882e13f458d805b058e3aaa0a5c011130e231445385e5113e19e408c843d116e227428e84b309f208cc45a89cb16ae052c1d989df119219a47b2894f047a231c3788bbc87672d5c4e588a7118a15fc16382d9076622ba0a5c43d116e12cc2ac89870bca00c40a2815702c62294451814b07b622ac044824909b61f8450880b300be01ac08e835b11510f6e0508c2482970b1c172814b115908ce46284f9113e10f445b84b30a3a15644c388a70bca227401881cb0afe105c1f48ced00b63d344ab8eab028a1f8416382fb07b6243c76989df0dae14fc455897b1191044602383e90cd5043e0b684b91045004621e800111ca0fd400888d50c1a043c459811104660a2c2648e9711ea14a41cd8083119a11f446d82df06721ab429e88eb0f023b0c44c8b8b0e6e3c3c46988f70c3e236446b870b82a21d0c120888a8a7b14a427d875b02d633342238b2688fb0c3473e408389920a2c306843d009e0c5c7888f43020616940c1808313cd0e6e00080d5119a013c23e42338222043c45980010022235421e88e507ea15fc47788cb0736233406a803b02ce08cc4758b230f02319446c824d08b2238c2858e8b058e0c3418088db11ba0dc40fe88d70f620cd4665445987ea13fc5344233821e22cc00088cb073623340b3803b01aa10f447280650222004446a860d07ea147425984fb04662d5c29e8b61171a187c22c453d821e22cc000824d04b223644e788d6846700041fe823311c50e6e00088cb0222043c459801111aa183421e88e51d920c5c1fe88e31cfa236c06f823311d62c8c3c0850f1e621bec42f81870b4214f43478495178108ce257803f07ea00042bf88ef0a3a05b427b8c9f13a61d6c0cb8bc511e9044608788b30002004446a843d11ca0fd42bf88ef11e604444758b2304663ecc1cd88cd01aa0bb424488bb11e9122631a8c3687370004479810f116604444758b2300222354119828b113223dc3a48fb30afe23bc29b804f058e0c2c7a188db2002235a119c001022223ac479810f1166004446a860d087a23941fa857f11de232c0328233119a035401d850105da059c07d8aef0f86065c51f839b09d214a42228e0f11ea254c598439b8a020bb407d87bb123615fc4778c791c221a6c35388f511b618d43bd82a716920ca408d88ce8467000421e88e51196019408888eb164623cc08788b30022235421882330a1a3a1c2b78055058e0bfc18588f71e86041446e88db0e92235c0a2818706ea037c19a8ac5119d08ce30680010afe23bc1fe88e304660e6a218c51b0a5214ac47a88cf030e31221cdc4fd13a6065c1fa803f056e208403284310643219c41f423380ca1834000857f11de13ac06d80df0862233c46d81b3061632cc15088f506c218cc46b4111800223cc08788b300222354306843d11ca0fd42bf88ef0ab214743b084f90642232c1cd88e30a2612ac0888233119a00b40828109028a0b1c512439b800223cc19088cb0992004446a828b0ab2043c459860d087a23941fa80530736145c7a188d708fa122447a86350ddf3cac4f384991b0d122627c87610a3a1a7c319833d199911f600080db01be233c46d830b19010c8627c8001087a239428e810f1166004446a860d07ea15fc477806509663694427884b104a2cb430f832111c62d5c4a288d9049a29bc002883f0d361a9c46d81b3054a00ec18588cc864300fc244410f8002004446a860d087a23941fa82891e5a23d4294810f11e60c8434f88eb16461e1c44c8ce10d2e29d447b861f0b4a168424a88d70e7a374c27a847d199a035406d80df119a233c46d83110429) (ReplayFast.packedGroup 6 0x1dc415c832706d2272c5ab8699047a32543db4369916a016c7a68e3d1d5605e440f82fb114a1e7c07388ae864f156414c889f0cf2046400888b9087222dc0a2815702c63d3445288a313962d5c1ce83d71a8204ea15cc771114e23142bf82c705b20b9445788ad1e363c5c76a81df04ee38a214cc01100020022136cda30191083e24f890e83fb0e7475141b7894610142f3804b03920b447f18ed0835b1fe437141998d4e380a0a5c6c70b8504463568926817b151c41540af859607ba041c5210359004621e8011116e052c05e847d115a044445980af113e1324041828b11423a5c06b82df118e14a419c86ad033222f43c08ec3171622640fe8c65114a187c46488a90e1622aa0ccc52909f605ac3ad853d089a110c13640af822222cc008814b017a11f44568609087a22dc4c3889d0afe066445e8b230f0219ac0fe8c65115222ac19a806b011206dc45a8ec90a1622847458167005e035c16f8301015e22bc0f1c94d053106de04481d1081200cc1f484af01661eac3d787ed1216381c651841d119213d42d78d6f1ca622ba0ccc111116600440a580bd08fa22b4304843d116e22740cc88b516ae3b2433588a105be2e8c3a786350cd223220ccc111116605b4008843d116e12cc28e80bd130e227401983e909ee328c64f890b0e761ebc0fe846d115104460a580bd08fa1824008843d116e1e0c1448f2d062607f46da88c71c5e22a42d285a10a52280410086fb005a078c27a8f21071a0ae446487031156083c1ee83e3064e05141b4818d031222f444f84b30e8201ac6a240bd829600444c3889d114e072c08884c9033222cc0db88bd0f023b0c39b88a511560ddc0498247017a22d474088a105d200d407081511c1218643df85b9158502f60cc88b30022229c08884c9029606dc45e87810e6e22ac1238ec3114a22744c381cb082e179c05e88a1051f0ba40a88bc6836f06644598011113a261c45381cb036e2284174803502d60a3c45a8949082619a433688c911561d3c1bc83c9102620543f987c11c0e007c70444138022066445988a7051e22d44a481b7114205ac27d889d006a0ba421e88b70a3a0444264814b0c1229ec31a88a90826231c6ce833d0c662962209c6091b190a3e00888a7113a06dc4508035033222cc21e88b7130e0a3c5d986690e9e23220dbc011087a22dc28e819911660444264814b0c1206dc45a80510a223b747128105058e0c0c1878491028a060c0bb88af115a29ec31a88a3114a0dcc454833b00e6037456241b7802210f445b851d033222cc08884c9114e052c3048987113a0fa42f384f7007212ac0db828f0cd212644648e910e9e22940ac8c9e851f004444e89870296182408884c9033222cc21e88b70a3a229c2f384f7007212ac0db857f082e104c1f486350936327c04e8159114906de29f84950c6a27520ccc1110992052c3048011051a3efc3e685a3092212640cc88bd1cae28ec78c805c8333004408884c902961e0c304828d14ea22a474b88c70f9a126424884951f7e168c2d085a5114e0a3c45a8f23085a06dc45084f5005a10642b788ad01ae0b8c1a186ad03322c322b7c309054910660a28153027a2292147c011022213241468f651192052c74b88c70e8210f445b85290c121f3424c88a7130e227420483e90bce00e4255841d193e20840a28b0082230044453814b0c1210f445b89870afe227c20c88b3051e22f459184db116a142c745856f00ae04422b7c5bd0afe15bc18186d88b7b142c3c08b230c1216f226dc25f113a00c40e5841708120fa465284af0bce10744508957078e1f841638ed0851f10644598011113e229c21e88b7130e227414788b5194a136c450428f8022227c20c88b302da10f445b84b30a3a229c12f889d0062052c304898716ae0a3c33689cf115201ac31a8b6109c22e3430f86330d1e1dd446346358e761d6c3478635118d0a3e44f86091156282c46487690cd21a5c3478639051d136e0b684b30a3a097c018840907d2179c27b892511d2243c5768085114614fc7b588a48833004444f88a70296182421e88b7130e227426d88bd1646395c4a388a100ae22ac07688b50a16044650386d3086903b612480890062072c20483e9095e179c27f811101da106226dc14b0f060044453889d113e00c4304843d116e156425984db1142015c0b484fb0cba22d45ab8a4b115602241248dd10f5e1e4454388ad06121ad415285a51b86295232ec8a1130e105c6768515104a29943df8a871159136e0a587830022229c304843d116e261c18a81e1116a2d5c28886fb0b42169c6e241e1913e12cc44e8031082e13dc676805b1216040c3d78145030a05e44518cdb1149052e008843d0cf215fc08c814b09920784243860d0516013c7a184b909b6169437744db9e82082225cc4c9087a027c6c3872488430b1c1708209036622b2115c4f90a3a156420b840907d2178c25585130832041441281451be507860f088b30296132400888c50cf2046421e88b7130e22740e582eb0bca08ac45e8e81116a2a8c27e8ced007208f41238899115620f4464422b8022261c46285e503c222cc175889d0396052c264843d116e15643b084f9084222d44e584b9003a08ac46486c309b62184455864d0e6e09e43c486350d2508ae008889d087a22dc46281e11166108445a89cb09f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2bf8011117210e414c88b7130e227431b840b01d2182400588b3022211f445681b7117a2c8c3c08b8b1e4e2eac347823d04e6227c454867701160cd40ea88a105be00bc0b38d37159622bc45a850b1add07567648ec10a1e3cc40168d6f028a05ec45788a5059233c20dbc299002222e421c88b701d2044423e88ad113a002c4598609130e102c2ac81b711420b7c06b816b09f602ec45a8515093e00dc5e886111a661d6c27388c70abe217c24083011a6e22ba0dbc299002222e421c88b701d2044423e88ad113a002c45986090c6e261c2bf83171d9222d427b81b7113e1354027828b1dde3e3c5ba8e971702040c39d87690c9a19dc46388a9028a23240ea833d0a822a1445741b79d9222d424f840b011605b401982231192077c11e8273036e02dc45588af0f56197c3f68e5283bf1da40b6808b081610e445b81df1c56117445788ab0c9a074c1b8824d19d608b2111ce13109237220efc16d087222dc3b483a71d7e117445588a50c9a09346b341b79d9222d4019808b093e102c11e8273016e22ac3d5865f1a72384c4528ebf1191044614c889d001622cc0748609002222e421c88b7130e102c31b857f114e072c0db84d5022222841748035044622f43c08e6b17161a3c451827902ba22ac0ef8677012e186469b80e1115e229436683a90589088e14c800b1166004445c8439116e229c08888a105d203a411180bb1169044600888b908720a6445b81b709aa2274453800b116603a43048637130e08ec45a8039044622f428783c71cd606445c5830f114624ac11e8285115a03744638111115108ee2bf844c8447004445c8439053222dc0db84d5113a229c00588b301d2182431b89870072179c27b849f1c7a20944ab884f0fc2088c69a823d0d323a5c3b488c71b8e2322111c5e70072127c71e8825109e182416382dd05a222b445786b50d4a0a9446481971b920efc3b341b7802222e421c8299116e2274453800b116603a44c3840b113e022c018825f044622d402d8ca5094606dc45088af0606042408184f5028a2492111c6090afe2d5c75a829f03fb144402b400b81d2182400888b908720a6445b889d0c6e261c33c8d550f06227c045800b180a0a24189823b19c2133422d845f116a00cc2d481fd023238644518185023d07f60a28163023e228a08cc5430a822294464817903f9002e14c8011117210e445b80e91aaa227c3c186090afe227420a8987081618dc45381cb001622f45918e57175e1a3c450805704ee26840538677116a05042518a671149002e14c8011117210e445b80e91aaa227c44e88a70062022c2bf8415130e102c25382230232228402b816909f634dc4d088af116a3c842f38f9f0016232208cc0e9062a0462111c559002222e421c8299116e229c07487831aaa18242bf8415058e0464450805705c62684456851514c9046614c8011117210e445b80e91aaa227c44e88a70062022c4c38119116a144414f4119913e105c02d82b9020503a600888b908720a6445b889d130e102c31b86790232231411188b301d222f45918369116a13f414a85e3090e18341db804f05163bbc29b84891f1e10843b782ff118e193446488af0d3e1b0c0e98e02876f0a6444e8295090e18344628987002222e421c88b70cf2046407488bd06d222d42f184fd1646088c4598637113e022c25180330886207c412890b0fda22043d783b7180e231c3bd8bb50d1e08f4139864d18d602dc0538b37114a051429f813c876f022c21c88b7164618dc16382d505c222bc45681b317b208f413980b711560edc0e8865f04590a5614c88c5002222e421c88b70cf2046407488bd06d222d427e8b23113a088c45989870816072c2f282eb00720a5444f81910826229404a849108ea13b436188c9092a22ac13c8d20892b00e40e5824706ee290469a449180720bac2f281cb081623ec384823d048e207c4558c611a422322209c2eb0bca10e445b841317da28b4464873b0eaa15345fd88c6882708f4129824711522b94455429585d613f45b940e98532227411188b3118a19e408c80111172261c2ac876101d2121c3068413116a144c2f18491093e227c027828b020a0424210814502ee0bfc14a88a5115e005c2a18a1889230a644628987002222e433c8119113a03a42438413116a178c27c822311661d84253816d00660a5422182c705c22094456884f203a24bc28f88c6882715fc20944438066184a074c299113a088c4598679023203ac4628011117210e445b89870b0615fc221889f09aa03a445a89cb089b014475a40e9807203a2221c2eb0bca27fa111c2990cf2046400888b9087222dc44e89870afe088c6028e3f04761014209cb571e6d101644f808b116a3d3401982b9828a06140bc88a31aca2292111c299118a19e408c8011117210e445b889d130e102c2bf88a70396179411182b9033222f47db8db1116a22bc01c84fd0d8e0b642764199918a156427c8271058e0bec18388af115a1b1c0cc42b9887222dc31b864d0cb638743b888c88447004445c8439053222dc45388c50cf204644c3889f057222f40c98327058e0bec18388af115a1b1c3538223116a0da6286829e864f040c083850d00b50ae600888b908720a6445b889d114e227c018808b130e23142f281cb0cf2046420586370ab2129c27c8d5d1192) (ReplayFast.packedGroup 6 0xb1c181830f11ba236c1b9833700062b120dbc001036e238c28880511dba0414163830f030605dc46d88cf0b5a234a0dbc00109ee06dc211890d042507a608b88b30022000446a800b11e20fd4465806503d20e2c3b18759074d0e2e000800b11e2235400888cb03d2019408b88b304c217841fa84ed07160e9e47a88eb0a1e269c4f887ce83d30fd40008303061e237446d81c901be07a21c5c001001623c403283f511aa045c45982610bc213b447a803d002214740b68cc519aa139446b8f6f11b608de1b18fb4822f0044000800b087222e4478857f022e127425a84ad0962232c47188eb13e2142c3c2819504172acc4808f4b03ab169c7734117802200040058439117223c446a85e107ea075446680410416232c08b82cf046e23d431385290b4614f43ab873f11c623ac47b850b1506365211bc001046d0b3e000807100de235c75388ce822f010406a83f50002095c12588d711b23a9c1918e71119e237c46981470a5601bc08581170f922cb43c98627033e23d446d830913d1082e21c88b9000223540ea88cd0082004400588f10bc20fd41318065041623ac16788f50b46168439f8145029e23dc469854918110b3e0328001001623c41318237919a010406a83f50d6208dc5d68197033e15bc46d4237858e0b8c1e841d58022000400588f111aa17841fa83151cae23ac0ea87570e9623d447b89e91e42236c46e80df033e07240f488cb1e46063c4718fe109ee108c4ac88fe83d3098c01e806503d1075600084391172004472b88eb0a3a0c5400588f111aa17841fa81d511963c8c0c788e31fc213dc2118459121621b45e988d904ea0f6c46985451b2623da0eac0011cae23ac28e8315001623c41fa8263007a0194276882d11ea187c31586b10ef227a446b88db06ba037c0cf8721175a25ac165814511ba0e2c1ef40118002002c21c88b911e223542f083f511e60044459875f04c20bac1df88e303aa12d42588449088a232c4758ec31f663a0446988cd02a2035402089e118f22bbc58a88db0d36065c57341d58002002c47881d5119a140402083a683ab000421c88b9001623c40ea88eb077e238c17582610ebe17841fa84411d02232c218803d00ca33541d38d0111ae139447a8bad033e236c1b18cfe83ab1d7c00084f9079a283428e83b70426232a008c001087222e4479800b11e223542f083f5002212d425684b10892111446588e311d63ecc74088cd01aa0bbc0208237053e2eb447a819b033e235c46d835d19fd00460008439117223cc00588f111aa17841fa81d511d6004446680d50a020bbc02083f10e8a1d4447b88f50a9208dc16788cb14fe3b0c43b8d7511a6146c467814700de323c7e282230d36066c46d88d706b23ec2167c041000201941678145029e302446942378002092c11b88d887e3010417785010bc2000468188d9046e0fc451842378a020354000823d04c6095c46588d714fe0654761809f1d4e0c8c06388d3119e237c02f81470a56042c4e381108023000421c88b911aa075447588f3001623c42f083f5088215fc11b873b0e8a1d4447b88f50a92149425e8a7f1f663a0443b8d7511c6186c1fe851b119e0114211890b002112f60c983f50002232c193803d00ca0bec18388dd097a236a292c54904c6092c46588d91b621b5c4bd4237800223540ea88eb11e6002c47883f50afe08dc2928db11f663a0446e88e305b22ad2292c1930002232c193803d05f60c1c46e8abb11b508de0008439117223540ea88eb11e6002c47885e107ea11042bf823d04c6095c12588cb11ae236450d8db11f663a04753802d11ba3acc471861b07fa233c16c86e5053221f400841d5800210e445c88f3001623c42f0875d046e233417781d5008205140a985be846f1474000800b087222e447888f30eba13e42ac85e107ea16f411b88cb04e20b1c18388db01be343a11bc51d0002002c21c88b911e21d7427c8559088200f40328b610a4a05140ab88cf046e16fe4698d0307b623622dec00111e61d7427c855904c6095c12588cb11ae23640c7809f04e23a9c6128307119e234c46d814d0d4e3142030c0370bbe018224ac3e9092916ee01c84f70e1116e61f48cd88b6f05a42b38b87109d16ce12e882c8b5f11dc1d8c4730269083611c820d076116b60cf8a7d161516a60b68fa68b4b06c43d045a38a52189c66945a1896a14a43138b8c8b3f0c24532859f1cf514f648a882110d6337c20e44ed8a52189c41644bd8392037c0f44499905a1a3400189ad1af51256258851d0bbe13dc569445989ee011468c85b283d3067c16581e8874f098422c85bb074d038e1b980e2892312f4128868b143a02ca015c0e503a61b1c01544899a722122240c18d1d6d01260248169193d04b60a2812c88b309842ee875f14e217743af82eb14c60e9a226c24f1539108627c8a6e8827059c59843f18b7616fc43743bf895a2b321dbc75f096228344fb43a78ebe0bac51843698a521a7c3138c16859f098c1778b3085731d14592429f8d3e1d444f1401189fa0fc403780db1b82004480b42998bba13f42118825110213a422885b6825b0b1c096429580ca00ec258851d07ea336422c8c9f104219f448a42238d4e0b9c63c41df8d4e0b3c4f141d581aa0bbc020870c836f011464f411181aa0bbc63740e986422452008c61f0b59)) (q (ReplayFast.packedGroup 6 0x14ac2ba82378316233a037c6b1000201c403788d706ce233a101c001087222e476188d308fa236c1cd800b11e20fd422081e911ae096c31587eb1e5107a60a882df0d6228140d8827d0b4a0d9c1fe88cf00a6142c19b811b04061bcc6b787c7037e1b0446e8a1701c5069621c88b9000200440e288f308fa236c02488b30392233416f800d11ea1ac406788cb001623c40f4851b0a3a14ac229845111d6233c761818b06ce234c09088d702a20ca412d81a5128507a621c88b9000200440e288f308fa236c02488b30392233416f800d11ea1ac450280cf11960e6c00588f107ea11042bf8cd511ae06c413e85a507fa014c54182091b1e0c0404f88dd018a032402f8075028a233c19b8ac506d60dd41b988f71d42234a0e4c001038a23cc00688f50d62004450280cf11960124459800b11e20fd42208ec91e1a0ff447585a50a3a1d8c66a88d6801b000400881c511e611f446d8a05019e232c1cd80491166002c47883f50c4e14a43ac86ad067233545d287150f2a235c11e888f001a06c43fd829b058e0b7c104804f119907160088001019e232c1cd80491166002c47883f50bba1d7c0db81c511ea072446d81b30d6e0a9c1b1836511ae233c2958cd483930fd400082e10d4e278c800851d0a56235c47588cf00ea30e20e2c001019e232c0db800b11e20124459875f0bba00441cd83f50d3e189c2948cd511ae06c414f8ccd058e0b84194856c836f3ecc27c88ea819f012445980110002002c47883f500ca09940db88f308fa281446d80df038a23d435881c91d92233401d816705be403c2e080b91662235c47587ad09be0d9c48d88cf066e033a0e4c0df0002002c478826500ca0fd422088e307fa00fc2d288d70c5606943c78f28838b1d642d141b7809222cc000800b11e20994032801107ea177468588f5036e233406a850105da00ec20941b7801623c43af85dd04ca03a446d82e10d4e30544718055022a23ac743850d05fe041446e818702f62b0446788d310fa204458541158a3a05b43eb40e986164072024c011087222e41fa84410002045423e8a0511b6037c07488cd00920b3c0cd88e307fa010c27f8cd9202e20844858197034a235c75388cf0a560c846e0419b850e0c4c50280531506306c5008a55092609b2024c4391172000407488cd0022045423e88db01be002c47883f50882232c032803b0092066c47581c90e76110447a86270a521ab439f87a911ee242c41a85490b7213d46e984bf11c5066e024800101d22334465803b002204541898a05001623c41fa851d02d21d5c14a8caf11ea238c46b86b10335012600080e9119a232c01d80650022045423e88db001623c41fa8441009223ac0db81c911e906de31385290b461ab422b825d04a2224c46b88d90e2a0c8c19888de8093000407488cd0076004408a847d11b60c4c502800b11e20fd428e84fb02d207140248caf0d361ab447188d711ea066e60d8dd7084e1692074c0010022045423e88db01be281400588f107ea11047648e571c7e238c1fe88eb1196177c01f84f713a6108c28e8065032e03a44104115802200040058439117223c42bf88f3022a06dc39d87450eba23dc47585490336079653f81951b2214642bb419b8002004400588f111e606dc3a888f503be236c3ae88eb022a233428084411196066c240806500763f040ad88ce836f00044798115119a140406a800b11e2177400883f5036e0b3c1b488f503be236c4f0851b0a3a14ac4758711119d077e1828730836f00044798115119a140406a8011001623c41fa84411196019401d836911ea066c0db88eb03931204467807f02b614ac6538caf11ad06de28e816916c1066e00088cb119a004400588f10882097412888d711b2329c1ae838d00fe33fc759848111b623ac3538b90822b00044798011001623c41fa8441062238fc46581150ea21d7447a88eb0e62064c2188e8711b6040c08388e301be1a9c016819a822b00040088e3f11960194188800b11e223cc2ee83f5022a00b4755807b185a233c46b852b0c5616ca08ac001002238fc46580650622002c47888f30bba0fd422081151a1623d439888db01be1a9c08b88eb032610c4743810711c6066e27a9013056d045e28e81e4822b00040088e3f11960c4400588f10bba0fd412e825111ae236461680b5071a238c46d88dd09fa0a6406f81de802300040058439117223c41fa88d50bc2004408b88b304c206dc25a84ad0962112446588e311d63a0476188cd11a6035402082e902a22eb40cd819f11ae236c7da832906c60d841a788f5119e237c3ac810b022906de000800b087222e447888d5022e22cc13080110bc206dc46680d500820ba411b88cb03d21cec3b187590e9a23ac47a88f71d861ac4469815119d2238c4f8850b0de61b0436688dd0392214c54080e283d3000400588f103d2003422a8cc283d3000400588f107ea2eb4276819b033e07a21c5c51d02d613ec42a423785d2010406a8001001623c413083f500ca059c5d685a11ede066c0f4c8f511b608dc46b41b7887222e408b88b30022000446a800b11e207a40db873b0ec61d3447588f70a1e29fc0c88ab0836f09842f083f5000206dc4758e810322238c1e38fe1058e0c0c46e81c9146e3f0a0dbc3f5000214740db8005008a3f844718145030605dc76e88cf11a6) (q (ReplayFast.packedGroup 6 0x17428589f11e9610940ea89008257072c2f08439117204ac450803509f6080c11988a502a6240c4fc82c705c6231c4f488ac846702747388d5b115622bc16b8d02840713ec01a84b104ae092c45488ab1d4e39c445188a501a218940a380e11a8e21320d2c4fb0d9227540a9853f114a027420c412b896214740e585e1062a063c7918107020622d427a802d081216ec36489d5103e242c4368bd3115639c409588a480ff10e445c800d114e018444e800b1186261c462807f1d86065445281a5114200d428082ef01c2340c455809f142a017421288c9166a311c12b888311521f0475380f701a2228a0d2c00d114e01fc4628061113a002c46189870afe36c474088af116a0b6427e8039095a210203fc00d118a018400588c3113a261c45e851d096201fc450803505de340c5cb88ab02a6033e73888a480ff003446288bd09f222744c381cb0016230c2f08061087222e40c78271060e0bec45688af13921b1c4408975104a27d44548ced17a60a0445a88ab1506014450940618882003444e800b1186261c44f84b500c2033c450802f034a01fc4628a05062611f445680f1117a08dc45a805907d213fc2dc8c1b121602c44548081114618ac035818d1a9103c606b873b001a2274017800b1186261c0b487570e96231c46486b11e421bd445786c101ca074c16680f10f72200c15982b505220dac45881e1869a1c0203fc1a5001a227c44e80cf114200bc030800b118612d422085010ea21d7446388bd03be120445688a300fe056c0348ca71f82097445441a5801a033c4508061113e002c461889d130e078445e81a5118a0c4c3c28203046e22d42ef8232846f1e141898a05087222e422084bf0a16375c37d8dd30b4e123c78c4233805e12d41f4840909fe16e44908acf016230fc326864f1146229468a88c8840700340f088bd130e227400588c3087222e444f8061019e22840d288c50f0a0c4c50284410afe097412888a91156306c1c68059097e142c6eb8c5d1db2374a0d2c4b5087222e42ee81a511560744044865304a22e0c4dc88a510d2152c0c087ed1e4a04fa0d2c501005e0e3445780e50d8e0b6c37288830f82382464b814503490786006889f113a033c450802f00c2002c46184b5130e147427d81690ace213c426894d0f220784462847d115a035c079801f01ca2eec45781e984a20e3445541e182d2147425a85dd172e071416382e704ba072645680b51151033e030800b001a230c44f84b5087222e4220889d130e033c5028ec91cae22d41fe88bd07d2177c019851d03921d5c46386b10b4a22a4315806b04ba14f20e4c0330bbe10243648c89028a055c45581a587b62292067c0610622002c00688c3113e12d444e8987118a033c39d87450ea21d7446488c7117a3a1c0c988b509fa00cc651890b0f5e03b40e483e5034a0d746f888a8839309bc13d88ab15f222a20d2c3e507c60d7c1ce88a302922292076c23d04ba0f941ae88a8819f00344c3800b118623142ee80610622227c25a889d019e22f474388b509fa10240198ca3191220944558881071a2b8445788c71baa407445640cf801a261c00588c3118a1774030889f096a227427c851d076622d4741807b185a051445188a900d218ac12e844b10590186005800d1186227c25a84391172110444e8987114e17840e58031019e0694450805700c21cec0a088bd01da22d425f89f10a1610bc503848f07ce16ac2d385710aee374c37d851b0a6a05141ec8caf00fe276445440ed839610e445c840901da299c45588a503020f6a0a0c26309f605a43a589cd11920b5c79088ae80c3003444e80310016230c13189870bc212d421c88b90882071445e878500c222d425f89f10a1610bc532848f115a15dc1718145145101862f082630062071445e81cb096a10e445c840901da018453388ab0c9e229405081411191071625a851d09f616da0d2c0cf001a227c44e88a70062002c4618263130e178425a83151cae22f428e81e1116a14444f88f49149205140c28179118e27e445188a50c4e1384034808715bd033e006889f113a10e445c88a70062002c4618263130e072c2f084b5118a033c3a287510eba232446388bd0a920694450850105de267c4e688b502b612fc6ba88a2834b231444f88a7006210e445c8233032622d425f850d1565033e006889d0062002c4618263130e072c2f084b5157a22b406782c7060e2e1428088a0819f00344c3800b1186178444e81cb157a22b439888c70c4e14a462a869f10da21ac48e8a9903da1c540cb8329054100362bf800111de0004006806f9f4a0022024c56309be1592008c5011c350036000800b0afe110421c83f5117223c4008800d093a12d425684b1088e112422288cb11c623ac1cd8a2300a63a047618d91119a234c4598151009223d403788f308fa142c3bb86b111b638943e786f3091e0c0436c857103d214d446b88cf04b63ca419a891680df054400588f10bba1d7c0db8a2713c2237446d82f3203901262bf8d9111663a044668ec311a60544029800b11e21d6402488f308fa142c46d8e2505be1ab419c84930e2a222c449823d0f9603246798236809317740db82ed053d00360088001001610e445c88f1009222cc06788cb038a23cc00688f5039223340d2873b0ec61d3447588f714fe152403782030a36) (ReplayFast.packedGroup 6 0x29fc11e824f04b622ac454809f0362385451788a3115e0344513419b881200dc63840c99d023c3429b88b5118a0b1c18583e90bc612b445686a71f41028603f800d113a0184459800b1186261c28e84b1014222840b584fb0ace21343c880c9118a11f445680d705be0d1a064c16b096217741768a5c8143002c00688c309621474074889f00fe22744c3804f01420c5c7648a53020622d427a814507d22112050c00d01d2227c03f804f0016230c258851d113a018445984391172261c46285dd09f208ac45a8a83144603240cd87d70141066e0a2815902062294163809d1d220ae42a788c881930034074889f00fe013c00588c30962147403088b3087222e44c3823d049e096c45588a9013e06c40648209028a0c2c3eb88ac81d301fc006889d00c222cc21c88b90016230c25a826501d21cec3af87630eb21d3446288bd118e2324502847d0a9222b408a88a102ce00bc06b82df089e22d425f850b0ae235bc29a88af11461fa419b81e2822b281418b8e8881d3003444e80611166002c4618265096a261c08a88a102ce00bc074894d13ea2a2c05c40e9801a03a445e89870016230c44e806111660454450802f03362314132816700fe11f445682df089e22d42858a050f7e204c7028edf01ca231c45783010f9d066e0b382650bba0bb45c387bf1102270a08ac00d01d222f444e80611166002c4618265096a01fc4c38115118a281423e83170a1e1f3c4568ba7118d04561328115116a14347438055020a0b1c18582ff030e05ec45688af114622940e986c706e6039c19b8996822b177413284b5087222e42048c15006630f44908c8905aa232454688ab115e15244fd88a481d3003444e80611166002c4618265130e14740b68495116a03a4450802f09f61a22074c00d00c222cc0b6800b1186099425a807f130e3b2446285dd022a13e4050c8ad13f203a4463407f801a227403088b3087222e400588c3130e229c2f081cb04c201fc050873b0ebe1d8c3a688c5117a232453f8ec30a9222940cd812b83223b3a050c8a704c2072c2f084391172028445e8ec3114a04ac0cdc8a1006a0ba407081511ff207c2095c8a7014222f41308e81116a2a8c46888c5058e0f1a050c5e10a3a12c405088a109f61f7a050c12b118a12c428e82610bc2028445a80511dba1444163830f0606041445688af028a060c0bb88a3114a0cdc06e837312da115456240a18962147413085e1087222e401c84f7092a27540ac80a0825712c428e85e1087222e41758a0d076e13e44a5855d02b22284050c53f0b36229203fc00b001a230c44e8061116610e445c88a704c2261c44f8b690062228403f873b0ebe1d8c3ac874d118a22f446388c909b6143c2a488b5097e27c42b885770f9e14d40a2817b058e0c3c18188a3114a22b44578337010e33c203fc00d087222e4453800b1186227403088b3130e227c5b488a1006212d41308a21118a01fc45e84db0a1e22d44f880a1114a05545468a290f6a0b1c43a87cf19a2189c46340a1914e152c0bd813d064e02841638d03115501fe006800b1186227403088b3130e12d451088c50062178428e816d195a1f1442782c705ba159c45684e10d6a32bc15281b51151018621c88b90882002c00688c3113a261c030807f1c7e2284095873b034a0c4c0cd847d116a22b401b84ad09fe16e406b88250f7e07547619019114a038407980f7028e0b3445188af06be3c84463873f11910756005800d118622f428a87571bae231a0d2c73b1c7e003400588c30afe23143a2875d119222f42a481e48257003421c88b900c201fc71f88a1050e110400588c3113a261c0d28313033611f445a88ad07d200dc25684ff0b72035c41287bf025622f476181950f0a22941f280e101e6051c451835f1806231a095c4ad0bbe10e445c851d02550696006806100fe38fc450889d0016230c4c3857f118a17740d28d91116a0fa401b84ad0b720a644f08825115a22040ef8ae1118d069600689870016230c46285dd087222e4030807f1c7e2284143889d117a145c28e84b1025622d40298a23140e0f9c2d589e104120c14456412b806e069203fc061087222e4005800d118622744c3857f114e072c03f873b025608dc53f8ec3032a395c0ea88a5114222ac0708035012609b445a850b13e2082a136c409095a2a442dc4237887222e4030807f02561cec006889d130e229c0e5800b1186178422088bd09621d5c3a588c711921ac479088af0406228427d82d7046e2294481825711523a9c1ae86430a7508de04e817d0a9e04f2119c00d115e228416b889d01ca22f427d8035130e22d428a85bb0b3e209445687bf177d080e0068f21115e1ac444e898703960c540c78f230e46040c4f488b51162395445685bb05222294165881f01ce0df4157412b8e7600344c3800b1186229c2f0889d118a1d143a8875d1192231c45e88770a9229fc76181950a6a15dc45288a309ea04ac4508519006a0bbc0a38c630f7e2adc71d88ab013e109450a412b8a92003446288a7113a002c46189870afe36c474088af0dae22d416c86c712f6102401c831f115501fe006889d130e10e445c88a70396002c46185e100c201fc09588bd1d86065472b88a51142038401a81d51156340c5e98093058e21a43cf8f4b081222d20eac7851cae06542bf809f142a)))) (q (q (ReplayFast.packedGroup 6 0xc4131878d0bf2308c3f087e3116a2284508848510ea143429f857280ff003403088b70016230c4c3889d1c8619442bf843d082a01fc064831308fa22b40718fdb050e38fc45a88a1006e177c25084ff1f3e035c40f88250f7e066473581950f0a228c1f1814b82962944452414b9ce20e540a54199881622f469c88a51ce23c7c0a5c8ab18d222ba071c00d00fe018445b80c908fa22b41898a05130e2274721840b0016230c44f84a901c622f472b88a1005e046445a8059183622a42ef825d18390466006857f00c222dc21e84151fd1038e254808b0816194407188a1005e05a45ed88af1e420e3446488ab0a8209444c540e38952102c3288ec9116a177c01984f7183a033e59b823d0231032603f800d00c222dc4c3889d1c86102c00588c30ca215fc21e8415118a17740648fdb1c7e22d428c88a1006e128427f8c1d1f3e207c412890b109e21b434180cf117a3ffc46388ed0c520b1c17381c8819f34e464d88a5114639c475388ab048a22a2064c00d130e002c46188c50bba01fc03088b7113a390c2058651113e022c25480c9019e2284017802b115e0be41c688ab03a209446398a9310d21b043f68f25057d033e25485dd08160c440c98e870206041c45a802d09ea3074644825d115622a41c680b5115e35a445640c980160034461889d00c222dc721889f0952022c4c388c50bba01fc2058651117a032406788a1005e326401582c705ce22bc456838d036602d445582a1115212441ab80671145033e45e889f095223142058651080a3a0c03d8179114622942448dae819305140b488a11d063d3203fc00d00c222dc4c3889d1c86102c00588c30ca2229c2f081cb00fe22f40648e571142033c44f84d301c6065445a805d188603a611e8257019601e445440e3801a15fc03088b7087a10545a640cf806a022c25482631a2e346c73b40c9801a018445b88a700fe22f444e89870396002c46185e11c86194446280c90142227c73580cf1146228401a82ef0a0232ec5a28c63047a095c0f787c31152065c51f80791f7627ac46340a189520282064c00d118a018445b88a700fe22f444e89870396002c46185e11c86102c3288145019239ac45180cf11420bbc0a3850110c2229436186c7119222bc2a68d12819f00344628061116e229c03f88bd113a261c0e5800b11861784721840b0ca215fc7408db1116a22bc250814a8193229c44f82631a2e0b1c1778327114101fe006889d130e072c00588c30bc2018445b8e4308161944252807f0192028444f80cf116a3c8c4f888a10c2e038c557868b141e1b0443482c705ae34e44578b291149038e12b824b115222ac75383231ce2228c458879b114903260068987113a002c4618061116e01fc72184a5039617842058651028a032444f80cf116a3c8c4f888a10c2e054c0af88a5114639c47b088ab115a092c1718a0e819f12942f0840b0ca200e42dd8c1d103e092c69c80cf115503260a2826302d233f44508f49116901fe72184a5039617842058651118a01fc050889f0332228401a80c585de3262050c08b0062098c571407f918a390c25281cb0bc2102c328807f113e0664450803505de057c50788a304ae3a9c454407f828a390c25281cb0bc200c41318163157a228c7b088ac80c3003444e800b1186261c21c88b900c222cc03f80e9113e028439d875f0ec61d643a688c5117a231c4648a0508fa3c3453f8ec30d62152445688a1114a0b7c0a880e1018a032445a850b0aee35bc379818b115e1b0445181d306e6038c19b8936819312b40d840c5801a10e445c80e9113e002c461889d00c222cc0508763117a3b0c452807f0ebe231478688a101c2054423e88ad05be1d3446485490eb2231c3588a050e76261c127867b0d0219fc1dc88ab036219d439788b50fba22bc285840303a6270440340a1801a03a444f807f113a018445984391172002c4618987014222f476188a5019222840a880e1034a2314502847d115a0b7c06281b50b6a16c42ef88b50a162a9c45783010f9e231c31385290d5a08aa0dac0c5001a261c00588c300fe03a444f889d087222e405088bd0192228403088b31d8622940a880e1034a231423e88ad05be06d406b8a05041612b42238445116a142c50385ab0b4e078c70480f50036138c0f2822b8672222a105c0c5001a261c00588c300fe03a444f889d087222e405088bd0192228403088b31d8622940a880e1034a231423e88ad05be06d406b8a05036222d42858a070b56169c0f18e0901ea006c26f84e3174a079646387770f9e1bcc18086c1154e22ba0f1c7bf0f2227d4408844d079222ac1b98a2f115d06c601b85b9120a3822062c00d130e002c461807f01d2227c44e84391172028445e80c9114201844598ec3114a054407081a5118a11f445682df036a035c5028a7f047a093c12d88ab1152027c0d88e15018a28bc451805f115e14ac56441b5805a014c70488b50f7e12b441285b8834b003421c88b901d2227c05088bd1d86229444e89870016230c03f80c91142038403088b302a2177428082ed034a2cd446481b501ea13c470d888110fa27d4408844d0f6622ac39788ae836b17743df87c313ea28fc55f41a580fe00344c3889d00c222cc00588c3087222e4074889f014222f406488a11d8622940a885dd033622d451180530a02) (q (ReplayFast.packedGroup 6 0x68c1fc86db0d4613e406c88710372036c1aa88cf0546061435c811d0242087438d83e483cb28fc4ae890683c713fc69d41df8d4617da071c64701c507563518db3109a21f47c441d38eb63fca0e8c4ff1fed072e25b83f90a3a188c24c41c98eba2c220dac0650c46388a0d9c6671e7906c61fc80d500ca005427d84b30a3a1e8c2c688708223068c35183f901d21124229901a815b140406a82ef03461a8c1fc803d047a06cc05681110f7e1f0c5b58a3f036106ce3c98c2b110206c630f86e70e7617120d2c77d1919066e17581a309fa0fe4000825f12fa03c43f0843b12ae20747ce41998a3a21c20c1c043095a30646b0414b835e0a920a0c04307ee035427f85290d521f9a096c521200633da08cc4fd17ad03c61fb81a30be6011408c84e509c603c208cc1a3008a17cc0f987e112ae0fdc0768d7b14ad04561fb81a30be6011425584f716ed03c65528455175903b6552844717d103a6625887081c706bc03c827d1211033e0068580819312fc78c40bb847208d41cf821081430d54091407f861614da030c30b009e0822015c193060e0c9a006c9790017002c0068987113a230c03088b71c8600ac459807f014202ec462847d023222b445a85df0942032444f8f0d1cd62284451815d09fe3e7c16f803719dd0326006889d00c222dc721800b1186028405d88c5023222d425089870bbe01fc23e88ad005622cc2058651011609940198cfd0eb2231c08a88a102ce0b7c56540bb814201fc006889d005622cc4c38061116e390c205800b118619442bf843d082a17743af80bb113e3f6c73588b5114613f406488a102ba066a064c537058e0c2c17f88ad115e1a9c0e986c71c0502ee005800d1186227401588b30ebe261c2ee80a100fe018445b8e430816194421e857f0952099467e88b50996288c79b8eeb114213d41768bb6814301fc006889d005622cc03088b7130e390c205800b1186194445e84a50ec6028423e88ad017622d406484f7113e033c45080d705be00dc24140cf862e013c081818302ee228c452848919ed02ee006807f00c222dc050847d115a22f401588b3087a3b2445082df0175032601989fc8143002c00688c3113a00ac45988bd0ec6018445b8e43094a01fc4c3840b0afe10f420a88c50bba085c27c80a1113e3f6c02788b50a2604240968104814317743b184a508161944132816d19fa31cc45a887310da21a402a885110fa34e46d789ef114a228c1638b6e80ff003444e802b1166261c03088b71c86102c00588c3114e01fc46280a1117a046445a84a115520b1c17480ce81430034050889f00c222dc453807f118a002c461889d005622cc1308e43087a261c3b180c9116a133c4f8823b11420ba405d40a1801a018445b88a700fe23144c3800b1186178444e802b1166390c32880a1117a046445a8c9d194a0b1c067c3c7114102863b1816d014101fe005800d1186227401588b304c2261c0e585e100c222dc72186510ebe0bac68b889f00fe39ac45180c9116a3a04450803502ba338a064c5e1081600e42508c1c80ff003444e89870396002c46185e1005622cc13082eb00c222dc72186510ebe345c44f840b087a22f410b84a519522abc1de88b50d8e1a9c267823b115e22b417a8f168057003403088b7113a15fc21e84151c86002c461898700fe1cec064802b062611f445680cf1fb60a1c71f88b51142075401b85df094213fc7cf80d71cd6065440f882511460f8c3df814a819f03240158313140a003403088b7113a390c00588c3130e227c04584a9019e22f472b8119114222d402c802f0bbe13fc7cf8c1b121622a43d7825d016e02cc6f4814500be379c45140cf801a032403088b7005611f44568313140a01fc00588c3130e227472186510eae03c446388a11bae3b2427a88b50bbe00cc067855a8057032403f800d00c222dc2bf843d082a002c46188c50ea21d7446388bd0056227c7ed8e3f0a323ffa015c00d00c222dc00588c300fe1d44463875d117a14c438888a30192077c45689870bba2274721840b0ca2022c25480e3114200bc01582e7115e07a461140e380160034461889d00c222dc72184a9011601fc3a888c70eba22f429887111146261c2ee80c90e76102c328831103263a1c08380ed020622d427a802d166e110c29f890b1a621ebc65380b300ce22a2064c00d00c222dc4c3889d1c86102c00588c3114e17840e580c901c6227c0a08e570232134c0ca88a1116a017401a84a109fe03a447d876705c6065c45686b50add050600680e3113e03244c3800b1186018445b88a70bc201fc39d889d1c8622f425287570e96231c46486410d62080c7058f211142228c457823309f603444db83fb13e221fa071c0c9001a22744c38061116e229c0e5800b11861784721840b011612a4018826301c622f472b81191142339c45a40e3801a018445b88a70016230c131889d0062390c25480c9130e072c2f0807f0e761d5c0a0855b118e228445a86b1062a144440740c9801a22744c38061116e229c0e5800b1186178403f873b1c86102c328857f118a1d143a8875d1192231c45e86410a62369c38888ad11460b9435380dd0192227c7ff84d3032a13d42ba8e030a9a1b1c45288af012a36c445080351a510326006889d130e072c00588c30bc2018445b8e430816194421e808b0952) (ReplayFast.packedGroup 6 0x4c01d88e3073622fc1fc806111e60c3405688e1017223c42f584ad01aa233427f8141030623d446b8363035e0aa206ac00d019e22fc0008f7500e2110420080130076238c1fc839b00c223cc05688e1017223c42f5860500fe013c4758b5909ee1d8c0e5825b11ad02e63028b4705161994785869711d61dd428e84f7095623d435481d3106a213410940ad80e200040678f7500c223cc186800d08821004009803b11c60e6c45f83f9059e38fc05a83d513d2233446b88f509fe06a4294887080c3033c0008f7500e200342208401002600ec471839b117e0fe435185ef1882235c0d7827d015a238403088f1095a1d7c67d8527058e233402781fe80c302b4470827d035e06dc5a389a50cca1a4c34b80610c7a1cec46688f505da14a44f140ad860a02d201dc40f1dd9004e067800100e2003445f83f91196019400988cd01aa00ec05688f1096a188c07488f316fe237405c88e102ce09941698b3109be2e3205cc071000203a4479830d001a22fc05688f10c46232c25a8013119a00ec06a806507f227a405c88f50b1614a444440e9801a22fc00080ad11e2188c46584b50026233401d80d500ca01c41fc86a30a0217a41b48467185623d446b819706c60a84163830511c2059c1328b30815b00040678f751196003400988cd00760354032844100e2269433280ad061a2dfc07488dd11c20b4c0b3811715a2170447188eb097e3b92056c071134a00047ba88cb001a004c466803b01aa019445f83f911e61a8c28080ad11c2059c1768c7915de14742228529035223ac59888f511ae2c8c11e877b14e902b600088cb0026233401d8071060a02b2009c001019e3dd4465844100e2003445f83f90616004c0168005007e040c4718145081e3b24743899d11e623ac24e84c10d4614742ce88f0802701c41858001019e3dd446580650882003445f83f900263b2447184af022223c431185eb01722384132811d11d6143c2188107028a2e3208ec4af0a3a13dc66240b9800201c400688bf016a0f5405c88d682233b2447186050616110445f866501d2238408b811111d6143c59187811a0a1a5c34786b304fe192a088c4af02da147427b8b8f022216142114117847a093412c88d90462235a088c51d104220945c48e23109e235c30f85670e76372a074c0b505121e0c4f48e1e802701c418580011196019400688bf11e61a8c00988f1096a17a405c88d7035e0a8415283630d7102e631183f9191631042758456802700040678f7511e601c418588cb00ca110400688bf07f2269433280ad11c2004c475843116463a1c47184af1ca220845c4891511ae187c13f869280270c2c2598da50842213c1268259104a236446b8e5103ae06bc00988e2815b033c0008f750cca01c44d2800d117e23cc35188cb07f237ac05a828911d6235c259851d022e2e2439d88210d2e394426088e280e301c4037c00100dd01c607480b901aa03ac056800d019e22fc1fc80011eea235447081a300820ba406d88f300e223ac53f8ec31dca234c471805d02a213fc0788aef04c2091c02f88f10e4a2362038c0011eea003445f80ad0172035446a804101b623cc07488e105d2068c1fc816b09f6221c57788f100e211245a389a311ae0e2c39d8f0e81b7068c1fc80010d4617c40db80db08a6115442d40e981720354056800d019e22fc1fc8001001223547d281a300820b3c3cb801501b623cc18489e907aa23d431685291076222441c85db0be6127427a8aff11c5036e0d183f900021a8c2f881b701d102e605c80ad001a22fc000800911aa23344708fa5022223c42f6826101b623cc1878edd078e238c47584f70ec6072a06dc2610c4617b40d183f90d461d7c06d849d15a90446000800d019e00247d2843d11c2235405688bf07f22d1c33280db11e60c3c4d18edd078e238c47580450be613dc255851d0846209442782130ace1cec1dd8697047a03c206dc1a3000200241fc85f105d606dc08e88eb1d02238c02280f1022208f4123825301b6236446b88cf013e385208ec5f10d46002428e8c4f0ec222044418b6b10a2111c1098566817302b400688bf07f2000400488d5119a3e940d18307031e0b3c38f8103020e238c01684f50be602e44788623095a108c410878b09e2210a05cc3070002033c004800d197a19944d4827101b21ae466781b9043e0a8a056c00d019e22fc00080b901aa002446a88cb1f4a068c0208065036223ac09088f11646047405688e111e6097c1748ee501e2238a090c06503460fe425a85ed0c4622242748c2a823b0004020800d00123e9406788bf034606c44758065087a19943c38b23015a23cc18489e913462cca056c041034603541fc82ef0be202b45d640b9801a033c45f80010012235446588cd087a3e9401e840100ca0474470825f024223cc187819b11c6103c3018511020e10b40a2849d098212fc05c88f111d606d43d6419b8002232c03288d507f2105c257805b134e042447584f51c1a248c7af412184be00340008009087a100401e80cf117e068c7d2846f07f21a8c2f882eb03360f3455288e311d6188c2078e7311e1047600088cb001a00247d2806511aa00f445f81a3119a0fe4183802b11d612cc28e811d11e60f544f488f50c5a045444488e301b614445d488ce823b000400680091f4a147418388bf11aa))) (q (ReplayFast.packedGroup 6 0xede1418b0e8767039401782db01f1070616c81c11a590e9e38d8538873f0bbc4e8439b83861e7a1c5c4fb150d0da6253804912661eda1b3c76302da129c2a18049109e21244a6899b163a03021a7c94d0116030432a801d10650d1e25482650ebe25b41e5859113210ce607284ff0f3e207c57840af838e02ba097c09501c2042c097414d89f6365a041c4f7029a127c04142b78a8e0ada0a5c69302961a5a19ac1511aed0cc62838e9a864f0c7c0f7400f806a003a190c6011bbd0c7e014801b083d0c062f783ef16f10b7e3b08cf712260b3e176819e857317a43a286e6856f05441bd813485671a9c55542a9829a0aa2157c4f918cd0aa627c8082853f070c1248d2f0f6d0a6627b849f15e10a561328af484fb068406b89b684f71d2c32b8b5084db022c01980b684d31994264849a801f17b43738c7f11021644007425780a6181c4c6423b85ae17b401a8e3a846f26ec5a840bd8caa02f211ac4c9051a1a5a119c261127908c63008b5a84571a746b6422384a629f45af42218cce09dc22e421f8d52293a10bc4fb1be9084e2648c0084171b2c6fc42039396130434b41ff89f205b42538f7f13ba36ca0f9c4d11ae507ae1e48813102a27d43ea85af16a1078e252824b0cb2074a0e7c5ed0eb2073a0efc52100da057c67a41d38eba29c42fb41d1872609a20dbc153163d06c62808222816300bc058404b80963cba067c40f019d06ae1f781d0809b01340f1419f81a232d2060c4a9018106662f88c7c824313fc574411782ae25fa08ac4b5195d043e00583ba81e30fa410b40e98eaa074a06fc5e903bd036e1f7811881a71d2c39540b98096043a04cc02f192d01be2648f0e80db13ec5f140658bd20882022c5fd1e15010e26e8f0480831324392403f8bfa07aa01ec50f00d900ee29a8710802b002c45f4001800201ba003c6c5070e2b62002c5e90c4220a44f5400380f20a047dd40018002110421c88b9000600144718979001a100445f83f501be1604357840f000e288c01d88cb00ca005401680cf133a03a421988eb093a23c427a8c26802b000421c88b9088200342008003000a238c2c080070076232c0328a23081e25e445f81ab01be0fd43c587bb002a23c408b8b57119a2bfc0d884f511d637ac78c88e111e6059c0694015800210e445c8441001a1004001800511c61604003803b119601942078979117e1abc0d580df07ea188c25a8c2b111217a428e88f3019223aa003c001000600144718439117200342c0840f12f222fc35781ab01be0fd4220840111aa001c0168041007a23344658a8317be3a04712836f11e223ac27a85db183d001e000800d11aa000c00288e3087222e42c0840f12f222fc35781ab01be0fd42208401000e23c44e58b5706de2bfc27a801500a239cc46588eb00ca066200ac001000600144718439117200342c088d5000e23c45ab89cb06de19942078979117e1abc06f83f508821004466805705c6036c4798f19135223ac10988e0800f25e4001800d117e1abc0d580df07ea000409085ed0c46232c6158597059e1f8c04c88e08007000c00088da800b0fb421c88b90002011400a8005000e00fc02188cb119a25e40068e3f117e04542c088e10d5e03c44788665134a0a2c5a380b91e561a5c479861f0e760b842f7885881e325e400688bf0d5e000400a803f1196011402188cd1c7e238408a8007005a0fb425685eb0c462dac43288810a3a23ac7608537186223ca00ac04507da10e445c8441000225e400688bf01be16040d586af01e2232c03284af0f161e4c00a88210ffa080c10b8e5111e223ac4798665134a37ac591878111c20eec34b829b04fe0cd446b40f192f2003445f86af035610e445c858101be01141f6800101e2233471f88e1022a067c4788665134a2d1c05c8f2b11e6187c2f781fe833f188c2f581fe822b013c27a81b714a623ca078c979001a22fc35781ab087222e42c080df008a0fb400084ff03e623c433289a5168e3cac30f81ff0bde23cc10f80b911c1011600080f1008a2352078c3ed082e000421c88d512f200340cf88bf01be15ec35780f111960194257878b002a208410b820b1ca223ac46689a711e503c600083ed001a25e445f85f301be1abc62088d7087222e42c0819f01b623cc10f88e105ba03c411e8261048e23c446c8665168e268c0d986970c3e1e0408a88ea843f10e445c800d0b0222fc1f68001059e06a400a820311e1087631185ed0b2e320a10bc51d09ee20e20f9c04307ea06ac0f9421389f614740b58c7883e71abc0f9420b89fe078c20d857d10361032104c63d1b9507fe1fb81fe8407188c2f5859683ff2dac6158453106d07ce25686230bd62a840e841e98606041a0e9c33912dd072e13c84b88317062c2ba41b58d4230320d4c6651351068e337854f1b41066e1728b988133067c130809883070d54151414b8eea192a0a0c2850d2d0476142863d0d25045e7ba840f00aa03a2088c6ed029503a62208b57133903561ca839d0da9033e25f899c815b103c5ab8511085901c658c864480c31b042ec401385ee1bda001c96500de01c400680cf117e0fe400084411eea1004009839b0076238c030802d0006010c4668e3f00fe0c2c08488e111d6144c05c851d095618145ac88f111ae188c2f5876312cd018606780011eea01c400684410802) (q (ReplayFast.packedGroup 6 0xc42b789570fc220841f985f10b06028c11e826304aa11bc240843b06aa124435c8d5f032e0a9a051c97908ce114427e84190d460fcc2f88583181611341788eab01b200040cb82ef01d901c6018856f12ae1f8448587af104a220427e84af07e617c4175825f0fd2301c2128bc31aae124c2488483028a120429a8cd6809711f424384190062119c4bc86a307e617c4025846f0c46098c25a819b090601c422780a311660bac3af8aa50d1a25a40ce8bb9028a0584240805f1696124a051c4190062119c0cd848312f21a8c2f88583010e00041778501154a065c0ce80d909020bc41aa844d054e071c35c89cd0076056c24940878a1a3972038c4b50c46119c4bc86a307e6160c27c875d081a071456a88b30002065c18380d88097103c24384670b0617fc2608aff06de13d402b850d020203f402582eb05ca22cc24180d903720d541418070809725e4227851d08fa12cc33284670d46121c2f880ad1166012c22680870d8217543688f8b0576121444183950e8e21441dc8448810f0b0c15f8397072a1554051404b88ce121c2f889790d4612cc28e80ad1166199420c80310556012c04385d90d8a07741d78484815b05b45834087838e00c44bc84670be2160c2028f8b090622044418ab710a207bc6d2819701b222ca025c2ab08ce1b0436a8f8b1102220c55b88510382369424783af1165011e16c8f7e80430fac25985031ebe242c436862304c617d2009c4150026121c23e8459090600840008419009a068423e8031008e113c72b850f019225e44598f3108a20fcc35782dd04be05142578aa508aa012a026c5db0bda17cc23780ad08a1011e4bc86af07e600c425981a1009a011c16382dd059622cc22686cf05820afc16181bf072a123c0f6844901121f840ab8a11177501364bc823d04c6097c23788b30cca268c3c180870d22114430f8aa10a79011e2598aa50c3e188c31684550c6211bc2488799090219944d1877502da1a4414188b28043120c1718047009a048422880c9089e12cc0b481270f7e253455b8dd11a5a008420c4127871625e2064c40f0191048624184af024225e2026c1a1047a098c12f825508de22cc240866513461e0c34882030d2e18f4228849d098a12441f585f3089e1aac28288211ebd004e20a845908fa121c4bc83f3083200c402684510c06021c0fe84bf089e049c24e84c10a3a22cc237816d0c4617b43b18b8d022a25a42a781c5081a017c24082d10926000427a844d06c2049400983a7165d049e2278603010e1064018845912f20fcc18489e9092218b4294821508de17b425a853911ce1d5c43584ed038a2e242be805f00021204093849283fb180c207836f03fa10b210ac6030b0619943c184c11626080a043c26304be092423788b3091e1e0c2608a4a809b11f4243841900620fcc20b85f3095e016c0268001061e15ec0818109089e051427a851d0a7a243c412890b0a7e213c3d78567010e098c12f846f116627a4248820b01df1d04242408797c22eec034808709262dbc224404d895e17cc20c803107e6013427f88211216255c05887af0fc2124c2bf8215089a1b3c16081bf03b6123c124808909e2112c05981ed01de114c2c9883e842b106401881c719420b5c0f788b3032e08522bfc41900620c2417b88b3089a097c2a6457b861e0f1a20ac57b082915f62958069122915de0b387bd1c0915ce27c81b48adf12bc728456d86c20a822aec7770a6a061c5ca418b8a6a062a2adc2dd07d9153e0348161171915360e382d11a5914f627b8d3a8a771a8c4834527806a0ba40b5814d12263822292c24705d613e44f68961120d019634e87510c422a6c032452385de1a743a8800e82ff05fc224450782da1d6c29144f180662cea274c16d097902ee0ed80ba89cb0e844eb417b82f6112226dc0390bf62c1225ec089049a02da0bbc177089112e63688de28187030c22444b78a9a11220bcc179089112660ed81d0892b098c01881570f6d000600088a08927000445144918002231a247c0011155122600088b0890b00044644483800222b2240c001115111f6000889e88df000446144678002231222cc001116d114600088b4889f000445e444d800222ba225c1c31da5026e04d844980022292222c185076d110e1398bf2885f142401b82ed085e036a220c3150eda265221dc4c50f0e35e221cc5490d9637b2219c4b1084d10c607280370a0a2faa008c26505da059c28089c500210f3619b81a10d5e0f32217c905033d109e35185f10eba17dc311824b145510962f982dd03422fa2210c2771aa10ee60ab83b8838309240e0441b84ca2d4220cc0011139105600088c08827024c4dd8684881b12cc0b682650d1a21cc4288a111b0a2f82205c039038606840f64409899219a4204439b80720e6a204c09d14f110162f881a1015e25cc58143fd806e2bc21fdc1c711f10fe626887810af10fde330822c87eb070c7c943f1867e1c521f6c52b01ba0cdc7f840e98a5203a21f4c4ad16f10f9e2578b78864f00e43ed8821064d0f7e2f584a116f10b8617085ef180d0f6e0d3822a87b3037480243d58072036a1e8c6a3185d0f3606e829a87971abc28e83f302d6039406b8c84877f067463d43bd8c5e1c521a1c6a30a3e1d4c31783430e290ce60e6833887771a8c36f40a38146126a1dcc5450091) (ReplayFast.packedGroup 6 0x18c40ce823f1281010e2648665083211340e3845907e6160c200827900861204318819d00de119c35182d90b2e1f8c0f7802d006a072c000406f8b06268c0a5404384f2027c2648665089a10640218ec31ce2139422788b309121474168836d00de268c0d98697023a187c39d84910d520cb438a8895102e0f140a28165018e01d4249406f85a20fcc23386a309f21d8462780ad11021214412806f0032009c072841f00021144207805117bd010e13c809f0992199422683f30832112402184670d460b6405d88b30e0e3a9c24484930a5603540768ccf0d261724049855513e503b62c1861f0c7a124435c83330e2a22445b5819703422bf424140d584f2027c26486650e7608d42e285cb0c7a1084248873d090902ee23382d901ce09e4264837300de1214056873b0eaa171431e8490815b119c3518279099219941f98583012606cc34b811d0c3e1dbc24886b9089e13e4603809d8a521a8c1f9888110f62a645b580e90e2a065c5738482812713242e485ff13e611442a48fa10956113a037c2d90d8a1d247658a430775010e13c809f099219940d489a30d2e1e043b4855504d2175c1068dee808310642438583080211644bc804d00de123c339809f1cc6076c049846f099209e46f78239017615ac1c988b3013a0b04021846713460c0c2ec81b3081e086c02e80408087112424284190d461d2417580430002140401a80e102a22214373404385d61a8c26483f305ea120c0d08043089e155427c82690b923d52021ce810086114424984fd07d9027613c84c9013e19cc2e385d3179e06cc4f981390436031a049ce63090a076c20c809308ce02740008e67089202b416382eb05760e4c45940ad8e8a1a8c1f98419015a113c7408451095a3e82056c7450a3a13e406f85450962303a04ec6a303b6140417782b9110221f455b88111ab2120413581d1047215ac459836b0892098419a409383b61b3c16082c5058e0bf417b8303074a22cc24180010892068401a8151046501be20c84870b06100422c8979009a0fcc037846f0c46092c04988b301aa119c367809d015a0b0206ac24b0c4610640e183f305d61d7c219844f1d86112406a80011d02114401c84ad09fa26ba06ac2eb006a02e60a88cba813b121c1258623083201341f9809d015b0b1c17b8303090600040d086af006a2a9204ec5d50b96106424383f3009a024c459824b0c46070c15f836b013a02b42248ec30752113c242851d0962195c13d823710e6005c00f89570a7a149c2288e9f000102b6056844f0a3a0564258868d10e621442b3814d09ee000476e8450815b121c20c80c9078e11441478000813b0fcc2c1873b0e9a1d643b186f90dea1214248844f09ea1a6c2a48021098e062c24184930342156a049c24b0c46070c04e80ad0baa0afc1b58395072e112424280930cae08b43fb887513721a1c3a58745095a113c23380c908a102b616082bb0da21b3c1b580d5090a119c22487450cae104a04ec2fd05e20bec2338483000200d40cd406f88b20fcc20c8665099201bc2e385c90b96268c2ff82c1058a119c22882c70d4613f404e88b3051a0bc41e784830d2a068430f8843064d027620c8039058e0fcc12380fb01da00040d082f5090501be33284590146114405c88b300de119c36780ad0bae0b04181800109fe0272056c4590cca028c22880b9116602b407c409d883200e404e83f50806209a05cc4190072084c11a80b908ce1cec3c3800105de113c2558cfa81f3028c22880f908ce01be27e806e81f31994051845101f6000407c8b2e81f7106401c84ff013903e620c803907e61cec3c08775089e124428e84f7095618b404e8423000220844128303122a213c08381451b0902b620c80a308a200e433281c308b20fcc27a80ad000202e4459824700de119c181850f089e12ac211842512ae120c3f08d2d03da043c0cb86ed054901be123841900720fcc17586a309b603b43f1819d147e1204373873b00dd02e610982fb046a1e1c13840ad89ea106422880390cca03ac04e8519035222ca051c4c90cca103c1b78aff005a014427a8001013a22cc1098a6d0469027620c82e907ea1f843e08851013a05ac0a880a3089d027626484191c1203ec07084eb08923b0c04e8409089e126c242853f0e9e1582026c3f30b06176c2c385ed0be617c4237845108ce19942648213081e03241b7804d15fe22cc227802d000213d428e816b05d231e406b8483015a113417b86cf17ca008415f848f09220dac1fa82470eb624ea056c2e902d6132433280e501f21efc3e18ab712aa0fd42a6848f047a27cc34b853f1795028e76184488097012c06c40a1854202840dc40718be21efc3e18ab7147e34aa025c1b90d72060a023c173089100863598e948027160c20084150026116423e848708ce160c4bc83f30d461064018804b08a2016c25784fd0ade2084412895711021f84038844f0a3a02e40108b89116611bc2408283015a120c05183550492123c02381970b220a9c71186b900be18f41124047850619942f888431abe187c248877d0d2a36d424685cb093210842268047090902b601885f1020101c62338419006225e4228856f12ae1f84412888109fa17c403888b3015a120c080c1a105ca02bc58181ef0896113436081bf1dd2123a056c46712f2106422880711166))))) (q (q (q (ReplayFast.packedGroup 6 0x116019816d08d9010e20c84f70a3a12ac1f585830086000471f831108fa011424180b509022e244108b790602176c2f5846708de27a414487830c9636d2022c04300020c4420c84f70a3a12ac2ac83eb082e1abc02284670a260c040838821030a20fc06e8492808b1abc02180011c7e11f4188841909ee147425583eb0b062814022883701ba124c0c2804d08de188c2f58b7910422e24711848100be30a2026c2890f0636d41f283b706be192a022c41907d620945bc85850bd62cb4237806900d61e0c24984450901010e20c84f70a3a12ac01b804308ce28145bf844d01ca011424186af059a035c0788f5c808b12ac28e84f70086119c1898419006e0fac2c180b513d21204248864b0d52011441081ab08de0a243c18db4808b18c428e8559107e2e2471180d108fa017c24981891499010e20c83eb0d4617bc1808821107e034406b849309060d5c18280b5054212040cb863110850106227845907d6004c20a8419008625e423384fd0bde011441088250f7e220402688b31bd611bc256806d06220c1417c80010906113401b80e501ae0102036c4670d46188c42181970b06036424181a7090201b436e8dd50d822df4226406d8e761d44248803b06ba124c091857d08f9013623386a30b06013403686bd00ea018422682d50dce0f44371873b0e9211bc36084850cca13144d2854912a21c5c39940758d460b1c179830b0dce0f4422680010e7611bc0728665098a3994118847c80db1a8c03a82c70dce0f44371873b0e9211bc36084850cca13144d2854912a21d94399861f0c7a07dc38c884309020a9c03640758d46018422682d50dce0f44371873b0e9211bc36084850cca13144d2854912a21ccc30f863d0e32210c24082a300db069c241406183b20b0436086d10dba01763a48484809b2a6423385830d7212443168d5f01d2301c0cb8ea90905011623385ef09fa10641f5858307d22de41f3846f093a111c23e86651bd608c4459873b0ef61ae4248809d180e0b1c17685370001010e4bc804316fe281420c83eb082e160c459844d1bd6395c189878508de000431184ad0bd600dc27f81ab10422a64022828720320ca402e84910a521aa410f8715032e01342e8820080bb0ca420c80e513d20d7424184810d5e035c1668a46809b1e14248873f08721212022c90b0f5e2094000846f083211f402c80b117ea124c247803b011209443248491016614a4535805f00d6120c60884808087010c026804508f901365bf841912f211f4226846f1d863c34256844900020544073803705a613fc5b681aa8087281420c83eb0b0601b40268043080625e43b586cb0a9212bc019805d00c211bc578860f04ca242c22487af151901b62578419006602ac5bf8665098a1e0434786970c3e08f4139827f0102192c4bc844d091e120404481cd00d602cc56e87ab0a3614ac3f68493045204941a98488808710645028043009a152436585d903ae25e4030c4af00660fac237848f0c4617ac132805d13622de43ac8821121612442be87af092612f42ae81670001017627a84ff13ca0c5c000404d895e106401983eb12f211bc24286230bd609943a6868d135e21ac27a84ff0afa00042498317030e041a021c0ab140a105c32685cd0086000428783171e621be40c38777083211bc249849104ca14ba021c4af083200cc1f5897908de13fc31185eb04ca3302020c50905b603da009c4150026160c20c8487080211644bc804d008211340e3804308de0174228807500da113c76180c91d0211242338001006a018445982610ebe02e2030c62307e60184049c52b0a52124c01d849080c310642438001006a119c28086a3089a071c2c180610636024c2498147191d024e753803b06ae06e41564061806a119c28086a30b0601843f087db09e6210c06b8091832e0364241407585ae0b4416c800111663c8c233406d89621474261840f083201d4233860300da0dbc57f805109ea00043ef88b3061209f424140758962147421380df0eba13e4247888313e6214449f406d8962147426186230832071c1f986031dba0dbc57f8001005a13d407287df116601843f087c108ae382407b806d00be051406b8493108e120a030cd5903de12040cb81a10122120a02ec4870832071c1f98039095a0174227853d104220944858957110221b43f080611ab207c40f780df090209840cb81a108ce22cc2418309012101861f982c705a20b6416588b308ce120c4f4849111ce079c10f405d882e121c20c81c700c2255c3f0805d058e0b5c16c8001078e119a02ec039082e38ec6ac81f103de123c240823d04c2065c0d0809f1166120c51d835500ba0c1c1504061895a10642438039082e0fcc1f48e510356138c23380011cae0f1c2bd88b3058e120c13081a10439010e243841912f2010422681c70b06100422c804d0cca010c24781dd0126114401c80750352268c459824705a20dc469687e10fb2255c40180a3089e3b0c22480e71d9a0ad4201806081470fcc255853c80eb024c22884c90cca0fcc20c84670d460b6403a8481050a13f4051879d147e2de477f86e709561b04362873b089e12142e285490c7a12446f68c071165028e23384fd05b2106401c81c70b061f0c3f184db03de22cc0cb81a11d4e120c24980d9060e000407280d101ed024e2ff80a280eb) (ReplayFast.packedGroup 6 0xdc40e681771026205440887f310a221f41168cf701be193423a849308de3d5c0bc847f009205b423e4179899e3caa0bbc3c907860594080c32908d2124a078c0f1090e01546c540f1802a113c07880c902021b447318bf908ce0b1424782c705f60bd427c85f1037e22cc24181e5048e068464140f1801222e4242855101f203c405c836b00ea22cc042848f014e19840e1824701fa01441168303020a1fdc23384f503c902764bc800b0b02005400488b9028a05e404e81771166124c23e8521094e060c24285410e9e158c4278849104a0d3c48c846f031211440c5844d0336121c12f803106d1066e5bf805503b20bfc23382c117f20114360836b091e1984396418b802a06042438ec908ce1a8c16a81fe831300cc2038298830722e44bc817708fa129c04e849302f222cc0a2800b0b020054004817308ce1b2c080844d02fa123c3388181090e281476481d7082217620c0c25f0062153448f87b682fb0054126817508a23b24243803105a20a7a0bac4a70066101c1368923053105ce00a8009087e22e427c876119ee213c426884b104a21f454c830108a205d416a8173019211320bac76109f2005435185211f22037c2378c6d07e212420b9c2c705aa2fe42264171896e05ec054416f93461354519414d85e22fe2059c6cb096e2dec05480b30ce205fc053414b89520a520a1c17f096e02e209fc5830b0213744d286630ede1a5a09ec5e909521a0a09dc0a50166033c2a8413985f2076415e4129806a0fbc20385f309fe0e6c40f8ef6824f053c590809882472904696412181ae06844da411d8f4e3db208ac0e1036e04d42758a34822307645ba410f9b421122080cebf089103f674f844881f739c422440f9892e1122078cb93089103b61cc844881d30e8422440d582e21122067c181089103261d4844881770e5422440b9827a1122059c143089102c60948556815b04a42a940a9827e1122052c13b0891028e1d18448813f0e3c224409d82de1122049c1290151022609480a481030eac2244075874a1122039c17d089101be1298d5680db05d4224406b873a1122034c4b90891018616e8af2809b0a146bc4045934a110a021ca11016602dc02f8145023d010613781d70b3100fe2f982e904be2f0a014c6a307de00e427e86e711022adc412831f1a59008e25d80b2803f06741114013851632c2008c41500261164011858308a2103c5118419080225e4020802d00a6015423e80010052113c25f80c9085a119c27a86a3002211bc3328deb11660bb401f86c1003e2d0c6f0873b090a080c368823d0085007e441801f0f820b3c249404388ce0bb422686d501ca152447e8576807f0c842ec848f03b20224126844d01ca15da00fc16705da2204441894d0f822bec04c83b3003e1124226854b02ea2a5c5dd824d091d00464bc84670d4611f41f98419096a17a400888b3008601142418305007d011606b82e713c206c4648873b0e8a053c360848503461122021c09312f100fe23385e908fa12d431189790d460fcc2c180b501b21204040819700d609744318c330a3614ac1948983092500a602080550002014c23e802d12f20fcc20c8a230a3a12cc0b4802915fe13042378115090200fc23385e90eba081464c89e111660b1c05a8482807f05a427d8b7f089a039401f8483061a06bc05a82a111660ca43b1826505a62ce2014c04100aa0004029847d02d225e427d851d0ab200b41f98a23081e10a428b8b7f089a00fc241830d005211bc332804303f207d415286e90bb1010e332830d00de04441014029896625e428e855907e600a408a8265090202d445940419446103c2c180cf133a2634227849d0986122c24684c108fa11bc014823d04ca0944459848f12c6075c6a88bf50bb21bac36a40298c4625e428e84f507e610640148ec916fe00042268169005e2e3408a80690902124c01f8483061a06bc2b6403f8d5e0b3406b8c788053188c4bc851d09ea0fcc20c84670a2e17a43ae882d081a01a4459807b0925008e22c8013082a01044bc84f709560fac20c80431166008c23386a30bde0c043b088251f42220416382d500c21132011c0431166106427b8b7f089a008c1638317061a00041e5848280472dfc22680431166106428e84ab0ab2105c01180010a2a05ac16984310e761d3c69f84848047281402188b3083213dc28e84ab07d6008c41088251216213c3d78029020605142b3873b0ec61d6c237849104120112014c02d009e11f40b68b890a0e13a42b384810922123c39d876304ce3cd4237402396fe113450280431166106427b851d09560fac5bc85870b1617ac2378665009a120c16483ed092601d423e803302da2bc420180230052009c036803f00e612143a783750ace24d4426848f142e0c8436082b480e728142c186cb0ed2398437a8f9903ea312438e8db4807f03f40b7803f08921874242406d916601d423e816d083200cc5bf844d059213dc081844302de123c2248377049a24d430e8989137e1cec242853f09221b2c1d6404d8bd611bc2c28a05008622cc20c84f70a3a12ac1f5804d0f5a1ed4711895500da12045c4807308fa124c03ac04f190101b613f8a73035e013c150847d06c6141c248404d940a12ac022827f14e606bc016804f040211f40eb84e9091d01163328481008a11f4264828b00dd)) (q (ReplayFast.packedGroup 6 0xba4169848700ef2dfc226406182d613ec00a843f117201dc2348fd3023e0ca4248851b0d521d6c497884d10962a6438a862f0b1e120441a836100c101ce0b584fb002a002421f88b905be1a8c1768761092601cc23e80d500ee11a47e9811f0652124428d892f109a212c43e8a991f221c52039c76105da05ac00a8009087e22e4253802f040a02fc67d85db0bd21edc228846f00b305e412c863f09010086001800112f200540058581089e002421f88b90042119c0788059091e03ec076847d0116129c0178169013a08f403984870be2095413181fb090211bc248863f1aa60d743be845b08be08941ee8d25053a06ea039c1691172129c27d8015001210fc1c6844d03aa0ecc24287c3147e037c237877116b901664bc800b0b02000c000802108ce03c428b844f001210fc011848700b200b4017803708fa114403982871446133c0658465086d03c616382db01e2113202cc9790016160400a844f0006000401084670046121c45c8009012e13ec21f805908fa05a40e4846f013a090c24080470926077c39d8747021f1ffc2424047808e3d4204ec1691172129c004843f0f6e308c3d784930f22011c7b0821700c3035c241405992f2002c2c08015089e000c000802108ce008c24386a309f622e4039805908de12942f4875d0cb2077c0e98493048a3a9c2404059850e13ec0058581087e22e426a8351134a12443a981df09263d5c2348f611d4e0f5c67081bd0ba20f4c1004023802a1a8c27d8009087e22e417780350be2070c0f1805908de11f41a884910ea61b9c0ef888109262adc7538d2d047e1202010c003000225e40058581089e00842438023091e0184242809d01fb113407cc2fd01e302ec5fc409d9172198400481c3012e00d400a843f01ca0b5c1c2812900b2048c228847d049608fc267846f1c9a1202030c8b9001225e400585810006000401084870046123c04b8035002a113c27d843f0d963c8422681dd01ca0b5c094845113e2016423e807300c2057c24984691ec20ca424186af01ae068459e406185ae03940e180351c1218643df8403156e176411d866308dd016601a8169053d008e2278009087e22e407d80ed08fa008c249804708d20d2c1af80f90e0a1b2c3b686710e69008e0b484a7006a13ec29080d1004612142a08ead109a1e441c580f3090603940a6844c804705a473186cb0eda19c4226873901ca14fc07989131d5900864bc8015001616042278003000213ec004843f11722dfc5028313089a03940108023028a011c039849308fa1484068808b094e00bc07987b90f8625542af85670a7e11e42a0873b0f3e12140e686cb021e19c424740238046016414380a701720294035855080b3008c18980fd00d6154405c80a7099e014c50f820708ca175c4d5402381da09bc07e402188a2127c010848f01f601645fa4021806e101c04b8338800725e400a800b0b02113c004843f117202740018451080e127c27b80af08ce00845bf8a05062e1134081802d009e0a6423e88251216022c42787af10da018445980f108de17ac096802302ea2f9c02f816309222f34249412d847a03f412880ed091d03f675180f881e31e0c5ae87ff014e154405c4061801210fc45c816d0b5205f43db8dc908de123c11e8e2b090900864bc845109ee00541f788b9093e027400585810012121c2f980391a7620944858957109e21b407888b3004211f40b6825f02e900863f084870016160400a800901fa12440968481033a094c030892909060b1c010412d887e22e403c8fd3092633dc39d876308de135402640fd8016160400a843f11721aa40e78dc7077e11bc242848113461da426a8663028103c600a845107de22e424f8009090e00e427b8d3b12ae1f84412884f0be610fc18a810300b603ec24780f109221aa46e383bf090a1204035876d05020f8a078c5f313d20d44241846f0496102a057c45109ee005436d86a3060217bc2898825020a041c44082c701be1b9c501846f0ea622cc248831106a2016a001c979002a002c2c0844f013a002445c80f1089a04b424380af0926000c4598165030211f4028810509ea14442338761126214ea001c009090e071c005843f1e92119c16c80fd090606ec0b98345065e0d0424884890902027c1918003014e029207ec015090e3d2423385f1001610fc45c83070206041c07e804b01b200b4214847d032e06e40f784a702c635ac0d2846e82e70b6400a85f109f21a8c0d080dd035a0a6c3628801090a28fc06f857308de31b424840af890e113400a8009087e22e423480af11663d247b0835f06b6119c2418491090213e42f882d9036a276c1a140af889a02bc2338511020a014423e816d030102be1da83290db61a8c27c85f10ec2079429d87e310f62a64057836506c21244240851f077902be226848306320684081802d015d04b64bc800b0b020054227809d01e2113421f88b91d06288c76480551166119c08187610d4613e416a830b090604b4249818302ee05cc24784850aa207fc05c809b08f904b667b80dd066e213409687fb1e25060e11e8f5702f211f42678bf682f3093412c8265091e120423784cd036505ce16a84f90ec210fc45c8177091e020405480a50a7e026c23e84a702da05cc2b2849312aa11a440b8d2282ef0b5427c8761002a002421f88b9012e) (q (ReplayFast.packedGroup 6 0x29a015c063090a1b1400a86a30276021406780a9001210fc036848f01f611f4015800101ca1404021888301230ae437186e108de176c39d822080870024017843f11721f043d38c7708e2124c2998042805711f400a8073090e00ac2418031011717c43628d2d0fc6101451f84f509fa0eec228873b0e7a132c54f849080e709bc18881070ad20f8a036c08500c6121400488b9044e018405380e500420004035ce3f090d018e067806b096e02a2030c6610d8a0e14402404d81760d2201fc43f1cd6124c01084871c7e000406882871172002407d848f012e033c00a8b7f0f0a0134189844d090a40641f18385039a1984194809f045a12243f887ef0ff62a640148483059a0a4414b4029862600544f480b509221204354852d0dfe18bc38940219172002407d848f012e10fc7358493002a070c010800101a200d40148467009a121401f82d701f9013603580b2807f1984091836b070a3b8c2264029806a070c04b80cf002a1a8c28080f10be207c43f087e30f8228fc07b86e71f16039422680bb015212dc24286610e52048a010c1c3002a002c72b8e8108ce11442f783d50072255c3f08d2d03da102c1638090802f000c4bc800b0b020054004843f0042134c0bf8e6b092601b4242804d002e0004740803f08a201cc03084870052119c287857b03d2120c2268337038e018a014c5ef05d600a2030c07f00c20cdc2414073847a01cc24782470482121c240804f0d75005e0bf804d087e39ac24984d3002a002445c8017047a01cc24782470482093c243848108de01e459f80cb08ce014c217845080e708f404d80a5018e03a403c84810422094c12d848714c211ba026c36b06f2029404d848e802f02040ae8015001210fc45c8017066e0cfc19d848309221204071848700e60f2439d874d009a11ba039c0351026205455b87c1197234b200bc08102ba005400b83c1089a204c40a8ab70f82067c280846700e62dfc2478487006a0fd2040c2ed013a119a00bc15d01a20b4c07283c1102620543f987c10f96067c70484df005a006c00b80350236121c02f80c307ee123a036c979000610fc0108e6b092605fc00a8009117212dc0a180a9010a026c1b580c90146123c2268489039a0cac040806d0002057416983c1017e204c40a80350fe61f04243822d0452067c32c84810a0211bc5d5846680db01b40314081847a091c1278487027e11ba036c4d30e7604ac2ba84670a621d5424840639d02114400a8061090e0b4401c89391a5901867408451002a3c3429b8467058e1a8c2f784fd12590086001897900161604004843f08fa0084000806100ea018c242808102e1018e0bd803f00da018c2264075847a097c12c8265090e120423789a50c7e134463a406d86ea00fc00a807508ce1a8c36282d500da204443e8de1077613d427e85f1020a114402a848680eb143c0828107005a0b1c18b806d090e204c55b854c80db0f241e181610201018e00a81db00ea01cc5fc82c508ce0b1c17a82ff0d82120c24381a10be2097c4948973077501860bd88b9001211f40458015087e123c053824d014a02e41b5853f096e1214330803f00c2119c031844d00da13d428684510bde2cda036c015020a041c01682c705fe121c034c1c30245018e0e686c5113608b2030c17b0a1e04140f48107005a11341638317039a048c243403f8e921d343a1846708de1244287853107f1008645c800912f211f404580030016160400a802f02ce008423382ed007e123c12680bf089a01843a4875f00c50186045802f02ce093405f844d16120184031c46f090a198c034403f85da25e428080150d46059c004802f0006002c2c0843f117200fc2268e6303b601d424282c50e921b042e386e11102220c4a688250f82036c1678451092601b42998f57023e05e402f8984807f0bb44bc8501002a1a8c0b38009005e000c0058581087e22e41d987bf0f8625344128a3f0182036c237845109a2199c4e5803f0dce1b842f886c5090e12143b78b5c807f1cec3aa868f0c761242010c97908fa059c004802f01d6000c0058581087e22e404e80630e7604b42478073089a039470487bf129a030423789a3004200fc228412d813a059c004802f1172022c00a824d017e11345bf848703860fd43f087d914221fb405b8475045a0dac1bc80b3090902fe07281cd06e2382430c87bf08f62b0a031c09d02ce002401780bf090a02cc1b580810192123c226824d01ca018a05fc09d02ce0024017843f117201842478073089a03941ba8e090f7e1e44408894d0792030412f846f1d8e121a039c6cf03b601d4162406182ce00bc045824d06f219841e48813102a1fcc3e0842b045900fe28584d10f02199c5ae861500ae118c21b402182ce00240178015087e22e420384a309fe2bc401f890b090e1ebc5ae84bd091d000e4bc800b0b02002421f88b9089e000c00084fb004222cc0b5807308ce0274030847d094e00bc06a80bf0f6e13a4060823d04b2123c2378481134618fc0bc8e2b08a212145e88dc881ab002c2c08015001210fc45c873b0ec61d3c3ad846f090a12444d1866318da1174228823d02e901864bc800b0b02000c00080211166113c0398467013a13ec004843f117204a40308493033e244c67b406181aa0182094c00b0b021d8c3a7875b08de12140b78490813b) (ReplayFast.packedGroup 6 0xfc3bf835907ca07e4050805a807f25e400580d9032e119c00a84910d72012c1158d27090100660078001032625e400a86a300161604004843f0032132c2868e83010e00840828107090e120c01682c70be206840cc89290e761f6c5448a9f131e124c2488345053500660078001032625e400a86a30016002421f88b908a20ffc1f785ef0056208440f883f0a360064249808f00762f54241849107b6120200cc51b133622e40048407032625e400585810006025421f810d0a5a12443bf801908de128405e848500521224085803f0086039c22682fb072e2fe201fc37d06fe00fc22681db091d010e00488b90006025421f8133026e052429f8c5f08f900fe1b5837d1daa113200cc77f09a232341a8807d1761003e4bc80150006002421f88b901c2006c01f8493028e003c228803707de353c08c400f887e006c00c89790016160400785ff08dd00fe00d8979002a1a8c735808f031a14cc2348bd508fa120c1948481005e352a00dc97901a201b200cc009000603844bc8015087e22e400c8451006e036c41287bf01ee03cc1738145028e010a00cc009000603844bc800b0b02005445c8095087e132c00d800f08de0884646848f0126120400c848709b21ffc23e8485029e00bc2a38389164203ca00cc5f1006a0bbc11f89b31aad003e004800301c225e40058581002a22e42f48019090a003c3a884910076124c0148489007e1134368839712f200540a68bf902720b1424182c7090e06fc01a8120807f051c07082db002e03d4504812e80530e440f0401786d60df40f08488801f00642428979002a17a4004800301c21a8c21f800f089a0b6c37388830f8203d404c814708fa39ac249400f92f20054351800b0b02002445c83971cc61b445fc8139091e0b1c2438017001d00664bc80150bd2002400180e10d46002c2c088b90a8e1d1432a8019089a00a42478393071a05345fc848709060b1c01a8af7168100a60018979002a1a8c3a288b90a8e17a432a8019089a1c9c058801b087e132c005858100120e2400b8029092214c42ba8145032a11f40178b08805319543a285e90c4200a200dc979002a1a8c00585810006002445c873b0efe1dcc3c384910e06121423786210a8e17a432a8019089a006c2478389002e00a644b85230d822064243401b8e760e4c0ed8bf9058a0b1c1e986c1064a2b5c37f848880330b6c00340178006089c12582510126121c26c847c8007002421f88b912f2002c00a85810006005c45980cf00c6121400c823d007e0004039802908a2018423386a30a0203c4026801b0e761dfc3c3849108de188432a82b9110221ec4fa898f153204f4023847d092603ec296848f0e2a092c1228345090e120424180531afd013651185ff090e11bc131824b012d006e000846701e2018c24280cf00360f8c05d80ed089a123c36280e5039a02147ca401b8002119c0788063090a006c18282f1090e11340e380350d8a039403880f68037000423380f100c612140678483003602ec02683e1090e0ca42f881a1006a0a6c59e895b0ff9006e233844d06361b1407280850122220c3e080f7003600bc7ca809788fa03ec247409185721b84237873d18b21242042c80910161f0451f80f7057200b4017846f019a11f2030c4cb0b021e1428589f1153e15e42308f190ba63e5a014c03f0002006411e8063090a033c00a8009087e22e4203803707de13fc03084670f0a03e422680e50052209477b83df15e2176c237847704421e940e6848e805301cc3df889101ee0b1c16682d707c60f942418487013e0ca47b084890052124a030c03f000213fc00a83ef001200dc20b843f019e01cc031848511721b6c35180f101b614644108825107e220428d82b91a3a11ba01fc019047a018c24280cf002a002421f88b91cae119c351802108a217bc27e802b104a220401f844d01760bec5fc403f8d8a0acc37186dd09060b1c39d873d07ca0d64248402b802a036c1ea8033090e38fc23e4021847a3a04741847d090e0954131848108de18fc0f9401980c612140678015001222e4010836b017603b404f844d091e122404b8661039a08b43fa87f112ae285c01580011cae119c362803f00c20ac400c829101b6120c0438450807f005416382d90206121c016805501b61142015c02106d6002405d844d01da123c0e68063090a22e43308097045a1fd450880cf087e03940158467007e024423e82c7059a0b5c0178483090e04747b080b508e2124c6f48480805703c4030402180c6121400a8009087e04ec015844d029a2fe4026848305f60bf4243800108ce008401a85010332029c39e8745092211bc31d827703e500ae031813b010a033c004802b08ce1e1472b803f0002029c0728091058e0b5c1f1826f090d024621f80cf1cae0004039803f08fa00240178785012203dc70484f509fe056c228809b9512124a048c43f019e395c0008073007e11f4004802f0f0a22e43df87bb129a263c023849302b6261405b8067093a12a42408c8d08dd011e0678015011e011c234848309020ca435781a7053501ce06b80d10087120c7b084928057033c05480630276121400a8009087e1a8c36280430056009400d81cd038e123c24380fb00e611f400085010122220c3e08c7701ee01b624980d7011e120a021c2db05b200042438e3f00e6)))) (q (q (ReplayFast.packedGroup 6 0x18ec2e24023802e113c45c8009080e25e400a8825004600a423384fd060100a60c88979002a0fbc2878f0d020a121c01685f30839008e4128ab7002e113c0c88005116625e40058581002a000c004843f11721284237800708ce143c7868b3f020e121c24082c70be601ba003c4a108de11cc23a819112f200541f786a30bde04641ea802d090e040c14582c705fe04fc22684850e92001a00dc017089e001445989790016160400488b90006025421f84a3003500862878979002a39ac0c88f0d0926041c243857b058e0f34241401b806602dc00cc4bd00ea123a00bc979002a0fbc45c8009080e0014459800b0b02000c2a18159093e13dc0078049109e2124412899b16f20a6418085f3163a119c243837300ed003e0018005116605644bc843f0ec2119c09480d508f900164bc80150006002421f88b9000a005c22883ef001e000472b8315089e006c4128957109e020c00c8493028a055c0158469020611f4241835f06b6013c35784910902121c2f983be803725e427b849f002a0fbc0c48b7908fa17cc0354019802e11444bc8005001e000472b844f09ee22e424f80030a8610fc041855f0926147c0c2860b0921003e4bc8015002e11441f788b90012101c001843f01c213fc01b800f089e006c010847d1cd6124c0a380f30f7e1f0c4128ef707be161c2f9846f1072121c62c852d0921003e00b8451001200dc4bc84ff002a0fbc00188b90a8600640a9800f0bb6083a010c14f09463f240794017800a25e40058581001222e40018095087e27c4010844f0f0a395c26580610a1600040ca80e108fa008c23085710a7e02c479086cb132a113437982c70612049c00b86be8047142c4f88f19086e174c62e8056804300144f88979001616040018009087e22e42a1801900023c8c7a483151d92144423e81450212121c253802d004212140148b2f0046039c22640298e761e0c1b4826308dd008e59786f9089a17341c38989047a098c22e846e8043144422040198006156405688b90a8600144bc800b0b0200540048095087e03840a9800f0032212c4248a991336246409a813100421de401d8489069a00a4011848508de0e24110848e80770df41c0844d1e421212011c36b00520c9424286fd070e034c22686c11d4900861b584910d52008423787570c421c543878329063a1bf4192848880431e0c110820b091e0e242424019801e000c0a9897909f622e42a180050016160421f855f125e00ec24e84a508fa11bc60083510cc603bc248400f92f213ec0018009087e22e428d84eb0a3e1484248849306be382c092847d00be129c5f8400592f2002c2c080150006002421f88b908ce003c227854309f2001400080e102a600fc228802309060b9c06b80f50f86255451f801901be121c2378021051213346a985610a3e124201fc4f9080e00dc24f83ef0bde0a64487882509d63532011c00f000a145c4bc800b0b0200fc23e8023090e288c029828704ae0c144c04023800a00042338979002a002c2c0800f089e13e43518003001210fc01185f1006a0e7c177848f0f8609d451f83310dce11bc39d89cb106100fe4bc801500161604007844f00060014000815308ce002421f88b9094e00bc01f8487004617c417780c5091e07ec23782771dfa124201fc003015602240028001001200bc233897900161604007844f09f210fc45c8305016a1204010811704ba090c237848f0cce0102010c73b0eba1d1c087846e800b000c45c897900161604007844f0a86119c21f8021000a120c183827108fa055c253802b09260abc427894d007e288c02a80b517ea120424780670486023201fc003117225e40058581001e113c2a18021000a120c183827108fa055c23384a7087e00ac24982af109e25340048487009600c424a87b708de08f477e402b830a3d82010c97900161604007844f08ce000c004843f1172114424f802b015e20940c2884f0106124a002c29308ce25e400a800b0b02003c22784f90d46000c004843f117200142ca84e709de1624010848705ca0064440888310f62adc428898f12520a6c11e8329007611f40c78051099e11a4065849300f20d04240403b8a86055c253855e8043150c4bc800b0b02025471f8a231d060c4402a847d028a2fd468884a70abe123c0ec8849089a266c0738382800b119c4bc8015001e113c27c86a3000622e40028e3f00f611f424984a70a42037480182a8800b0a4c4bc801500161604007844f08ce000c004843f1172121c0dd85f105ca068400c8881110621ec4a68ab710a224a411e800509223bf423784a5092a0aa423e8e0b0925001654c84f90d460d0c1ec80050902124c609846e80330b944bc80150be213e435180df0dce15cc2378747092231b4242400f88ce25e40058581002a002445c8003012a10fc00784f509c2140427e800108a2064c0828107007e3a047418021005a0b1c17d848308fa121c22685f101ce302c0e383fb0fc2022c2388a11090a02dc3b981490135003e23389790016160400a8009087e22e400780010326006427784eb007e120c06e84930a6611a408f803b17aa0ca402f84910902069c3178043104200ac228850d0042135c032846e8087064c4bc80150d461f9442182190bde0084228403f8326119c4bc801500160c1c04380d9020611442f7802b1042) (q (ReplayFast.packedGroup 5 0x25e40058581000a22cc0148009117202540aa80170f56266c3f6801b004611d423984a9026a11bc01280330cce3b6c247401b800e114400b87b512aa007c227850d0f5e247400288b312f2002c2c0801500121cec00d846f0ebe099423389f11d922cbc018848680371cec0038451002e1ed44aa801f089e143421f84cb0f5e247400288b312f2002c2c08015000600244e5801b09221d543a18467090a3b245ee8b2f090e08f4018c44d00621532011c0170f6a21d400288b312f2002c2c08015000622e4011847f0a8e121420d846f0cc600ca011c0170f6a21d43d5899b00060014459815512f2002c2c08029002a002445c8095026a009c073882f089a1934019846f02962d4c0114033887e001c22880170f6a255400f844f099625344098003000a22cc0aa89790016160401489cb0036124408984810c7e05e430a86930792119c13f802b85d6121a00fc003000a22cc0aa89791172150c00784a70091005e001800511660554003845112f2002c2c08029001222e404a843f002e113c2a1800f094e0124424899b003e11bc4e58b1d00b202da014c37306ee0dec2268023891e00867318484803f129c2a1897902aa012442789f5002a052c5a98367090a123c1b98e630899005e001800511660554003845112f2002c2c08015001222e404a843f0996143400b84670d46007c2438a231d0e0154163830b05fe10dc0828483089a1184231818701ce0dcc0bc8493066e03741e0881510221f543fd8135053614fc2a3858b0ae212141a3876f08dd007e00b8467087e001c22884cb00060014459815512f2002c2c08015001222e404a85f10062097c17580c1016e11bc23a89cb003612443aa801f090218fc0d9848f06ee01a200dc4cb0a6231b43bd80b11ef9005e001800511660554003845112f2002c2c08015001210fc45c8ec9090e00c412f80c108de00f41178493058e0c3c1818483089a0cdc1b981c71cbd001e00288b30006001c23e801702aa006a00bc8b9000e11f425180090066005c2278979002a0fbc203800b0b02000c21f87ab0f5e242c08c8af11ee6107423384f508de176c2f98781165e121c5ae844d1d9a123a003c017089e105c00288b312f2002c2c080150006002421f88b909a6008c3fe88810042119c35184fd0bde00ac250800708de255c3f0803b090e00e41758b05180e1b9c24784910e7600a201dc979002a1a8c29b828b058e04fc02e86e6805725e400a85ef09fa1a8c26983ef00161604015848700fe14dc24182c705c20f447d0849108de1cec62b402b89fa0c044ab87e10bde00e41758b0519f60f44603848f0e7611bc248802984f2) (ReplayFast.packedGroup 4 0x14c4af8197035e120c357899280270544070813513321f4419b833f06761e442418491090238240718035090d003e00288b30006001c000815112f2002c2c080810052002445c80950a8613ec0078114800f000c4bc800b0b0200144598029002a002445c8095000e114400b847d1d02113c2a18159001e004c23784a50092213c42489f513362d4c09a848f004e039c05e80210899004e4bc800b0b02001c228801708fa3a04227800f0006001445981591172150c0148009012a272c00d801f002611d4024884912aa266c40b81350792039c163844d1dba119c1758111090d007e21f84cf00a208f4349846b08c618fc0658911086e120407f8253008a121a009c01b000e11444e58979002a002c2c0801708fa3a04227800f000600144598159087e133c0288013091e09e4349861f08d6118c31d863f019610dc248848101fe144428f86a9067a0114233802b1115004e00d8003000a22cc4bc800b0b02001c228801708fa3a0422781591172150c0148009012a10fc1138093003e121c7bd846b0025007e4bc8015038608b43fa87f10faa247458e8d2d058e0bac76e84668037001c22889cb12f200540058581002e11f4740844f087e133c02880051166000c2e78667086a2f7c24780930a22119423380130d46149424340178006))) (q (ReplayFast.packedGroup 3 0x2c2c080810012038401488b9012a10fc2678e6b0926004c23789cb002e1ee43c8899b10220adc24286631466124419f83c10ede08f422e4017899e067c70484f5005a00d421b8435090e118c2e78f7a802710fc007844f1cd6124c26780051166000c003800102a225e4005858101020024070802911720254009873b0ebe1d343ac8467090a12444f886cb0a1614c437985710d6614fc2418135066e1f4c3e8899b0f22203470483c1003a19ec3408832802725e40038001087e003c2278e6b0926034400288b3000605440058581010200240708029002a22e404a801308fe07ac130824f04b6121c24784811446) (q (ReplayFast.packedGroup 2 0x160400288b30052001c00080e102a2003c227801708fa004c73584510926101c27f803701a203cc3df87b9104a266c1d883fc802f003c22780051166000c003800102a225e400585810102002407080291172025421f802f0132049c3df8473129a006461f4013801e113c00288b30006001c000815112f2) (ReplayFast.packedGroup 0 0x1087a004400688be8003002445c8003012a10fc4bc800b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38580 : (runProg 6 (evenMask 217) (s38580,get4 s38580 0) p38580).2 = 0 := by rfl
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2105 := (m.upC 40 1 [41, 8] (by decide))
  have Z2109 := (m.upC 40 1 [42, 8] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3896 := (m.shareC 4 0 8 1 (by decide))
  have Z3898 := (m.shareC 4 1 8 1 (by decide))
  have Z3917 := (m.shareC 8 1 16 0 (by decide))
  have Z3918 := (m.shareC 8 1 16 1 (by decide))
  have Z3921 := (m.shareC 8 1 44 0 (by decide))
  have Z3922 := (m.shareC 8 1 44 1 (by decide))
  have Z3925 := (m.shareC 8 1 52 0 (by decide))
  have Z3929 := (m.shareC 8 1 56 0 (by decide))
  have Z3970 := (m.outerC [1, 2, 42] (by decide))
  have Z3992 := (m.outerC [1, 7, 42] (by decide))
  have Z4013 := (m.outerC [1, 11, 42] (by decide))
  have Z4033 := (m.outerC [1, 13, 42] (by decide))
  have Z4052 := (m.outerC [1, 14, 42] (by decide))
  have Z4070 := (m.outerC [1, 19, 42] (by decide))
  have Z4087 := (m.outerC [1, 21, 42] (by decide))
  have Z4103 := (m.outerC [1, 22, 42] (by decide))
  have Z4118 := (m.outerC [1, 25, 42] (by decide))
  have Z4132 := (m.outerC [1, 26, 42] (by decide))
  have Z4145 := (m.outerC [1, 28, 42] (by decide))
  have Z4157 := (m.outerC [1, 31, 42] (by decide))
  have Z4168 := (m.outerC [1, 35, 42] (by decide))
  have Z4178 := (m.outerC [1, 37, 42] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4195 := (m.outerC [1, 41, 42] (by decide))
  have Z4203 := (m.outerC [1, 42, 47] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4206 := (m.outerC [1, 42, 55] (by decide))
  have Z4207 := (m.outerC [1, 42, 59] (by decide))
  have Z4208 := (m.outerC [1, 42, 61] (by decide))
  have Z4209 := (m.outerC [1, 42, 62] (by decide))
  have Z4245 := (m.outerC [2, 7, 42] (by decide))
  have Z4266 := (m.outerC [2, 11, 42] (by decide))
  have Z4286 := (m.outerC [2, 13, 42] (by decide))
  have Z4289 := (m.outerC [2, 13, 50] (by decide))
  have Z4305 := (m.outerC [2, 14, 42] (by decide))
  have Z4323 := (m.outerC [2, 19, 42] (by decide))
  have Z4340 := (m.outerC [2, 21, 42] (by decide))
  have Z4356 := (m.outerC [2, 22, 42] (by decide))
  have Z4371 := (m.outerC [2, 25, 42] (by decide))
  have Z4385 := (m.outerC [2, 26, 42] (by decide))
  have Z4398 := (m.outerC [2, 28, 42] (by decide))
  have Z4410 := (m.outerC [2, 31, 42] (by decide))
  have Z4421 := (m.outerC [2, 35, 42] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4440 := (m.outerC [2, 38, 42] (by decide))
  have Z4448 := (m.outerC [2, 41, 42] (by decide))
  have Z4456 := (m.outerC [2, 42, 47] (by decide))
  have Z4457 := (m.outerC [2, 42, 49] (by decide))
  have Z4458 := (m.outerC [2, 42, 50] (by decide))
  have Z4459 := (m.outerC [2, 42, 55] (by decide))
  have Z4460 := (m.outerC [2, 42, 59] (by decide))
  have Z4461 := (m.outerC [2, 42, 61] (by decide))
  have Z4462 := (m.outerC [2, 42, 62] (by decide))
  intro h43 h73 h117 h121
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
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
  have u45 := (R u73 Z3921 73)
  have u109 := (R u73 Z3922 73)
  have u53 := (R u73 Z3925 73)
  have u57 := (R u73 Z3929 73)
  have u74 := (R u105 (R u73 (R u65 Z441 65) 73) 105)
  have u75 := (R u105 (R u73 (R u65 Z447 65) 73) 105)
  have u77 := (R u105 (R u73 (R u65 Z450 65) 73) 105)
  have u89 := (R u105 (R u73 (R u65 Z452 65) 73) 105)
  have good : Claims4 f s38580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,(R (R (R Z1782 u66 66) u97 97) u106 106),Z2661⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3862,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1241,(R u37 Z1992 37),Z2860⟩,⟨Z611,Z1448,Z2239,Z3135⟩,⟨Z813,Z1588,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3307⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1143,Z1862,Z2745⟩,⟨⟨Z346,(R (R (R Z4013 u43 43) u66 66) u107 107),Z346,Z346⟩,(R (R Z1354 u74 74) u89 89),Z2036,Z2959⟩,⟨(R (R Z720 u74 74) u77 77),Z1507,Z2342,Z3206⟩,⟨Z898,Z1612,(R u113 Z2553 113),Z3341⟩⟩,⟨⟨⟨Z155,Z3710,Z155,Z155⟩,Z1203,Z1924,Z2777⟩,⟨⟨Z396,(R (R (R Z4205 u43 43) u66 66) u107 107),Z396,Z396⟩,(R (R Z1410 u75 75) u89 89),Z2062,Z2999⟩,⟨(R Z775 u75 75),Z1536,Z2390,Z3267⟩,⟨Z941,Z1646,(R u49 Z2591 49),Z3437⟩⟩,⟨⟨⟨Z258,Z3784,Z258,Z258⟩,Z1219,(R u101 Z1955 101),Z2807⟩,⟨⟨Z517,(R (R (R Z4410 u43 43) u67 67) u107 107),Z517,Z517⟩,Z1426,(R u41 Z2119 41),Z3075⟩,⟨Z791,Z1562,Z2458,Z3283⟩,⟨(R (R Z986 u67 67) u81 81),Z1675,Z2635,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,Z1794,Z2665⟩,⟨⟨Z306,Z3868,Z306,Z306⟩,Z1245,(R u101 Z2005 101),Z2864⟩,⟨(R (R Z615 u74 74) u75 75),Z1452,Z2243,Z3158⟩,⟨Z817,Z1592,(R u49 Z2525 49),Z3313⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3660,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1169,Z1881,Z2749⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z4087 u43 43) u66 66) u107 107),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R Z1359 u74 74),Z2040,Z2963⟩,⟨Z724,Z1519,Z2346,Z3218⟩,⟨Z902,Z1617,(R u113 Z2557 113),Z3349⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,Z1207,(R u37 Z1928 37),(R Z2781 u117 117)⟩,⟨⟨Z404,(R (R (R Z4209 u43 43) u66 66) u107 107),Z404,Z404⟩,Z1414,Z2066,Z3017⟩,⟨Z779,Z1547,Z2416,Z3271⟩,⟨Z945,Z1650,(R u113 Z2604 113),Z3455⟩⟩,⟨⟨⟨Z262,Z3826,Z262,Z262⟩,Z1229,(R u101 Z1959 101),Z2821⟩,⟨⟨(R (R Z535 u9 9) u43 43),(R (R (R (R Z4448 u43 43) u67 67) u106 106) u107 107),(R (R Z535 u9 9) u43 43),(R (R Z535 u9 9) u43 43)⟩,Z1430,(R u41 Z2123 41),Z3081⟩,⟨Z795,Z1570,Z2467,Z3295⟩,⟨Z1010,Z1742,Z2639,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1832 u67 67) u97 97) u107 107),Z2669⟩,⟨⟨Z310,Z3877,Z310,Z310⟩,Z1255,(R u101 Z2015 101),Z2888⟩,⟨Z687,Z1456,Z2269,Z3181⟩,⟨Z821,Z1602,(R u49 Z2529 49),Z3333⟩⟩,⟨⟨⟨Z147,Z3675,Z147,Z147⟩,Z1190,Z1886,Z2753⟩,⟨⟨Z375,(R (R (R Z4145 u43 43) u66 66) u107 107),Z375,Z375⟩,Z1382,Z2044,Z2983⟩,⟨Z746,Z1526,Z2369,Z3250⟩,⟨Z922,Z1621,(R u49 Z2577 49),Z3395⟩⟩,⟨⟨⟨Z185,Z3762,Z185,Z185⟩,Z1211,(R u37 Z1932 37),Z2793⟩,⟨⟨Z472,(R Z4289 u67 67),Z472,Z472⟩,Z1418,Z2070,Z3043⟩,⟨Z783,Z1553,(R (R Z2429 u107 107) u109 109),Z3275⟩,⟨Z955,Z1662,(R u113 Z2614 113),Z3463⟩⟩,⟨⟨⟨Z266,Z3830,Z266,Z266⟩,Z1233,(R u37 Z1978 37),Z2831⟩,⟨⟨Z586,(R (R (R Z4459 u43 43) u67 67) u107 107),Z586,Z586⟩,Z1440,(R u41 Z2127 41),Z3097⟩,⟨Z805,Z1577,Z2482,Z3299⟩,⟨Z1014,Z1746,Z2643,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1121,Z1858,Z2673⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,Z1330,(R u101 Z2019 101),Z2892⟩,⟨Z694,Z1461,(R (R Z2273 u106 106) u107 107),Z3193⟩,⟨Z894,Z1606,(R u113 Z2549 113),Z3337⟩⟩,⟨⟨⟨Z151,Z3684,Z151,Z151⟩,Z1199,(R u37 Z1892 37),Z2773⟩,⟨⟨Z379,(R (R (R Z4187 u43 43) u66 66) u107 107),Z379,Z379⟩,Z1404,Z2048,(R (R Z2993 u106 106) u121 121)⟩,⟨Z760,Z1532,(R (R Z2376 u106 106) u109 109),Z3262⟩,⟨(R (R Z932 u66 66) u81 81),Z1634,(R u49 Z2587 49),Z3432⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3776,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1215,(R u101 Z1951 101),Z2797⟩,⟨⟨Z476,(R (R (R Z4356 u43 43) u67 67) u107 107),Z476,Z476⟩,Z1422,Z2074,(R (R Z3051 u107 107) u121 121)⟩,⟨Z787,Z1558,Z2435,Z3279⟩,⟨Z971,Z1668,Z2626,Z3508⟩⟩,⟨⟨⟨Z289,Z3858,Z289,Z289⟩,Z1237,(R u37 Z1988 37),Z2840⟩,⟨Z590,Z1444,Z2235,Z3103⟩,⟨Z809,Z1581,Z2487,Z3303⟩,⟨Z1027,Z1751,Z2647,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1038,Z1784,Z2662⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3863,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1242,(R u37 Z1993 37),Z2861⟩,⟨(R (R Z612 u74 74) u75 75),Z1449,Z2240,(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨Z814,Z1589,Z2522,Z3308⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3654,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1144,Z1863,Z2746⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z4033 u43 43) u66 66) u107 107),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1356 u74 74) u89 89),Z2037,Z2960⟩,⟨(R Z721 u77 77),(R (R Z1513 u77 77) u89 89),Z2343,Z3207⟩,⟨Z899,Z1614,(R u113 Z2554 113),Z3343⟩⟩,⟨⟨⟨Z156,Z3712,Z156,Z156⟩,Z1204,(R u37 Z1925 37),Z2778⟩,⟨⟨Z400,(R (R (R Z4206 u43 43) u66 66) u107 107),Z400,Z400⟩,(R Z1411 u75 75),Z2063,Z3004⟩,⟨(R (R Z776 u75 75) u77 77),Z1537,Z2391,Z3268⟩,⟨Z942,Z1647,Z2600,Z3439⟩⟩,⟨⟨⟨Z259,Z3789,Z259,Z259⟩,Z1220,(R u101 Z1956 101),Z2818⟩,⟨⟨Z518,(R (R (R Z4421 u43 43) u67 67) u107 107),Z518,Z518⟩,Z1427,(R u41 Z2120 41),Z3076⟩,⟨Z792,Z1563,Z2459,Z3284⟩,⟨(R (R Z988 u67 67) u81 81),Z1676,Z2636,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3579,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1044,Z1803,Z2666⟩,⟨⟨Z307,Z3874,Z307,Z307⟩,Z1246,(R u101 Z2006 101),Z2865⟩,⟨Z621,Z1453,Z2266,Z3167⟩,⟨Z818,Z1599,(R u49 Z2526 49),Z3330⟩⟩,⟨⟨⟨Z113,Z3665,Z113,Z113⟩,Z1171,Z1883,Z2750⟩,⟨⟨Z353,(R (R (R Z4103 u43 43) u66 66) u107 107),Z353,Z353⟩,Z1360,Z2041,Z2964⟩,⟨Z731,Z1522,Z2347,Z3232⟩,⟨Z903,Z1618,(R u113 Z2558 113),Z3392⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,Z1208,(R u37 Z1929 37),(R Z2785 u117 117)⟩,⟨⟨Z405,(R (R (R Z4245 u43 43) u67 67) u107 107),Z405,Z405⟩,Z1415,Z2067,Z3030⟩,⟨Z780,Z1548,Z2417,Z3272⟩,⟨Z946,Z1651,(R u113 Z2605 113),Z3456⟩⟩,⟨⟨⟨Z263,Z3827,Z263,Z263⟩,Z1230,(R u101 Z1960 101),Z2822⟩,⟨⟨Z565,(R (R (R Z4456 u43 43) u67 67) u107 107),Z565,Z565⟩,Z1431,(R u41 Z2124 41),Z3088⟩,⟨Z796,Z1572,Z2471,Z3296⟩,⟨Z1011,Z1743,Z2640,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1834 u67 67) u97 97) u107 107),Z2670⟩,⟨⟨Z317,Z3878,Z317,Z317⟩,Z1307,(R u101 Z2016 101),Z2889⟩,⟨Z691,Z1457,(R (R Z2270 u106 106) u107 107),Z3183⟩,⟨Z822,Z1603,(R u49 Z2531 49),Z3334⟩⟩,⟨⟨⟨Z148,Z3677,Z148,Z148⟩,Z1194,Z1887,Z2754⟩,⟨⟨Z376,(R (R (R Z4157 u43 43) u66 66) u107 107),Z376,Z376⟩,Z1384,Z2045,Z2985⟩,⟨Z747,Z1529,Z2370,Z3258⟩,⟨Z924,Z1624,(R u49 Z2578 49),Z3397⟩⟩,⟨⟨⟨Z186,Z3763,Z186,Z186⟩,Z1212,(R u37 Z1933 37),Z2794⟩,⟨⟨Z473,(R (R (R Z4305 u43 43) u67 67) u107 107),Z473,Z473⟩,Z1419,Z2071,(R (R Z3046 u107 107) u121 121)⟩,⟨Z784,Z1555,(R (R Z2430 u107 107) u109 109),Z3276⟩,⟨Z956,Z1664,(R u113 Z2615 113),Z3464⟩⟩,⟨⟨⟨Z267,Z3831,Z267,Z267⟩,Z1234,(R u37 Z1979 37),Z2832⟩,⟨⟨Z587,(R (R (R Z4460 u43 43) u67 67) u107 107),Z587,Z587⟩,Z1441,Z2143,Z3099⟩,⟨Z806,Z1578,Z2484,Z3300⟩,⟨Z1015,Z1748,Z2644,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1131,Z1859,Z2679⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z1333,Z2028,Z2946⟩,⟨Z697,Z1463,Z2329,Z3196⟩,⟨Z895,Z1607,(R u113 Z2550 113),Z3338⟩⟩,⟨⟨⟨Z152,Z3686,Z152,Z152⟩,Z1200,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),Z2774⟩,⟨⟨Z385,(R (R (R (R Z4195 u43 43) u66 66) u106 106) u107 107),Z385,Z385⟩,(R (R Z1407 u75 75) u89 89),Z2049,(R (R Z2995 u106 106) u121 121)⟩,⟨(R (R Z771 u75 75) u77 77),Z1533,(R (R Z2377 u106 106) u109 109),Z3264⟩,⟨(R (R Z933 u66 66) u81 81),Z1636,(R u49 Z2588 49),Z3433⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3780,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1216,(R u101 Z1952 101),Z2804⟩,⟨⟨Z477,(R (R (R Z4371 u43 43) u67 67) u107 107),Z477,Z477⟩,Z1423,Z2075,Z3052⟩,⟨Z788,Z1559,Z2445,Z3280⟩,⟨Z980,Z1670,Z2628,Z3509⟩⟩,⟨⟨⟨Z293,Z3859,Z293,Z293⟩,Z1238,(R u37 Z1989 37),Z2849⟩,⟨Z591,Z1445,Z2236,Z3104⟩,⟨Z810,Z1582,(R u49 Z2490 49),Z3304⟩,⟨Z1029,Z1769,Z2648,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1039,Z1790,Z2663⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,Z1243,Z2002,Z2862⟩,⟨(R (R Z613 u74 74) u75 75),Z1450,Z2241,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨Z815,Z1590,(R u49 Z2523 49),Z3309⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1147,Z1872,Z2747⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z4052 u43 43) u66 66) u107 107),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z1357 u74 74) u89 89),Z2038,Z2961⟩,⟨(R (R Z722 u74 74) u77 77),(R (R Z1515 u77 77) u89 89),Z2344,Z3210⟩,⟨Z900,Z1615,(R u113 Z2555 113),Z3345⟩⟩,⟨⟨⟨Z157,Z3713,Z157,Z157⟩,Z1205,(R u37 Z1926 37),Z2779⟩,⟨⟨Z402,(R (R (R Z4207 u43 43) u66 66) u107 107),Z402,Z402⟩,(R (R Z1412 u75 75) u89 89),Z2064,Z3006⟩,⟨Z777,Z1538,Z2392,Z3269⟩,⟨Z943,Z1648,(R u113 Z2602 113),Z3452⟩⟩,⟨⟨⟨Z260,Z3791,Z260,Z260⟩,Z1221,(R u101 Z1957 101),Z2819⟩,⟨⟨Z520,(R (R (R Z4431 u43 43) u67 67) u107 107),Z520,Z520⟩,Z1428,(R u41 Z2121 41),Z3077⟩,⟨Z793,Z1564,Z2460,Z3292⟩,⟨Z989,Z1677,Z2637,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1070,(R (R Z1810 u33 33) u43 43),Z2667⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,Z1247,(R u101 Z2007 101),Z2866⟩,⟨Z671,Z1454,Z2267,Z3172⟩,⟨Z819,Z1600,(R u49 Z2527 49),Z3331⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,Z1173,Z1884,Z2751⟩,⟨⟨Z367,(R (R (R Z4118 u43 43) u66 66) u107 107),Z367,Z367⟩,Z1372,Z2042,Z2965⟩,⟨Z733,Z1523,Z2348,Z3236⟩,⟨(R Z908 u17 17),Z1619,Z2574,Z3393⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,Z1209,(R u37 Z1930 37),Z2787⟩,⟨⟨Z470,(R (R (R Z4266 u43 43) u67 67) u107 107),Z470,Z470⟩,Z1416,Z2068,Z3032⟩,⟨Z781,Z1549,Z2418,Z3273⟩,⟨Z953,Z1655,(R u113 Z2612 113),Z3458⟩⟩,⟨⟨⟨Z264,Z3828,Z264,Z264⟩,Z1231,Z1976,Z2823⟩,⟨⟨Z571,(R (R (R Z4457 u43 43) u67 67) u107 107),Z571,Z571⟩,Z1432,(R u41 Z2125 41),Z3090⟩,⟨Z797,Z1573,Z2473,Z3297⟩,⟨Z1012,Z1744,Z2641,Z3536⟩⟩⟩,⟨⟨⟨⟨Z61,Z3618,Z61,Z61⟩,Z1111,(R (R (R Z1836 u67 67) u97 97) u107 107),Z2671⟩,⟨⟨Z318,Z3879,Z318,Z318⟩,Z1325,(R u101 Z2017 101),Z2890⟩,⟨Z692,Z1458,(R (R Z2271 u106 106) u107 107),Z3184⟩,⟨Z823,Z1604,(R u49 Z2532 49),Z3335⟩⟩,⟨⟨⟨Z149,Z3679,Z149,Z149⟩,Z1197,Z1888,Z2771⟩,⟨⟨Z377,(R (R (R Z4168 u43 43) u66 66) u107 107),Z377,Z377⟩,Z1385,Z2046,Z2987⟩,⟨Z749,Z1530,Z2371,Z3259⟩,⟨Z927,Z1625,(R u49 Z2579 49),Z3399⟩⟩,⟨⟨⟨Z187,Z3764,Z187,Z187⟩,Z1213,(R u37 Z1934 37),Z2795⟩,⟨⟨Z474,(R (R (R Z4323 u43 43) u67 67) u107 107),Z474,Z474⟩,Z1420,Z2072,(R (R Z3048 u107 107) u121 121)⟩,⟨Z785,Z1556,(R (R Z2431 u107 107) u109 109),Z3277⟩,⟨Z967,Z1665,(R u113 Z2616 113),Z3465⟩⟩,⟨⟨⟨Z287,Z3832,Z287,Z287⟩,Z1235,(R u37 Z1980 37),Z2833⟩,⟨⟨Z588,(R (R (R Z4461 u43 43) u67 67) u107 107),Z588,Z588⟩,Z1442,Z2223,Z3100⟩,⟨Z807,Z1579,Z2485,Z3301⟩,⟨Z1021,Z1749,Z2645,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1133,Z1860,Z2680⟩,⟨⟨Z335,(R (R (R (R Z3970 u43 43) u66 66) u67 67) u107 107),Z335,Z335⟩,Z1348,Z2030,Z2957⟩,⟨(R (R Z718 u74 74) u77 77),Z1469,Z2340,Z3201⟩,⟨Z896,Z1608,(R u113 Z2551 113),Z3339⟩⟩,⟨⟨⟨Z153,Z3688,Z153,Z153⟩,Z1201,(R u101 Z1908 101),Z2775⟩,⟨⟨Z387,(R (R (R Z4203 u43 43) u66 66) u107 107),Z387,Z387⟩,(R Z1408 u89 89),Z2050,(R (R Z2996 u106 106) u121 121)⟩,⟨(R (R Z772 u75 75) u77 77),Z1534,(R (R Z2380 u106 106) u109 109),Z3265⟩,⟨(R (R Z934 u66 66) u81 81),Z1640,(R u49 Z2589 49),Z3434⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3782,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1217,(R u101 Z1953 101),Z2805⟩,⟨⟨Z478,(R (R (R Z4385 u43 43) u67 67) u107 107),Z478,Z478⟩,Z1424,Z2076,Z3073⟩,⟨Z789,Z1560,Z2456,Z3281⟩,⟨(R (R Z983 u67 67) u81 81),Z1673,Z2633,Z3510⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3860,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1239,(R u37 Z1990 37),Z2855⟩,⟨Z609,Z1446,Z2237,Z3105⟩,⟨Z811,Z1584,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57),Z3305⟩,⟨Z1032,(R (R (R Z1779 u66 66) u97 97) u106 106),Z2659,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3577,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1040,Z1791,Z2664⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,Z1244,(R u101 Z2004 101),Z2863⟩,⟨(R (R Z614 u74 74) u75 75),Z1451,Z2242,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨Z816,Z1591,(R u49 Z2524 49),Z3310⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3658,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1148,Z1878,Z2748⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z4070 u43 43) u66 66) u107 107),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1358 u74 74) u89 89),Z2039,Z2962⟩,⟨(R Z723 u74 74),(R (R Z1518 u77 77) u89 89),Z2345,Z3211⟩,⟨Z901,Z1616,(R u113 Z2556 113),Z3347⟩⟩,⟨⟨⟨Z158,Z3715,Z158,Z158⟩,Z1206,(R u37 Z1927 37),Z2780⟩,⟨⟨Z403,(R (R (R Z4208 u43 43) u66 66) u107 107),Z403,Z403⟩,Z1413,Z2065,Z3008⟩,⟨Z778,Z1546,Z2402,Z3270⟩,⟨Z944,Z1649,(R u113 Z2603 113),Z3454⟩⟩,⟨⟨⟨Z261,Z3792,Z261,Z261⟩,Z1228,(R u101 Z1958 101),Z2820⟩,⟨⟨Z529,(R (R (R Z4440 u43 43) u67 67) u107 107),Z529,Z529⟩,Z1429,(R u41 Z2122 41),Z3078⟩,⟨Z794,Z1565,Z2461,Z3294⟩,⟨Z1000,Z1731,Z2638,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1816,Z2668⟩,⟨⟨Z309,Z3876,Z309,Z309⟩,Z1248,(R u101 Z2014 101),Z2887⟩,⟨Z686,Z1455,Z2268,Z3179⟩,⟨Z820,Z1601,(R u49 Z2528 49),Z3332⟩⟩,⟨⟨⟨Z146,Z3674,Z146,Z146⟩,Z1185,Z1885,Z2752⟩,⟨⟨Z374,(R (R (R Z4132 u43 43) u66 66) u107 107),Z374,Z374⟩,Z1381,Z2043,Z2966⟩,⟨Z745,Z1525,Z2349,Z3247⟩,⟨Z920,Z1620,(R u49 Z2576 49),Z3394⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,Z1210,(R u37 Z1931 37),Z2792⟩,⟨⟨Z471,(R (R (R Z4286 u43 43) u67 67) u107 107),Z471,Z471⟩,Z1417,Z2069,Z3034⟩,⟨Z782,Z1550,Z2428,Z3274⟩,⟨Z954,Z1658,(R u113 Z2613 113),Z3460⟩⟩,⟨⟨⟨Z265,Z3829,Z265,Z265⟩,Z1232,Z1977,Z2830⟩,⟨⟨Z577,(R (R (R Z4458 u43 43) u67 67) u107 107),Z577,Z577⟩,Z1433,(R u41 Z2126 41),Z3094⟩,⟨Z804,Z1574,Z2480,Z3298⟩,⟨Z1013,Z1745,Z2642,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1115,Z1837,Z2672⟩,⟨⟨Z319,Z3880,Z319,Z319⟩,Z1328,(R u101 Z2018 101),Z2891⟩,⟨Z693,Z1459,(R (R Z2272 u106 106) u107 107),Z3189⟩,⟨Z883,Z1605,Z2548,Z3336⟩⟩,⟨⟨⟨Z150,Z3680,Z150,Z150⟩,Z1198,Z1889,Z2772⟩,⟨⟨Z378,(R (R (R Z4178 u43 43) u66 66) u107 107),Z378,Z378⟩,Z1395,Z2047,Z2990⟩,⟨Z750,Z1531,Z2375,Z3261⟩,⟨(R (R Z930 u66 66) u81 81),Z1631,(R u49 Z2586 49),Z3422⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3767,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1214,Z1950,Z2796⟩,⟨⟨Z475,(R (R (R Z4340 u43 43) u67 67) u107 107),Z475,Z475⟩,Z1421,Z2073,(R (R Z3049 u107 107) u121 121)⟩,⟨Z786,Z1557,(R (R Z2434 u107 107) u109 109),Z3278⟩,⟨Z969,Z1666,(R u113 Z2617 113),Z3488⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,Z1236,(R u37 Z1981 37),(R Z2839 u117 117)⟩,⟨⟨Z589,(R (R (R Z4462 u43 43) u67 67) u107 107),Z589,Z589⟩,Z1443,Z2234,Z3102⟩,⟨Z808,Z1580,Z2486,Z3302⟩,⟨Z1026,Z1750,Z2646,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3652,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1139,Z1861,Z2734⟩,⟨⟨Z336,(R (R (R Z3992 u43 43) u66 66) u107 107),Z336,Z336⟩,Z1351,Z2035,Z2958⟩,⟨(R (R Z719 u74 74) u77 77),Z1501,Z2341,Z3205⟩,⟨Z897,Z1609,(R u113 Z2552 113),Z3340⟩⟩,⟨⟨⟨Z154,Z3708,Z154,Z154⟩,Z1202,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2776⟩,⟨⟨Z391,(R (R (R Z4204 u43 43) u66 66) u107 107),Z391,Z391⟩,(R (R Z1409 u75 75) u89 89),Z2061,(R (R Z2997 u106 106) u121 121)⟩,⟨(R (R Z773 u75 75) u77 77),Z1535,Z2382,Z3266⟩,⟨Z936,Z1642,(R u49 Z2590 49),Z3436⟩⟩,⟨⟨⟨Z247,Z3783,Z247,Z247⟩,Z1218,(R u101 Z1954 101),Z2806⟩,⟨⟨Z479,(R (R (R Z4398 u43 43) u67 67) u107 107),Z479,Z479⟩,Z1425,(R u41 Z2118 41),Z3074⟩,⟨Z790,Z1561,Z2457,Z3282⟩,⟨(R (R Z985 u67 67) u81 81),Z1674,Z2634,Z3512⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3861,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1240,(R u37 Z1991 37),Z2858⟩,⟨Z610,Z1447,Z2238,Z3109⟩,⟨Z812,Z1586,(R u113 Z2506 113),Z3306⟩,⟨Z1036,(R (R (R Z1781 u66 66) u97 97) u106 106),Z2660,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38580 ok38580)
