import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s54326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153060608667254972) (lf 57349) (lf 57349)) (lf 122608365592731) (lf 106115288719529) (lf 62127843385361)) (node (node (lf 40134926016521) (lf 3391749) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552453) (lf 139101174472877) (lf 123159866572952)) (node (node (lf 26939175854093) (lf 3359031) (lf 26939175854093) (lf 26939175854093)) (lf 130304812884109) (lf 106115691421857) (lf 958569)) (node (node (lf 84626873552489231146975240) (lf 3473785) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030800529) (lf 647245) (lf 111225898279995991998988336))) (node (node (node (lf 9463472261) (lf 2105473) (lf 9463472261) (lf 9463472261)) (lf 53328528793625) (lf 7084382990303170461848) (lf 132506252353681)) (node (node (lf 110512261243017) (lf 3375377) (lf 110512261243017) (lf 110512261243017)) (lf 100617059360903) (lf 35738356146207) (lf 123709890863261)) (node (node (lf 7674566190327676371080) (lf 3424585) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 131403519221927) (lf 7121298999747529801888) (lf 7047028777)) (node (node (lf 6789122479188201341064) (lf 8859074564) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93091568025198314593337380) (lf 14832771277) (lf 9445818464107209818288))) (node (node (node (lf 1543626759) (lf 70926889394241) (lf 1543626759) (lf 1543626759)) (lf 106113677910173) (lf 35738222026805) (lf 5973401623)) (node (node (lf 95118293082253) (lf 3440925) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335497) (lf 106115691372719) (lf 140202833862863)) (node (node (lf 10182981046451145187332) (lf 3359063) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 62125695688745) (lf 5704818693) (lf 7584194605)) (node (node (lf 51131384569883) (lf 11677646894) (lf 51131384569883) (lf 51131384569883)) (lf 101717107859607) (lf 7449731143) (lf 69826975031351))) (node (node (node (lf 7305658333200028598407) (lf 141304224751841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454617) (lf 68723570810925) (lf 66526963769429)) (node (node (lf 43432789794823) (lf 3522857) (lf 43432789794823) (lf 43432789794823)) (lf 12483674283) (lf 7084410014100092207262) (lf 106390194929471084095537184)) (node (node (lf 47830836371463) (lf 3424613) (lf 47830836371463) (lf 47830836371463)) (lf 97318524526737) (lf 99135754527527676485877828) (lf 69826572574799)) (node (node (lf 8117288054694580748428) (lf 15033172052) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279136297) (lf 8781650092566125265038) (lf 136904768684216)))) (node (node (node (node (lf 1089541) (lf 69827243728959) (lf 1089541) (lf 1089541)) (lf 7010483411371519295630) (lf 136901614297257) (lf 114912858284177)) (node (node (lf 110510650499207) (lf 3457285) (lf 110510650499207) (lf 110510650499207)) (lf 94569275629700) (lf 139100905971869) (lf 53332555767885)) (node (node (lf 44532435656717) (lf 3506487) (lf 44532435656717) (lf 44532435656717)) (lf 8707709976289488437388) (lf 141300197744825) (lf 892997)) (node (node (lf 84628054252200188107210760) (lf 3391869) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 32439284441139) (lf 5436448837) (lf 132507192107185))) (node (node (node (lf 10000375941) (lf 70927023841345) (lf 10000375941) (lf 10000375941)) (lf 18143888220177) (lf 9150449853405433495704) (lf 7852466261)) (node (node (lf 42332338626565) (lf 3490065) (lf 42332338626565) (lf 42332338626565)) (lf 100067236438150) (lf 34638576148511) (lf 123160135041180)) (node (node (lf 7674638256168252833928) (lf 3391821) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715651750) (lf 9445602264933327044768) (lf 66527500509225)) (node (node (lf 7969822190145161576584) (lf 9664380944) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 15906480325) (lf 68727597867093))) (node (node (node (lf 4765048839) (lf 70926084087873) (lf 4765048839) (lf 4765048839)) (lf 123705863954585) (lf 33539064504365) (lf 7986667591)) (node (node (lf 112710479093893) (lf 3359007) (lf 112710479093893) (lf 112710479093893)) (lf 128105521160329) (lf 140200686117039) (lf 123160269275294)) (node (node (lf 99516339626117) (lf 3539287) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 13423386756) (lf 8389500973)) (node (node (lf 51131384602653) (lf 12214517814) (lf 51131384602653) (lf 51131384602653)) (lf 101167352037526) (lf 7449731087) (lf 113643749955258445950943288))) (node (node (node (lf 40133315338247) (lf 141304224555201) (lf 40133315338247) (lf 40133315338247)) (lf 1351717) (lf 106115557187741) (lf 66526426865689)) (node (node (lf 96216999387271) (lf 3457325) (lf 96216999387271) (lf 96216999387271)) (lf 90671650296583557193433100) (lf 35738356162593) (lf 123710025212121)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 99135754527527676485877768) (lf 140203907735759)) (node (node (lf 1302559) (lf 17046683732) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 44535523123217) (lf 70926889492573)))) (node (node (node (node (lf 4630585349) (lf 115457138711704186097745982) (lf 4630585349) (lf 4630585349)) (lf 8191210140627843072142) (lf 136902151184565) (lf 123709085556937)) (node (node (lf 84122371432581) (lf 3522821) (lf 84122371432581) (lf 84122371432581)) (lf 30239724216359) (lf 1564735) (lf 53332555702301)) (node (node (lf 44533509398537) (lf 3440961) (lf 44533509398537) (lf 44533509398537)) (lf 61026049810471) (lf 106115557171377) (lf 565285)) (node (node (lf 101715631349911) (lf 3506557) (lf 101715631349911) (lf 101715631349911)) (lf 29140480991253) (lf 6241755205) (lf 141303419347177))) (node (node (node (lf 13221666949) (lf 70927023743073) (lf 13221666949) (lf 13221666949)) (lf 53328528777233) (lf 67623924949035) (lf 6241820693)) (node (node (lf 24740957888517) (lf 3375385) (lf 24740957888517) (lf 24740957888517)) (lf 89464347790445215167578120) (lf 69823216705567) (lf 69825498701911)) (node (node (lf 46731190542357) (lf 3359055) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959233624260750) (lf 5167980613) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 10469687324) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 15906480269) (lf 66528305913909))) (node (node (node (lf 11208302727) (lf 141304359002305) (lf 11208302727) (lf 11208302727)) (lf 88521223381137) (lf 68723570860061) (lf 1777753)) (node (node (lf 1171471) (lf 3490079) (lf 1171471) (lf 1171471)) (lf 8560118005452542083208) (lf 140200551866551) (lf 53332689952801)) (node (node (lf 98966516703364) (lf 3375457) (lf 98966516703364) (lf 98966516703364)) (lf 62126769446957) (lf 43435608825863) (lf 139104396091565)) (node (node (lf 85837127663781805736230924) (lf 12885606464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953558581) (lf 16040730831) (lf 113643749955257345633878072))) (node (node (node (lf 13745036271621) (lf 141303419248833) (lf 13745036271621) (lf 13745036271621)) (lf 29139809902597) (lf 139100906021045) (lf 66526426767385)) (node (node (lf 113811198713999) (lf 3440943) (lf 113811198713999) (lf 113811198713999)) (lf 90673421238057828838834188) (lf 96716463925156082222497824) (lf 141302345441441)) (node (node (lf 100066162573463) (lf 3457393) (lf 100066162573463) (lf 100066162573463)) (lf 106114751766697) (lf 128107668971721) (lf 139654084812974)) (node (node (lf 86441664369572614550798350) (lf 16912449622) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35737953443865) (lf 53331750395977) (lf 114852675792889672658288700)))) (node (node (node (node (lf 2483200005) (lf 140754603065534) (lf 2483200005) (lf 2483200005)) (lf 35736342749213) (lf 106115288604825) (lf 123709085556881)) (node (node (lf 110511187370117) (lf 3424519) (lf 110511187370117) (lf 110511187370117)) (lf 1324087980348203014) (lf 69823350956091) (lf 68725718556701)) (node (node (lf 82209907429036952849072140) (lf 3547567) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 91277957943850287122137102) (lf 141300197728433) (lf 7584161865)) (node (node (lf 101715631349909) (lf 3441023) (lf 101715631349909) (lf 101715631349909)) (lf 64325255864341) (lf 6241755149) (lf 141303419117745))) (node (node (node (lf 1006706695) (lf 70926889590881) (lf 1006706695) (lf 1006706695)) (lf 53330676293657) (lf 104466222637210) (lf 102762974726248130400518164)) (node (node (lf 9887797112474236461060) (lf 3490073) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121824421) (lf 106115691405495) (lf 69825498701855)) (node (node (lf 29139004465157) (lf 3424597) (lf 29139004465157) (lf 29139004465157)) (lf 26941189365777) (lf 4899512325) (lf 136355079848104)) (node (node (lf 1286173) (lf 11274993704) (lf 1286173) (lf 1286173)) (lf 93696104730989123407855654) (lf 6376005711) (lf 7852433461))) (node (node (node (lf 13355835527) (lf 141304358904033) (lf 13355835527) (lf 13355835527)) (lf 123705863938193) (lf 35738221912093) (lf 66526426882121)) (node (node (lf 25840603766799) (lf 3408169) (lf 25840603766799) (lf 25840603766799)) (lf 32438747504683) (lf 105015642808479) (lf 53332287299617)) (node (node (lf 47830836387863) (lf 3490145) (lf 47830836387863) (lf 47830836387863)) (lf 62125695639569) (lf 13826056326) (lf 138554573168812)) (node (node (lf 121506840682645) (lf 13690912844) (lf 121506840682645) (lf 121506840682645)) (lf 35737953558569) (lf 13893165199) (lf 136904835801273))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 3557138469) (lf 106115557138605) (lf 123709622395033)) (node (node (lf 113811198828687) (lf 3424565) (lf 113811198828687) (lf 113811198828687)) (lf 130303739125925) (lf 96718788228421268019740704) (lf 9445746397716005126304)) (node (node (lf 18143619768341) (lf 3375481) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 8560226109437932765320) (lf 70926084186161)) (node (lf 122608365609119) (lf 106115288719541) (lf 53331750395921) (lf 140754468831452))))) (node (node (node (node (node (lf 17314136068) (lf 2089087) (lf 17314136068) (lf 17314136068)) (lf 105014031999119) (lf 106115288719513) (lf 62128917192721)) (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 99517145063557) (lf 139101174472861) (lf 136354476007576)) (node (node (lf 26940249612303) (lf 3408183) (lf 26940249612303) (lf 26940249612303)) (lf 6936768500368374268044) (lf 141300197744829) (lf 860229)) (node (node (lf 84628054144109948558278664) (lf 3506553) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607889) (lf 1695949) (lf 111225898279995991730552880))) (node (node (node (lf 10000343173) (lf 70927023841401) (lf 10000343173) (lf 10000343173)) (lf 35736342749201) (lf 9150449853405433594024) (lf 712789)) (node (node (lf 1155085) (lf 3408145) (lf 1155085) (lf 1155085)) (lf 100067236446375) (lf 69823350956079) (lf 139103322218653)) (node (node (lf 7674638247921714299016) (lf 3457353) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015105904807) (lf 9445602264933595545776) (lf 66528037642313)) (node (node (lf 7969714099905612644488) (lf 8993275910) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93091568007182266614972436) (lf 15906513101) (lf 9445818464106941382832))) (node (node (node (lf 2617368583) (lf 70926621089889) (lf 2617368583) (lf 2617368583)) (lf 123705863954589) (lf 35738222026797) (lf 6376054855)) (node (node (lf 112710479126669) (lf 3473693) (lf 112710479126669) (lf 112710479126669)) (lf 128104984289445) (lf 106115691372703) (lf 123710025097375)) (node (node (lf 86321931657349) (lf 3424599) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 11953868503918762827780) (lf 68727060930637)) (node (node (lf 33537319477269) (lf 12080283700) (lf 33537319477269) (lf 33537319477269)) (lf 105015642742935) (lf 5302181903) (lf 2039929))) (node (node (node (lf 1122313) (lf 141304224751809) (lf 1122313) (lf 1122313)) (lf 123708011454609) (lf 68723570810909) (lf 53332287332377)) (node (node (lf 43433863536647) (lf 3375405) (lf 43433863536647) (lf 43433863536647)) (lf 1417261) (lf 9371810785588751548590) (lf 106390194929471084095471648)) (node (node (lf 47832447049751) (lf 3457381) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849709) (lf 99135164195684672269221896) (lf 69826572574767)) (node (node (lf 8117414157133615939724) (lf 16107044948) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 66524279136281) (lf 1712209) (lf 1153058409375531192)))) (node (node (node (node (lf 872488965) (lf 69827243663455) (lf 872488965) (lf 872488965)) (lf 8191075032088930599054) (lf 136901614297241) (lf 132506252353743)) (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 98967322140804) (lf 139100905906333) (lf 68725987057749)) (node (node (lf 44533509398541) (lf 3522871) (lf 44533509398541) (lf 44533509398541)) (lf 1433647) (lf 106115691323553) (lf 892965)) (node (node (lf 84628054252200188107194376) (lf 3416479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 168229171806259) (lf 6241787981) (lf 141303419363561))) (node (node (node (lf 11074117765) (lf 70927023808625) (lf 11074117765) (lf 11074117765)) (lf 35736342732825) (lf 9150449853405299277976) (lf 5973385237)) (node (node (lf 24740957921293) (lf 3522833) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 69823216705591) (lf 138553297830044)) (node (node (lf 1220629) (lf 3440973) (lf 1220629) (lf 1220629)) (lf 8781442908838841073806) (lf 9445602263833815416992) (lf 136905372803273)) (node (node (lf 7969822190145161560200) (lf 10201235480) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524836) (lf 13758931085) (lf 68727597867061))) (node (node (node (lf 79187223900077411688054791) (lf 141304359002361) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106113677910161) (lf 33539064504349) (lf 5839052823)) (node (node (lf 112711552835717) (lf 3408159) (lf 112711552835717) (lf 112711552835717)) (lf 6789194545579406164104) (lf 140200686117023) (lf 139653010940062)) (node (node (lf 85772108734596) (lf 3178841) (lf 85772108734596) (lf 85772108734596)) (lf 26941055115281) (lf 13691822212) (lf 7315497005)) (node (node (lf 85835946946058649289785356) (lf 12482936890) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 855785096552431766) (lf 100949364644900102929432590) (lf 113643749955258445950812216))) (node (node (node (lf 22541666164743) (lf 141303956250849) (lf 22541666164743) (lf 22541666164743)) (lf 29140078370853) (lf 139101174472891) (lf 66526963769417)) (node (node (lf 113809185431687) (lf 3506477) (lf 113809185431687) (lf 113809185431687)) (lf 90673421238059478307651620) (lf 35738222010401) (lf 123710025179297)) (node (node (lf 100615582834823) (lf 3375473) (lf 100615582834823) (lf 100615582834823)) (lf 106114751783057) (lf 99135754527527676485861384) (lf 140203907735727)) (node (node (lf 52231030448159) (lf 15033172054) (lf 52231030448159) (lf 52231030448159)) (lf 31339638497305) (lf 62128917192783) (lf 68727329235005)))) (node (node (node (node (lf 1409392645) (lf 115457138711701987074490430) (lf 1409392645) (lf 1409392645)) (lf 1318945) (lf 101716973658265) (lf 132505178579145)) (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (lf 25841275035655) (lf 35738356244535) (lf 68725987057693)) (node (node (lf 82208726765350394861289480) (lf 3473729) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 61026049810447) (lf 106115557171361) (lf 13134604257418583506980)) (node (node (lf 119307817394327) (lf 3539325) (lf 119307817394327) (lf 119307817394327)) (lf 64324987412501) (lf 7315497029) (lf 132507057856689))) (node (node (node (lf 13221798021) (lf 70927023743041) (lf 13221798021) (lf 13221798021)) (lf 53330676293661) (lf 105015911211163) (lf 7852433477)) (node (node (lf 42333143932933) (lf 3408153) (lf 42333143932933) (lf 42333143932933)) (lf 89464347826474012186542088) (lf 34638307647519) (lf 53332690001951)) (node (node (lf 29138736029701) (lf 3440975) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 42336097181701) (lf 136355549880520)) (node (node (lf 10604478619) (lf 10603888670) (lf 10604478619) (lf 10604478619)) (lf 846777897163456660) (lf 8707854109071898083468) (lf 8389566549))) (node (node (node (lf 13355786375) (lf 141304358969585) (lf 13355786375) (lf 13355786375)) (lf 106113677893785) (lf 35738221977645) (lf 53332287348809)) (node (node (lf 17043571204103) (lf 3522847) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 105015911243935) (lf 70925010313297)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (lf 62125695672337) (lf 47833655336967) (lf 132507057627309)) (node (node (lf 121506840682651) (lf 13422461000) (lf 121506840682651) (lf 121506840682651)) (lf 31339772813353) (lf 14027448463) (lf 141303956185305))) (node (node (node (lf 22541129293829) (lf 9482770506747171700960) (lf 22541129293829) (lf 22541129293829)) (lf 3557105701) (lf 103916399599773) (lf 103972048137830297584074776)) (node (node (lf 96217938911367) (lf 3195187) (lf 96217938911367) (lf 96217938911367)) (lf 90673421238059478307602444) (lf 96718788228421268288241712) (lf 9445746397716005191888)) (node (node (lf 100065759912070) (lf 3482023) (lf 100065759912070) (lf 100065759912070)) (lf 97318390276241) (lf 128107668906121) (lf 131957436039342)) (node (node (lf 86441664369572614550765582) (lf 17046683734) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 66524816023593) (lf 62127843418185) (lf 114852675792889672121417788)))) (node (node (node (node (lf 4630683653) (lf 140754602934462) (lf 4630683653) (lf 4630683653)) (lf 53328528793629) (lf 136902151184553) (lf 132505178579089)) (node (node (lf 110512261111941) (lf 3457287) (lf 110512261111941) (lf 110512261111941)) (lf 100617059377319) (lf 35738356211759) (lf 68725718491165)) (node (node (lf 82209907429036952849072136) (lf 3260741) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524510375) (lf 141300197728417) (lf 7584161833)) (node (node (lf 119307817394325) (lf 3506559) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 7315496973) (lf 9445818464107210014928))) (node (node (node (lf 1543577607) (lf 70926889590849) (lf 1543577607) (lf 1543577607)) (lf 53330676293649) (lf 103366643761306) (lf 6376071255)) (node (node (lf 86321394720901) (lf 3522841) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402149) (lf 106115691405487) (lf 69825364418639)) (node (node (lf 46731190509573) (lf 3473749) (lf 46731190509573) (lf 46731190509573)) (lf 62125695688749) (lf 5704884293) (lf 1941613)) (node (node (lf 33537051025429) (lf 11543412780) (lf 33537051025429) (lf 33537051025429)) (lf 93696104730989123407855638) (lf 7449747535) (lf 69827109511255))) (node (node (node (lf 11208417415) (lf 141304358904001) (lf 11208417415) (lf 11208417415)) (lf 123708011454621) (lf 68723839311917) (lf 48934106505241)) (node (node (lf 43432789811215) (lf 3424553) (lf 43432789811215) (lf 43432789811215)) (lf 102816082665643) (lf 140200551833775) (lf 70925010214945)) (node (node (lf 30238247673863) (lf 3514795) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446929) (lf 1646665) (lf 131957301805228)) (node (node (lf 103914386137229) (lf 13825114190) (lf 103914386137229) (lf 103914386137229)) (lf 35737953558553) (lf 16040845519) (lf 140754200363224))) (node (node (node (lf 40134925950981) (lf 3219847) (lf 40134925950981) (lf 40134925950981)) (lf 3020201989) (lf 106115557138589) (lf 136904298930329)) (node (node (lf 927837191354310790) (lf 3473717) (lf 927837191354310790) (lf 927837191354310790)) (lf 130304007577765) (lf 96718788228420168508112928) (lf 9445746397715736690848)) (node (node (lf 31338296188951) (lf 3408249) (lf 31338296188951) (lf 31338296188951)) (lf 132503030833297) (lf 8560262138234951729288) (lf 111225898279995991999184976)) (node (lf 87421577519247) (lf 101717107974313) (lf 62127843418129) (lf 140754468831420))))) (node (node (node (node (node (lf 1106053) (lf 70927023792239) (lf 1106053) (lf 1106053)) (lf 122606218043535) (lf 136902151184567) (lf 123709085573321)) (node (node (lf 84122371432583) (lf 3424517) (lf 84122371432583) (lf 84122371432583)) (lf 99517413499013) (lf 103915996946589) (lf 136354006106264)) (node (node (lf 18143082815497) (lf 3424567) (lf 18143082815497) (lf 18143082815497)) (lf 8707709976289488486564) (lf 106115691389105) (lf 860197)) (node (node (lf 84628054252200188107210772) (lf 3539321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8855234388183685070992) (lf 1687756) (lf 111225898279994892218925104))) (node (node (node (lf 11074084997) (lf 70927023841393) (lf 11074084997) (lf 11074084997)) (lf 53328528793617) (lf 9150449853405433594008) (lf 6241853525)) (node (node (lf 15944059559941) (lf 3440913) (lf 15944059559941) (lf 15944059559941)) (lf 95668787273862) (lf 69823350956063) (lf 139103053652125)) (node (node (lf 7674638256168252850316) (lf 3490121) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015105872015) (lf 9445602264933595545760) (lf 66528037642281)) (node (node (lf 7969822190145161576596) (lf 8993292294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93091568025196665124454420) (lf 14027432077) (lf 9445818463007429755056))) (node (node (node (lf 4764852231) (lf 70926621089857) (lf 4764852231) (lf 4764852231)) (lf 88521357598865) (lf 35738222026781) (lf 7986733143)) (node (node (lf 112711552868493) (lf 3490077) (lf 112711552868493) (lf 112711552868493)) (lf 101716705222793) (lf 140200686117047) (lf 140202833862815)) (node (node (lf 99516339658901) (lf 3473751) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 112713432342661) (lf 62129722466349)) (node (node (lf 51129505521685) (lf 12080300084) (lf 51129505521685) (lf 51129505521685)) (lf 104465954168998) (lf 7449862223) (lf 70926621122617))) (node (node (node (lf 13745036271623) (lf 141304224686305) (lf 13745036271623) (lf 13745036271623)) (lf 8264866511433774596240) (lf 106115557187765) (lf 66526426865737)) (node (node (lf 43433863667727) (lf 3391789) (lf 43433863667727) (lf 43433863667727)) (lf 26941055082509) (lf 9371810785588751548574) (lf 106390194929471083827036192)) (node (node (lf 47832446984199) (lf 3506533) (lf 47832446984199) (lf 47832446984199)) (lf 106114751783081) (lf 99135754491495030974873608) (lf 62129856700463)) (node (node (lf 8117414155484147122316) (lf 16643981396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35737953542185) (lf 53331750412361) (lf 69827377979451)))) (node (node (node (node (lf 1409359877) (lf 69826975227967) (lf 1409359877) (lf 1409359877)) (lf 8191210140627843104918) (lf 106115288703145) (lf 123709085573265)) (node (node (lf 110511187370119) (lf 3490053) (lf 110511187370119) (lf 110511187370119)) (lf 98967590576260) (lf 9298023808194401697964) (lf 53332555767837)) (node (node (lf 26940249612297) (lf 3375425) (lf 26940249612297) (lf 26940249612297)) (lf 26941189349391) (lf 141300197744817) (lf 958533)) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 7315529805) (lf 141303419363505))) (node (node (node (lf 13221601413) (lf 70927023808609) (lf 13221601413) (lf 13221601413)) (lf 53328528777241) (lf 67624059232283) (lf 6241820741)) (node (node (lf 42333143965709) (lf 3195157) (lf 42333143965709) (lf 42333143965709)) (lf 89462576903014139050622984) (lf 34638576082975) (lf 1826911)) (node (node (lf 15944596496389) (lf 3457357) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715651726) (lf 1613893) (lf 136905372803241)) (node (node (lf 1269787) (lf 10201251864) (lf 1269787) (lf 1269787)) (lf 103366442524820) (lf 15906611405) (lf 8121131093))) (node (node (node (lf 9597689991) (lf 141304359002353) (lf 9597689991) (lf 9597689991)) (lf 123705863954577) (lf 68723570860085) (lf 7986667543)) (node (node (lf 112711552966797) (lf 3440927) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 105015911309487) (lf 139652943691934)) (node (node (lf 98966516727957) (lf 3211609) (lf 98966516727957) (lf 98966516727957)) (lf 62125695672361) (lf 1630279) (lf 68726792233005)) (node (node (lf 85837127663781805736280084) (lf 12482953274) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465886920854) (lf 14027448519) (lf 113643491687329514818043960))) (node (node (node (lf 40133852209159) (lf 141303956250817) (lf 40133852209159) (lf 40133852209159)) (lf 24741763391493) (lf 103916399665325) (lf 53332287234073)) (node (node (lf 96217938927759) (lf 3522861) (lf 96217938927759) (lf 96217938927759)) (lf 90673421184014633310388236) (lf 35738221944865) (lf 141302345474265)) (node (node (lf 100615985488007) (lf 3408241) (lf 100615985488007) (lf 100615985488007)) (lf 132504104607919) (lf 128106595147973) (lf 132507191861423)) (node (node (lf 86441664234464075638292494) (lf 16107044950) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 66524279119913) (lf 53331750412305) (lf 114852675792889672658419804)))) (node (node (node (node (lf 2483134469) (lf 140203773386943) (lf 2483134469) (lf 2483134469)) (lf 18144022470681) (lf 136901614280873) (lf 114912724066449)) (node (node (lf 110510650499205) (lf 3358983) (lf 110510650499205) (lf 110510650499205)) (lf 30239321546759) (lf 35738356244527) (lf 68725718556749)) (node (node (lf 82209907356971112272592904) (lf 3506497) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 91276186993368266130636814) (lf 141300197728441) (lf 1908841)) (node (node (lf 101715094462601) (lf 3359103) (lf 101715094462601) (lf 101715094462601)) (lf 33538930286613) (lf 5167947789) (lf 141303419347121))) (node (node (node (lf 7231862348606289805445) (lf 70927023611969) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35736342700049) (lf 855787295844155546) (lf 5704818709)) (node (node (lf 42334217674757) (lf 3424537) (lf 42334217674757) (lf 42334217674757)) (lf 89464347826477860678582280) (lf 69823216672815) (lf 69825498701903)) (node (node (lf 46730922074117) (lf 3457359) (lf 46730922074117) (lf 46730922074117)) (lf 26941189365801) (lf 5704851525) (lf 136355549880488)) (node (node (lf 12483526811) (lf 10603905054) (lf 12483526811) (lf 12483526811)) (lf 1499191) (lf 1695823) (lf 8389566517))) (node (node (node (lf 10134610055) (lf 141304358969569) (lf 10134610055) (lf 10134610055)) (lf 123705863938201) (lf 35738221977629) (lf 66526963769431)) (node (node (lf 25839664226311) (lf 3211559) (lf 25839664226311) (lf 25839664226311)) (lf 8560118009301034107016) (lf 140200551866543) (lf 53332555735073)) (node (node (lf 17044108140551) (lf 3440993) (lf 17044108140551) (lf 17044108140551)) (lf 35737416572945) (lf 47834057990151) (lf 139104127393965)) (node (node (lf 86322065875085) (lf 13422477384) (lf 86322065875085) (lf 86322065875085)) (lf 31339772813337) (lf 14966972615) (lf 141303956185273))) (node (node (node (lf 40133315338245) (lf 9482770506747171700928) (lf 40133315338245) (lf 40133315338245)) (lf 2751766533) (lf 139100906021037) (lf 103972048137830297449857048)) (node (node (lf 113810124955783) (lf 3375413) (lf 113810124955783) (lf 113810124955783)) (lf 97318390292645) (lf 96718788228421268288241696) (lf 8302034753247350751392)) (node (node (lf 100066162565254) (lf 3506545) (lf 100066162565254) (lf 100066162565254)) (lf 132503030833321) (lf 8560262142083443769540) (lf 139654017433774)) (node (node (lf 86441664369572064459407374) (lf 1144052852273938518) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 66524816023577) (lf 44535388905489) (lf 114852675792886373586534460)))) (node (node (node (node (lf 4630814725) (lf 1153061708313116862) (lf 4630814725) (lf 4630814725)) (lf 18144022437905) (lf 136902151184537) (lf 123709085524113)) (node (node (lf 92919001391241) (lf 3490055) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 35738356211743) (lf 12839492372788570325020)) (node (node (lf 82209907429036952849055752) (lf 3375433) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 131403519221931) (lf 141300197695665) (lf 8121032777)) (node (node (lf 101715094446217) (lf 3539327) (lf 101715094446217) (lf 101715094446217)) (lf 64325524299813) (lf 100344827939109294114897932) (lf 9445818464107210014896))) (node (node (node (lf 2617319431) (lf 70926889525345) (lf 2617319431) (lf 2617319431)) (lf 88521357631641) (lf 104466155389082) (lf 5973401671)) (node (node (lf 95117487743109) (lf 3375389) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222823) (lf 106115691405471) (lf 52232641437727)) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 46734412128261) (lf 8389533805)) (node (node (lf 33537051025421) (lf 11543429164) (lf 33537051025421) (lf 33537051025421)) (lf 93696104703966975552176150) (lf 5436465167) (lf 69827109511223))) (node (node (node (lf 13355901063) (lf 141304358772929) (lf 13355901063) (lf 13355901063)) (lf 106113677861009) (lf 68723839311901) (lf 66526426882073)) (node (node (lf 43433863553039) (lf 3457321) (lf 43433863553039) (lf 43433863553039)) (lf 11678351531) (lf 140200551833759) (lf 106390194929471084095537232)) (node (node (lf 47830433718279) (lf 3539297) (lf 47830433718279) (lf 47830433718279)) (lf 97318524526761) (lf 57730333810761) (lf 138554371571884)) (node (node (lf 121506572181645) (lf 13825130574) (lf 121506572181645) (lf 121506572181645)) (lf 66524816023607) (lf 14966972559) (lf 140754200363192))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 3557072901) (lf 139101174472885) (lf 136903761928345)) (node (node (lf 1187857) (lf 3506485) (lf 1187857) (lf 1187857)) (lf 130304812916909) (lf 106115691421881) (lf 9445746396616225063072)) (node (node (lf 18143619751945) (lf 3424633) (lf 18143619751945) (lf 18143619751945)) (lf 106114751733905) (lf 8560262142083443769480) (lf 111225898279995991999184944)) (node (lf 105014032031887) (lf 101717107974297) (lf 62128917192777) (lf 140754468700348))))) (node (node (node (node (node (lf 1097860) (lf 70927023595583) (lf 1097860) (lf 1097860)) (lf 122608365592719) (lf 101717107875993) (lf 132505178595529)) (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (lf 98967590600869) (lf 139100905971885) (lf 1810525)) (node (node (lf 26940249612301) (lf 3473719) (lf 26940249612301) (lf 26940249612301)) (lf 8707655931444491223180) (lf 106115691389089) (lf 958573)) (node (node (lf 84628054252196339615170568) (lf 3375485) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8855301943827497320592) (lf 1679437) (lf 141303419363565))) (node (node (node (lf 13221568645) (lf 70927023841377) (lf 13221568645) (lf 13221568645)) (lf 53330676293663) (lf 9150418326558640242840) (lf 5973385285)) (node (node (lf 24740152582149) (lf 3457297) (lf 24740152582149) (lf 24740152582149)) (lf 100066833784966) (lf 34638576148527) (lf 138553499295948)) (node (node (lf 7674638256168252850312) (lf 3539273) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7010555477762724118670) (lf 9445602264933595480224) (lf 62129453998121)) (node (node (lf 7969822186296669536392) (lf 9664364560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93091568025198314593222676) (lf 14832738501) (lf 8389599349))) (node (node (node (lf 2617434119) (lf 70926620958785) (lf 2617434119) (lf 2617434119)) (lf 106113677910169) (lf 68723839311931) (lf 6376054807)) (node (node (lf 95118293049477) (lf 3522845) (lf 95118293049477) (lf 95118293049477)) (lf 128105521225897) (lf 106115691307167) (lf 140202699514015)) (node (node (lf 99516071190661) (lf 3490135) (lf 99516071190661) (lf 99516071190661)) (lf 62125695688721) (lf 13691846853) (lf 8389501005)) (node (node (lf 51129505521677) (lf 12214501430) (lf 51129505521677) (lf 51129505521677)) (lf 104465954168982) (lf 6375989263) (lf 113643749955258445950943320))) (node (node (node (lf 22541129293831) (lf 141304224686273) (lf 22541129293831) (lf 22541129293831)) (lf 8265006124671624773784) (lf 106115557187757) (lf 48933972287513)) (node (node (lf 87420906365063) (lf 3440941) (lf 87420906365063) (lf 87420906365063)) (lf 33538393350157) (lf 1581121) (lf 106390194929469984315408416)) (node (node (lf 87421443301511) (lf 3539301) (lf 87421443301511) (lf 87421443301511)) (lf 97318524493969) (lf 99135754527523827993837576) (lf 69826438094895)) (node (node (lf 8117414157133615890572) (lf 16912449620) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35737953542169) (lf 62127843434569) (lf 2072701)))) (node (node (node (node (lf 2483101701) (lf 115457138711704186634616894) (lf 2483101701) (lf 2483101701)) (lf 8191210140627843104910) (lf 106115288703129) (lf 132505178595473)) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (lf 1368103) (lf 9298010295745849426076) (lf 68725987057741)) (node (node (lf 44532435656713) (lf 3408193) (lf 44532435656713) (lf 44532435656713)) (lf 26941189316623) (lf 141300197744801) (lf 958501)) (node (node (lf 101715094462613) (lf 3473789) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 5436448781) (lf 132507191877809))) (node (node (node (lf 11074183301) (lf 70927023808577) (lf 11074183301) (lf 11074183301)) (lf 35736342732817) (lf 67624193450035) (lf 7852499029)) (node (node (lf 42334217707533) (lf 3277077) (lf 42334217707533) (lf 42334217707533)) (lf 89464347826477860678582308) (lf 69823216705583) (lf 53332690001999)) (node (node (lf 29139004497941) (lf 3539277) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715618958) (lf 46734412161093) (lf 132506789159081)) (node (node (lf 32437673631771) (lf 10469670940) (lf 32437673631771) (lf 32437673631771)) (lf 101167217803412) (lf 14832738445) (lf 8121131061))) (node (node (node (lf 10134560903) (lf 141304359002337) (lf 10134560903) (lf 10134560903)) (lf 123708011454623) (lf 33539064438813) (lf 103367511432038939215052822)) (node (node (lf 918828892453707908) (lf 3473695) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 105015911309471) (lf 1843297)) (node (node (lf 98966248267908) (lf 3277149) (lf 98966248267908) (lf 98966248267908)) (lf 35737416605713) (lf 47834058006599) (lf 139104396091597)) (node (node (lf 85837127663781805736280076) (lf 12885590080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1515577) (lf 14966989007) (lf 113643749955258445145505848))) (node (node (node (lf 40134925950983) (lf 141303956119745) (lf 40134925950983) (lf 40134925950983)) (lf 3020234789) (lf 103916399665309) (lf 66526963769369)) (node (node (lf 113810124972175) (lf 3359023) (lf 113810124972175) (lf 113810124972175)) (lf 90673421238059478307651596) (lf 70922862567457) (lf 123709890961569)) (node (node (lf 86871620378758) (lf 3441009) (lf 86871620378758) (lf 86871620378758)) (lf 132503030849681) (lf 128107668906181) (lf 140203773255855)) (node (node (lf 86441664369572614550798358) (lf 16643981398) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 66524279119897) (lf 62127843434513) (lf 114852675792889672658419772)))) (node (node (node (node (lf 4630618117) (lf 140754603065566) (lf 4630618117) (lf 4630618117)) (lf 18144022470673) (lf 136901614280857) (lf 132506252353741)) (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (lf 30239724199943) (lf 35738356244511) (lf 51132995575837)) (node (node (lf 82209907429028706310520840) (lf 3522881) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 91277957943850287122169870) (lf 106115557105825) (lf 8121098345)) (node (node (lf 119307280507017) (lf 3383707) (lf 119307280507017) (lf 119307280507017)) (lf 31339638464533) (lf 7315628109) (lf 141303419314353))) (node (node (node (lf 1105927) (lf 70926889590897) (lf 1105927) (lf 1105927)) (lf 53328528744465) (lf 104466222637226) (lf 7852433429)) (node (node (lf 42334217805837) (lf 3473689) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826477860678565896) (lf 69823216672799) (lf 53332689936415)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 46734143692805) (lf 131957033337000)) (node (node (lf 12483543195) (lf 11274977320) (lf 12483543195) (lf 12483543195)) (lf 93694038668630720082395158) (lf 5436465223) (lf 68727329169461))) (node (node (node (lf 11208351879) (lf 141304358969537) (lf 11208351879) (lf 11208351879)) (lf 106113677893777) (lf 68723839311925) (lf 53332287348761)) (node (node (lf 43431850270727) (lf 3375401) (lf 43431850270727) (lf 43431850270727)) (lf 1400875) (lf 140200551866527) (lf 70925010280529)) (node (node (lf 30238650343447) (lf 3473761) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 113812943986823) (lf 138554573168844)) (node (node (lf 121506572230797) (lf 13690896460) (lf 121506572230797) (lf 121506572230797)) (lf 66524279136309) (lf 16040714439) (lf 141303956054201))) (node (node (node (lf 22541666164741) (lf 3162371) (lf 22541666164741) (lf 22541666164741)) (lf 29140078338053) (lf 139100906021021) (lf 136904298930377)) (node (node (lf 113811198697607) (lf 3391797) (lf 113811198697607) (lf 113811198697607)) (lf 95119232770189) (lf 96718788228421268288176160) (lf 9445746397716005191840)) (node (node (lf 1253401) (lf 3539313) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 7969930299079227113608) (lf 1974385)) (node (lf 122606352326807) (lf 66524279021593) (lf 62128917192781) (lf 139104127525053)))) (node (node (node (node (lf 78582687194285503361908741) (lf 140203706269886) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35736342749209) (lf 136901614182553) (lf 132505178546321)) (node (node (lf 110512261177481) (lf 3260685) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707719) (lf 69823350956087) (lf 139103322218701)) (node (node (lf 6493974569610265067656) (lf 3408201) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015240155303) (lf 141300197695649) (lf 8121032745)) (node (node (lf 119309428007049) (lf 8859058180) (lf 119309428007049) (lf 119309428007049)) (lf 93089501971846011145191444) (lf 14027432133) (lf 8892402629997261095088))) (node (node (node (lf 4764803079) (lf 70926889525313) (lf 4764803079) (lf 4764803079)) (lf 88521357631633) (lf 1548349) (lf 7986683991)) (node (node (lf 112709673787525) (lf 3391773) (lf 112709673787525) (lf 112709673787525)) (lf 128104984289447) (lf 140200686117051) (lf 69825364418591)) (node (node (lf 46732801122309) (lf 3539285) (lf 46732801122309) (lf 46732801122309)) (lf 26941189333009) (lf 5167947781) (lf 7584194637)) (node (node (lf 51129237069837) (lf 11677630510) (lf 51129237069837) (lf 51129237069837)) (lf 93696104730989123407757334) (lf 6375989319) (lf 66528440148023))) (node (node (node (lf 13356032135) (lf 141304224751857) (lf 13356032135) (lf 13356032135)) (lf 123705863905425) (lf 33538661785629) (lf 53332287332425)) (node (node (lf 25840603750407) (lf 3506473) (lf 25840603750407) (lf 25840603750407)) (lf 12483657899) (lf 140200551768223) (lf 106389051217826615441096736)) (node (node (lf 47832447000599) (lf 3391845) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 48933703852041) (lf 1957999)) (node (node (lf 6936696433977169445004) (lf 704596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 31339772715033) (lf 16040714383) (lf 140754200232120))) (node (node (node (lf 40133852274697) (lf 3375365) (lf 40133852274697) (lf 40133852274697)) (lf 99517413531813) (lf 106115557073053) (lf 136354476007624)) (node (node (lf 18143082831885) (lf 3522869) (lf 18143082831885) (lf 18143082831885)) (lf 103915460010125) (lf 106115691421873) (lf 893033)) (node (node (lf 31338296188949) (lf 3449251) (lf 31338296188949) (lf 31338296188949)) (lf 132504104607913) (lf 8560262142083443753096) (lf 111225344864161882050265136)) (node (lf 122606218076303) (lf 136901614297269) (lf 53331750363153) (lf 139104060407996))))))
set_option maxRecDepth 524288 in
private def p54326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c49b863897131c3c3e84b87824e169408f4b8586ce2e0e14e82ce9703234c3e78b7f912626125bec0eb06fa2dee131860d024d2de624e84f496ef222c453811896eb15642bc48c5911e23125b9cad50ac12dc61b38b6f81f604825b6c0bf04be18640944b6b8fa22c4c3734b69912622aa5b3c7d116cb2d143c24b6385360b2a5b0c14300692d7e45c895b13052d7605f8b5b8c322d661318b5786fa04a25aac8a916a7256c4ba4b0b961613d25a7c60d04be2d3a5a8c60d04c62d3e0788126969b02f459d4b4b911e22a25a4cab902312d1e3e88b4595ce25ba5a1cab511612d062bd85cd0afd2cfe42387d0967b2cd44894b3b81e2048a59cc6e70f0a2cde4ab8b3592e625c2599c37d08020b2a598ca1912f52cbe4cb88ee965b097420181a09657204c4cec89313392ca657b84f8964f09745904b25908e128427c4b2384c22c8620181a8963f220c4bd87d0963b20dc3d487d0963709740d04b198d1a2c5e3e88639162b25ec4c5893696272b9c4aa4b1193122c3e4c5897a961b119c170432d85b60cb2585c893122d2c264218784960f224c4634b05912625da581c54b0aed2c0644b88c903d92bfe57388a495fb198442187b10fa12bee24e8af9909213e257bc88f12292b3e3a786a5159d2bd621f84f095e703a41b5811e95e31ab437a4aef94ea13e2576c6370fa12bae48a8ae992b62562573c97f12f9174e08f85d302512b9627c8aad955a2402571c64f119a25fc4a14ae188ae13ca56fc25f03512b764cb896a95b70a540ad82b3030e281650288dc95b314d4300871915af15ac56ac78515a72484568c97f12dd2b3e2448800959b096430c86fc9597090c564c6c50ded2b1e1bf82d2958b10640d4432989760d7c16d8328958707cc4648897114222c408a8ac18026060a55fc1e703c211dc0db4abd8baa173437a4abb86aa0f6408e84f11573229c4b98912956f2a5c0f84ab5932e2322559c5690ad6012438882b29563058c24e81f309f22abe4648aad932e2432555c1e103ce11a40db4aa984661154553c4f5074e2a964878aa3931623da550c7310fc1167e2cf854a953f0a7c1e54a9d8236172c4508a9b932e24c254cc1af015607b40898a979192265c4504a95822a28942b44a93822616f408e4a9184b6079a547c089012a001a546c6af0bda2a2e3728a3302352a261f98a8780e60ada026c129009a0492516c22f06aa01cc15b8a3909f528363d787ad0e021c1c3d38a2d138628344f189e708fa121c4e789ff137528363d687a7141a279a542c8dd150725cc4c04a7f86ae27f2506c7ad0f5e29fc4e18a2d0e021c1c3e189e313fa0ccc5068a87150626ec4ff83530676273c4d389bf081a021c14e82d30e66185454285b10b5e1ffa543c9fd06661d543ff87fb0b5e1a7c18489e104fe17ac4db877b06ae1d844e78a8190a227a2506c9e313fa0ccc0038a810eaa2832540ca8115052a165418a8113c626ec4fe835306760ccc4d389bf010e03a40914a83936e278c4dd834d13f92a06003828313c626ec1d589ff081a273a53fc5810f5a275a516c5810f5a28b44eb4a7d9146262c4724a7b814e299e08e8a61803e228c52ec98b110128b65308a5d0f5e1eb4380870f0e0e1e9c51689e714ce270a539c74f14c928c650e82b6945b279c4e189df0e9e29ac357865514e626dc1f98a31109a27a43dd87cf12fa221c488895514f61ffc21f8487091226ec4d78349145929ee34386a50dc229e611989ae94e719543a78001134629cc34386a5135e08cc3708955110e22d44be8a77138e0a7c1fd83c902a605ac4d583f5025a061253bc3dd0f7e1f3a539c6550ff21ffc426843f090e11c424489e91376272c16f89af0f7612641198a43137e29cc4e383dd0f9e13d453aca3712f929ce1b4829d07f60f24027805505a61e2c1954a618f5e1eb438087a7000a277c53089b7140629ac35786551346279c4e185550e9e0a0c53289cf14e2271c1fd83af006204ac0a38029135608e41fa815d030a22d444389550dc21b9434385e30b6529c61ee87bf02ca1f3c537c64f14db25e44cb894094c31eb44ef87a70b6a29842c28a6b93ce2784534c74f0d3e21943fc4a61800a1eb43d787a71406268c4f389c314c2299e3a789cf14cb11f443387fa94c711f443387fc94c30fcc2aa86550d5e16043d687af0e021c3c3d38a5b0f76279c4e189d713d21d3c4268a318ff21fec34386a5087e121c4d789bb069228c252fc84d102d29763d6899e94b71f3c4bc8981112e222c4a088dd0c9e2966023803b0565295e2b38a5591be294e4ad892494a3224c4ae4a4f86ea09fc1844a4d943e046a525c973114d292645f898b12a5291e33585e50ad52916179889311d9290e19b89fb09ee29064728a3f9316243a51ec47d10ce200251dc2b709f228e646d8a3792fe244251ac08f0af128ce453897312ad28c61198a2d122a223c4ac8a2f8dc216e43734a2d84660fcc27d4a2b922213ea514c2af007a0ada513c11b0aca28964908a2392fe2292510c2b1143f229450ec97f11b5286e4518a19931622fa50bc951142b265c4ca4a13911623a2508c8b512fe2552507c97f1241283606582851417121c1844a098eaa0c22503c923140b25cc45b4a038b6a1612500c5ef06b61e124ffc35113fb1e142dd877c93f7110c16c82ea93f30d144fbc7650f05) (q (ReplayFast.packedGroup 6 0x1cbc4f289c3138e19544f08605185e1db43d1885910ca27a44f3849f08ae0efc55684f487230f3c31589df0c7e06ec4d18391138e101c1fe840b136e270c4f280670f5e09cc38f82ad18832a143e44391879e06ec00380990c56277c320863f134619445728491093a126c24f8493136626fc4f489cb187a13ec488888712fa0e444db841f082627944e186550f5e27843e486050d8a1c5c617881f0ed2278a1c8c911110e236c1e780670722270c20b82b5187f1c7c4f24c3d887e10e421b81b105b626bc61dc45913750e464868911112e221c48088db077a0e441564ae595ca0efa61cc6fb186f17742ea8121186b00b42bb46058c2218142c24c31932e225230ec0070132097c30e81a3185e30b40ba8407081630c40168129024217642be8c338f2e1cd2618cb410aee1cd42ec8797024d30be00385850ab215142bb4c2d81de049c090802d16821f543cb8c2b858e1cd2102c6c3040a161405f8120913b237c025888f1139300601583ae837706ec046808b00c63004002862b0ca2269c4cf89df136e274c00d80190c7a1c8432c865313ca278451d83cf083a273c1aa82b711be223c4928565184f17d4610c5e9180b275c2c189da94771f7c3f0886b0e6d06ee60080050c5604ac32889a7133e277c00680190c7618fc3208c21139e28ec0d381a3079e084c60289d3184e279432a89e1049209544d989af0272270c20983fd136e271c1aa871f093a0adc46b88db112e221c464891103de06ec2784c2784260f3c002899f003200344ef841f082e102c4db89c3138e0d5409c89af04aa08f44d9849d18061c5438d87db13c620844298ab10d96034406d80d913b626fc2ab86070eda1782602c62b13be196432989e513c2105c12a8c04947718ac61089cf13be18f4002899f00260064006801b1802269c328816700ba016c0b589b3138e088c61381911476274c32c865313ca27843ef87e110d61c544f1835b0c021594512811c947712743288c2914760f641ee89b715422792614c33306b60d544f189b70e5e0b4a51dc22313be190431d86511476279432a89e1183e160c4ed80db15262a5c0f94a3b8fbe1f8455088210e2a28ec4db4c278c5626cc24e822313be190431f863b133e0064006812b0ca206ac1e78c2713a630944f0865513ca107c20b89b713860d5460187150e3615f42bd89e30c26152a613c3cf0c56277c320863f0cb2279420f8417136e270c1aa8721180530964d9822313be307c2c1861113b615dc06d85a70dfa1bd441086cd15622164611c35b13c5308631589df000a267c0958651184610744f286590caa274c4f08261034601746104c238c56277c09586510356098412989e1135e195409c89e513861f7c28d83ac984318ac4ef899f0ca2064420e8419081e27944e18655027227844d78c1f0c2230742be88710e69307e2c286051605307630884b78d421bf218ec491096612dc25489bf13d2272c42e84691032149c18e8436983730541564c198c1218542c24c17856630561df8c13973e235a600c085000a18ac0958651133e277c006801900262ff460089d30cb2194c4f289e104be068c0d58055083a107c20b89cf136e270c3908139135e303c608c60d0c321612607c121024e030c060833313ae26ec15b874b08a62e3e46d8b8f05e5300604280050c5604ac3288c0113c2097c30e81a3181b017402a8c0b8aee2c0c604c5ab02413006095862b17fa277c320863f000a267c04286510caa2794600805d034e068c20b8251180b270c09c89ae980300144cf8019001a02140958c01083a107c20b840b139e26dc4e189c7027226bc12881a302ce01544d98227093a301c60187150e3630142be4c0786660d5c0938c058c3e278a601c2b711ae236c44b8887120224441dd838f09e1300604281ab034e2a843f0821304ba09140b589b70e2a1cac4e789b3138e278c1ab8afb17ff28e415b4bfd93be021432883cf0356069c12e825f02d6273c4f089c70caa194c1ec89e513a62a844db4bfb84962f225fcc41504fe0b525fbc24d024d2fd64c08bf3966a1e0a577c49b15de29da1e5c16b07952fc6061804c97df03145f64bdf8c3221c45ef8bed8706186c0944be5818a2f925f5c15307912f9e30a85b10b522f9c0914be98c2a013409385ab17cf01642bc4be586ee0132579c6f50dfa217436645a581d20dac57985a5024d2dde5bb88ce97c70d9414e82d297c32dfc3e84adf883e2b7a5efc5af0df92f762d887a497b7030c0904bd98d4216ca5ebc0c506e6048a5eac27f05952f4e0ee812097a3155c5e24bcf87020b4a5e6c88711692f2e52886e497930e0c3078126978f0a741654bc58a9615e25e1c99510252f063a985b2977f0484094836f01f52dbe30d80bf000a2db412f836f16dd2ef63508acc97771a1c39d85b294eb29d43e84bb988ae0e9a1e5c4c107952ede441873d176b257c3894bb38eda1e8a5d8c985055e224c4704baf8df61bd443486aa975b1c1c3e84b9186fa106412e8b9105a92e5e5cb88c8975723244cb88bc975323244cb8950974f208437d4ba5931625b25d1c1430d552e860d581a3080605d25cfc99712012e7615788c9132e235a5cdcb2f11ad2e662ec8576972f265c4714b9592fa1f425c9ca7d02312e4601585d2971f25fc4734b8386d22e0a5c6c6170f492e2e42c8774926f) (ReplayFast.packedGroup 6 0x115422b8453135e279c4dd86a3018e079a62ac7af079e315448789111106221c47b897d074e1c143e44c55879e13ec27a8aad15fe0f044e34b318b06275c30280990062050c0a3857f0aee26bc4e187150baa2af405687af0df61a1c355882110d2273c11783e908aa1f2459881d0989f19444ef865913a6001c04c8605185e30b44d389a30c8218fc31d821304c209244e789b3115a034c62381f31192233444b8887121a24146278c4b09f2051c1f489c2989f0d541a18aad136e26fc147829b138e0f741df4c4b98960f3c27c4c2d93be30b44f2865518aa097c4f04c2d98ae273c003809113be190431f863b0ca2316c63289e10ca6274c60c8c2d185e2bfc2c189c7189e275a632c0070122187456489d298b7315c4e780070122268c4ef86410c7a18ec32880290062050c0a389af1386316c4f0825f0722274c6088c6384be04a4090833301a2317c4ed8c610fbe1f6c1e7840b083e1c544e389b7052a01bc139889d055d3186410885510d621844f489e313ce1d8438c85e70e7a172c3be8add1261317e2c185dd0df61bd443086aa98bb17640904c5b88aa277c32886530466274c60c857f0e2a1cac39889e3136e21241ab8c5984e60f9427d8a391451315e003809113be194412e8c5513ca10743ef81ab10de00a401889e10ca6274c1c8cc19072230ba62ac0070122277c32886590caa274c4f08c190c3a30bc014803107232e6409041bb8ca204ac31589ab0376001c4ef8391139e314c4d3809104ba06ac20e89e50cb219544e9861d13c1314e4ef863f1346001c3288c5313ca196432a89d313c202641308605034606ac61783cf0832103c20189b71386271c0ba80670e3e1ebc13982950d860acc37d88dd1042222c4c087c898a7277c320863b0ca210743ef886f10da215c4f089e313d2194c30189d301322a840d589b70426091c129851b0a1e019c1ac89b303662a5c21c84b113950e4631589ab13be190431e863f0c7606ec4d18007025619441c889d30cb2194c4f289e11592018c04b8091147626dc4d383cf082e102c39083551386271c1398c15052a0abc57f88d713b6225c06b8c51912a012a564cc51159230444d34ac998a2268c557840b138e314c57f849d093e16144d989e90b42092442a8ac898a3268c62889a7155e102c4e38c53093a127c4d989e90492215436286fa955f06ac3ef8aaf10d6308a629c9a3138e30540d581a7049205d260ac3cf082e107c4e189b704e61c841aa8295182a0aba628c9a3000e097c0d181ab079e105c205841f1386271c0ba89b704e60a54102806f0e421bec159885511ae27a444b8c4512020efa1c8c62b1356277c320863f0c7606ec003812b0ca202641c889a7183230bc2c189d70c3a278432a89e5185a2bfc4e38c4f881606ac3ef87e11542084c6284aff8922127424f849b136627a44df86c715fd30b630e89e1000e026460c8c2f1346313c4d9824501de068c0d58c2d024e04840b483cf083e1f6c19980bb138e26dc39589af052a278c119884915c9313e30e89e1000e026460c8c2f0b06275c1138c4f03561f7c3f08aa118a3094441087150e5626dc4d789e30d220d5c39f85f70f0a2cdc3714c4f83d2268c00383cf082e102c20f89c3138e05d44db8295077e068c480890504a2225c44389af121a233422a81f309e203441998349024602f44dd461d800e026460c8c2f04be06ac30e8c38872318ac4d581bb000e02644ef86410c7e18ec4d1812b0ca20e440d581a70426300c4f28655115a27843028249185e26cc0ba80d3188e07cc4648897121a312c1aa8343185226dc626c29b137d312e27c84f707d210fc624c3ad1385311e24884a5094227a44df86c115fd300e10987df0fc22a8441087150e5626dc4f1806706aa2abc4f08603180631144f4884b13ce1cf43c2897112ea222c447895711521b8c08d869301a626bc11e89b2988b129424f89b302d2271a601c35500ce2a5c4d98169138e0f6414a8ae4952f034c0f98a9702352abe41082130492095442a8861136626bc4f489e701a6129422e84f7129b2abc0f943918c5626ac0dd80070132277c320863f134619441e78391104222b44f28417083e1f6c4e189b70e2a1cac139806713c6212441989e113d2181461786c11036102c1aa86fb0922271c1098c02915b20844ef8655108a20bc41d89e113c627a453585850ed219d6360881687230f3c31589ab0376001c04c855b09ce277c320863f1346002409586510722084c11d8223045e068c4f089b3135e05043028169115a30bc4e3887b0b061b0c4a689d70df61bd433a86870d461f0c43ac9e70f4e1d1c43a8c450fea10fc22b845b138626ec14283b0988b261c4c48897110624044bd83bf0f92127c38b89e910b2278a43ac28f052e0a544df89b7188a21d4620c4df15ff1dbc40f4391879e06ec00380990c56277c31f89a307220a3c01e8aad15fe26dc14a89c707fa102c4e189e50f5e09cc38f8c41056d2bfe4d18043007a0a3c1e780070132277c31f8651083e104c20389e51386271c32a87af052e27844df8605185e160c4eb8c4513c61c5c2fd87c915fe046a622c72f06d20b3c621c0330afd2ab61998355069e0d6c4db89bb13c60a0439782ce87230f3c0dd8007013218ac4ef86410c7e19441c8833306aa0d0c1ad89b7137e278c20f8413080e))) (q (q (ReplayFast.packedGroup 6 0x274c32a89e1011a307c4ed85850c0a00144cf863f0c7622b4526833306aa0d0c1a7835b136e26fc4dd89e30826101c397875314d61e7c4e189c70f4e115c3af876b04fa0e9c4f488ff093e2caa526c3cf13c200144cf8a4d1366059c12481a318e226dc2098407138605444e387af04fa1a8462b86f50d8a27a463987c90e2e278c5358457074e2a942794c7392f225ec44b8883132a23dc40983a70ec2115c53589e298e309d438f8a8911b62374443888b12de260450687c898df0464005811a96930f3c45288a71152221c445888f12fa244c4ba84fb141a1f2438f8717136e278c2098a6b08ae270a526c3cf13be036c1118ab1138e101c4db827500e61c7c5268a888acb19444ef865913a619544f0808d183e276c31d85651592084c1308249139e26cc45680db18522d246354c2986aa0d0c61489b7053a26fa60fc0050b06155c60f4c6b842631ac63689c707920f1c14f8491136e0fcc27c4c6d893a0f7427c4c6b842605ac0c689c7093a312a564c605011a00140d4816700ba05ac2bb8c1f138e169c2c186fd0dea1b3442e89cf07ba30922b2c605011a00144cf80a9014a275c4d7858304aa1a840d581a9183a1bd40a2816700ba05ac4e186cd138e21741eb8c25139d06661538005133e277c31d86510332273c20e87df0fc22084437886d10c61c544f089e313ce194c301873d13a6023455089b704ea01cc1ac878512da25c44ba88831116223c4af895711521594371811d0d26005c4d7871304a61ed40d581451385159610982250352059c4d94199854e00144cf89df0c8218f431d865103321f7c3f088210e2a15944e9808d15421cac4db89e304ea01cc1aa8c6915921c2400b878512de25d4443888f11b622a415b811d07ca084c11789c3035605144d74c698bde17ec6024c558b06275a564c35500e609d44108ac913ce1cf43c2896d110622044af801f0e26029405387b5135e26ec4e18c21890a2be60a283ac95930d540398275104221844f0823b1592221c44288db003e0adc05480a5014e0f944eb89af1376270c2428c64959322944b7811d02361e0c05485c91809159641089df0c7a194c29c807513c221ac43089e313ce18041ad873d15aa15920ccc005133e0f3c20b841f138626dc13e807306aa06644e987210a720adc46c88df1106223c4408925003e15940548c20833300144cf83cf082e270c20589c7083e26dc62a89af06aa01cc13e808d1592063c0cc8c5715f208ec4f0860518ce279c3da8457074e23dc44188d9121e0adc279871510421f6a633c8610d461bf257cc355000a267c039827d18b610fc22b845313ce26ec63285850a96275c2ab8b410152307c3958c0313c22be44f14c658eaa1a943ff4c5b89e2243c4888883110e23dc46d83a70e020ada62cc38908820e7c1dd8b9f11e9315e248849d0936124c4d989bf139603cc0d8820898ab0d54039827d014a08bc22a8c0309e213ec57f882113b61f6c5498715185b22a415b888f11bd300e48789111106221c44088db003e1c0c15b4ac9811a00144cf8417138609f420f89b70816271c1e7823d13662b244f08255034601746124ac9893a0d544cf8073047622744868911112e221c46488db03e60adc06d871513b6160c2a58b40913b127457d84f913c6208443ac72b0fb508f60b3823d03450a9e4ef86410c7a18fc31d8651000e268c61689a710ea278432a865313ca274c04c889d139e08ec62a89c3159226bc0a182a71805315604c8147082e300e0d58c03034d2b2600380991346115456482a7879e102c20f89c7054e26dc14a8aad00ce09cc1568c5391ae225c44a890100960efc06b8c4f95fe276a564c7df0fc22a844108715136e0d5462c489d93be194c4e9865513ca30b44d380070ca2314c20e8143028e1f7c3f08aa1135e270c410886d10c61c544db89e313ce0d64301873d0d261ed423188998fea1e145d2898890eb30b44d3800713be190431e863b0ca221d444e8023005e050c0a389af138622644e7893390de10743ef4899934608bc22a88990b06275c0568933159226dc033835507ca09cc15688d911b6220c44388bf114a07442c5811c959302b422a822f083e1f7c550882110d621844e989e313ce01a42fa835b0e7e1a6c3da811d0fea228c557c98b131124ce147803d008624cc4db841f0fc22a84165871513a60ccc2fa8531144d24ce021803d06aa0f9413982950226271c452840b110e1f8446d8715145122664d1858513b6305406b89d300d217a444c804b051e24cc51d89b708160a544e34933883e1f7c165833318c1226644a8899112e221c45089330236172c1998355069e0d6c3af89b71376278c3a986170e5a1e7a44ecc2d134e268c00389df0c8218f431f863b0ca2314c4e78aaf13b6035c60a89d300d22b2404b8a3b136e0f3c20b840b06aa270c4e38273052a22741564c15800e02643028c2e955f268c0038c1501322abc1e784170816107c4e189c7054e26dc1398aff052a2ab40338c1a982b268c00389d31592025c51d840b138e2bfc60a4875985a269c4d1800713be190431f865113ca19644e980990c0a30bc2c189d7189e2cc462981a30356273c1e788ad18aa088c11789b3135e05a436189c70df61bd434386a310e931561e7809918aa270c20983fd136e271c1aa829515fe2b9262acc55087e) (ReplayFast.packedGroup 6 0x27444e289c913e209cc24f8457154d042e085861c8abb178c0848623135a18a40dd865113aa197c332855f0aba27ac4f78cbb13da21ac3ed8cab0e5a0f3c456c25f10d61bf437d893313a226e451d8417138a09cc45689bd069209ac64f82b6915b097c1bd8cb7000e0214456812700aa068a65dc5f30bce32e64ec858313b932de1bd8cb484d709ac22983a6996b02440938b6d0bba161243ac86b10e932ce56888da8c3b001c04c861c996321843ef4caf922a231646281d0995b051c1d7461d84be323c30e4cab90d61f7a654c96d0f09329e0a38ca585060eba651c27f07553286060811e993f23dc4c588d8993b1a8c3fe4c9b880e196264cc49f08ae204c1d38995132e23d2085c08d183e1614302825f0215325e41086fc992b25cc46e410b82160c7a649c2b5001e0aba648c40b02d606a2647c007005200c41c84c8d828e0eb262ec007183230bc2bf857d005a3172645c6e3166e1e0a644c08d0aee15fc02e8ac50e6904260dd810913552e863028c1504c2001c04c85d50d8615dc0188ba0990f217436086fa990b100c641c4c10789320605e812898ff1cac42987da98fb136c1e24c7b8ed231ea621c72f18860b525d1c1ab17461bd263dc8590ce931e60b483c698ef204c56ec78315ba265263ac491079930ce0468c1f0b0a181413081a900ba15f42bb8c2b8e6a169c43886fc981b2b140b3805d0aee2bce2d38af298131d3c3fc465982d6195614f83c88ca7107c55042a790de1f7a0c8cb870b09043e18f854a8217302c60c8085000a307c2c28bf30dfa1bd43ea810e821319444ef82a7000a04244d38085021606444f286590caa274c4f08c1904be307c2c28bf30dfa1bd418f810f8ca6043c2bb80e70b561b3409488591855194e0428059181a049c2098c32863f15f42bf8059181106461538109134e042c1e78005133e277c328841d082e107c4e789c3136e09f40c887d5063e22744e986530e4214e403d89e110d621844f189e706ae31ae39e87b518530adc3898aa991b22a964c5895e913b02140028c190afa15fc606854a863f0a9c08489a7021606443ea8005133e105c4e1827d083e26dc20589c7083a273c44e83cf010a277c328821304be091412889e1136626bc329849d08aa274c55484f518321c043da8707122615f44f3888b0aae217c4b889db14fe278a0c8c2a7000a267c08489a70216105c4e1827d083e26dc20589c7083a273c44e83cf010a277c31e863b0ca21f6c38a8aa513c2194c4e9872b13c60d5c6148213048a09440c889b3135e0c7c24e8afb0aae2aa448989db0e0e222c4b88a7e985330640428c290aae30342c24c29800a043c02a80e7063d3036042800500ba01640d18121018605425f9c5a70b5e15dc02c8120954b1f6c4db808504be2cac39b8c19183e1bf42c285a7115a2a92595c25f0fb61c54002899f138609f4042872b0c42274c37e807b17e5227608583cf010a00144cf89df0ca2208459589e5083a105c20f87db139e270c4db871504fa22744f1872b13a6194c03d89e104be188437e8bf3915a068c02a8121024e028c2d7837b181e033a456c00502a21a840ee858501d6048244ec821010a1ddc424883f0e6e27844f38c19183e097c2c2869f0df9042e328810b13ca1f7c4108651021627943f08715010a277c31e863f0c7622b44f0865313a62a8439589b713c6302c109825d048a273c4d98357113a0c7c2ab805f13b60f242f589c707b22bec5588bf312250c7e4d98c1913c200142bb8b030b56160c4ed86c90bd630343af87610eca27a44df881f01d2018418f8122981b0d5c002899f04ea1e0c4b5896f112e221c49888db0b9603440728061137e0a3c15082af17fb0f644e3489d8ca2042c4f289df0c7618fc45689e10ca6274c55089b70fc21cac4f18c0b04ba273c1ab82451366084c60c8715010a001402e816b031a2c0c4e38bfd0b06227455889db122616f45f9c5c917e5302e04280050352017402a810e915b1f843ef8085000a267c12f886f10aa21ac43081a9139e27a44f189e700ba0154622810f0e6e30442b2c73d0242049c051833306e60d9c4dd89bf04f6116c0ccc76305e6204c088ca1511c5043e60c8c0a8217021400289df0ca2196432a89d313c2306412f8c0d0351042615389df0c8218ec328819913ca196432a89d313c2023460f89db0aca16f40848ac90426098412489cf136622b46148c6b121a225c46481f3092212744e3816b078d042632882a713be06644f2865913a619544f0808d183e16144ed85650bde278c5358005133e18fc1e78b2b0212103c20989cf136e0d546384109879e1e9c4cf89c304fa31d44e78457074e23dc47d88831116243c4bd88890f921c0c084801f021e044427d41098216042427d4c75933e270c13e83cf0832100c4db828b138e01cc38f83050f912cae32889df0cb2274c32a89e1011a307c2c28605000a208445689cf04c229362078b2a8acb194415389df0332279432c89d30caa27840468c1f0b0a1814002899f0c7e15941e78a4d139e098420c840f080626dc4e1828b138e09d4039871f0f5e0c143e488211657307437e81510b4e2a960d1805d0aed0c164bd89811106222c47b88dd07460e9c15b8389087e0ccc1ac833f0696272c4f189bf13760b6c3a98304949b0a9c0cc89e50aca0f3c32889df0cb2)) (q (ReplayFast.packedGroup 6 0x26b431286290376194419485e30f9227b465f89ef0cca2754050872f0afa15fc522858513b2152c63d85d50bae163444e89f3138a316443286f30f361bec3d186a30fee1d44109826104920da44d889bd13a226d40d989c105ba115413c882f094a290c21d89cc98b30424311855d13520ca43e489ed0ca206ec3148625135a32fc4f7866513aa29142c28c7b13e627c44118cae948b178c050872f0afe15f465f89ef0b0616a45348c1513ba27c464d805d00be16e42dd89c9148a27441308ac4948b0f7441d8cc70e161d244de83750f4a0b3c42c827f13e627143de8c988f9317ec2f78cb88653042431189ad0ca20ca43e489ed18b227c465e8a4513de21144e84c59907e20dc4e8893313dd1f2619488210212188c4d6865118b232fc4f889ef1046199441d89f313aa2744302872f04c210641bf85290df620543d143298212188c4d686250c5206ec328832913da31644f88cbf13de19944ea80a10e5e32bc302857d0afe160c2d48c151936017c4e48cc70dfe1c2c3a489bd06ea1e9416782d310e2216413f83cf13a227cc4e287bd08ae0e9c3e48cc9961e23da663ccc70f4a0b3c169887104d20f3c20989d1138a115c1d387f511f225fc4c64cc786660dfc1ba836913a226f44e083dd08b6126c6624caf8212188c32889ad197e27bc33289d50e5e02844f886250c5216144ec860b18f61d1c4f98c1f0afa001c2eb889d138a32bc3cd879f10e20ccc1b489d11382115c1f484a3198b1fd451f84f2995f042431189ad0ca2161465f89ef0cca27540508c1f000e22744e2860b0e5e15fc0198c7b13e627c44ec87470c4a18a43ae8375195e084c130824905aa27444da83cf08ae12943fa84f5147f28fc4c44cbf883e32aa657c75d06ea0424311858518f627cc4f889d90e8e182c4d686250c5219440038097113a0a044e28caf10d621c43c889ef13a20b54167866508ae0fa4203828f13aa1fd44e4857f130e1ef424f8031112e068c4808153077d32be00380970b0a1bf437d86ab0d86050c0d581a3080e05d262cc1090c4615744d489ad0c4a189c3288865197a27bc33289d50c0a0284397857d14d216144ec8c1f0baa175c4d2879b0f461cec19986fb142b084c12a8249136226d405680d30232167445188ad931624a2194c1090c4615744d489ad0c4a18a431381bb0ca21ddc456832913e232f44f7866513aa18140508a4513a20d6c62c83cf0826101c4e289c9197e001c4d08c1f0b0a277434f8a150426095412489b1136a029422a8caf18d9285637e86f5109e1ab44f987bd0ec2127c3e48813142a25e265fc005182a160c4ec873f0f0a25b444189290b3a028c05680af136233144de4a458212188c32889ad197a27bc33289d50c0a09844348a450df600145d04c59814232f44f7835b197e1cec3a0870b0e7e26f44ec85830d3e30543fc87ff000a326c427848b090e11d44e489f302a227144e6849f07ba1ef40d3815318b132fe456878512da220c494895f0e2632fc4e2827d04f226844de8005182a160c4ec859d014602b44d88cc584aa1a8c2458cc38286079a65fc269194e0eac4d0848704f626f265ec41f19610ca632881090c4626b4456855d1352189431486270e7a0ca430289d50cca27bc499841f13a20d6c579c8990f0a2bcc4e248ad8e321c5c4ea865313dd0ca639e87770212188c2ae89a9135a189431486270ca222b400389a1065227142098a4513a20d6c3c28af392da220c4af89890e261fd4134843f075529160848623135a001c04586511266098456289ef00ba059c33289d51606307c5798c888653022c39e827d11321c4c4e8895f12c209845628883110e016c4b6898d0f0a1dec3fa8353068e1d7c22689bd13820ca44e648ad913a271444c89d104c21064456489986b6115c44c48ad913a271404b80050fce1ddc0d5802f028626c423187f51312220c4b6878506660d6c16a89d112661ccc60a8ba10b062e8a44ec413194d15760848623135a18943148627037619442ae889d13aa197c33289eb13de097c49989d1115a27b438c8aa70fbe28ec6588821013a2b7c4f881ab0e7a304452289a1194e00a44e2812908ae0ccc44c4a458002291402a89a4948b1cf4090812701460ccc1b98785137a25dc13d845b14892a9e4f6841f13721cdc3ed882110c22a9c39e89f0915b27543108cab10d60f3c20f87db13721c54456807b00de32de4d08005134922762ae81090c4626b431286290c4e06ec3288a8f021627ac33089ef196e27b439587e10fb6105c410855f0426227462e4cb7821627ac65b882110921f7c20e89d0996f194c4dc871b021627ac60c8a8f196e161461789dd197a1cec39e874113e226f40628cbf04ba09144e889b50d6e330410986e3138225645a989f8998303a41b08122997f30645478c0b17e60c7c3ea87f8997b194c4dc8005134209d438d8aa70e26302c4af825d110627444b68a7e996f1c6c2c189d90e7e2a9c65b8713197709a413a8273134232b44e24cb78b0627644af89611106221c4b6892b0f0a167419983410146048c07889c0954f1c6c20e841713a227141ab82730db31e1438986d7954a25b22aec1090c4626b431481bb0ca2157408589eb0cc21b5c36c89ef0abe27b42f585f7197118762c189d88abf194c4dc872b18fe1f843ed89f3079e107420b840b10be) (ReplayFast.packedGroup 6 0x21544f987e1079e2084314862b0c4e1c6c30e83571852028413a82730f9226844e289a9000a0ffc5478c5d134a2724109815b093e06042aec4f9072328dc45a41bb8ca2000c4ef866313d6199c4ea866913de21d44f686050e6226e42ae89a9151e0e440dd833306ae0d044e889c104c62d4437e81290b5e16120ddc00313be19a44f7866713aa1cc44dc861d0ca20e443ef83cf0cc627ac43a89ed037615744d48a8f0e2a1814314862b0c4e30a413a827304de26844e289bd000a0ffc05e89a5185e27240ad8295056a237444588b70302084c37d85dd0241187603b806b196d0e462ae89a90006277c33489ef0cce275439889b90e2a194433189eb10ea27b431286290c4e208443087d510de27c44e8873d07e20d5c1c883291852269403b800513410e46547826904ea09cc13789a1138a26f4002861d075602f41c8843f0426157e3fa8a3f09f5157600189df0cd227bc33389d50e6226e438a86510cc627ac43a89ed0c4a18a4313807d0f920d642ae882110c21f5443789f113a21cf444c83f118521e144e2826912da0eac441843f13121fd22aec6510006277c33189eb0cce275433489ef10ea27b439889b906b201f438a86290c56189c3ef83cf037630a413a827313422714002841107fe26944e889c9052a08d40ad82b5047b28140c041bb8e761cf439f89f113b2042634f87f881430f3c3c286d912de09d413988871342271446d800507fe0ad44d282951391000e32881bb0212188c31386290c4a26b42ae89a9000627ac32f866113aa27bc32989b90142178c2af87150e5627b41ac823d0fbe105c20e89c513a221dc13988490db121de39d873d0e7e27c44ec85a10ff108f61ac87150faa32ec11e455f8ca626e43ed87e11042105c20e89c513a209cc1aa823b0abe27b438d823c8143194c4dc8099014221dc3ed87e10afe20841e7841d10f227444f6823b0abd21de32989b9014226840398275000e026438a872b13da0d643e4823d0fbe0f3c20e8879056e27442bb88db047621242ab888713ba22944b7811b0b921e0a11ec7c910421b6439e873f13e22764431884b0b0627444f989dd04761d8435a8c8a8143194c4dc8099000a2694617858313b217e4050857f0e2a1cac4f683590e7e08f41348273138a19ce20b8cac814317e400289a50ca626e405087150e5627b41ac873f047a09cc4e284170c3908f61948713079e257c3ef8883104232a2050c65313721f6c3f08821079e105c20e89c513a209cc1aa823b10ee157c4f640038212188c2ae89a9135a189431486270376194405089b9047a27b41ac87c900061f0c332873513aa181404c857d0afe19cc1e78879000a00c4019854510ee269460a89d904e61c2c1378a45142a2af44e289bd0d56252e24283b090f30d6438d89a10a9609d403985a70b520adc46c88831102257c00f8713014a029c39e89b1137a27c424587fe8ce702644dc83590ce6271413983ed10ee001c02e81a7035209540a848778e3600142a289a513b21cfc194467381321f0c4dc83590e3618743398033000e268402e805f186601cc0d381a9079227440a282130492272442283f3136226d40528c0318d919ce3e189b907560ebc21f8031028a001c4d089b11866274442283f3145918761348275075e00c44d040038212188c2ae89a9047a27b43e480a113720d6438d86cf135a18943148627037619444f7893313a22a9c2ad8673129621e443b800319621f7c4f888210e7a2bca001c60506b21c6c1e78417138a09cc55489a1000600141948c150e7e1872554c93313a201cc15b88d91106220447b801f074e029422b89b113e209546334aa7954e28ea11ec1090c4602844dc855d135226b431481bb0ca232345548a6913e2316411e89ef126621d465589d113aa105c1aa8081138a09cc22b82b7193e0e9a11ecc590212188c5548a6913e2185c2c18651014226e4646855d135226b4314862703761f0c33289d50132305400289a104ea01cc52689d106aa0adc46c8883110223dc00f80a51362095460e86a10dea2164366823d028a2ee44e24a4d8b06305400280990c2e09844388a4d1865316655485830212188c05089b9135a19441e78cab13de19941f989d513a230cc60a4aa98ca2042431180a1137232342ae89a9135a18943148627037616144ec860b18f627cc62c89f115520f3c65589ef0cca0fcc4ea89d104c221c46198caf97421bea554c747155209a413a827304de26844e289bd028e0ec41d7843f08f211b420b89d1139a27bc41d83550932331264cca3f0fe93236390871f13aa21d44f74aa995521c4c4d28965000a223c4d0888d00e63216054801e98b30424311858518f627cc4ec80a1137215744d489ad0c52189c0dd865110ca31644f7893310ea32c43ed89d113aa0f3c20b871506aa02044e28273056e236444188f712be0e9c389843f0e761fea62cc1090c4602844dc855d135226b4314862703761944332871f13aa026460f8007134a019c5228c5915521cec3a587f90ff626f4351843f08ea120424389b1139a27444e2822f09320d5462d4c59879e0fcc1f689d1138a11f46464aa98e26257c44188d900ce0ca41598355067e0a3c14a89d1138232144e44a4584d209cc13789c5137a121c0a383b086531c4c5548a2881330264046800681430424311855d1352)))) (q (q (ReplayFast.packedGroup 6 0x21844f3882113be042c4d589a302ba30445478c2f0142273c001810f191e1f543288189116a221c48884fb087e115c6244651821626ac5478c11043e08ac4d989af01de28b40904641821626ac05089cf07e21c6c5478c11000a307c4cf858513b601dc13a82b711b62374443888b12de22dc31d8c591042218431fc9fd0c7b1cf44f3463b8006084c12c818b03d304b44d740a1951e30444378263186e32f437e40038ca2000c05086230cb6195c32e863f0c82274c4f089e50c0a21d44f181e9138e18ec4db871b07be18f44d38a8f1132268c617806b052a317415a88d7112e24041df8aff139e21bc61b4c5d8142188c31e89a70c7626dc32880030cae278432d89d30cba279443a89e306660d5c62e8263139d226605086230006196c4e9863d134e2a3c44c81e9138e18ec4db83df0ca2195c4f0865d13ca21d44f1871b0c0a19040028c1f133e161403b8275198e26bc0968181116e222c46e82b3056e0a441a68ccb937e2e6c4dd4cc78ca2028431180030cb6274c31e89a7151e195c4f08c1f0b0a181432e89e50d4228b4629c2590dea2b340908855147f039c366463d9132000c050862303d2271c31d89b707be194432b89e10cb6274c32e89e510ea278c38d864118d201f41ac863d134600144cf8275056e236c46e897f1116229445b811d0026060231ec0a10c4628fc4e786510006195c4f0865b13a619744f2887513c618ec4db835900fa07a44e383df0e36190431e863f052a314c15a4a3f8142188c32880030cae278432d89d30cba279443a89e30c7626dc1ac807d18d222640f489c707be1c6c320886f0fbe10444e1827319520adc4cf88db000a221c4d188a5047a046c09780d3147d226600180a10cba188c4f2865713c222644e7886f198e269c114821d147f26bc51f89b2998f194405086230006195c4f082130cb6274c302865d13ca22644e7886f0dfa2a3c61b8cbd8b0a2fcc61748998426028431180030cae278432d89d30c0a194410f822b046a26cc44c89ae8c77028431180030cae278432d89d30c0a19744f286510e622a8420d89cf0c76084c11a8a2b821e269a31dc0a10c46000c32e89e50ca2196c4e98aa1082a270c20d89cf0cae278439887db10c2279c22b81e9138e21544f4849f10420f3c43a89e30c7e18ec27a890d112e2654409876113b628ac646c08f183d28ae05086230ca2000c32b89e10cb6274c32e89e510ea278c39887db10c2279c39e8aa1082a270c3da88210836273c22b81e9138e21544f4849f079e13d4487888313121fd431d863f121a225c4ca88130ec2276c2c189d70b32162c343864112020efc489888b114e232430280071346026c01e80430afa04540f98abd134e09344d941e98006028432e862313ca196c4e9865103d226dc2048aa083d302843118c8d139e1944001865713c2196c4e9865d13ca21d44f1871b07e20d5c0f4882110c2279c39e8a2b135e08ac22e84fb121e24444898883110e222c4c488db12e227f43c289db18d2160c4d389d7151e162c60f87f513461c3c5144a2b8142188c64689cf0006195c4f0865b13a618143288a2b0426087c11a89b31133269c5478a2d11320482515c0a10c46000c32b89e10cba27940f4886113ce208464689cf197a270c1ff8a2b04d209d41d78149133d28ae05086230ca2000c32b89e10cb6274c32e89e510ea278c1ab83f10e3619045158005133e01dc15b88db11ba221c4458911116e13ec0c0843f02560eb2515c0a10c461944001865713c2196c4e9865d13ca21d44f1835707e21c6c00389a3029228a41d688db087e221c5154cbd8142188c32880030cae278432d89d30cba279443a89e306ae0fc438d864104e6115c65484fb133e244400288871346236c51441e98142188c32880030cae278432d89d30cba279443a89e3191a273c1ab83f10e361814320863d0fbe0ffc4e18273197a26bc51f89b3043e07a465482af133e235c002889713462254035804b01a2034c4d38a8f04b2331605d8120997b09cc05086230ca2000c32b89e10cb6274c32e89e510ea278c1ab83f10e361904115812f047a32a465dc9a3196f00144cf423d80d608f45144a3f8142188c001865713c2196c4e986050ca2090c37d8c1d147d07a614782730142188c32880030cae278432d89d30cba279443a89e3191a273c1ab83f10e36190431d817703d2087c654899f000a268c0b7804314520f3446b8491195b225c46481f2995301dc099823d056d323600180a10cba188c4f2865713c2194443784050fbd322e26c816d079931765478605024e04a45168c5f0b0a30bc2d580590aed31665f986fc986f18145478263183e1bec61b800695532aa43c14b9b818a33025c2c2db086d2bce5c782b695532d5408d4aa78dfa1bec2d78a3f8d861612516ca8f0176030c0038a15983e161244cc0e701de30ba43ccb9b0631043e5478c5d0afe001408748778ab215d230ec29d065506ee07481268143000c32889df0cce198c334862b0c5218944ea89eb13de21d44f681bb0fb61f84410885510c221bc1e789f313e2274439e80a11372105420489c51392115c24f87f5131226344418887121e23e427a84f3074e084c11a834504d226a44e08a8f170a3172050c6510006277c33189eb0cce275433489ef10ea27b40dd87db10c227c439e886f13a2) (q (ReplayFast.packedGroup 6 0x1c5435686c30d8a1a1c2c289db13d229ac350854f105226bc22e8adf135630e41158c59116622dc441888b1312248c2b387090e1a1fd256fc86b0fb61cb44db8cab079e02844e98c1113be105c20589c31656271c00389a30122059463146418142274c6088719186a19044d58adf0b061b0c07789d70df61bd4298873f10422f7c4f2886113ce1aac5e989b714760d5c20b89c304e6332e3da86d897a7107c04e8bd303552f7e4ef800318ee19445c58357024e02744db4adf8c8226ac56f89e517be31de1e783f307ba26dc4e3809d02d206a25efcadf13ca21144ef80a113a6276c2a78c350e32000c5ef897f15c92b7e4ef80a113a6276c2a785850c8226ac6088bf314761f7c04e885515be06ac4f4815302ce1aec00389a3113a02fc0a18c6313852fce4e98c350e321ddc4ef841f081626dc39b89c706ae1f6c410885513d21d8424f86bb0f8231da320c0a113a630d438c8c110c82279461c8cc7123e24844918883110e222c494896f116e332c1e78c59045626bc63389e70e7a20fc3c28333068a0d445f989bf1376161407680c50249332e05089d3186a1c6465887df13ce208442a873d0ef61e144f483330ec22fcc4ed4cc7986a1c644ef8003197b15a42b5854f18bb14c46024c5993a630e44ef8003031606240a9815d02be268c4e38005133e04cc4e183ff0caa28ea61cc079187130de61a8719000622d44908c370ac215a429c8c3980da32ea61bc9df0006154c32589a30312001403c899e8c8302844e98c350e32277c00183f5108a2f7c443897d0c822b9261ac5f30bce30125efc96f125602844e98b8b1822277c5f989db0a9e2f7a5f9c0a113a630442c186c301de275c37a81250a621cfc34380a30b392f7e5c588450e32000c50689f90fa226fc4c080ed1116049c49180630ad12e2e422871913be000c199865113ae160c4ed854f0bce2b94443896f13fa27e43a089bf06c226ea572c92112fa158432bc70d0fa1194638c85310be61cfc3c2896f110e24844be85610c8319243e740a198222a3c08589ab014226dc3208007185e160c4eb8b8b139e2f7c1c0836706e6278c4df89bb0e7e195c0878c8f0ca21cc415f82c705862fcc4f283af02de05cc42289c3078a114c13c8491099e290c4e54657814226dc5ef837313760d9c4df838113c60ccc6088a8f0c82001c6178b8b139e277c08589ab134605740018213049a09644d9816f135e311c06f845917e62e5c4f28aa10fb60f3c204882110aa195c4e389e9007a1f045724b978e2e0fd44228b9709f52fce19989df00061c5439882bf058e27941e483f5108a2bbc4e34bdf98222a3c05089b70c82001c6178b8b139e160c4eb89df021626ac4d1815d000628fc109824d04b226cc4d78c4717be048c051802d017a15fc4dd87150e5e1cc43a5845913c627941a883f5108a13ec48789111106221c472897d17120bca5efca8f13be000c06880f10bb226fc2be85770e2a1cbc398803113c627941a283f5108a312c5cbc90d1222225c44388c912fa07cc32287ce947f28fc0934b8b86fa098c5bd8a3f8252176461a4641814226dc5478c11183e161432089cf06fa098c5f98c59024e1bd4468c85d147d19065478c1f0b0a00144cf80a1136e042c4d58c1113be000c32088d101d22e6c1b38127024626ec109824d04b2028c2d5827b136626bc2bf8159025a1164397873113c627943a083f505e6061457bc8e5131622ca468ca8f183e161405089b7182226fc46889e307021cbc5f3879f17161e92468c005133e23444dd827b182202844db8a8f183e161432089db021626ac4ef874115ee043c109824d04b226cc4d781590d7a12840728459016207cc5cb82f295ef1d044ed858513be000c38a873113ca0fd442289ff12da25bc441888711ca25f44fd87cf0fa2272c3dd87af0f4e27a44e189e7109e1a7c23887fc91a3304405089b7151e307c2c2864113b6001408589ab13be0dcc5eb80c501a2039c02c804d136615f4109825902b21af4250872f0e62052c0f989e313ca23444228af7189519065478641137e0d1419b89e313761cbc5eb8a2d80b215f2320c333151e03a45cd8123137616ac1a8857f0e5e278a050ca8f18220aac3208a2d183e16140508b4d939e0d2419e8cca81432a3c60f85851822098c0508bdf0e6a0c7a516c64105562a3c6088007185e19744e78263014228b439a810e8cbb0ccc1a4833d13762d344df4641821626ac5478c1113be000c32089e310ea27941fb871f0cba268c617815d00d631ec4f487bb145a273c41787cf1306256c45c818904261942516c871186d197632089e310ea279438f810b13560fdc5478c110d9e000c0028c1f133e161403b827514d60adc3d388dd111622dc4c0863b0fa2208462c46418556042c4d58a8f18221ddc38d864113ca1cd41fb810f0afe084c131824d139e26cc422865d000a267c03b82750c76226650282b68cbb277c0ac83f70006001c4d18c2f006201ac62381890722312a320c10b13562a3c60880a1139e0fc43208007134630bc0358657187201ac4ef815d07e21c6c0018213049a06244d988b5116e311c443888b1222237427c82b510660a5414989e9138e26fc26d86c11035195e4ef810b1356268c0ae80a1139e000c410885513d2195c109824d031226cc45a84a50cb7221c48884f88caf) (ReplayFast.packedGroup 6 0x333c63089e714d621942c286fb0dfa311c2ee86a3024a26bc199837b043226ec27c826f17fd318e64a82b698c30e544f18c110592317c4db8ccf0142274c56687210aca19044d98c6313b6160c63d8c4713ae27a43a38c6113ca21ac37d85dd024a0ccc1bd89bb08b609bc5ff84f298c3317c4db89df00061eec3d387cf12f6260c441888f12be22e43898c6119a309bc1bd89ba98c702844e98c1105920e544f18c5f136e2b3439085650c8226cc4ef80030a9e159c48f89211246249444188871116223c4af896f116e237c630833306f626ec3a4826f0e260adc50683cf199931864ef8003009a04a400389a3012205844d5821f07e2062262fc381009a04a45b9c093000d2b7e24884a115ab20643b589be8acb0e544f182c90c8226cc05089d31822277c00188210df61bf43568565105220ec4f489e518f632ac3ed858513b60f3c38a872d0d42153c4db89af15be2b3410c89ab0ace281c62c45659822208437e86fb072a278c16480a113a61b3c4f38a6b0d4616144eb89af18f617744f48125024220bc199838106f6018c4f289b7147626ec39083cf04de1d2c22c80b715e50e566088395104220fc41986fb0dfa279c4f4869f0d8216121cac0a113a630d438c82c90c8226cc60889df00060e544f28565079e2b5400289a30aa615844908923124a221c445888f12de22dc46f8b73136e107c4d5821f18b12dce1ab87850e1628a256ac3cf0142274c38c8c11000e267c026833315aa26dc03d8275198e295415b4ad5866602844e98c350e321054163837313861f6c4dd827d10c21d0436c87b513cd159605089d31822277c51d8cb10fbe279c42a873d13d21afc2b28007009a021c199812101a203ac4ed854f18c1159661a871913be000c0028093134604a42a98ad4872b30d438c89df00060e5400389a30aa615844908923110e222c4b789810aca0fcc1fa83e9136e26ac572c89d138515961ca8007186a1c640018b8b0fa204a438380930f0a0d5c4db4395809a1fac5c542c98c8226cc05089d31822277c001839513c60b244f288450aca001c3f58b8b15a216144eb80eb16e61942568c845186a1c644ef80030b0603144ed89bb0a9e1d044ff8ad115c91fae1e783f307ea0f744db89ab0cb2271a2b2c845186a1c644ef8003000a02fc05d8029017a268c2c289af1376154c623821906a215846258a3712410b2605089d3072a278c61a8719014619044d98c1113be000c164882110aa21844f489e70d7e129439e8c630b06317c4eb85650fc20f3c3f58007134600842a9812715ab15841998ad48fd700144cf87eb06662dce1ab8127010e26da3f5c73d186a1c643c2896d12de25c44418887111624a449089130b3a331c27987eb001e1b622b2c9e30e7a20844e98c350e32277c00187370faa3344003899f010e049c2b283330c922dca668c73d004200a405e802b024e0ebc4dd8333138609e46654c638b0a1b342d786f498bf30440758c5f0176001a164cc110fb61f7c37d86fd0e6e0b1c2d782c90b0a177409343958142274c1ca8b2b8e2a1c743c3c9e510d61f6a1cacc110c821e1c59589d7014626cc05089d313be0e542a9864b134600144cf8c63024e0e041bd89b71376033c144807b0e96303c667c3cf07e6333665589e4981f09d40938333181e0adc4e188d911062204472801f05e604ac21f83b098c700144cf80a30006018c0428087135626dc10f83f104ea062445988b71106222c44088dd003e0adc0968349135e03044dd43958146277c0018c63000e0e540938063010a021c2b389ab136e248c0ac821f07e2222c45b8188872b267c001833307020dec4db8289137601ec137874b0ace247c4928883111e220447288df003e0bcc15b812b087e0e5463bc3b11385318e4ef8003000a00844d1812702c20e041b789b7137e01bc14980df0ace2f4e0258c3112392cae2c28c1101d6177400386fb0dea02ec43286aa959b01ec0378cba8f0f160c2d786f50dfa216436646418142274c60886cf13be000c32089e31656279438e8787135631dc5e9858314d6276c3d3883b0a9e1f444bc897b1302225c441888b1282257c4c48923159a26bc22e8c630ace333406280bf1376267c3a4827b0e253336031812902420e0407389b700de268a631c6cf14d602844e98c110a5a14e4384899f0fea024405f868702521bf43ca85b2959b277c05089d30b06276c2a7871d1822000c35080c30dea2b3435686c513d21eec3278c630ace14b429c85b3133e1e5465a4c6380c600ec5efc12101ce268a5e9cb2b13ca1e1c4d58c770142274c38e864113c630444ef80030b0a275c3618c7b0a621bec37a89e91042219434387bb13ce1aac3e787a70e8e25ec441895f13121c4c3fa8269087e115c4e1814507611e1e05089d31656279438e864113c630444ef800318720fd45e9858513ae1b0c0778c7b0a621bec37a89e91042219434387bb13ce1aac3e787a70e8e25ec4c088831116257c4c489230e261fd42b38269087e116c2a689bb0bc203041bd878706112f4e1fa8c390e3a1b3c4ef80030b0629ac4ed87a71076153c3e889791302260c44b888b111e250449188b90ad2159c2dc8539133e00144d1815d0312193c11587bb135e27a4350885915952cae32089e30142274c60886cf13be000c655886b079e1f6c37d86fd154e))) (q (q (ReplayFast.packedGroup 6 0x22dc4908887114a000c12d824f04c226bc4d989ab015a060c08a812d01a632ea37bc3330386278c4388921110e229405089a713be16144ed86170a9e17a437b875f0b921e842d687530dfa26ec109825b022a02ac4d746f78666247444b89310142269c4ef86f7104a093c4d980db0d7a172a412c923111622dc48e8897128224c405089a713be000c37d86ad0c9e172c06d80dd136626fc26386c50a5227a41e787c10312271c20189aa8def084c08186fb0d5a172a0e1c921110e25bc48e8897126202844d389df0e3218040e182130c7a273c54188250206041c5b8858513b6153c63085cb0d5a1bec2d086f696e3160c67089d70d0e14c45b848258142269c30087191242221c4b7891f110624a4084858313ae14c439f87850efe1d7c67086870b3a02b44d786a313ce209433ac67513d1338637e85cf0ded04262c289db18c21dfc39d873d0212279a630c75f0eca1d844df89e917e7132440c463d8142269c1ad822f044626bc4d98cdf0b0a276c35081e913d22b2c410884f0c7a1e120f4c8330ec21e0a0e1c0a1134e180438c8921110e25bc452855b038626ac0f489b318c2273c1ad811b19be276c2e48783104221144f28bf30fbd337e2c186c313ae1cfc3c2877f104220cc66ec75f19b7205c4f44c61838626ac0f489b3049202844d386010e32249444788df1242221c4b788a5123a225c4a08a8312662794630811b19aa336c4ed85830d86275c37d873f0ba21e1440b882b13d1336e4ef80030a9e171c06b80dd0c9e268c4df87bf02ce131c66cc3c7138d33561e78419081e26dc4e18273056d31861998359068e26dc4df8419098e14a20f4c0a1134e18044908887114a335c0f4835b139d07a605089a71242221c452860119ae0d4c4dd8359136e07a44df81c313561c6448e8897120223244ef8261150624cc4f28cd518c21064295852908f2119c24884c90982270c4e589e9138e0e243dd83ba99af047408d80d301b6268c4ed80050b06267c05489d699ab0ccc1af811d023626ec06980a7197531861e789df0a5614a424884c9097613044f489cb138e1afc1eb81ef138606bc2d7c47b135d07a61a380d90235070e05089a70c021c64491888b116e248444388a5000606240c183cf0256070c4e78a830fbe27941fb83ef136e270c1d783ad050611ec0f4899e838704ac1e7835b07e20f9c08e89b71386004c3c340a193be000c05089d30386084c12f8263049a09644d589cf136626bc61c81590b5e278c6638923111622dc0c48183079e0fc41f3812b025a26dc4e18787994a267a2d7c1c3049a26cc4ef825f1356056405089d3187209644d78263139e084c00185650b5e062445888b3116e22e444b88831116223c46488811246260c63081f319a6276c2c189d70a621e1c2a98649134600144cf814b016604b400f82690e0a1c3c13a827d0f9a26dc4e189e5082a0eba3c3c0a113a6000c4ef81c304be26ac61c824d1366056410985af031222dc44589231162225c464856504c6273c63081f319a6276c2c189d70a6231ec4f489410c9e159c3dd87150f0d334e2a785bd199b15a4381856298c312944f4885915bd16be0e18263139e097c4d583cf07ea33321cac8951192012c0f9828f092212741ca456593be1af435f82c993b631ec4f441c38142274c60880030592273c2b289b70e422b342d7800513462a0c37d86fd03860e0c65a89ab17fe17742c286a10b5a26bc3d2873919560f3c2028411138e270c139812f15b5070e05089d30592273c2b289b70e422b3454185af000a268c60889e3198e249444788df154e070c5ffc1250042049a541c85d150627a20e1c2c9139e15944db80a113a61c8456685af000a268c4f18cc7124a223c46f8aa71246222c45b891f1106262439b8c1113be000c37d86fd0fb61a1c4f28cb5135617740ae83f70312061c2c286a10d3e26bc4f381c30e7a20dc3d387f4954f0ccc1b58377137e26ec149826f056116be05089d30592273c2b289b7159a1c846088007133e14e413a85af009a0ccc1c1837713c61cdc4dd8c35198e1d0448f8921124a220c443888f12be25bc46f87130f0a0adc41087c50fb627922d7c2c9139e15944db899f04ea02844e98539000e2b343908c1113be000c05185af0b06321c07589d713d22a0c37d86fd154e176c34389b316e2278c5e483830f46021439c89ab195605641e78411138604cc0c38baf803e29744594b71986a1cfc663859d115a247a541c9df00062084437887110d227944f189e70f76331c3d387c711a32a0c49145af8142274c16489cf0aca26dc56687211822277c001858513b603142d7854f13761bf42b3882110e224844f18887186a1d04320c34d12de1e122b2cc1106fa1594003804d010e2df409385850b5e1bd446886fc8acb0df460880930252049c5ae80bb0b0a17745d742c98142274c6088641059214c429c89d7133e160c00280bf0aca26dc0498b710251159605089d3059214c44eb8539133e02fc2c187110e06190460882ab0aca0f3c1f98a3b13c9159656689db136600144d180e113be1af42a78565012204a45df833313c628a452a8cc68acb26cc4ef89a302c2000c4d5816f043e06244588897112a232402581f3051e0a542488395879a271a164c641136602844e98c110d9e0b241ca89e30aca317c4db8721159a) (ReplayFast.packedGroup 6 0x3fc4e9887513ca181405089a70d9e277c00188ad0e5e2b2c65589cf19f6160c53585a90a8a276c3d3883b000e267c04787eb0afa1f442a6897912f6225c441894111ca33f43d2885913d21eec35d864e99fb0ccc1ba89bb0e92116c13d80a705e533ee07f89d3115a32ac4e7860515961cbc43a89e50142269c4ef858513ae152c63d8005013600cc4f489a30afa1eec675854d12f225f444b8887112a24044528cf906660dd41b489bb137e02bc06a811699f30b5416783cf051e012c06a89bf0536271c24f83be989720bc3d186fb06660da41098c4b094626fa655c60515961cbc438837f0f461e942d485850a96175c04d857c95971cbc2bf8c47011e001a456c0ff13a621d44f280a1134e1b3c4ef8003136e22b42c289db14d61e9c56589cf10e2293467789ab19ee2cac3e686490c8a1eec3df89e91956271a67bc26904ea09cc137899f138626ec667c0cb08f20de43a98308959703fc4e9887513ca1b3c456858514d61e9c4ed89b70142269c0018ccf06aa20ec3e8897d1656221c13a88a5133e00144d18c1501ae26ac11a811a915b26dc56580ff13a602844d3858313ae22b44bd897d1302260c44188871116223c4af88a511ba22e467a89cf199e0d5415b82b504ea09cc4cf89c3000a268c0218295022e046c4e380ad042608d411189af135626cc0a1816907fa069267ac9b701fe274c43a89e50c0a02844d3800310e233bc678826904ea09cc137899f138626ec0028479195e0ec4679c9ab0256061a678c2b706660cfc1a589bf13761db43d0873b0ea21c4c3d389e6915b277c43a89e518f627a43dd858313ae26dc05089a7000633ac4e78cef0f9a1c3c38387af0f4e270c4f38a6514c61d4434389bb069602bc15b859d115a2362677c875079e0fdc4d58c33195d33ae4ef87bb105e33aa657c60510e209846574acb81fe274c43a89e50c0a02844d389df000614b4388870d159616144eb8c7b0a7e27a44cf87bb188e26dc67389ab013215dc2a685d519de1f1c410882f0df609844e74cef93be03fc4e9887513ca1eec30280a1134e000c4bc8981112e222c4a088dd0c9e1afc4d982490df621c44e78ccf19db0d5415b4ce780060fdc3e689811306222c44788dd11720adc159818906660d5419f828f043a273c4df89b30eda131c07c832e988f1cbc04d857e959714b407f89d30c0a160c565872f0afe15d40478558959703fc4e9860510ea27942c189db15961b3c535870d0e2202844d389df000626dc5958c4713560fdc3e687d10c8a1eec3df8821107627a44e389cf1957131440d88190d8a1d7c3b589b3137e087406d833f1539311e3678a6b0b0621d44f28003149a30544e7883b0fd61f42595c9b70b0603fc4e9887513ca02844d389811116237459589ab149a30544e7800506aa2a244cf4b2b9306223c45c89811116237407f89d310ea279405089a700060fdc15b818906aa084c11489cf135e21c460e4acb8e1a14b44ef80030a9a155432485750aee268c3978099000a26dc4d5899f07ee006c412c7cd16be061a0e1c95b117103fe05089a713be000c61380ff198e278c5958cbc8203153c60240ff8142269c491888b1302070c4f180ff139e0404109822f044626bc4d98acb13d2209467384b78c2e12da565cc7b10b22b2c3508584820303fc4e781c313c6248c4458981116e248444388a5123a225c4a080a1134e309c36789df000604042c289db0c2e29ac2a78cab13d2311c4f2871d10761e9c3e88ce9999e0fd43f583e919d1311e42c80a1134e1f6c623872d0df626dc362835516e132ae4ef80030d76193c3e087bb138e279465583cf081606244d5410181fe273c0e189e31246222c4c088b71242221c45280a1134e309c4ef8c7b13d220940808c4713ca20bc3dd871d19d7000c3e387cf0f5e333c1fa87eb19d3270c4db89ab113a001a623c0a1134e000c65587db079e1cb40c489b713560d541248b7199ae26ca412c9df00062084432886b13ce279438e87bb0def1e9c3e341018b06275c0e189e30c1603fc4e78921110e229448f88831252247444b88c90142269c61386fb0d5a1b0c4d98cd7188e07cc0808b7081ff070c4f18925111e237c4908887114a247c4418929123a225c49880a1134e309c43886f701fe335c4d9824f104a339e2c2860b0d861bea412c0a1134e248444388a5184e1bdc48e88971262247c4418929124a223c46f81c313c603fc66b89b3049e046c43889df0b06185c4ed854f0b9203744128ce586da26fa07fc21310e202844d38ce701fe33a42c289d70c1602b405786fb135e26ec2ed86c308fe0de44d9852b0f4608746724ce990e202844d389df0b06185c4ed86fb0dfa153c35685ad0d42172c4d7875f01561e841bc89ba99cf084c43880a1134e045c5b889d70b06185c4ed86fd01b603742d686a1136626fc4d784c706da08a429487a519cb26ac38a8cd496e302844d385810a62276c3058ce10df61a1c2ed86c30b3a26cc39d874b01b21e844dd8363137d1bde0e189e310e2247c44189290142269c19986f70b06182c4eb85310bea2dc410981070df61bf42ed86870f421cec2ce4b718b06275c305833310e2247c4418929123a225c46480a1134e2dc437d86fd0d5a176c36186870f4226cc39d859d020202b405781f3135e26ec2488ce388fe149a5b8c9231116)) (q (ReplayFast.packedGroup 6 0x26cc4d1816d153d335605089a716d22a844f28c4719231ebc3d389c313ce11f4434869f0ff9311e63489df00061f443e688211056192432287bf18c227a42e589c7098a035c1e383c500b6268a5b4c9df0006100420d840d138e27944e187bf16571ebc3e647c58142269c45689e318d203fc4e98003136e1c6c1ac87c516d2273c5958c470c7e25bc44388b511b60adc66a826919e630ca31fc9db02122084434863e988f276c05089a706b21c6c6348003054e279461d82b711b62374443888b12de26040848821168d30ee134827304de270c4dd847907552cae4db83cf054e279439a8b2a96d31f144ed88ad13c602844d389b706b21c6c63480ff13a628044f28c3b079e0fc41ec87df1356271c42a8099182a32444f48213049207a44d9897716d2335a61dc0a1134e22b44f189b70f8a276c50089e506b21c6c6348c3b056e311c13a88b5133e221c00288a512de268c31e8c4581ae046a61dc7c513b622b44f180a1134e26dc1ac871b18d203fc4e9800311b62374443888b114a25bc45b863d03d2312c08d8cd713d226ac06880dd136630544df81670d8a137c124821094030d6438d8003108a0fcc50082b711b62374443888b12de26045a3ca0d0fa12806422870b0e1e2d1c50047c5915a278c05089a7136e0d6438d80030f8a273c61d888711b625f462289e5108a0fcc3e8870f056d311645689e31876221c46d88b50b06275c39f80a1134e0d6438d8c6901fe274c62383cf07e20f943ef89ab1386208442a80990f0a27a460f8971000e222c0a38913075a069c0d5843f188a084c27b4c478006312c15b89ab04d209d4139899f0ce6270a61dc0a1134e0d6438d8c69114a25bc31e8cdf16e11f1645689e30142269c4db83590e3603fc4e9860500061f144f2893310de26ac3ef83cf0822270c13982b711ba222c45b8ba78312084c10e86fb0d8626ca3e2c58313ae26dc4f186050142269c3e187350f8a2cac5d380050aae152c2ba4ba78c0a001c5d38023006215fa5d3c9a3000e160c4eb873f0142269c1ac871b18d2181461d857f0aea00942ea8c3306520adc2ca88db110e22944b7811d0f0a084c5d34c3b8a5a00cc6148c3384e609bc4e189bb08f20ec2595c7c30c0a0f3c1fb89ab01320984619857f035600c400347c58e7e0d6438d8c690e1e1c343d787a71386279c434847d0ffa1a1c35189af015a1674494888311b225b415b87c50f0922b607f89d30142269c4ef800310ea279461d89cf195626dc38f8cef142a26ac623800513462cac2c28c7b13d21eec45687cf0f9a208c38787af13ce270c5328a630ea21a8c4dd89af069608a45148ce7940a0622456c8ad1656275c2c4858501fe274c43a89e51876273c65589b70e3e25ec4c089831106222c447895f11ba22e467a4b2b988e001407f89d31876273c50a887513ca32ac4db8cef0e3e21c436789df000629ac67b8b2b0f4e1f443e688230f7e27a44e384c510362064362876b195f05bc15283cc988f03fc4e98c3b139e28544d5887513ca32ac4db8cef0e3e21c405089a70d9e277c001899f04ea2934657858514d6311c59588230f9a27a43df89c7098a206c40c86c50ed626cc4df821d067e226644c8188995f1c7c4ef8c7b19ce31de3dd89e8949b1ebc3d389c313ce299423e8a630ea21a8c144814b0761285665588750132293450a8cae987703fc4e9887513ca33a407f89d310ea27946758c77187533ae367882f107627a45358c7b0b0931de07f89d310ea279430280a1134e1b3c00187010e1e1c343d787a71386279c53588650b0a31ec4f48ceb12f626044c188831116223c4af88dd117233c462589b713562b2c44e854a987703fc4e9887513ca181405089a70d9e277c0018c3b133e31dc4d58c4b116622e4441888f11ca260c3e587d10f761c5438f89e9136e31ec42c8acb0b0a16a45358cfd0f4931de61d899f000e22b407f89d310ea279430289df0006026460f858513b616dc2de85b914de27a442c8c470e5e2b2c64d85a90b4e271c3d286f30dfa0ccc3628213156226ca623c0ff13a621d44f28003136e1c7c13a8b2b0fa130ee45680ff13a621d44f286050142269c0018005134630ec62389b70e3e0d543e889811306222c44788dd117228a415a826904e60a544e189c7189626ac0a383fd075d312e11a8188987721d44f289df000615140138031006616144eb8c7b0b1a162c4f487bb0f9625ec44189891876279c3fa843f08ae31da61dc00310ea27944ef8c7b13d21eec3e5897d110e24444bd888312be14b4302856d0afa1c543978713136e09cc13789c31376121c1d8456d90ca18142b685d50bae1bcc37d879b0f461a8c1098751066626bc61d84fa915b03fc4e9887513ca181405089a713be000c45687150e3e1c0437f8705136e2b2c65589cf19f600142a2809b006200cc4d1858513ae15f463d854d0baa175c4f487bb105e34043e5897d19f2221c4f3891110ca312a680c3cf07d233fe1d789c299f325e44bd88971106225448088e519f20ccc1ba89bb015e116c1794cfb81fe274c43a89e5115a1c7c4db8cab139e181456587010e2a02844d386cf13be000c003854b011e1fac2c18a6b0b52169c2be89db1076153453789e910b21e6c37987a50dfa1d7c3b586ad0d8a0ccc10989bf1366036454e4a6f8f761aec53787ca915b) (ReplayFast.packedGroup 6 0x15dc4db89db0a5a09d4571ca61152517264ef80ff02ba268c002899f025a02844d380a50372057c4e38159136608d40a983cd0b92133c4ed81b50d8603d4105456d81fe054c05089a713be084c2b68063013226ac0ac815d02be26cc4d189c7049e090c002808f00a2273c4d7899f136e0f34052812d06aa0fc413a8c030922133c2788445139515b6109860501fe054c05089a713be15b44d9824f0492090c4e789ab135e040c0ae815f1346271c0028c1f133e276c052812d0b920a3c02f829f0afa15dc4db87150a5a0d5413a82b10c7b007c52e88d88b93040c00183c919160f3c4df818b0686037445b8a4b022515b6109860501fe054c05089a713be05840ac8163134626ac4e38005183e098412a8c9b133e276c4e789af136e09d406d80a506aa01cc08988a3114a220c443888111b615b402f83c9079e102c61f82b68adb15f42bb87150a5a0adc00f83cf0256069a07fc0a1134e277c00180ff00c6040c4d5821713ca15b4003899f00e601d44db89d3191a326c30289db138e1efc2e489cf0c7a084c12489b301b61af424e81f31192233444b88871142250c327854d0b6e15f4637872f184518f62b680070142269c07f821713ca17244e787eb13be040c4d5899f00e626dc64d89c70f7e01d44e98c8d13b6018c001863d1366088c06d86bd093a30940f9854d15c52b2632788ad9126252231ec0a1134e03fc10b89e5020626ac2b6899f00e626dc31e841313861ebc00385c9139e1fac4ef8c9b138e1efc03a89d3191a276c2c28605001e003403186cf0006059c0d18151183a1a8462b88210dea1f2c35687c58d8a196e63989e88c7b03fc05089a70ada267c03a89d3000e01cc4db8c8d13b6085c4f281031356018c4ef81a91592059c35e89b28b9303fc05089a70ada267c03a89d3000e01cc4db8c8d0b0a085c08189ab195610641308af08adb02844d380ff020626ac0318005134601a403389d3136e181460a85830ada273c20c826117421bec4348ba28adb02844d380ff042e279408189ab000a268c03389b7113a270c3d7806913a630542c189d70c0a00fc03189df00060fa42e489e30e5e2b2c63d8ceb0afa27a43dd87cb12f225ec4be88971106221c4a089891222193c2b686bf13ce26cc3a3845704921fd43438abc8b93000c634835b0e2e1cfc4228b66842f040c4d585c9133e00144d1806900ce085a2e4c103135601cc03a8217936e194c4e9410380ca01c465d40ff8142269c00180ff13a622b44f187c50206273c1ad8c87079e085c4f286530e621f6c20489ab104221544e38235189627a445a849f0cb5085e64383cf0142269c45689e30206273c1ad87c518d2277c0018717108a085c4d58407138e29dc4be8887114a24444b7863d0f06046c27c85c9189d321e05089a7115a278c08189cf06b61f1463480ff13a6000c55089e50e2e211410b89ab175a25f444388a512de18f43c1811b19ae17244d98cdf13b52eb64ef800314ee271c64d8007194e270c3d78b7187d21f4210bc8450e2e0d6c1fa8c4b116a22e4443888f12de260c5d6878482071f1445689e302061c5c4f2886f16e1040e3e288ad13c603fc4e986050142269c001821706660d4c1a389bb137e040c2c2869b000a0a744cf8c8719aa0f3c20c840d16d226ac4e189830266223c45c818699ab084c04780050142269c55082cb04fe2bc44d5814f045226bc23f86a1019a2a42578c9e50c0a028457889a6990f03fc4e986050f8a040c34d8585115a02844d38ba71542279464389ab04c22bc66448ac90b4e2bc2643c7c5115a278c05089a701fe274c10b835313761814081869b011e0ccc1a389bf053a2e9c165827f13862a844f289db0b0a321c1f788b11172225c4478931130633525d3c003079e10645b489ab0eaf26140c486f3912622ea34dc007013630ba081c8ad13c602844d380ff13a61f1410b835313760ccc634860513be000c2c189d70e7e323400389a301360a04379882110de21a442e89e513ce1d5c4f487a70f761f1c4bc897b1306225c441888f112a24a445c8ba705960a3c0818c87135609845d08ba282070ccc0818107009615342bb852d005a1674184869b08fe26ba5d3c28100060f3c20c851513560c240c480c7045226ba379c0ff13a622b44f187c5042e181405089a700061bcc1e7841916d226ac4c1888f11722e9a379c7c516e2279407f89d3191a268c2c189d7115a278c05089a706a626ec1998c690de6096c13089af135602b4109824f190e26cc45a8887114a034c08a4c87800606241f78183138604ac13f83ae8de7160c670852b08fe120435542178142269c63486050de6160c4eb873f153e085c4f28b7188361f7a10bc0a1134e31a42c189d70e7e2a7c4ef80030cea25bc4ba8887111e25f44548b71190e1bec67089e90d861eec41589b30dee335c4f3821718ef1a8c4d74b718426093c5b846758b06275c39f87850efe20ac3af8674953f277c001882110de21a442e878513ca279c4f4896f0f4e1eec443897d0f8d1bce05089a718d218144ef80030b0a276c31f896b12de25d444b8887111e24c44be88a919aa0f3c55089e519221bcc410885d18ee1f1a379cc910142269c634800318c22a7c3e388371056279c4f4869f0de61bf4362821316e12a7e4ef86490c8a1efc3dd85cb138e27a406d80d7098a))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc3e28a01051e0f240cb8a2712fa2604443888b1222248c27c8cc70ace088c4f1853115e3269c4eb858316dd289e4ef80030f9e2eb43dd89b713d20a4c26d89be8caf1c7448e89790cae159a510c3330e3a0f1c1e28169051e26cc3e28a018096225444b88d712f20ad45d689b68f8b037c06989bf134e2e2c3b8c36f13c5126607f80810cf6279438e89df08062a0c130849913c630d4663891d1242249444b8887111e25044b788df0346268c2a984230a520ccc084c6750211108e4ef8003098613144d989e90d7e108a24cc2610806020433d89e50e3a277c00184990a9e154c4ed89a30b0605ac0d189d70792237c298805100ae223c5e48925134e309c2b54499810219ec4f2871d000612642b385690a6214e461389d7133e269c1c1856d81222db224cc261010219ec4f2871d1506100c07f891d124a225c44788951282237c0d189a309320a3c025856d078e130c26089b301be26fa2b6c40302d20f0c4d9852901be339224cc403010219ec4f289df00060f241e28169098a26cc4f4856508471eec32741a382d615741e440ff810219ec4f2871d0d9e277c00181530c96028410089cf08060f1c1e484c3098a26cc4f481611056208c4d189e314d615744eb88df0a6203d644789250acd02864ef864b0c9a191c040867b13ca1c7400187cf1302222c4918cc70ace15a44f185310a721c442f18c2713ae267c4d38005017e097c4d18c5f14b626da040c9df000602844d380ff0c9603d44e98c270346271c24c83cf0ada26ac201840b080e273c4f289b70e3a108c040865b91a215a22e4c973124515b624c83cf0346271c05089a701ea274c61389df01fe192c0a98003187205640ae89b3134600144cf85390ac6248c492888b111e22dc4c088df0aba0f3426189cf046a108c62c89e48abb00144cf828f053e26dc3908275056512660d189c701ea274c07f81530142269c4ef83c707920a3c24c89cf0aba26ac61c815902ba26cc4d184d9000a0a7c4df899f136e28ec1a1872104ea0fc44f282b1150a108a2aec1a3138e03fc0a983c90aba06a40d280510046001a2aec499139e068c4e380ff02a60f2405089a701ea274c61389df0c96084c12489b302c2268c002829f0542267c4db89bf00ea14e4390833d01b2289a24cc1a3138e03fc0a983c9078e277c26189b302c205644d189ab00a22c8a0d1c0a1134e03d44e98c2713be03fc325864d02a6000c0af816502c626ac4d189b3000a09244cf80750a72158c48f89231106222c4408981034606a40d2808b025626dc51d872104ea279400f83e1084602a43e689cf1922275a0d1c9df01fe192c05089a701ea274c6138165134600144cf8075000614e42b18925111e237c491888b1302057c4d583cf0346273c21189e5082e107c4e189b704fa1c84676442381ea274c4ef80ff0c9a000c38e87cf040321142ae41a3879e277c07f864b0142269c07a89d3184e05944d18005133e01d400185390ac6248c445898102be26ac32689330832103c4f289b713861c7c59540f593be03fc32681530142269c00186050ada03d44e78423134600144cf8201138e057c4d580990352068c50a893319122b141e7840f0256278c4f2854b136e270c14587170f5e01cc13a83050f99080607f856d01ea273c21189a3000a18140a989df040226ac0ac89b309860f1c1e68401080a014402f857d0aee30ac581442382a6277c0ae81651356271c100c099164103d62b689df01fe19340a980a1134e03d404c81a9034604ac1008007134630540b28b31138e102c4f2420181fe277c10089c70846058c4d94201840203d404c8c1f13b61614002899f0ada03fc0a981a9079e068c4ef864d0142269c64d840b07fa26dc4f2815118e2208460e4423840203d404c8c1f13b61614002899f0ada03fc0a981a30352277c32680a1134e1b3c4e38499136e01cc21189af02a208bc0528417152627945a48a010abb33ac4f14423800a267c4db82750142269c039820101ea026460f85850ada03fc0a981a9079e068c2738605028a30744e1842310ea1f5443089e30afe279c38d852d18d5126607a8099183e276c2c28005133e15b407f8153034604ac0d483cf0c0a277c32686470d9e000c329841313ca270c0a887af04fa315c60e86a110421bd43e287ca840303d404c8c1f13b61614002856d01fe054c0d1812b03520f3c30289df0c9a191c05089a70d9e000c199835b06aa0d3c1a189e3136e26ec4df88750e5e29ac3a98c9b08262e0c4f287a710761e7c4e389c302a209a43e5876b18ae196a07ac0ff0142269c4ef89ab02b205740af89b31346271c07a8355068626dc4df829f191503d64ef80ff135605744d18005133e057c4e38159136602844d38235020615b43028153000617244d780f5014602a400980a713ae26ec60e86a110421bd436289e90ee208040d883c713960f3c24c855d03151dc60f081e3090a053a07ac0050ada18144ef80ff0c9a191c0a980a1134e28841e68c8b092213744df89e915e2276c2c185570d8603d42f0854b0df61dc43c5857495e3280c5498767183a2284410889717852886002899f0c0a02844d3828f00a2017c14f8c1f0afa26dc4ed871504ea288454945c993be03fc0ae89a3000a267c0af89c70142269c11a81030ada1814052812d0b92014402f829f183e) (q (ReplayFast.packedGroup 6 0x1a14001887f079e1f643eb840907fe06244db89c3116e1c84139888b11ba248c15b8cc71566159c199834913c6178c29887a5144e26ea43fc9df01ea26ac0bc89a302ba001c0cf89cf0ab60204342800310fe26dc52b89e3198e248c44588b70312060c1f3812b194a270a52bc86b14031cb43ee487f93be268c2a989ab02ba000c39083f1031222dc44588dd1246159c38882b705660cf414789bf0abb0f241e284d902dd05e60cf89cf01ea26ac2ad80810d0a277c0018005133e14e443f8a010c9605644d981790aba0f1c1e484d9051e0a7c4df89b7067a1c8413a8a570561157629c8003079e10241ff89b713861c84099856702f7281c0c5417981ea26ac4ef8a0102b226cc325887f000a267c29c819f139e156c04086850006084c0bd823502f2269c60880e70aba0f246458409137e26dc19e872104ea295c15b455d800a267c29c8051053e157409089b711b2028c13a8aa79106220400f4a0190fe00144cf8539033e273c07a89ab0ab602043428a01042608d4115821f134e26bc4d98c1101ce2a9c1e48051053e04844db80a30182030c39083f113760a244eb874b181d2a9e29c8003079e10241ff89b713861c8413a8133030e22cc45b88831116220446e801f056e028c1998124940321fc002899f0a72067c4e780f51356156c0408685000628041e483cf0fb21f5c20483ff031226dc4e188b3116e1c8413a88990266220c445833306aa0d5c1a488811246269c4f189bb003e15ac60887a50b1e289e3a989d6940300144cf800305420a7c4df89b7067a226243fc005133e14e40cf89cf01ea26ac2ad80810d0a000c0a9805500b6013c0b689b3043e21fc50089a7184e289c4908923110e222c45288b719ae312c1998355069e0f9c4db89bb17aa270a513c003198e15ac4f1871510d61f72500c55b010203d434289ab033e273c43f83c50a72000c5008333113226dc1b3838106e626fc4f189bb0e3230d4663874104f6247c4908883110e23944b789fb0efe272c3b18a2189a227a244cc72107e209d444c4a019822000c0918127014609644d7812d030622cc4418881003e09a413a82cb136d21fe29c8003079e10241ff8189136e270c45988b70e4209d40998883111632a4440892306660d5400f856b134e028c0d1c5e30245067e2ad808101ea1a14202819f1346068c24cc3c700b60f120d1c19f134600144cf855b010203d434284051356277c24884c3098a13044d989e9137e1afc0d18499134e304413183830f8a0f240288057024d1f1602a804f024d12664ef81590006309c10e80d91585068e4ef84c3136613144f486bf01ea26ac0ac84c1137e12440cf89a30ab60204342840510de1f744f18737186a331c3b1829f123a0f2444b804f119224c432b81f3093208742a781a28caf039406c81a28933277c0ac81f30b9608740d1c9db16fa269a0cfc55b010203d4342840510de1f744d589df006e05742a9819f098613044d9816f137e0f2406f828f054a012c396889513c6225c48e8cc6833f1a14202886f0fba0f1c1e2816f049e14a415f80ff854a0db439b40f5810219ec4f2871d01ea0f3c07f819f000a268c0fa89cf1506098412489a70122068c46b88df112e223c4a089250446331c294838313c5092638e8003184e15a448e8897112a250411183c7078a054c0b4828f1366034c025422393be130c2118161136507d61f983e915ca26da0d1c25f18220f3c040867b13ca1c742ad8a83034626dc1be8b5d0a5632d409381290b0a1be42ef80bb17221aac3fb87a10e65068e00289a3079e0fb455389c30252051c600419f81fe03d41e780810cf6279438e8003000e267c64d816b0fd614e44db83c9139e159c61d83ed051e014402b8261123e24944e181a11106223c0a2812b1102237c4d7801f0562028c0528333032f047c4d340ff81ea0f3c040867b13ca1c744ef854f0aa6190c32589db1346160c0028c9b02d61fac4eb899f136e0f1c1e489cf0a6209d41f684910986130425c828f00a2015c13089c3136626fc4e581a1028a04ac4d781af0166007c43f8881112e220c46488d903ea0ac406c833316f6269a07ac0810cf6279438e89df000612644e7820101ea15342a785530c92276c4d187cf000a326c0b58981133e26dc445827511ba068c15b855d033e0d5403080eb134d03d6040867b13ca12644e782010e3a000c07a819f080e0ff44db89c304e61ebc3e889811116237449182b70ace0ccc1aa85310a72269c4eb8b6d133d03d6040867b13ca1c7400180ff134600140d1899f11be14e407a40ff8006020433d89e50932273c1008657112e225407f81970096088c12487c51401088e07f8003010219ec4f28499139e080432b8897112a065c02589b3044628820cbc001133e020433d89e50932273c100871d00060a3c1e483c5032e05a451389811116248c66385670ad2278c2988c2715e1280651089b302d228041e34a218002267c06f80d301c226fc4d389db01222d3a500c0d10002267c01b816909b20f244df82a501aa025c4d38c11024d1f16000899f006e000c040867b13ca12644e782010cae225c4a0889501fe277c510822302d2137426784d9079227a4152828f0f76025c025864f034203443568143036a082a111c0810cf6279407f8499139e08045108491066600044cf871d0006) (ReplayFast.packedGroup 6 0x19dc4f283f70e3e067c4cf80770cae277c00187cd10fe19344d98189030e08540958133135e270c23d83f90759195e04080f513a619dc4f2865716562934561c71f136d195e4ef84c3136613144f486bf010203d44e986791356056426089bf0922067c4cf80070cee27943028003079e0fdc4db829f011e0f2432b80551642269c081821d158631a44f1872f158d29364ef808101ea274c33b89e5098a27a43dd84c1137e067c4cf80070cf2000c59589b70c7e237444589810f9a1f3c526882b13c52cae4ef84c3136613144f486bf010203d44e986791356056426089bf0922067c003860500060a7c04784010cae0f2402a8b21134e08740f988c9132e040c45881889643098c4a4c37d024d18fe04086791356181403b8275056e0ccc19f8335134e26ec1318a8f0252049c062820581d616120cfc08101ea274c33b89e50cf226ac4ef8003000a268c0cf89b700d61c7c1fb894915ca0fe44e187af04e6081426284c113d226fc3dd82930f9a2a141594205833e26dc04080f513a619e4002894915ca0fe44e182730cee27943d789ab07ee1c7c4d1806b13be057400183cd0c7e05bc10289a710fe26044c1888b111e237445c82b703120ccc1ac834b0452278c4dd89af10e2338a43fc9df00061f343e887bb104221fa102c005010219e40b789ab0cee27941fb871f134601ac30289df00062a3c1028a9f137e0a4c15988dd111626043e687d10f762084578c81b13d12a7e1b580ed17fd25260cf800501ea274c30282a5098218fc4a489a7151e0dac0948b51017e16124a4c005033e0a94260828f010203d44e98679135619dc4f289b707ee1c7c4d1806b13be0574001894913860fe461d82b311ba222c45b8189030e08a409589af133b11ec1d64949810219e44d5867713ca0fdc38f89df00061ebc13982b311ba222c45b898103121f343e8821d0f7620844d9887f93d219d6362881a8c7f020407a89d30cf226ac33b89e5033e26dc1fb871f000a268c03589df02ba000c109824f0dd61bc40c4816f103622e41e389e9111e0fe43dd89831656270a0cfc9df010203d44e98679135600144d1815d0cee2794200819f1292269c572829b137e035431f8213049e1bbc37889b302de0f1c24884c5097214044f489cb0ffa1eec35f89e703e6208c3f288d3133a203a31fc08101ea274c33c800508022b9414d89bf10fe067c4a489a70136277c4d589a302ba19dc4f2860515e22cc438a856f0e5e0afc4f18c69068e18fc4eb867516421cfc05689bb153e26bc599c47f0a5518fe040867713ca160c648863e966303d44e98401033e25244d3809b000a268c30282d506e226ec5908b2d8b062c8e2a28b749643275c057867495e300144d1829b137e03541478401013609a415d828100660ae42bc8b75137615342c183390096275c44a889b015e1d2c44b888b11c625141798223087e1482572c3c9078a130c0b7463f98d218140028b750e2a276c4ef80810cf226ac4d1815d0cee2794001803502562b941f789c302920eac4d78479045226ec0c18353116e2cd431f4ae58006061c45888b9112e223c4988983188d21fe07a89d30802067c4a489a70136277c0408679135600144d1815d0cee279400180a3005200ac1d789c307de1ebc33a80c9019626bc4dd8229025e117c13c887e8ceb020407a89d30cee27942c289d715ca0ccc1b2837f137e278c06a8c690e2e1cfc33a4ae593ae1614200808101ea274c33b89e505960b5414d87150e5e26fc4f180d518d21cfc1a38675953e045c5aa86749293026c4ef80810cf226ac00289a302ba19dc4f286050006098c1be8b5d17fe04a42c280ef017600a405e802b136626bc1d789bb042a270c13c845f07de1ebc097887f831220261d381ff954622ca0cfc40101ea274c04d89df010219e44d580051346057433b89e50c0a000c081803f134e098c1be8b5d17fe04a42c280ef017600a401589b302de26bc1d783c7042a270c21183ef025e2524379818481eb02042ad80f500c630e456689ab136e19ec64d8407000e268c03489a71822097c0cf89cf06fa2d740948585005200ac5c88b2d16661ccc1e188710a51067e12f8c11010219ec4f2889d13861ebc38e820103ea2eb44bd888312be05e405f80bd13ae26ec298874b04f21c4a0bcc12918be2e2c4f140f58ab602044ef80f50d0a26ac0cf89cf02f2001c4d1815d0aa621fc10982350456087c4d389af1366304405d8ae503fe26dc52b809313c604a40908719186a331c199836706e603bc49089bf1376276c44387650e8225bc3bf41ff98221c841f88ab303fe0adc134827313861e4e0a483ae83ff0fc439080bb1822000c46e88df1116223c45b8925030e331c2b3812b13c614b4298886b1012275c3ee89c30d420ebc37c85b303c200943c981ff024d2b9607a89ab033e273c43f8235134e05e4003822b135e02ec608821f1366084c4ef89a30aa605742ad80810d0a0f3c3eb840907fe26dc4e1872104e62acc15b88df111e2494663880913c52ace199833d17fe289e07689be901309cc39086cf13be000c2b385690a5a14c4384870d13ae160c53586a113b6115c37c85b30b721b143a989e9137620a41a482b711ae236446d88971106221c4a089891222193c3f7880909e521fe4ef81791346154c07a89ab02ba067c4e7855b0102))) (q (q (ReplayFast.packedGroup 6 0x144d182950102277c00182c1135619ec33c89e513a603d4566898111160b2646e892305661c4414c42c1806e271c00289a3052a277c0b28081000601ac160888b116e260443f818901ea269c109821f13ca30444d986771566274c15a855311ae237c44b888f112a2494025829919a63172160c005134601ac0bb84e7006e271c14a82ab0102277c00188dd12460acc15a82690e2209cc137833306aa0d5c4e189bb134e278c05e8c110532274c33b8a8f0852197409483af0b0a1bbc0188bc08533154c2b340f5806e271c4ef8003040229da01bc08113be000c07a89d30cf219dc4d589e5006e273c10083f5053226dc38f86751366056410f82c9133e00144d1816f00d6062445b88b90582222c44783cd11ba260c14787d10e1e0aca164c037139e020407a89d30cf226ac33a89b3043e277c0ac867713ca0a644db871f07ea0804001807704ea062445a88b71172221c445888f12de23744c182b70f9e1f441ab87bb141a0b244f14675810203d44e9867713ca0a644db871f0cf226ac01b89cf07ea181433a89811306222c44788dd1172226c4cf8275109d226e4ef8003000a268c0ae806b10fe06244d3821304562a3c55989af056a02ec1498a270241213e003899f00ee0af233ac08101ea274c33b89e5053226dc38f8679135600dc4e783f50402277c00187cf0fa21eec3d389e913ce13744278674857b0acc15b828f067a322c4df4299810203d44e9867713ca19e44d58037139e0fd410089df00060af414c864d02b205744d989a3099e00143be89cb133e0fec4e187af088209f409987cb0f2733241d34299857a020407a89d30cee279433c89ab006e273c1fa829913860fec16083c10456087c4d789b30efa001c14187928efb0a7c0b683c88783000c0c48185025600343c342c1810203d44e9867713ca19e44d58037139e0fd410089df000622d445c8887111e25bc4c182c10e021c1c3d38a0d0f9e279c4ed87bb13d2136c63d86c1109e26fc4f18817068a0e2e3af877c858322e444789830922020407a89d30cee279433c89ab006e273c1fa820113be000c3e887cb0e2e1eec4f189e909b6137463d89bf1366276c10f80e515590a6615e8491010203d44e9867713ca19e44d58037139e0fd410089df00061ebc14c89b3043e0b0445a88b9110e223c488898309ea1f2c22087bb1442272a160c037139e020407a89d30cf226ac15e82991366087c33b89e50f5e12441fa860513be000c43f8189030a269c031800d025e267c4d7800510f609644d18c5f025200e44f1833306e62e5c22989ba8533020407a89d30cee27943d784910cf226ac01b89cf07ea080430289df0006137426784d913d2272c4df87bb08820a643e5897d1306221c4478911117213d4279887f04560ccc19b89a7135e26ec54782bf818204a215ec08101ea274c33b89e50cf226ac01b89cf07ea277c15f83fb13861ebc1e083cd051e0a7c160829b057a001c4d189bf02ba2c8c4d9889b134e21fc1c58c3111612c8e4ef808101ea274c33c89ab02ba19dc4f287af006e273c1fa82010c0a000c10f80df09422ab443f8185134e04bc43d89af04b204a2556c8b11172225c44788c9130607cc32287ca8783020407a89d30cee279415f83fb13861ebc33c89ab006e273c1fa820113be000c0a983c1000a05b44cf89b304fa04cc10f8185116622e4441888f11ee260c1d387cb087e115422b87bb135e279c4f4884f19390f0615f83c102a60fec4e1808101ea274c33b89e50cf226ac01b89cf07ea0804003816f0136226c4d3823510fe2ab445a8887122213ec21f8a4d88aa11044ffc9af11e7272c46ac1b10871226e07a89d3000e026c040867713ca0fec4e187af0cf226ac01b89cf07ea1814126887b02520484163889a90f7000c05d80bd135e26ec1158459025e09e40ffc3a703fe061215fc08101ea274c33b89e50cf226ac01b89cf07ea080430283c7078a054c147805b0536001c4d1816f137e21ec44588b7122621fc4d3824d057e02ec05e89af137608ac22c833709f50afe003809b0252048415f889b81de2c8c2c2487f8006040c625487b810203d44e9867713ca19e44d58037139e0fd410089df0006226c43d89a702060354625838b009622e43808649111e260c3e7487b92e203d44e9809b010219dc4f28037139e0804302824d0cae21ec014802b19fd0e2e04080f513a619dc4f28679135600dc4e783f50006040c6258b5f071521ee4b888e90cae028c05f80bb017a275c4d789bb0e96115419b827905e5195e094812118be0dcc07789e31376276c38b863f8e8227fa1c5c08101ea274c33b89e50cf226ac01b89cf07ea08044ef80030fa21f2c38b86490f76278c02589e901c631ec4ed4299810203d44e9867713ca19e44d58037139e0fd410080030426093412189a7135e040c1a184551896067e1c884fa806f067c0038657006e26dc14f8401078900de5268657033e001c01b899f010203d44e9867713ca19e44d583b5000601dc38f827507ee21fc44588dd0c7e0acc15b828f05320ccc1e683c511aa054c1fc887b138623cc0998187116622e4441888f11ee260c1d183a70fa20e2c21f844b104226bc12d8526949b195c04080f513a619dc4f287af0f4e270c4f383f910d211f43fe86ef0a4921fe4c088b7010203d44e986791356) (ReplayFast.packedGroup 6 0x342dc80631822040405089b7006e271c04089df0006057c61c89d30cee279407a820112fa260c443888f12de22e40c2822b043e26bc4d9865701ce03040618127137616144eb83810e96155c36189e307170e2c2f045b9806e271c04089df0006084c12f89ab02be30e40c289d3117219dc44789e5130603d2080c0a1136e00dc4e3808113be000c08080630376269c60885b91356057c61c89d30cee279407a897912fa260c44b8887111e24044b788b90d7600140f5899f042600340c246bb8402277c01b89c70f7e06ec4d38c1100c6001c4d1803d077e2bfc24e8585136602fc12686568b733044199825f03d604a400380bd017e26ec2c28337169e26fa0ddc081020626ac33c89d300ea01a465d4101806e271c04089df000604044cf8005134605940dd89a709ca26ac43f88b71172222c4478923130603d44f2867713a6154c613856889cb02044ef80030cf619e44f289d301ea154c613865a837704044cf8333014226dc6088093072a097c5b681270252161407880bd037626fa1cac0051346277c33a89d30aa602844db8093182200dc4e38165000626ac0b984e5031222c445b88971116248c66385670ad2278c29889d70b0602fc4ed8c5f19a616e41268395136519d605089b7012630444ef8037138e00144d181650102000c33c86771356279407a8983111e22e40c484e5842608ac09480bb135d040605089b7006e271c04089df000600044d181010c0a19e433b89ab13ca057c07a8983111e22e40c4887f042607ac4d341018002268c19980a1136e00dc4e3808113be000c4e98539020219ec4d5815f0592269c60881eb04260934378863b136622c445b849d112e222c46489011246331c2b389e30c92190c39683bf03e6139418789be8593000c613887f0583281c2b541eb86660134043812701d603a42c289bf018a06ee19b89ba8203274c04089df0006279434280f50116260444589230ad6159c2f18c270a9e269c4ed825f01d6049a050c037138e02044ef82ab03d6267c13a82c10202057c4d5867b0cf20b244f2873913a60acc15b80a10a720a441998201137e1aec4e7410183d6267c1608275000e0aac01b89c7010219d414889bf020219ec33c82c90e72274c15b853906661aec4e78355134e304412f808503751aee4ef8037138e020433d89e50f7e19e44e9800304c22a0c2728923111626043e687af0f4e270c4f3840f08fa14aa272c9df0006331c2b5856713c6178c2a787a30eda276a080c1eb133e0b0413a808113be000c4d586bb13a61a1429c84e5100e061c45988b71316222c4408923003e15ac2b3858f0201201e095812d0266201a272c1eb133e1aec4e98539006e271c33a8291137e0b0413a800713be000c4e784e511320adc11a821f11be269c4d9888f182203a44928cc70ace278c2a6854f13b61db436185e089cb273c0f5899f0d76274c29c8037138e19d414889bf051e0b0400389df00060ccc1ab834906aa278c4dd89a7182203a441288b71116248c2b3854d0a9e276c63d876d065e0cac2f082db0d861392412cc110006062431d822b009a1bb606089ae8d7700dc4e38675052226fc0f5899f058209d400380810cee279435d888b11ba0adc37689cf01ea0d544c189a7111e2a3c07488b90c76301a376c0810cee279435d888b12c6237444489df006e271c3df86050cea0a444df81eb133e0b0413a80030dda061c45c888f13061f343e7870d0f5e1e9c6488821003e270c4f389d7016611f463b87fc8ddb07ac4cf827505820adc1558081025604b4099801b135e270c12d847b07620a2441286ed10e2079c4f180c106b2269a412c2b70666149c25d84c7036e077c06080cd134e16141ac8cf113c51aee4ef8037138e1efc0f5899f0582000c45b8981030e03d43e687cf025a04cc4e787a7104226bc35d89c28ceb07ac4cf82c104ea00dc4e3808113be000c15988d711ba237c44b888b111e240445b8981124a0b244d58189030e084c0968133003626bc4e186750cee27943df80f50f9a1f3c4e787a710421aee23d8c9d13cd19d601b89c70102277c00189d30d0a331c2b389e30a9e192443589db077e124457f89cf08f6104429242c991be223c49288dd111626040f5899f0582001c01b89c70102277c001867b0cf227944e987bf01ea14e466387cd139e15ac4f18c91184e16144d380eb010a0e0c5bd42c181022b3403b89d30cf226aa0f5c037138e02044ef8003000a268c0b282950582273c33a89ab00d603e444588dd05920acc4e982690e1e19dc61989e502561efc41240f99356277c01b89c7000a268c0b28081000622dc48389810312061c109812b01f219dc4f287bf077e1f3c3e6849110421ebc3d386e91386279c4f4847d105612d42938ce513c503e64d589df006e271c00289a302ca000c45b8187025606241098945120e05cc04089d30d0a154c541884f13d21f041df864f092207ac25a86ad0d7626cc4df89db01f20842427c9df006e271c00289a302ca1ba424884bf09960edc4e589b307120854403c9c3135e10444ce46e98426020440d86e90d8a1b044d98585043a08544d389af017e2aaa33ac2c1139e00dc4e3800513460a544ef81650102000c33d867913ca274c3df8acd0aa62a0c164888b120e25144c083bf0c9e1f3c24886ad100e2bc2160c037138e)) (q (ReplayFast.packedGroup 6 0x19e44d5815f092212fc25d81f3137e1dd402280d91346269c0478b7c863b028407a89e50e2e278c1de89b30aca085401b89c713be020438e89d30cf226ac0af86050e3e26dc0018133025e267c4d7800504b60c744d18675134e06ec0698189168607ca35ec8b31196062401c81f2877b085401b89c713be020405080f513ca1c744e986791356057c302871713c61c54438871f136e0dfc3d187050e02000c12783bd11ee220c4598189030a06ec006812f134e267c4d786758176317a1dec9c70cea04cc097899f135e0ef418985268ceb0e8c1d38389087e272c25e8526842b00dc4e389df0102028407a89e50e3a274c33c89ab02be1c7c4db87050e02000c10a89a70376087411489b3135e19d40c388b3110623dc18983a309ca0e244e546758102028407a89e50e3a274c33c89ab0e3e26dc10a89a7045226bc10e89b30426181438b89e30e2a21c41bf87a313be00dc4e387bf0e02000c0958133133e0ef4374852713d20c4c24188f713ce220c411897b0f950ef604d8005098e132c1548775059e03e62eb80330af103d638a80810cee21bc3ee89d308361c844db40a1806e271c04089df000602844db80f5139e0ef44f286770cf6106c43789d31356295c61c815f13c6331c48e8923112e222c4a088b7030e06244038213133e001407c89a300920a5c4df83650a52131c26489b313d21f0435f864e877b03d44e780a1136e00dc4e389df00061efc1de884f1386103433a847d13ce1e9c3e689830202223c4d588b90d79213e1de89df006e271c3df87c301ea273c05089b70102000c3d787cd1306223c45c810113561a140af86050312061403181bb001a04bc4d3899f135e098c1be80bb0251040613081008ceb0ef44ef8037138e1efc07a89cf014226dc0408003081a0eb433a87cd1306223c45c88251356066c080482593be1af60af83c08ceb10341d5827f01021e9c64889e710d21fec3fe875b0dde0dfc29543bd93be00dc4e387bf01ea273c05089b70006084c1de8b690f9e1f3441087af0f4e32444e189e708fa1fec1d5852b04fe0dfc3ad43bd8426277c01b89c70f7e1f0c07a89cf014226dc040800312f225ec4c188971106223c480894111ee22e408089ab0d0a057c10a89a7037608741148187136626bc09582c913861ebc099899f000a268c18984e513960e241de83bb00921244255864f13d21ab442e881a89cb12f446a4313887e11fc23489bb139609e41c483a0859310344ce42158c0a084c1be8a8f164204a4164800701ce2df44d98585042a030c4d742c9817602fc4d78585042a03bc4d941019302222c4918979112e250401b80810cf210644e98101134e30441be809d164204a40bc8007005202fc0d0858501de05d20bccc11164200dc4e389df0006039c5be89b313b6058c35e854f0c9d04064ef80030376309c65e40f5806e271c0408003020205e44d381bb0626221c48882c913ca03d410089811116248c3288235135619e427289d31346309c002856b0a72267a328c9df00062bbc636863b89f213ec4df8395936612442498c3d13950b261898887114a05e44d381bb020200dc4e3808113be000c33b867b13a626ac613815f046a046c16481890a6222dc4eb888b0b06248c66989da871700dc4e3808104261bbc37586f1053213e42788201087e27943fe89e7107e115c4f189c3082a295a189c179134e00dc4e3808113be22d44be80f513ca19ec4d5815f10fd0a66248849f15e105e60808037138e0c4c4f280f5040225f4443891102f2084c1268c6d136505e618989e501ea2604445892312fa221c488820102f2304408080a1136e00dc4e389df00060e2c4f1838118be0e5400389a30cea02fc4e989d70a620a621cac087024e039c07589b30b0a31b40618219135d0e2e18989e501ea260c44788b91302222c491897d110e25bc10081791822040405089b7006e271c04089df0006331c4e98679151e26ac0af81890456087c4d789b30cae02ec06080c3000e26ec2c289d701ce1d2c2ab86c307150c4e0bc80a1136e020433b867b13a626ac1898005133e0e5444388b5124218ec66384ef13c50e560808037138e0204488896f072a084c12682590dde1bc44d989af093a13c421f845d0b731ff44f34395862600144cf8037138e277c040867b1356057c33b89d302f2304408080a1136e0e5427789e3186a331c3c289230e82222c4dd88b706e62092277c08718220e0462f886b09dd0e56002899f010e20841ca89e30702317c277c72d024e1e9407585b10b090e560018cc7107e248c4f3888b116e06240c3822b025604cc4d789c3091210541d64313806e271c4ef80810cf626ac0af867713a605e46088101014226dc001800713460e54049855307020d9c1b989e3137e26ec61a8cc70e820a5c48e891f1242248c44b8883110e222c44a88e512de22dc025877f0f0a0624068831309de084c09080a305dd05e60408179134616e44f286770cf6274c03689aa8b73277c01b89c71346059405089b701ea25e44be8897110e24044b786ba82f3018c6088101014226dc04086cf000a267c008800d001e16e442789ab0cf619e44f289d301ea08040bc897b12fa220c443895f12de19442c289db018a2b4450689bb13c61c4c3a48a6a8ca3277c001858301d6275c09386510702278a427c005133e) (ReplayFast.packedGroup 6 0x5741558c3b03760a9411e83c507be271a121c17909fe0ccc23c89bb08fa279c3a48465139611ec4d7843f000a268c1348283136e06ec10088e311ca225c44188ef1146236411189bf054a0a4c16c83c50562271c01c84a70629088e199803713c20dac1b689a713c6019c634823101560472100c33305d60bcc16c80ab137e0dac4d341bb8e2a1c7c3ee89e482f30eac01783ac814300144d1803713c2000c294852b087e11ec23c847d135e26ec4f386930e9202844f288390f4e1fd44c38989112e220c4a0897b01ea1bdc38a871d0e3e274c4db809b02030a0c16a40f593be19243df8223138d02862958479137611f44f3874908f626bc01b89e10d2611944e5843f0a52124400289a313be1f7c3ee8715014226dc07a867d028e274c1d78acd004a00ac0d08153020226cc0ba86b3043606bc26281ef13d223243f28827112e261c3f9410193be154c01b89e10006131c10189bf023e269c61380d5046202ac54a40f5936e30ec4d1803713c2277c00189ab02ba08b403580f5138e0a541ef8ce7056503d657284c10549028644e80818e621a0201bc9df010200dc4e380a1079e040433d89ab02be0f7c1ea83db037626dc4e189cf042621bc3ee810908f603d44d7899f04520a0c4d383af18220df40498029025104261d582c30a5503d604081010cee274c29c80f501420f3c01b89c70cf626ac1ef89b714ae278c663891f110622044ef815f037605fc1ed89cf07aa270c23d8479135e26ec058827b003d040607a80a1079e00dc4e3808113be000c4f287bf07c60f5c1ee83e11356270c4e789b70cf2098435f8101113a274c541899f0a7204241bf85290a5610fc23d847908ca11f44d789bb1396279c058827b0f4e1d2437b8713104625844f488870992239c4df82d905e1042601b89c7014227941f189ab07c226dc1eb89c3113a001c04580f507ba273c040867913a61afc54189df0f7e0f3c4f18733198e30d45f1891d124226fc44b8887128225bc0bc89a7068e04220ddc0f501420f3c01b89c70102000c33b867b13a626ac1ef83d507b626dc4e189cf14ae278c6638923111622dc0c1812b100e1e1a07ac08101ea19dc33d89d3187226aa07ac1bb134e304403180a1079e00dc4e3808113ca0f8c1eb83dd07c226ac4e189cf136e19e4130889d16420df4003805700aa0b4c16581a10e660ea4438852a814300dc4e389df0006028438080f5139e1afc4d5815f077a26dc1d189e3049e084c12189e50f7e08043e5897912fa260c44b8887111e24044b788b90312061435d800d196d090e04080a1077a26dc1d189e3049e1bc41098037138e277c35f89ab02be03d44e787050e021c540018677042a274c4e18c39031222cc44188f7053226cc12189af025e11541d34299871602841de89b70746278c12782130d7e26ac0018037138e277c0af8c39031222c444b88c901ea273c04086f10dd60a642b281f2871702841d189e3063a1c5404083bd136e093c37880f5139e084c35f89ab000600dc4e389df02be30e40c488b5110e24441c583330f4622dc44589231162225c48086eb0532334c4ed8c7b0eda27a44df87c109df0c3c1df43a381021c6438b83a2877b0204390871f0747274c33b89e4849f0c7401b89c713be028435f89ab02be03d44e787010e2a020412789b3093a087c2b284ef13ca19dc435821513a6270c61c83bd0746269c45888b5184e225c44388c9114a07cc66b80db01b20ccc4ed8bb3137d13be07a89cf01421afc4d5821f006e271c24e89df02be1c0400187bf04021f2c4bc897d1306225c443888f1192244445c81f318da21fc0c480d10666269c0318126849f028435f89ab01ea273c01b89c709de21ac42c89e513d2127c12746bf810219ec33c89e50e3a274a277c0a10e2a0c7427786bf134e1b3c53580f5139e00dc4e389df02be08d443f88b5110e244436187a50b5a1d4c37c89bb0d8a0d3c22d89e9093e13c2361c33306ea0da44dd89bf08b6126c27846bf98be0e045ee44ef863a03d44e780a10e061bfc3808715006e271c04089df000616144eb8aff0d86093c37c89e50d0e19dc33d821513a626ac4e18c3902be0e8c45988b71106222c4948923077a269c613859d0ac602a42a98cba877b00dc4e389df010219ec4d5815f063a03d44e780a10e02317c43d84ef000d0e8e0018c4b030e269c0998c5f10f6267a18ec60b0c2e1612127c0f5139e02843808715006e271c04089df0e3a08044e986050cf226ac3df89df02be000c3e589791306225c4478901117221fc1df89a7051e2a3c62f8381024e0b3c073802b000d085620a87dc81eb028438a80f513ca1c7438f871713a626dc4f1860506fe21c43d187a5042a270c206824f0a5614a423c847d0eba160c2d686f9102a1b342638774849f028407a89e50e3e26dc10a89c3081a00dc4e389df01021c744e986791356057c38b89e310e21efc38080030426098c12786ef0dd620944d389b314c622c445c856513ce225c44788c913061f2c41189e91036132424889bf01b207ca10ac037138e277c04080a101ea279438e89d30cf226ac0af86050e2e278c38a88710e3e26dc1bf87a30f7e1c143808003042a0ef44d98565063a061445888b3112e220c464894111ee193c1d183a7071210fc4e586bf0a4e10e412d81b28d7f00dc4e389df0102)))) (q (q (q (ReplayFast.packedGroup 6 0x54423389cb05fe10fc4cf828b06e20764003819b134e021c0d1811f009a174c02b80551832161416981a10d02186c3ef8732834700dc4f089df0006092c12e89b313561acc0ac81af039a22f445f8897110623244a981ed0dbe03440d14171933e0284146828b06e2076400389c3006e27844ef80030a56148c10984910336269c125808704ba095c4d989ab135e06cc359815902e2271c25c89cb089606bc0f788c9112e22c445e81830016072a0b8c9ab13be26cc0ac803713c21acc2488003076a0f540b881851162225c464890103e607bc06881af139612fc25d843b13d226fc17b87c101ca048c1df89db0b9a0a3c03041d98142270c0998139135626bc23f82530a55066e050828b051a0dc44cf80071386277c0cd8103001626ac64d8327138e26cc0b181d90a560e8c12988c9135e225c12188bd1396112c0d781ca83b300dc4f089df087e119c23f8481139626bc4f38693049d066e050828b051a0dc44cf8007006e27844ef819b1356326c4e383271366058c1c58887118223340ec83a3806e27844ef86b30a56148c1298491135e07bc12181af13950e2e05089c304fa221447c838b0a56094c4d780a50486007c4e5870d08960e241d2438b887e119c24089cb13ce0e243da83a4864f001c145808b051a0dc412381670a56068423f815083370284145800713be000c0cd8887116a060c0af8159041b271c3be89b283370284145828d06e2267c4e1803713c22304466819b0a46076621f847f090226bc4f380a50d2607420cdc99f04fa001c4ef8003092203cc4d9877d097a132c4e389cb13d2057c1ea83890f82060c0c6c3bb02232e7c45840f3806e27844ef80030d6605640c181f31166036c44189db1102160c4eb853f1909028601b89e113be000c05080f3135e11ec1d583ad025605144d5819b13661acc1108159022214ac291825703b212444d387fd0206279c0c188b1116a225c44388c912aa07cc06d89db0b06275c2fc868f0dbd04464ef8159006e27841108269133e000c1998111134e040c0c188b3116a220c4438881114a063466b80a70c0608064dd837913c5066e07989af08f60eb40a289ab02560eac13480a1133e00dc4f089df0006090429585250666130c26589c713d2057c35887c10222269c0818237030622c445988b5112e220c443894111022294327818d0152029c4eb89bb0b0631944ed89e70b86209c546418d803e2a4c29f8c0482230df41bb828881e702844cf8007006e278400181b901e626dc61d819b087e11e4232847d13760a244e581b513ce02c41d786930e9204ac0a5818d05f626cc0b3830d138e0444294820d0412080435685dd01ce23944ed89a7110617b411889530dbd0c3626183c685f700dc4f089df0d66086c0d7824f03a2271c45e88c302d6225c44583c7119223a424884c103e20bcc178830d137d063621f803713c2277c2808247031a26cc1e3824f138d066e07989b7037202844cf83ab075a0a24095814b0486272c17d852b0336148a17dc03713c2000c17d837706f21fec4d389e313ce0294118883d18d21a4c22882f98dce0bbe52481d0833712440dd803713c2277c109825d048e066c4d389b30fbe01cc05286b3035e279417789bf067e036455b811285df00dc4f089df0d66124400184c9098227a44e387c1105a058c1f08b8103dd090e0dc803713c2277c0018243092212f425f84bb097226cc0d989e9137e271c359821b02c610ec17a82f90a561fec12e89e7134e1a4c41380d90dc20a665d481f28487148c17a843681e706e4050899f000e03cc1d583ad04d209fc0a589bb193602c44e381cf1396090c291843706ca0b72121c4bd097606cc16e843a839f26ec01b89e113be113c121852b0a46091c24881111366073c4f386870ff9090e4dd844f06fe090c4f387fb0ffa16b43ad40f38142267c003803713c2277c21f847908ca11f44dd89cb05be279c13d80b10d261d240798c9b138e04441218529048e26cc127c4a9039d090e3a4803713c21a4c001837d06fe08044d389e311ca08c441e8c69110608f64a986e682231d2401b89e10d26277c24881cf1366131c26589bf13d20b6435887c10fca209c1788111101d073e359821b035e058c0e78bab03dd03ce4cf80b104f610fc0dc8007006e27844ef89ab045a04b40e888bd1186225c44588c911d2080417882d9137e0a7407985290922130426389c71366057c3598223835e07ba079c501064e03a40798264814300dc4f089df000a268c0bc843f08f611e4232847d135e26ec4e589e70d261d2411180a10a02090c4db889d050626ac1d7815d025600a40188023047a0b54036810313a6269c3988c190d06048c5cc8c2e8487084c4d1803713c2277c0dd824304ba091c4d389b300ce0d2c359816101a62a62121cc3b0426268c4d5806b0486092c4d3834b01560bcc47288831146236408980430561090e4d189ab00d6277c0ae803713c2000c4d9816f0d6606bc1e389c707be12a40c48b4303dd08f61098003030622cc44188bf039a07440d780ab1366092c4d3422382f211e44dd847d13ce1d2423289cb08f626bc21f8005134613fc12183af0256051c4d5823d06ca26dc61d822314fa080211ec03713c208b44ef89a302ba0ccc00189bf05b208f44db837d134e040c055818315ee0bba11ec9df1346) (ReplayFast.packedGroup 6 0x2c3c4af46c381e6066c4d780a11386267c13e8007193606644e3847f090626ec4f387b50e921c4c21183128d771c540dd87dd0d7626da35fc0f302e2001c0e789b70116066432487150fba1aee16a89e506fe1c5c4f1419981e6001c64d89c7033626bc12980a11386267c13e803713c2277c295852506660df41bf837106ca12444d389e3137626fc11280a70e8226cc27284cb139627a422486b10f8220c40cc4649839e26dc0cd89af0142270c4cf827d087e120c10689e713ca1ed43ee872d0e620e9c28bc9e313a623fc663850b9126249a0e7c19b135e03cc12980a11386267c13e82ab0376073c4f287df0fba19f44e987370a720994295843f08fe120c4dd89e70f6a1d24225c3a70e26108e47d83a392e6258a132c38306f2269c4dd80a705ed073e0dd819b135e03cc12980a11386267c13e820d0a560ccc15b88e1115a073a106c7af006e2784001843f09060e9c4f388f710722c7a0e7c0a113861ebc0cd89af01e6094c4cf827d13be000c46c88dd1106222c47b8981074e1f3421f86490c9a1efc1d1852481e7066c4d780a11386267c13e8007006e278400189ab026603cc4f181cf13ca1c5c3d783ef10861f444bd89811306220c445888f11ee237445c83a7087e081410982370a56269c199837d136e01dc15b4205933e001c4ef80030316061403b815f02b208344db41cf935604cc13e803700061f7c3ee86810e2a15cc2b88731136e0fac03b81cf031622dc44588dd056e0d341a08359137626fc4d380c11981073e03b803713c2084c11b8221134e26cc073812702420ccc05180c3056e275c46c853f154d03ce01b80f313ca1f7c2e6868081e7066c4d781cf0142270c4cf89ab026609f401b89e113be1ebc1f780f3042608dc11089a713660e0c2958529087e120c23484910986132c1d389e71396271c4f488f510721efc35887e5112e265440741cf800e178c19389a704ae0e0c5f8824281e702844e1899f135604cc0cd89af000e142c07989a704ae0e0c30f8a8f0252049c061820481e702844e183ef0f5e267c099827d0006040c0c588b1116622d444b8883110e232447b88a5074e10fc079833306f2047405389ba81e7040c05089c3133e04cc0cd89af04fa14ac2918241092203cc4d9419b8142270c4cf827d000e00dc00181b9027205440cd81cf1356108c4d380a5064e040c285851713c617344f287af07de062c45988b51106221c47b88a5074e047421f844b066614ac29189cb097a09922e6c72b0fb9145e0818327006e27844ef80030a2e27943ee8731136e0fac1ac856583160474228ca231169108e0e789ab000e02840dc81510336267c4e1813904fa00dc4f089df000611442858c19151e108c4f1851713ca1f743988715136e0fac03b818b116622dc441888b1102237415b834d068226ec4df8cc11736028c17fc2ff13ad145e38b87af07de210c3e8897d1306221c447895511721b9432381848a1726ac01b800313a61a0461c85390fbe27941f7871d05830b040c544238706073c4d58007014206e40a8819b133e270c09c803713be000c28587150e5e1cac21189b713ca192432583eb00ee1ebc3ab87cc8a172a3c60c80070fba1e943418be70a9615fa228c1cf1356001c05081b902a2066c4cf89c3027200dc4f085e30486160c4ed85eb0b6e17944f189d307062a3c2118be70f49108e05089c304fa277c00187150e5e1cac4db89e507d601dc3d7818b116222cc45c88971106223c4a088f713060e9c3e6843f0c9a1efc29183a38846271a121c5e3000e00dc4f0858513ae152c2fb85f113c6274c5478557160615e43958682839f001c05081b902a2066c4cf89c3027209f401b89e113be090c0e789a704ba06840a9816b00aa059c4e389b30d660ef42c289d707462f242fb89e2877b00dc4f089df0d6602844e1899f04fa001c2c185a5170e276c4df833306fa12cc07289b703e606ec1e9829117390e8e01b89e1000616144eb8bc90d2214fc05989e30dbe1cfc1c5c957060b1674445892c839f001c05081b902a2066c4cf89c3027209f401b89e113be000c0528305048e26cc35981cf136e01cc193838b13ae1a4429f86df003e29744a9438b864e01cc01b89e113be1acc05280030b06276c06d81151146229c441888b110223944ab801f0dbe1c24343869313ce1fe43fe8755087e26ec1a582f2864f00dc4f085f90bda30120e7c03713c2277c182824713661acc4cf80a5000e02844e1827d0272090c0dc8151033605c464d89c702c6073c16582d5053a26fc25980d903e6232444b88a10716180c61383268717046408a834700ea0c9e4f1872f13a5073e0dc82470366145c1b8850b039e10e44e54305933e029400380a1138609f409c8243037205440cd8171006e27844ef81ab0342054c0b5805b02ce271c4d986b3060a26dc165833306ca0dfc4df89e3096603646348b7703e50c1613e89df00060f4c0dd807305ee274c33e89e50f7e1ebc3e6897b060a220c4eb888105ff14fc00f42f78006309c29c81ca8487000c0318099010a022c4e989a7136e1c846138539014a072e2b581a3803e297448f419b806e2784109822d0462086c4d589a7136602140b381a082e3028401b89e1051a05c423f89af033608b410d89ab064e26ca0cdc0a1051a05c423f89af006e278424089e70d26)) (q (ReplayFast.packedGroup 6 0x66c3af877b0e761cfc3a0873d13ae26ec4f382810196120418441cf935602844e18037010227941f789df003600144d1815d01e627840018393039e20b441c89e913ce07dc17b85830ed2275c40c88170922132c26484bf0d5a173c4d989bf13961e8411086bd0e761d4436f888313761664472827905b2112417842f7806e27844ef858513b61abc17b4393806e020434189e500361c5438e89d301361aec0198acb1682184c2c241f78142270c3d7801b000a268c01b89df000625444aa8897110e25044be87cd0f7e03d44e385291032206c1e3876903ee1b2217bc03713c2000c3a787f90d0e1a9436f82c3845a26ba0e7c9ab0142270c01b808113ca0fbc3d780f30036278400187d112f225f444b8887128225540cd82b90dca073c109822d046e275c4d789a70c3619d215cc03713c2277c35786b113b61da44f4419b8142270c1f787af13be006c00289a302ba00dc4f0819b13b6160c4eb81cf0d5a09963588cda839f00dc4f080030dca1b74109822d0d1e14ac4d7848313cd066e01b89e113be000c357855514de193c4f480f51031066601b89e100061c5c42187d11302222c4b887850f061cfc0e740818fbe02043ee40f3803600144d180a1138600dc4f089df00060ccc1be837f06ca269c4f189bf01aa0c9c07989ab02ba08dc081811b114a221c45a89210312331c1f789d313ca1cc43ee40f3806e278405089c306660df44d383711376006c00289a306ca26fc06a832706fe278c3a0827902e226bc12980f282e308c422f80ab033103ce00d80970142270c1b889bb04f20dfc4f1874106fa269c193800513460d944df80d5066600dc4f08143034206ac07982a907860ae40b485250d7626cc21f8171044a06665c982f281e70dc44dd837f13c61d041be89a7064e0ccc00d8005134602844e1803713c2000c07982c30fba279438b87af10861e144b5896f112e221c4a0897d0fa21f1c1eb80f503230f144e340f38036050c04b80a113860dc44dd827906fe278c3a0837d134e0c9c00289a306ca26fc06a8333006e27844ef80030d760b440b880f300d2274c0ec856f13ca00d43d78843019209943c289d7022f16444b78971110e222c4be89570f8e191436e40f3864e03cc08b417184f21d04193803713c2028c057803513ae14b42d485a70ff2279c41e8cca81e700dc4f088a51152221c447892112ea331c3c289d3108603660ec89e4803700dc4f089df000e267c0b8819b135e03cc12981990036326c04589c705ee269c1938191025600340d0815300b6059c16589b306660d943598cd7137e228406c84b319590bde045825306fa14ac106c2cb00b6015c28b81a0832303cc003801b1936271c211819b135e094c05089c3133e09f41938191002201d44e981d913ca1ebc1eb8265041a14aa132c03713c20ccc1bf837113c626ec3a088430db1076633e87de83230c9c00d8199084602844e1899f04fa0644199837f06e2278c4dd8741014e047445188a91106223c4408975003e1dfc29f81cf98c230120c8c0f3000e006c64d89c70116108c0cd89af04a605c405089c3133e09f429582cb08fe192402d89bb07ae06a405389e505ee19f44e9401b8846066c4d780f304a602844e1899f04fa26dc00d8191134e01cc0e783ed13ca1f7c3ee867d0e6e274c13282f70a56029c23f89ba8323006c4db8423033626bc07982530142270c4cf827d000e00dc4f08003032200443618acd0ead06460798007010a006c4db8423033626bc12980a11386267c13e81cf07a60fb44e389e502d62c9c3ee867d07921cdc4e9805704ca2f240c8401b936e0664211819b135e03cc12980a11386267c13e8007006e04ac006801b03b2269c04281a10356054c0b5805502ce271c4d983bd072616140938bc918321cdc3ee867e83b3267c009800d0332108c07980a1138609f4003832703b20474452888711b60adc15883d3051e271c35fc16b07910666211819b135e03cc12981710142270c4cf827d000e000c0cc812b001a006c35f89b70f0e0264042804f00a2274c4d383c9064e271c2b583d3124a223c46f82b703b30ccc1a581d913751e1e003817101e6066c4d782530846066409586bf136e267c00d800d0142270c13e803713c206840d5815302d601540b389c7136608944d38393024e2e1c60c85850cfe183c39b87dc87270f4c199838306d60ddc15b89e3137e26ec46b874109660a4444b8c2912020e4c1db46bf806e278404581a100b6059c16589b306fa08944d3442381e605c400381bb0d76022c4db41998d7e066c4d780f304a602844e1899f04fa001c01b89e1084606644db83d307da271c4f2816b061a1f7c3ee867d079226cc4e9873700a2015c11282650342269c295851783b6047a0ccc6bf01e6066c4d780a11386267c13e8007193606644e3843f090611a41eb89e7139627943da83890fbe1f74396867d0a2e0e92211c6bf01e6066c4d780a11386267c13e800700221b0c4db8c9b0332271c21f847f090611a44dd89e713961ed43a483890e26108c1d246c380c601cc1e98acd07da269c4e389d313ca05ac33e8b268d7f066c4d780f304a605c405089c3133e09f4003803713c2000c35f806300221aec36189b700e62b344d3875793a6302c33e89e50f5e0834295838306ee278c4dd874110861bbe38987d10dd3) (ReplayFast.packedGroup 6 0xaca08bc02f136e06ec61d801b000a268c05089c3000625444aa8897110e250446d892112fa045c10980ff02ea26ac1e189d303b227943d783ed01eb03d43e643c393be000c56685530ad10ef605089c3003600144d1802f136e30ec0dd821301fe05d44d5803713c228a4199852b05f226cc112821b134e26bc04880bb02862aac24181290b421a9a17cc49113be131c26584c3137e27a44e38293033105d601b89e107d601ac11082b313660a5426189c681ff00bc4db81bb1876006c00289a30142270c07f852913560ccc1f58a28822f255444388db116a00bc4db81bb1876006c00289a30142270c01b89df000605c44d5811713d20be40ba881b01fe206412385db0d9105d6265817513650be64ef815302ca271c26283c6822f000c4ef80a11386006c00289a3005e26dc4aa8887116a05c44d588db037630ec08b80ff033605940b089c70493130c4d940ff805e26dc0dd8c3b003600144d180a1138614a41998a2907a60fb44e389e5078a1f7c3ee867d01fd066e4a888971202277c24881751366131c26189bf138e0a4c1e981998f820efa0bac49112aa221c46d8951112e23240f980390086037c15989bf07a613044e341178006277c05089c3003600144d1802f136e255444388b502e226ac12e824704a6269c4d989af01a60584124811682e305741f5806b0311045e00d80051346277c0b089571116229c4a88897119200bc4db806701a6335c0f98333069612c429180f39376119c4e5402f803600144d1803713c2277c00180f30336025c08b858313b61abc2aa802f02e205d44d380d70332084c123825313661b244d781610492206c4f482f90dca254444b88c9126225040f985cb101a193a17cc03713c220b441882bb93ca28044f14249842600dc4f08003092214040f988c9112e254436f86870d2616e20ccc01b000a268c08b858313b603cc0cd8097005e05d44d380d702e2277c2aa803713c21abc0018529057612440a189af046206644d986c902c207cc46488cd119e225c443888b12a2250c49a86e50c9e172c4028cdc8333131c26182a882eb160c12e8b870a520c9415484c301f505c601781170b06276c00d819b012e03cc01b89e1064e17944d3819913a500be08b801b0336025c07982cb005600bc19381cf134e278c12e8bec805f006c0cd809701e60b2c14089bb005e09a416989df000a268c08b858313b6155401b89e10d5e02844e1800305f21c240ba89d303b21cbc1de89e513c625ac0b888970a5206844a080f502a6193a0bac2f90e12006c0cd809701e60b2c14089bb005e09a4169871513be00144d181170b06276c2aa803713c21abc05089c30006092439689e318c205c429481a10786269c5c3820302ea130407d43c381ae01a42e585691262265c48e4171806e278412e8253134e26bc06b835302e109262ad89a3006e279433f81ab034e097412389a702ea01a412443bd8e2a045c2c189db033600dc4f081d90e5e27944f1884318c21dea17cc01b0336025c07982cb050226ec13482d30e2a045c2c189db0142270c01b89e105f2274c0ec872f13ca278c3d788430e82318438986d70ef50be600d819b012e03cc1658281137600bc13482d30e2a277c00289a3022e160c4ed8555006e278435780a11386000c2ad8561123a247c49088971106221c498895f12aa25bc17889e705f21c4c3d789e50e5a278c630877f0b960d4c06889a704ba2e1a17cc03713c2000c39d87410ff2278c343872d0dbe19fc10981aa85e31ed43a48712822f006c0cd809701e600144d180a1138600dc4ef800313ae0bc408b89d30aa614c417c82d305961c5413482810ac226ec48f874b1106257c38987af0f6a27944f3872d0eb61fe43fd84830d510be64eb811713a614c400d80051346277c2a9819b05e2000c14782f904ba091c4d389b300d205840698bd30ac50be64eb811713a614c400d80051346277c2a9819b05e2161404b80f3006e2784001852b057610fc095802f0052050c35d85d3135e15844d38231015a1a444938b0703a1045e00d819b05e2275c2c2809701e600144d180a1138600dc4f0800303b227943d780f913c6210c08b82cb0332269c1de852b057610fc0958143135e08c4056869105f10ef639f803713c2210c38b89df0006084c1238253136626bc359816101a61a4436e895112aa255c44b8887111623244be897103e61f1c3bd84910f761d7c40c89e8857714a40d083c30552131c0ba4199800a097460c8529024e04a4192802905520f0c0d04117803603cc0cd81d913ca02844e187af012e161407c89e3022e275c39f82f100560a0415d89bb03320d4c4d3839384ba174a0ccc03713c2210c38b80a113861ebc00d80051346000c0cc878507ae25ac4b789c7112e221c1e2894112fa03d43e3411793ae1cfc01b89e110861c5c1788585012e277c0018b9105aa269c134828113760d4c3c281170db103e639786070f4603e416a42f193ae161404b803713c20c9c0e785f1134e278c4e9872f1721066e079801b000a00dc4f080810d06066c2f18327134e024c0e789e303ee160c4eb85f11886274a0fbc5e3006e27844ed869b0bca274a0e7c03713c217dc2f58c04833726ac05089c3006e02044f283ef0f5e03cc00d89e10006073c4f1871710861f444bc897d112e221c4a0895512de))) (q (q (ReplayFast.packedGroup 6 0x26dc39086488a0312cc4e9811f0ba603b42c289db137e2fb44f18cc70e320cec4928b5313f912ce5478c190251045e4d5824701a6012c00d8821006e2784001816f12a2254c4aa88971106221c4648989116a140421f8519096606240c1812b0d7a267c08b89c308f611e4232847d194a26bc4dd89cb13ce26dc349874907ee1fcc4f287e50733215c4f44117800605bc4aa8887116a060c0c4895311062624410811707de0e644d789e50906215c4f380d913d11af6099812d0b5f16bc4e144b39356091c01b89e113be018c61c810313a6269c60c812701a21a9c4db86bb000e1f1407380e9078e26cc4df89c70d6612cc0f946bb983204a401580bf05aa16143988683147d1a9e03580771975140600d804b02de255c4458971048e034c41085210666140408189a707060ddc1be89e3137626dc294c7410e361e12280c333003605bc4ab888b114e255444388b5000606240c1812b077a0eb44cf89c3000a0fac4d189b706fa0d944d389bf01aa046a0b7c821006e27844ef80030dca1b9c35786b113b627a42c1885101ff275c34789e681a7012c00d8821006e27844ef80030426146c07f89a701a600144cf816f1356040c12383bd030622d444389550dca1b9c35786b313b626cc2c182410963275c254c691135d0ef609581331891091e4ef815302be33620b7c0d30036146c109804b104200dc4f089df0006091c12989b3036626bc35984390dca272c4a881af112e23240b781ef02a6058c66c416f895a12a44df89c705420f2a069c0ff134e006c28d82130096208401b89e113be000c4d1816f048e094c4d981b3135e1acc069816108721b944e58951035e2c020b7c01b0a36001c0bc89c3134603fc4d382130096208401b89e113be000c4d5810302ba045c4d78241136605bc35983c70dca271c4aa83d502e3221c45a8188822f00dc4f089df000604bc0c188b5110e255437286e70d5e1a4460240ff8036146c109804b104200dc4f089df0006097412b824b135626bc4d981b30d66056421c86e5139625440d78897119207bc25489c7078e0f1402d816e8097006c410803713be000c2f18327039e269c4f1838310b621b443389e913ca279c3dd804b0dee1c5438e871f13a626dc5478ac705aa03d412e8683159615f4019805f000d03d662f8127005603ce02b80068097006c0e789e310da279443389e70f4e00dc4f089df10b627a43588327134e0e0c410897b12fa220c443898912aa012c290843f01b226bc34987f10fea1f943a480f281b310fc23f84691376272c3a487e50fdd028611686930dc1012e01b89e10006084c12b802f8dc21a4c4d7401b800602844e1801b000a268c01789b7187606ec0df80d901ea012c07f8327134e097412b824b135605bc4d783eb00d60f1c0978adb138d03d606c802f136e006c00289a30142270c4ef800311ba045c4458327039e22dc4d389e3070614a4109825d02e226aa06cc03713c2036446b88dd022e225c4458901128222dc4c080f513a60a1e2f885e5180903660df802f136e006c05089c3006e278402585e3064e073c4d389e307060a1c1f580d91356274c12e80910be204a405f89d6850f02844e1801b005e26dc61d81bb037e012c2f18327134e073c4f18383077a27a424880051346277c0018a290962271c26184c1137e0a94149833507920acc4dd816f00c60a1a258ca59052a1f0415983bf007e2b2448543bd800a268c26284c9138e26fc14a83d305660abc031806b066a26ac4dd828784ba32020dfc03713c2277c35686b30d6226cc4f481758996206a08bc02f136e06ec00d8005134602844e1803713c2277c00188d711ba237c44b888b111e24044a088b7130224941e189d301b203d408b89e50f5e1f443e6882d10861efc4f489e3138e20641e2876b0549045e05089c3005e26dc06c801b000a268c01b89e113be000c3ef87dd03b215bc2b989ab02ba01ac0c4822d046e061c10989af134e04ac294837701760a1c01a40f58142270c01789b701b206ec00d8005134600dc4f089df000603d44f281d913560574035818904420be44d940f5800603d2025c02f136e06ec00d8005134602844e189df022e0fac1e983ed01b226ac4e389e513a61f7c56685530786247444b889502ea130c26089b3137e058414980df009505d607f8193078d045e08b80ff042606fa08bc01b000a268c01789b703760ef44808897123a0f0c4e98909111e251c4bc88b11876108c52c80a11386000c08b81750961045e2488501110e233408b802f136e006c00289a30142270c01b89e113be000c372817103e626ac4d981d90996279441689e8877b006c00289a3005e26dc61d81bb084629642808887119a0ef40df849105f207cc4d941bf806e278400181170dbe006c00289a3005e26dc61d81bb084629642808887119a229407f81bf135601ac324c2b3051e0a540c841bf84ba091c12989a7136626bc0338115037e07b2280c117005e26dc0dd8c3b003600144d180a1138600dc4f089df000622d446d89051242250c4be83c313a603645148a590a020ef407f81710dca26ac0ec825d13ca269c4168843067e27a456a89e28a2f1dac40c40d987d60fb406c89aa8a0300bc4db81bb1876006c00289a30142270c4ef800314b20ef40b884b1935607644f280f58f5e03d2211c0390086) (ReplayFast.packedGroup 6 0x21b4433838313ca279c4d387a702fa1aea086c9bb020a08044e58223137e0b6406985210666045c025801b15f2270c22482790672278c1bf886d070626dc08689e5134e050c38f83ed150e267a19cc8210e820bac472888312da1e143c087170ec60e644f2410d937609e422489bf05b20ccc410803713c226dc08689e70f6a05f417588e91116263c3fa87ef0d0e1a3c3f281e713ae27a4061885b0709088e08282011396034c2908333022e012c00d8821006e27841b2836b06da26dc4d389e318761c6c3a0878512da25c4441888b11ca26244ab816f046226bc57c89c30892043417989e70146029c3da87f5133e1a1c661420181a61484199804b0036208401b89e1086e08044d38223135e13944d9822502de255c445897105c626ec16e836506da26dc29489e285d31d043c242238402269c16b8333003600dc4f0823102de254c4ab888311162394453897105c626ec16e80ab04460d9408e89c3136e01cc0bc899e85c70ccc410837106be0de44db89bf13c61c6c3c287830e7a1d8c54089e68447117c13c80ab05d108061b5837705b905f63a4873d0401041608b80d30096006c410803713c2277c001843f086226ec0bf89e510da215c43189e313d2279c3a086b1020a119423489c3135e1ed434987f5041a1b72082c03713c2277c00d811702fe279442b89e90d62012c0698431137621b44f1874110c6279c21f88210006272c3f28105138e12ac3e0880f132a225c4a889870dba1fbc34987b50b5d041600d811702fe279443689e3020a012c069843113760f14147817d136e30ec38d834d056105f61e3816b000e0f144e5801b02fe279443689e310c6041402580d3086226ec28c889d05f60a6c24789bf02fa0cec25689a682ff006c02580d3086226ec21f8821006e27844ef800302fe279c428847d10ce120c23589e91386278c4d789cb0d621eec13c810d0f5e1c5c2a189b70f8e271c4bc83c7078a0a6c0b4889702a626fc4d988c9095e086c111417f820a006c02580d3086226ec21f882113be000c3a487a7036a270c13c82e3136e05fc4d386bb135e11a44e582fb0a86271c1e2829b137e0ce464d84ad806e27844ef80071346050c0d0815302d226cc3598225095a2a5a2a1c38907ae1efc1d08cc90f950bee0458097000d05fe04e817e836b10c44dd8749087e11ec23289af036a0bea082c01b0096034c21889bb087e04144db8c3b159a274c10b89e505c6270c23d846508fa26bc0da89e70e921e9c17d42e38e3e2084001810d13ce1ed43a483ed05c61f444f4897d10b6221c32089e285c71ed421f882113be000c3dd87cb12f625f4441888711ee26244aa83a701b21fd40b781c5838a26ba10bc0630cfa06ac10b89a70283302c647410d9042277c001886310a2219c4f289e913c61ebc1f6871f0f761d041a68b650f950416031801b0096034c21889bb104200dc4f089df00060b8c095800d0342267c0a98005113a268c4e1803f020a279c431885110ce27944f489e30f5e1ac43dd87170c9e29b43e341058036012c069843113760b8c006899f113a270c13c80051346018c09581ab087e05dc410803713c21ed43a4817f134e1aec03489af0282274c457867d10fa279448d810501b21fd44f4868f10b6150c4f183530e2e1b62082c989131e220c445895311d205bc086810505e510c621f8821006e27844ef800308f2119c23f84811386272c0da89af13ce1a4c3da82fb0dfe1cf44f1885b10da27a44f287e50f761f1c58887f085f700dc4f086931042277c00187f50d7626244d3888312a605bc36e821b0d5a1abc4d9820f01de276a171c0630036146421f80d3006e278417189c308f6119444e847d135e272c0da8007133e279c349800f00161d2417d89b302ce068410483a900ae0b2a171c43f0096006c41089df000609e417189e710c6214443389e513d2278c3dd87af0e2e1d043e3897b12fa220c44388f712de0e9c3c283d70676271c1d2c9bf05360f12171c279071a0b8c031843f0096006c01b89e10f6a1d240bf89a70d7626bc23489cb0862220c4a9816f044a043408289b305e6239c44388f9074a0e2463c89c6886311a44e587490f6a09e421f882111ca23dc4c483a501b21fbc4f4843110b60bac1a989e28d77208401b89e104621a4c0b785018fea0836557895282ff006c28c843f01a6012c410803713c2277c001817d135e1a4c3fa89891106254c37386dd04361ab435786b11366276c4f480ef103e1744093417d82fa02ec0a18129023e174c0d085850b422aac0fd81e082fb001c146820c822f034c01b89e11356091c08b8221045a08dc4d989af134e05f40bf8521087e11ec241847f1386279c4dd87b50e9214040318c390d4e274c4db8c190d761af6093864981ce001a280c27900362084001819107d60f544db89c70efa001c05d80930a010646404818682ff00dc4f089ab022e08dc4d3833307060dac1be89e3137e26dc38d8c3b0d4e0ac41478291032105f601b89e11356045c11b89a7045a26bc069812b02fa05fc4ce89c30266267c00289a30c9214841c1836b06ee0df44f189bf137626dc38d829304f20aca324c9ab006e278408b822d135e04ac4ce89c30266267c00289a3046e269c05d817f02fa08844d980d30036208428c848308fe279c4dd874904f212cc4e985010126)) (q (ReplayFast.packedGroup 6 0x26dc4e189ab0d4e057c0c38189026608844cf89b3000a0be44d141fd8f7e06de3e787010f9506d600d800308020fe4202819b936e270c4f281618e3e088a06cc01b0a1206fc28284fd0a0e00dc4f089df0006036408686870ffa279c34989af022e1b940b089a7046e08944d589b3083a100c20c840f097a27944e389b71386272c3d3817f84e605f6226854282c3006c28385050a1206fc06c810d006e278427e86870ffa279c34989af0b06276c24889df018612cc0f189d302c2131c26584c303fa26fc4f489c7170e04943b387c100c6186c40989e31336294c663416193be03642c189db0036141c2828509037e043401b89e109fa1a1c3fe89e70d2626bc06184b313a6153c0f18003022e1b941e789b3036e088425f84b9135627a44e3841d02c627943d38a6e822f160c4ed803713c20c9c2f289a7020b04144e9410d8b06276c01b89e100061b7437085e3064e17944d389d309662a3c06180bf024e26bc003821b01ce26ca06cc01b0a1206fc28284fd0a0e00dc4f080030b0a275c02586dd0dc20c9c0e785f1134e278c069c9d309662a3c5e480eb01de001c4d980bb043626ba025c03713c21a1c34785b8803700dc4f089df0006006c410804b0a06143c06989e5021a03644f3885110ce27a44f186b10f761d843b181cf0e2e276c4df8583098e12ec26089d71366272c0db89c7022e05bc36e821b044a1a1c4d789a70ffe078c060875a822f00dc4f0800312a625544418887117e25f43e783e107ae0f8c4db89c313560eb41d58af9025609fc4d789bb04361a4422781af03990366086801b009614342878503104200dc4f089df000603642f18327039e16ec4d389e313b6216c2c189e913ae1ac434785f113a612cc547812701d603bc2ec8007134626cc0bc80bb017a00b40b089c3135e26ec2bc821b04f21c5439786e1033626da06cc0d313ca1e9c086801b0096140c2488821006e27844ef8003022e1c5438b871d0e3e278c4e989b710b627a435887bb02fa03643e58951112e25044ca880f0fca272c25e84bb097226cc4df89c70ece058c1eb83e313b6193c4e189ab0b06181c2a6817905f62f120bec9df01a6279400d81170e2e278c42d89e90f7600dc4f086b1021a012c2488821000605f208bc10d01a6279402584910036208401b89e113be000c08b885b13d21ac43dd86f702fb25e44be8897110e26544aa880f0dba1f9434789cb13ae12ec2c189bf0ece276a08bc7e7021a034c4f2804b0036208401b89e113be000c4f18873098a132c26489c7136626fc3df86b30eca1bdc4ed897d0b06221c4eb89550d1e1b72086c0d313ca012c00d882113be000c08689e910b6131442889e3138e279c0e787170e7a1efc37b8b450ef5043606989e50096124400d8821006e27844ef800310061ac43dd8813132a225c4a8896b12f203644f3886713c6073c38b877b0e0e1f1a06cc0d313ca006c025850d0a1e208401b80030fce1e9c37b88730f961c5438e871f13a626dc06c85e3064e269c54780f585a603d416a40d981a6279438f89b70e3a274c38a801b009614342878503104200dc4f0800302de1b74347869313ae26bc30980d905f62be416982d5138603d41eb89a7138e089412440d993ca1c744e98715006e27844d58683046e28aa069c01b009614342878821006e27844ef800310da215c43189e313d2279c0e786b10e7a034c06c8995112e25444b5816f0dba1dec34786930e2a1c644eb89af0fc2274c33e89ab046e269c082c0c309650366069803713c2277c00d885713d21ac443189e700961244410881110261f943e089cb0972271a069c03713c2277c00d885713d21ac443689e3039e218c4f3804b0922208400187610ec6276c4df8583097613044eb89cb138e1a3c3f287c10dba285c407404b8036208401b89e113be000c02580d3020a236c443895512de03644e1811713c605f44f2885710c627a44f386b10e7a1b74347869313ae26bc2c1847b021905f608b89e301b2270c08288db110e25bc069804b0036208438b817d0e0e1e9c3c289e7066611f4290417d822e278c38b80d91386041446e888b1302034c025801b1042277c00187c70f761efc4f489c710a20f1c1e289e700b606d40bc8006822f03644e1810511ba222c4c080d30096006c41089df0006216c436886713d227944f387bb0f4e1bdc0da871f0a420dfc4db40d9820a2374445898111b6221c4aa88d911062624069804b0036208401b89e113be000c08b89e310b621b443389e913ca279c35887bb0f5e1b7437b86930e3e26bc4db80d906fe148208bc10511ba222c4c088db110e25bc069804b003620844ef8003022e279438b87af0f8e1f443dd83ef13d226ac428817f13ce148439e83330f09045e08288db110e25bc4aa88d911062624069804b0036208401b89e113be000c42b886313d2279c35887b50e7a1b74347869313ae26bc2c180d9021b276c290876106661e02082c0d30096006c410803713c2000c08b81050a4208044e5810d06e20ddc1bc82e3136e269c4f1896d12de25c438d8883110e222c4c4897d12ae05bc11889af15f2270c11189e510ae218c4f489e70fca1ed40be844d0fdd088e3d783ed0fa1043608282011396034c29083330096006c4dd8223137e0b6408689af089e0dac4f1833904d209e41d589c286d7) (ReplayFast.packedGroup 6 0x279c3fd8751137604444df84c7097626cc4e58221071206340c4411185220cd460d410d8922006c20e89ab083626dc35389df080a271c0af841113860f3c01b89e10006132c26484bf136626fc4e5822105220e240c48111076d041600d83cf01b2279420289c7083a26ac20889c3083626dc100888712aa277c0af80d3104200dc4f081050a4e120c23489e7139620f441387b50712278c4f48313103223d43b58897137e24042538291076d04160698821037e006c01b89e10006084c28982570482269c19386df0d0e012c3fe89d713ce160c41386c915e103660698821003600dc4f0882d108627a44f180d9021a141c120881b10321da436440d981b2034c01b89e11072279c42189e3105a27a4410801b079e277c00189af02da10fc27e847d090211ac40c89c31376272c3b4876b0f5e09e42c289bf0e9e1fe42d087a50e2a05bc4d58403138e1efc253810482df04bc1d388f7110622cc4bd81850c9a1f320b6c7fd0ff616b4354410d81b2034c01b89e11072279c42189e3105a27a4410801b079e277c24185270ffa1fec24884c50996132425f86a50ea2271c4d989bf139616144dd87bf02c61da440b85cf0f461c5408289ab021a26dc3978ba71872274a086c6a704de0a4460b410580360f3c20c840f136e270c1398291066a0e241dc8c13055d0366069803713c220e44f3884313c620b44f487c31042006c10980d9135e120c29387fd09961a944d98585044a08843b489a71356205c30784190bba1e8c09380990e7103664ef80d9138e1efc10980d3006e278441c89e7105a27a4410801b079e000c10d822d136626ac2658419081e149c4db89c3087e11ac139871f0f5e272c3e68389130a0e8407fc89311fd036610980d3006e278441c89e7105a27a4410801b098a100c29389ab09060b0a069c01b079e00dc4f0800301b2034c200840307f210140da89b71356270c4f28981130609cc353871f1116223c0be88dd124622e4159828f079a054c0c48187042608dc110822d0266269c4d989af133e05b405d89a309660a4c4e989bf0786178c54f40d380360f3c01b89e113be000c4e3824913ca07f44be888712aa05bc10982f901fe0c9c0e786d5134e278c1c1810d0b0a275c2f880d281ff271c17c816f0006277c00d83cf049227940fe897d110e25bc4aa8979112e25043df80d9006e278436e817302fe26ac11b89a701fe0b8c1be8ac281ff00dc4f0822d135e084c2938105090603fa0bfc16f0426000c4ef801b079e09244f281fd12f6220c47b80d90832103c4db89c304e61c7c3d7817d0a4e10fc18981c5074d05f64c0888b11ba25f4443896f00360f3c19982e314520adc4d389a300e632da0b9c03713c2000c4e382f913be006c1e7824913ca07f44be888712aa1b74343816f042625e444b89410f7e147428a817313c6219c4f3868f0d261e9c4eb89af020a26ac20c840f136e270c139817f134e08944d984e502fa272a0bfc0c30c36079c0ce8128820b160c4ed8213006e27844ef800302be08dc32789a70a9e04120b9c01b0a2a147401b89e10006271c17c89df079e09244f281fd12fa221c4aa86dd0d0e05bc109896f12f6220c4af8979112e24043df80d90eee1c5c0bf89e910e61ffc39d877b0ebe1d8c3b089bf13b6160c4eb875b0b221a444d782ff067226ac11b8221134e26cc07780c10422047c02781728673006c20c840f136e270c13987af0e250bfe4f4801b0a2a14741e7803713be1b2c2ee84e5065e272c14784ab07720efc1c4815f1386103c4d5417f8492279438b801b0a2a00dc4f0800305f2277c1e781fd12fa221c4aa86dd12de25e444b89410f7e036442889e70d1e1a4c39e87a713ae26bc3bd85830ebe276c40f85c10d92193c272815f139626ac20c840f136e05fc4e142f982de000c4ef801b079e09244f281fd12fa221c4b780d9006e278435686af0da21ac40df89db13d2160c42d881f13ae278c3af82e98e7e1c5c3bd416f8006277c00d83cf049227940fe897d110e255401b89e102de073c4f182e90d6206fc42d89e885d3000c4ef801b079e09244f281fd12fa221c4aa816f064e269c0e789e3070625e444b89410f7e00dc4f086e10b16275c2c189db0bca16dc4e9864f151e057c0b281631356268c4d9825d01ce2e1a124c01b079e00dc4f080030836104420e89b7138626ac100888712aa09240b785e3064e073c4d389e310da0e0c0df86e10b16275c2c189db0bca274c547872b0f4a2f9c2d48b7482df00dc4f0800302de06fc372424980360f3c20d89b70822270c20e89ab0402221c4b789df02be1a9c139803713c2000c1098237045a269c4d782e9000e267c4038187116622dc441888b1102248c17f824905c60be217fc0a301860bfa17cc003009a12cc2f189d30a7215aa174c03713c2006c20e89ab045a26bc11b89a704260f3c20d89b70822270c100888712de1a9c13980050176268c14a82490566237c447892505c612cc4e983c30be2045c4eb42e386660e0c1bb89e31376073c17442498e421c6c4e989e3070612ca100c9df02be1a9c139803713c2000c45a88db030e0624099812f042608dc4cf89af134e001405d89a3052a0acc1568721066612cc4e940d980360f3c01b89e113be000c06c895112aa225c4438901116a25f40da89c703fa279420d8411083a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44406983cf0492221c4be8211033626aa124c03713c2277c4aa896f03fe1ab4357881f13b61d7c15c858313c6275c0e7873f0f01084600d89cf13be22d446d8211134e040c43f815302ba0f344d1828f000a0a7c4cf89b704ea0ab2108c9df047e08040a9815d079a268c02880e7170e049c10885cf0b09066e001840707fa102c0cd4201800606240c28c39001a274c4cf80bb0965067626e811101a60f3c00d89cf006e27844ef8003031a101c20483fb13561a0c4f289c30f5e06743e58b3f0c9a191438a87050e2e1c744f189d3038a26bc0ff8955110e22d443f89a7036a08fc08741ff806e278400186e10dca162c19389d7134e08fc08b41c588aa04bc0ff419d9356006c4e7897d1306221c4478955117206744df8345066e0d0c4f189bb134e06d410081c50483021c5b94201806e27844ef800301de039c4ed81f7039b1abc37241c5806e2784001812702462f5c11f80bd13ae26bc12181bf8d221b9a0dac60f0c3616120cec01b139e000c14d83cd1916054c003887f031206144d38063025e03b443d811f047e26ba0c6c01b139e26dc19e835706920d544df89e31376269c076876b103e206436388530b0a1d4c062861b0f3e048c547873882230f3c00d89cf006e27840018213047208ec11389ab134e26cc20383fd081605a426e89b7138627941e6871f04e60a3c11189811116237415782b3067a018c56689bf13a603b460340d3879e006c4e7803713c2000c199811101a620840c6819d047226ac20383fd081605a44db89c313ca0f3438f8273051e2ec4111419d831a0444069882106660f3c00d89cf033a255c4ac81b51116223c0be8971122a13ec21f8c3d1396110c22384451376279c4d7835d06c631944db89e313ae1c6c39f8784833b2084199803713c2277c001819d0d5a1abc322881f13b61d7c3c6858313c6275c0e7873f0dce1e04347896f13ce221c425897d13ca1c5c3e7419d904200dc4f08003033a1b920dac9bf06660f3c00d89cf000625544ac8887111e22d448a84fb09f210fc24a89cb086e10e416e81b105ea26bc22a89c307f60ff41d889b7135604ac353818a833b2084199801b139e178c19381cf134e278c1bd878d0f2a21344dd881f13ce1b1c22d858502fe276a0c6c11101a6208419983cf0036273c01b89e113be000c4d986b3044e06344df84a109f2245444789590dc21b942c581cf13ae278c2c1878d0d92207a0c6c3cf021a272c00d89cf006e278411389df0d660ccc001817d0dca25544ac8887111e22d448a84fb087e10dc18d82db079a26ec0a9845313860fec1fe89b713561a9c0c4410d8036273c01b89e1044e277c35983330006125c08684f9137e245444789590dca05f619381cf0ee2269a088c333079e006c4e7803713c2277c001849109a2137426d89cb136626fc113810d108e2794204840b07fe26dc4d589c30d4e05642208189072213c2086c01b139e00dc4f0822713be1acc199800309f2243448a8897111e23bc4ac86e10dca162c19381cf13ae269c4f1858306f6276c4dd85bb01ca0b6418b40d3806e206c40c81730d5a161436480d3022204344f3816d0d4a1ff2086c01b139e043422e844713fd04364ed858506660f3c00d89cf006e2784086878f0f121dac0bf8213047208ec11989ab134e26bc203816901860f34152805101ce0482088c0d3103600dc0b986c913b61614356881906660f3c00d89cf13c210fc08889e702fa04343c7876b02fe08e411d82331356269c4d783fd06f6123416e81b1087905fe00d89cf006e278400184fb122a223c4ac86e10dca1a1c34983270bca26bc4d389d3047e030c54785b302421514324410d8ebe0ccc00d89cf006e27844f18773039e1cf4086417d85fa1e243ac41118b0a1d7c199801b139e00dc4f081050ff21cec3a789e30ee6073c086c781064225c41e6888b02d2244c4d5823909f5041600d89cf006e278400186870d4a26bc11986e101b32bac27d40d382e6161440c8333079e006c4e7803713c2000c42488471082278c4f289e70f121dac204840b07fe1fec3fc89bf136e26ac4e1843f0d0e1a9413986a7047226bc0978c5b0316125445989cb110611d445f82dd039a06b421e401b806e278400d80d3104203642888505020a271c20289e5105a210c41c89e913c6279c40c87890ff5041600d80d90a0a14440698821079e00dc4f089df020a279c0b687fd0ff61a942c2810d137e05bc4d3817313d220c43e0882d096a278c4f28379083a26ec4d5815f06fe040c4db826f022105ce40d85db103105be1c183770eb504361b6835f0eb5041600d80d90a0a144419980d310420f3c01b89e1107220f441389e513c627a420d8411083a0e0c1b68379103620644db89c31356269c4df82dd13761d7c2ed8201086e276c44389cb01ba23c416c84a7062d0366069882100360f3c01b89df000603644f284050836104420e89c7136e270c4d5815f0d4e09cc0868105135e04bc0b7816d13ce1ed4231819082df006c06c89e5083a26ac1e789df080a271c0af8003083626dc353803713c2043408289af045a0624459888311ee10444e1812f04e610fc1d3839f0f6a0e244f3846b1395043600d841b136e10444e18273083a26ac35389df080a271c0af80d310420f3c01b89e10006124427e810d13d220c43e0882713c6) (q (ReplayFast.packedGroup 6 0x271c1e7801b139e00dc4f089df015e08444df849b020a08e411989ab135e107c20b89b713860a4419e817f1396135c0d8843d087211cc16e417f88820e24279890d112e24041db864d0771041601b89e113be04444ed86af042226fc2c2801b139e07e44f38207020a206c40b84d702fe093e22389ca840f006c4e7803713c2000c2f1861b0dca269c4ac8343165104160888585006e27844ef89db0d5e07e44f3801b139e041440a817f087e0bd422388f282ff00dc4f089df0d5e006c4e7800309ea245444789590dc21a4c4d781ff06661e240bf41f98036273c01b89e100060be434386a50dc20bd40dccb0b12b9041601b89e113be04444ed86af0b0a206426b81f9040e272c0dc89e705f21d3c35287a105ea0ccc08241b9806e27844ef86af0036273c001844709ea245444789590dc21b9434983270bca26bc4d389d30186093a057c9c70036273c01b89e113be26cc3598227093a06e42c289d702e61da440b85cf058602bc4f342c38036273c01b89e100061a3c3708959111e245427c84f50666111c3d189cb0e5a13544db81d7867a26fa0dcc01b139e00dc4f089b3044e277c359858313b61b2440b876b137e03945588333067a0cdc1a189b71376269c3968753036a1e9207dc0d3079e006c4e7803713c2208442488471082278c4f289e701f606e405781d38d4a0be2057c1b9138e277c4d981630036273c24e803713c2089c359858513ae05cc3b488170b9e17740e984d513960b0c21f84890916270c4dd82df0712075c4e985f1058a0dbc1b489a7136e02bc5668aba858b006c4e787a306561cb414789b7076e0d244828a3709e10b0e00d89cf006e278400187fb00961cec3a889bb0886075c4e985f10a621b7c4a989591106223c49489150b3a13c405180b5015e0ccc1a4899f134e26dc049812283af006c4e78c7f0e5619f43d189ab06de05f41b489a7136e040c0578aba83a7271c4ef89b302c6006c4e7849d006e278411386b30006138423b87fb0ffa012c3a882dd087606b40e981d703de232444b89510dbe0c9c2f889a713a6093e54781208373271c00d89cf1366127401b89e1044e277c4d782f502da06e42c1817313ae1aa434887f90e761d444dd80b7049e272c23884d5138626fc13c833709e2099e52082f2837300dc0b682f5138e277c4d981630036273c24e89e1044e1acc4ed86c91036205c3b589bf09c2039423a81f31376232419b8897121a13c207dc03713c2006c4e7884113ce21244f188210222161417c86a5135e08cc410801b139e00dc4f0884913c608444df81110b0a21044f382f90d4a0bd442389e501a6271c1e780fb083e105c4db89c304e606e456689d30cfa31fa108c4df0a2d06e624d8291067a0ab451c84f081f7208400d89cf006e278442489e30222161442089e705f216842d389df13b61abc3a7884713ca26ac0dc875f0ed626fc07d872d0fb61e94340833307020b142bc89a70a9a0c9c08180dd153903ee06989c713be26ac0af83cf0036000c4db84210d4e03ec1c881888373006c4e7803713c221244f188210222161442089e705f21a9417a85a10e9e034c4e383cf10321e843cd849109be0ccc38a82c7137e13c44db829112261a9c64a82b482231b1c3b4881681f700dc4f0801b139e21044f3884913c6208417c874f0d4a1fec17a8471090e272c4dd8493069213c2069c3cf0036273c01b89e10006034c07d88211092211c42089e313ca279c204840b07fe26dc4d589c30d4e08e41398111136613740c681730b0a0be43a786a50b421e944d78715025e067615b8a050315044601b89e10036273c11c86a713be000c3598adf02b206244588897119207cc08885e30b7a276c2c1876913ae1e8c2f8872b13a504463538003006e278400d89cf0472277c0ac8189116a221c4aa891115be1acc36f82f70d0e05cc3fe84db087e26fc19e84f081f70f3c01b89e113be000c088819d13661acc07d89e3039e1b944aa8887116a25f40cd89ab02b2062435389b708120fec4f289c30e2e1ebc3e840fb806e27844ef819d13661acc08880d3079e000c0dc89af0422221c4aa86e101f61b92108c3cf0036273c01b89df000622d44be819b1356056443f8189030a269c0318c390d4e00340da89d3136e267c204872f000a02ec34181230d3617642be40fb8d0e00dc4f089df13661acc00d89cf0bc60c9c2c589a713ae030c2c1811705f2276c12889e70bca16f44d589d302b22a3c09180fb092213440f989cb1192111c44b890d09e903ee364881b103e214c3c5876b0d0628b407d41b9806e27844ef819d13661acc08880030372084437086870d221a4c4eb82f913cd084617a819d1366044406983cf0036273c01b89df000625544ac8887111e22d44be8915033613d44d58267092212840ac89bf10fe06243b589a700c6207c0da812701e21b220cec111079e006c4e7803713c2277c00184dd033a08444d782c30b06276c35782e313c60bd427d8915111e2564370868705f21a4c4f342f9909a302217ac9af0036273c01b843f08ba279c426816c85c700dc4f089df0d5e0f3c00d89cf0006073c372895712b2222c4478971122a13ec22284551396270c61e83fb137e26dc38d89f8858700dc4f080030b0a275c3638691103e1d7c3b489e3039e1cfc3738249966e1e02108c19d09ba) (ReplayFast.packedGroup 6 0x278401789e9106a277c35883cf000a039c042899f0242049c13a80a301820dbc15789bb137e0bb4251831110250b8e00d89cf067a0d2455989bf1376001c060808519810b0e00d89cf0e16165c4eb80c3039a0ccc559804d000d073615b8a2900c62f7a0c7c01b139e00dc4f0883506ae07a43c289db0e7e315207dc03713c2006c4e7802f13d220d44ef86b100060f3c3dd81b712fa221c4aa86e5042608e44d5823b134e08cc4d782271366034c4b78979112e265420382fb138e127c40980af13c61d843b189db137e160c1b389d7031a1cfc4dd83510f0902be0da8675015d034e38b871d0e3e278c4e989b7036a19d404c80af87021af2017c3cf0036273c01b89e113be000c06989c701f600bc4f181cf039a0ccc1ab834506b60d444db89bf134e26ec0c682c3015e279438b81fd12fa221c4aa896f0dca1dec35686b30ebe207c26f89b2815f006c4e7802f13c607341a289bf06660d444dd8357136e0d6c4d3818d031e279c0e780fb01a6271c1e7803713c2000c4258415138602bc2c28aff02e61dbc26a881713961ab422081b983721b92057c01b139e00bc4f181cd068a26fc199835113760d5c4db835b134e06340c789e7039e03ec1e7803713c2277c00185830eaa276c3fd86af087e1b9405781b88587006c4e7802f13c607341a289bf06660d444dd8357136e0d6c4d3818d031e279c0e780fb01a6271c1e7803713c2277c001873b0e7e275c2c189db0d5e1b944aa8959110e223c4be891503fa279442587fb087e02bc27a41cd831e279c01789e3039e03ec06989c7079e006c4e7803713c2277c00181cd12222454443888f12fa25640fe89e510960b0c39d873f0ff2275c34386a514f21b9a161c18f13ce000c4ef83cf01a6271c07d81cd1222221c4be81fd13ca212c48a888f12b2244c4458971005e278c0e7801b139e00dc4f087850f021c6c3af89b7102e107c35689ab04721b92108c76513f2080637f878083f305cc0fc40af805e034c4e3801b139e124457f80af03f31dcc40c41cd81f6034c4e383cf0036273c0e684f3093602bc4df41cd831e279c07d80d3138e0f3c00d89cf006e278421f81cd1386114c22a8441137626bc4e58c650b0a2bfc27c822703f1073621f802f13c603ec06989c7079e006c4e7803713c207344df820109f22bec1ca4201887e063c4f3802f13c6073c07d80d3138e0f3c00d89cf006e27844ef8003047208cc11389ab135e26cc209841709be26dc4f28c3d0e3607f44e5897d0886221c4dd896f18ca1e1439f89d6839b00bc4f180fb01a6271c1e7801b139e00dc4f089df0006126c27c8239046626ac4d78413082e05144db89e507621c6c14881fd04d22ec20c7c02f13c603ec06989c7079e006c4e7803713c2063c4df849b068a073427984f9087e115c223845b08ba084c11c823b044e270c4e589bb135e26ac4d389b3028a06c406081de839b006c4e7802f13c6063c4df83450e7a073c07d80d3138e0f3c01b89e113be000c48789111226220c443888b131225f44b881fd0f021e144f287650e021c6c4ed89b70b0610544eb89c30d1e065622b87f4831f00bc4f1873d039e03ec06989c7079e006c4e7803713c2277c001824f015e063c279890f1222244c48a8883110e222c447898912fa25c44ac81fd0f0a2794380871b0fea26dc347841f13ae26ac2c18239039a276a0c7c24f015e00bc4f181cf01f6034c4e383cf0036273c01b89e113be000c199835706b60d444db89a71376063427a8911122a221c44788b512fa25640fe86e70dca279434986b30c8e107c4d789b3135608fc100418d8036273c01b89e1042608e41198227135626bc4d982fb01820416076811e815f00bc4f181cf01f6034c4e383cf0036273c01b89e113be000c2488aff093a124c2c289db1366272c35780af0dca25644ae895b112624544c188bb09f607f41998351031a27944dd8415083e0b6c4e189ab086e057c0c28473025e26ba057c01b139e00dc4f08213047208ec11989ab134e26bc07680c3036208240ca818f024216840f0402f81f6034c4e383cf0036273c01b89e113be000c057884d10a6279c4f281fd12fa221c4888955042226fc3b5824f020a124457f849d103e16144d986ad005e13ec109823b0466269c4d781b506de03b40618124805f006c4e7803713c2000c19984e903fe00ba082c24f0036273c01b89e1020a0ccc27a8213047208ec11389ab134e26cc0da80ed09be049c04e818c849f006c4e7843f088e116c4e589bb09aa2e12108c00313be0f3c06989c701f602bc42989e503fa260c44788b912fa221c488884d13ce006c4e7849b020a0cf419b8343136e26ec4d382c509ea10fc22b89c3082609fc4d583b102be04ac0c241058036273c27982c3049d02be07d80d3138e0f3c00d89cf13be000c05789e50f7e07f44bc897d112e221c46489011222255410889bf093604140e942118036273c01b89e100061dac108881713661ab436482270dc21b94163c5830b16275a0e9c01b139e00dc4f084f909e60b0c11382f5139626cc223811113ce074c2c241058036273c01b89e113be0cf419b8343136e26ec4d382c5020a26cc359816309de07ca162c1b50036273c01b89e1042608cc3768c5e8587006c4e7803713c213e42798227087e0bd40fcc9b309ae2352057c0fb01a6))) (q (q (ReplayFast.packedGroup 6 0x161408686c70baa26cc2bc803305a20b5414d8333137e2c9406f84a1129904362c28769005e207c40b84dd09a221344d989cb021a0b543cf82810eb905c6003803713c2000c4aa896f02e21b9437085e3039e162c4f189d70e5e2cb20b8c01b139e00dc4f08213047608cc11389a7135e26cc60c80bb0cad056601780d3000e329c4e187af05f6006c4e7803713c2000c0b88b3f12fa221c4aa8159042608cc0d58143135d05c617d80d3000e00bc00d89cf006e278400187150e3a274c0b889a7064e08ec3728959111e24540fb803300620b4416a81a705360ccc0b489bf164a26ca0fbc57b168215620cdc9a3000e2794017801b139e00dc4f089df000626ac341823902ba05644aa8887116a21fc1e08189134e270c0318c390f5e274c5ca8171983200bc38a87170afe278c019838105a9056601b89e100061b9437082c703ed03ee017801b139e10fc0bc8a4d1385034e017801b139e00dc4f089df0006001464d877d053e26ac4d983c5079208e4248804f01a606dc3dd89e909a2136c4e589bf021a0b2c16982690e2a2cfc38387af138609fc4dd84431485034e01b89e10036273c11c899f005e25f44c18887111e244445c84f5040a10fc1de402f8036273c01b89e113be000c1e7802f13d21ac441a80fb0546271c069819b02b226dc20483fb13ca1a0c4e187bb0f5e06dc4bc897d112e221c4ca89550dc2162c4eb858313b607dc2db85bb053e29bc409815318e905660cd89ab0546271c07d81cf13c60c9c4d385e30036273c01b89e1005e27a441a89df0d620f3c00186a702e2160c4ed85e50b6e274c54782c3000a267c13a82fd13ca1eec38f81b712f2260444b888b1282237432782bd02b226ca17ec03701f6178c0e789e3033626ac353817113c2160c4ed85e513a60c9c4d38a8f058600144cf80d30546271c00d89cf005e27a441a89df0d620f3c00183ff138604cc0c588b5110e2554370868705fa115c17682ff90be279a17ec003079e066c4d586a701a600dc07d85e3039e278c0b889e10b06276c2f289d3064e269c54782c3000a267c099818b116e222c46e88b5110e2444459888311ee09d415189c70036273c01789e9106a13d41d384a50e020af44d942ed8036273c21f84570b710b0e2c18007185e1514341872b16e905c60cd89ab01a603ec19389a70036273c01b89e1005e27a441a89df0d620f3c00189d70486162c00286e1134625540ae81708337034c15189c701f6006c4e7803713c200bc4f4883513be1ac41e780030816066c20383fd13ca25e44be89b713861eec38f8897110e1ebc139899512aa1b842c589d70b06276c2db85bb14de296c40981531346124425183cd054226fa069c2a3138e03ec19389a70bc6006c4e7803713c200bc4f48835079e084c11c8233044e26ac4d789b30816066c20383fd02d227944c089b71386034c44582e304e6237415781cd051e31d417642a381f6073c4f18327134e178c00d89cf006e27841da82fd042608e41198227135626bc4d982f7015e26dc161816701ce048409380c302fa16144eb82a30be201842ab89d285fb277c01789e90f82006c4e7849f01f6073c4f18327134e00dc4f088350d620f3c00182fd0dc2162c4eb858313b617942db85bb13a6204c54789951332225c443890d12f2250c27c81fd0c9e0ccc4f2815f02ca058c39589ab134626cc1228be885fb277c01789e90f82006c4e7849f01f6073c4f18327134e178c01b89e1106a1ac41e7800312a225544ac8897110e223c4ca897d122a204c0fe84f90ebe16ec4f2833313b6160c4eb85f113a61cac547879f0f461f5c42f857f0afa1d742a585d905eb02f409140fb8036273c01b89e1005e27a441a89df0d620f3c00180fb13ca0bd44db8409083e10544e389ab1386127c3e0815f04721b944a8895512b2225c443888f120222d448a83bb030a0e3c27a42f581f6279400d89cf006e278401789e9106a277c35883cf00060bf44d5840b082e271c4e1849f0f8206e44d782ff134e0bd44d9822702c61b944a88959112e223c4648901132a24540f981ef077e203c40984f509f20344187842d051e1d7c2298333137e272c19582db13750bfe11d83550dca2bac27c41b9846611540dc42fd81f6279400d89cf006e278401789e9106a277c35883cf000608e435386e512aa221c45a818b0312057c0ae89c713460ffc00289c30266267a17ac23f0036273c17a835705c606d44f142f585ee03ec4f28417138609cc00d89cf005e27a420589c7093e08fc1e782ed05ea04840da8c1913c6274c38d8acd031e32cc15b42f78122021400342f593be00bc4f480fb13ca102c4e387c10036273c24f803713c220d435880ef01da039c4ed89bf05861d9c4f188130e362b72176c01b139e00dc4f0802f13d220d41e780a3018603044eb89bb0e96114c13384f2858706d44ef802f13d21f0400d89cf093e08fc01b89e1106a1ac41e780071346024405d8165052a04a409083bf06de03bc48289bf13b6221c3b38999102503ee00d89cf006e278401789e9106a277c35883cf00061eec0db897912f625f44c088971106221c445899511ca25544b788dd0dca1b741098239047608cc11389ab134e26bc4d980d301f626dc0c789e3036a0b0c17182ed000e268c04880bb1452334409442ed836a0b8c00d89cf006e) (ReplayFast.packedGroup 6 0x214c3ba40f5848203d41b9810513c606d462f8127018a02f42c280eb000d041607a8373048202bc06989c70036273c01b89e113be073c0b2895112a6225c44188c9125205fc1a289bf03be041408f89b301a21acc24e816303e5077e0e7803713c2028c06280c1017a275c4d7899f0e7e1a4429f859c82ff02bc12080f506e6073c0b28959111e245406989c70036273c01b89e109f22bec57f849b136616144df80c50209059601b89e113be000c37286e70d5e276c2c185d313ae030425440f5815e034c4e3802f0036273c01b89e113be000c4dd8165135e116407a89e3039e1d041a884fb1222244c48a88871116223c4be897112b207f43c286e50dce279438a86b10d261f744f4884b13cd03d605780d3138e00bc00d89cf13be000c0da8c5f01ea27940fe897d110e244427a84fb15fe07ac2c280bf000d05964dd80af01a6271c017801b139e277c001817f137e126c19b84f9121a243c4888913122a225c44188871116223c48088e512fa25c44ac81fd13ca05944cf827b031a278c0da80f4831b006c4e78337006e27844ef8003039e1d0437289fb0f021ab435986b113961d7c4d989e909ae207a07ac2410e5a0e0407a416581a6271c00d89cf093602bc01b89e113be000c00280bb1346059414b83bf0c8a1b942f181cf18be278a0bfc9bb048202bc06989c70036273c01b89e113be0d9c0bf89b30d66063400380bb023e04a406881b515620d444f1418d86ce0904017801b139e00dc4f0800301d20a740938b8705a6178c0da89d70e2a1b944f1873f12ae0d4444589710f0905fe1b3824101da04140938b870176161400385d1053a0cbc19584d305bd02be017801b139e00dc4f08213047208ec11982271356269c4d789b305f605fc0028167034205140578367031a0a740edc28d059502be0178213006e278400d89cf047226ac17d8227136605fc0b381a10476269c0738233135e02bc4f180d3137e0d140ef80c30182076c0ea858505ba10ec10582090d8e138a0efc03713c2006c4e78239135608cc4d7802f04260bec11389b302fe059c0d081451386034c4e38c570476269c07380af13c6073c090811f18320dcc4e989bb0e321d042298785167a13ca0bfc213006e278400d89cf0476269c11389b3046626bc11c89ab05f602bc4f180d3138e00bc4ef80071346050c65380bb138604144df829709360d140ef817f0d5a1abc35889cb13b627a40d880ef09ae083a082c3670209077e0e7801b139e00dc4f089df00060a5c24d834502fe272c0d881e103be1a1c21f81ff8dba2bac27940d3805e006c4e7803713c2034c109823904660b144d589af0cb20bec0b8c007021b050c0d040d3806e27844ef810d13b61abc069800302e20a6c14f89bf1346038c2aa819b03fe278c0e786e50b962a6c4a841ff81a604344ed8171053626fc0cd829f1346038c003828f006e27844ef86af0b0a00bc00d89cf0e5a1f74429885f13d21dd44f384a302b2081c27a890d112e23bc18c8333066e1e7c3a989ba833700bc3b3876513d2278c4298a0082e300dc4f089df021a276c35780d3005e000c1e284910336279c0ff86e512b2223c48a817113c61cb442f87dc83ff00bc01b89e1039e17944f189d310be17320cdc02f0792054c1e28491006e27844ef810d13b61abc001819b121a245444b888f1192256437086e50d260c9c0e785bd135e269c4f181f3070207fc4d9419b805e0f1424883c901a6006c4e7817109f213d44f1833302b21cb4163410d81a600bc00d89cf006e27844ef858313ae04344f1872d0fba1f84429885f13d2279c358868f03360f141e48491054625644478915058a13e427a833302b20b1e169804f000d0b1600d89cf006e278411c8227135605a44d942a38036273c01b89e100061b7437085f10472274c124c67d1355066e2c189d7021a278c069802f0e5a1f7442f89e70e8e00dc4f0868f13be214c4f486b10036273c001829b053e26fc00384a302b2066c48789151106223c4c489590fea1b843da82391386329c4d5419b8036273c27984f506860cdc4d382c513750566017801b139e10fc22b819a821b160c4eb802f0036273c01b89e10006073c39f810d02b226cc11386e512b2223c48a8171092212841d24171805e006c4e784f909ea0d141a8843f137e26ec14d83c5099a272c2208ca3138505662c189d70e7e04340e7802f0036273c3be800702e227a40ac8491099e13644e589bf0ec60d143c089711116244c279843f0882066e0bc89c282b3073c017801b139e00dc4f08003078e0f140b4829b135626fc11c876302b105c62c189d70e7e073c017801b139e00dc4f080030d8e13741e383c5103e05a414d875f135626fc11c8159868a0924372410d839e00bc00d89cf006e27844ef86ad0d661ac44d989e90efa137400383c7078a03ec40f816905361d7c4d589bf04720d1427d8b3d0f01034e01b89e113be000c4f280d30d5a1abc35986b10c8a276c4d989e9036e160c26e897d13ae207c443875f0ed225bc4f181cf05d1034e4f280d3000e00bc00d89cf006e27844ef800303360bec0ac867f02e2221c4be8bad036e1c5438b87bb13c627a415e8b2d0546161408682270d8e26ca15ec6130c0e1612151c9df0006034c0b8888712fa06dc3dd89e90c9a268c003802f0036273c01b89e1165a)) (q (ReplayFast.packedGroup 6 0x7d4003412f820602bc4e3801b139e00dc4f0802f0426089c1198239058a26cc4d789ab0efa05c2081c0af138e028400d89cf005e0bec4d583e71386040c003829f009e0f22082c68f0e8e0e2c37341038046329202ec58313ae02bc4e3803713c200bc4ef8003020a1cb43ee87e110be214c4f389e90d1e1d1c35886e112ae25744a989731232262c49688bb131201740ac81030fea17e43da89a713860e04080405d800e0a7c64d83c905a61a0402e87991789040e3a3803713c21a3c0ac87f50f6a1c3408189c2820b160c4eb80af138e00dc4f089df0006278c0e781050dca1b9c35886b30d1e27a44d989e709ba212c0b9410593ae278c39f81cf015e271c050801b139e00bc4ab895d12e62464491892d12e222ec097899f020a1c0c298878513a60ccc1a28731189a0b4a082c0051346275c4f1873f039e006c4e789df000605744e980d313560f9c4e181050207040c2ce415d8e32154c2b04103800a268c01789df0006227465289ab025605240ae8183135e040c61c80b7134e274c4dd873102bf0dcc5fc412f92ba246445d895712e624b44eb89e30e7e073c05789c70142006c4e7802f0006000429f89a3053e326c1e489ab02a60f9c4e181050b3a002c560410593ae00dc4f0802f0d0e1a4434789af13ce12243ff83ab04fe1d6a057c0a10036273c01b89e1005e277c00183d107b60f744e189ab13ca227417d899f000e047c06989d30a7204142c18aff13ae02bc2f8897f124204bc4f18cc70e321cfc00585610c861b944ab8973125a25c42ce87850d220d444d78c21137504be01b89e10036273c05083db13560f744f280d313a604142c189d70be20f444e1889d133e14e417d8007023e00bc4ef80030e5a1f7442f885313ce27a434787470d621b844ab8973125a167405180a9134e06d41c080eb0245041600d89cf01420f6c4d583d1138622744cf83dd13ca034c4e9853905f6001c08f803713c200bc4ef80030b0a276c35785e50a9e1b944ab89731246158c2b080750e2a1c644d389e3036a0e0408282d30b62015c09140d38cfa194a057c96f12aa028400d89cf07a2270c1ed89ab05f62274003811f133e0f744f2803713c2277c00180af13c6073c06986e50d5e07ac4ed89bf0b0604bc1a289d713761cfc5fc87150f0904be01b89e1039e255400186e503d626fc4b788e704f6063208fc01b139e00dc4f0802f0426089c11989b3135e059c07ac1450341034e05789e3039e25bc4aa88e70036273c05083db13560f444e1889d133e0ccc069836706e626fc4dd821104f61d044ed818d0b0613ac4eb80b505e5034e19989e3039e2554488801b139e00dc4f0802f0006269c11d86e509ee07ac21f8ca3070d02be473801b139e02841ed89ab07a2270c44e899f07ba2794017872d0fba217c4f380af070233f44d340af8142006c4e783dd13ca00bc39687dd10be279c48888e707b626ac1e889c3113a001c17d803713c20b541698bf904d2015c14e89bb137e116c3a4833709ee0bcc109823b0146065a050c01b139e00dc4f089df0006034c05789c7023e269c12080f50372278c0da8381014226cc3598163093a057c4bf88cd12aa04bc0f981650dc226bc068858b0246030c4eb415f81a6271c00d89cf014226cc24e89df02c6047c4d381b913c60e04120802f000624144be81fd13ca1cb43ee82d310a60a3c0cc89e8825f2334488895503de13d40e086e0814306e44f1811f134e03d406989c7015e00dc4f0802f13be000c11f8245135e26ac09788b5117225fc4ad8955130607f44f2808110a6217c4f489e70d620282097c9df02be00bc001812e8373047c4d380f501a6271c057801b139e00bc4ef8003039e05944ae8919117606e424e89b3047e09144d789ab02be04be4128185025e270a0dcc0af023e269c07a81cf02ca257448c88d3122e22ec4ab8973125a248c4aa897f0482034c4e3801b139e00dc4f0802f000613d427c8333068a0d444df89bb03be07ac0de858513b6081c4d9823f048a26bc4d581b9104a270a103c1eb087e25544bf894312ba246446989df0006058c0f980d10b86048c32785a30b421f043ff89e9049e279a0dec1eb039e00dc4f089df0006160c07889d702461cfc30489d30a6230dc38c89ab0ac20914128864b136626bc0f781bd0d2216720f5c03713c2277c35686b10d5e1acc4f489db188226ca0b2c03713c2277c00186e50dce1abc35989db1366160c11f84b0823f034c4e380af0036273c01b89e1005e277c0018327023e276c2c18aff13ae05944f1835b0e7e13e44898915122225cc4ad897f12e222e44ac897d0f0a1b940fe87150e32191c4f287e113a621fc1244165823e276c2c189d70036273c06989c715fe0c9c057803713c2277c001816513ca07f44be897f1222255427a86e50dce10fc358804b0d1e05fe4f4884d13cd059600d89cf01a6271c08f89db15fe0c9c057803713c200bc4ef80030e5a1f74429885f13d2279c35886e512ba246448b8164823f0c9c06989c7015e006c4e7803713c200bc4ef80030d5e1b944ae8955123225fc48b897d03fa279408f89e30e5a1f74429885f13d2279c24f816589ea10fc22b845b1386328c4dd411f806e2784193800313be1abc372895d1232245c4ab897312e2006c4e7835b15f6084431d41058e5a1e7c16987dd053a) (ReplayFast.packedGroup 6 0x40c050805d136e006c4e7803713c200bc4ef800310be214c4f389e90d26117435886dd12ba246448b84fb09ee0f6424884a3138e26fc15083c4822f01844f28103014201744db801b139e00dc4f0802f00060ccc19e834906aa26fc4dd89a701d206d40268127014603040628085151e26bc4eb89ab13a61a0411685310fbe041417f40618206028402e89b70036273c01b89e10006045c0b8897d12fe25540308333067a0d241aa89bf1376269c0f581b5009a1b940608a7880c3045c0b8898112e623744be897f1222057402e89b70e3e00144cf82750036273c01b89e103360adc1578a89044e08cc11c806300f60a3c4d389b3135e26ac4e981b501ce059c0e680610186155c2c2411782ba01744db871f0f8600144cf82750206028401b89e113be000c0be811712262454488897312b625fc46e895912fa0adc0db822300c601dc32289c31356047c372417d80ba26dc00d89cf06660cf41a48355137e26ec4d380e9036a013409380c5151e161439c8bb2822f057402e89b70e3e028400d89cf006e2784017819b044e08cc11c823b136626bc4d589a701ce059c17b811f036a04840d089c303aa077410482ed092213ca081c0a100ba26dc00d89cf006e278401785e3064e269c081858513b617944e98a8f022e06ec2e689e502ba05f40cc81970336084c1138233136626bc0738bda83370574050801b139e00bc27c8651092212644e341978006244c488897312fe25c44be8b4682fb00bc01b89e10206276c2f289d3022e17344f2805d136e06ec19389a7151e16dc4ef86af0b0a178c050801b139e000c4d18007058630bc53880bf138e065c0c983c707920a94192817d0245065e2c28007017e2a3c5df84b302d20dbc15283c8821b006c4e7803713c200bc1098233058a04344d74117864e269c01b89e10206276c2f289d3151e16142f1801b139e065c1098227046626cc4d780c3022e04843cb80e7165a001a0cbc327134e00dc4f0810313b617944e98a8f13be1abc2c285e3014201744db801b139e00bc00181970dc225744aa891912fe22ec48b897d02e2279439587e10cfa26ac16186a707e206240cc8247092213e20cbc327134e00dc4f0810313b617944e98a8f0b0a178c343819713ca05c44be898112fe25cc48888dd0336001405f8545165a1e442d9419b82ba01744db871f0142006c4e7802f133e001c13a819909f219441578491138e0a3c1e2419980ba26dc00d8b4c832f0c9c4d3803713c2040c4ed85e513a62a3c2c285e3014201744db801b139e00bc395885f10a61f844f3867d0d2626ac16189af07e200140c68205116a25fc488819713760dec5cd87530eea1e7a0cbc34908b613ea0c6c99f00ba00bc09583bd0266270c1d78163890a0a22081c0a1006e27844ef80030b06275c2c58103031a065c37086b102c627a442989e4832f06340818327134e00dc4f0858313ae17c44e98a8f0bc6028402e89b70036273c017895d12aa24644bf891712fa05c44f2872b10be1f844f3867d1356090c1f8865d02b213ea0c6c103064e269c01b89e10b06275c2f889d3151e178c00d89cf0426089c11989b3135e03bc090812701761e5c5e8800682ff155c2bc417182ba01744db871f0142277c00181b70fa21eec3d3817e82c7057402e89b70e3e028400d89cf006e27844ef80030d5a0ae435886b30da207ac4f489b3137e207c19e8aef09ba271a081c03713c2160c4eb85f113a6162c050802f13be000c2e689e5015e040c370812f8d5a0ae41324103805e00dc4f0858313ae17c44e985cd13ca057402e89b703760c9c4d38a8f0b1216342f180a10036273c4ef80030426089c1198239136626bc4d580ef022204844f480c101761eec4dd80070f9e09bc08f8981138625cc3d789630e2502be0ae80a100ba26dc00d89cf13be000c4ae8955123225fc48b897d03fa06dc4e387bb13d205cc24884db03ae074a050c01b139e00dc4f0802f1042211c42489e513c61f7439589d3050e01744db801b139e00dc4f0884713ca00bc41087dd1092278c39589d3159a21044f3883513d206ec00180a113b6160c3b4811113ae205c4d985310d5a089c2b5892112fe239c4aa86df0b2e1a442cc804b135e10fc24589bb04de0d2417940a180ba26dc00d89cf006e278442389e5005e20843ee884913c61cac4e98acd1082279c41a89e90376277c00186af1406153c17c85690d0e1a9449089af12fe08cc4aa86de80bb006c4e7803713c200bc02e8821108e212415d405d806e278401789df0006028405789c7020604bc0ae89e500ba276c3578163000a0a7c64d877d133e0f241e289ab1366054c24881710dca255c4ae89731232248c46981f301ca036c4df89a706ce0b4c39889d300f2334a0b8c0af138e058c14f812f020602840ae89e500ba276c01b89e1005e17b40e789a713c60e0439682d282c704bc08180a102ba279402e89db0b0a02bc4e3803713c200bc4d18171031a26fc0b185e3039e17944f182c313a5063614d855c82e300dc4f089df025e040c050815d13ca01744ed86af015e271c017800301a6274c2f286e512ba24644698163137e0a6c1e483c502a605a424889b301c207ca0b1c03713c204bc4ef8103014205744f2805d13b61abc00186e512ae25cc49a85550336038c2e5415d8036273c1fa87eb1356)))) (q (q (ReplayFast.packedGroup 6 0xde3a1868f167100be33d8a3a803700dc00d802f13c2273c02e89b7014201144f1871b039e0d5c05789db0b06275c39f878512ea256c492804b042608e411d89ab134e0bdc07689e501f6331c4e9867d028206aa07dc0ed13ca00dc4f0801b139e012c11c89ab042601744db802f042e2b344e940ed806e278400d89cf009608ec4d3823913560bdc02e89b7008a278c1ab81cf01421c6c05789db0b06275c39f878512de25fc4be800302ba088c08b89c3023e268a025c01b139e01744db804513c60d5c0e780a10e3602bc4ed858313ae1cfc3c2896f12fe25f44ba895b12b200dc4f089df00061b9437386b10c8a1a3c4f489e70096212c4f2815d036d012e01b89e1015e276c2c189d70d1e279c34889af0d0e011402587f90173122c3ad40af8036273c02e89b7008a278c1ab81cf0e36028401b89e113be000c2da86af015e1b944ab897312e2063c3c2878313f227a439e875f137e279c05c89e51096205c40c84df0d9102e600d89cf00ba26dc02289e306ae073c050871b12ae25cc4b887850e0e25544bf897d000605743e840af940600dc4f089df0d5e01144f181cf00ba26dc38d80a10036273c0178003042608cc11c823b135e26ac4d380c3015e29fc4ba897712de25b44ad891912fe262c4ac88ff11c223b448b896113121b7434380b913ce03b407d81e715f204ac4e1827307ca1ed45dc40fb8036273c02e89b7008a278c1ab80a1087e11cc24289cb138609cc1f287b509e61fbc21783a081db279c01b89e10036273c11d89a7047226ac17b8233135e089c4d9821300ba26dc02289e306ae1c6c4dd826f08b60bac17982d701da03ec08f89a3000e28a40868bfc81f7006c4e789e71376116c02e89b7008a278c1ab80a1138612341f281b109e6124421e40ed80ba26dc137804513c61c6c01781e715f2050c4e1899f002e0bc205cc03713c2000c05089df0d5e01144f181cf0036273c02e89b70e36280c11989af015e29fc4ba895b12b21b743438977123223b4470823b134e030c11c89ab044e26cc109858106ae00bc3f380610d3a26ec4a7826f12d2227c05c8af90ffe270c2d183e5039902e602e89b704de26bc00d89cf008a278c1ab871b087e122417989c301720f9400582b6815f01144f1873d0e82279c4dd806189163192022c0a100ba26dc00d89cf006e278401789df0006040c0308007008a084c1138233047208ec4d989af1356269c05d814305ee04340da81a10242271c171820303f603bc07683d901f607844ed89bf0d0e1abc24d81fe808b018400389a30206028401b89e113be000c02289a7036a02bc2c289db0d5e1554372895712aa25cc4bf892312e225f408289d3151e30bc1618b2d0cfa1c544f2815d168d041602e89b700061c845668568815f040c050803713c2277c001858313ae02bc37286e70d5a0ae4358868f13d2297c4f340af8b06275c4aa897f12fa04144f28171015d04164a9898b1312255c4b9892300c2268c081805d136e00bc08281bb0b9a0f0c4e9410580c2001c08180a1006e2784017800310be214c4f389e902b21a3c3a387f30fea1f943da870d1396270c082817908de11b44d780b71375011603080071346040c050805d136e006c4e7803713c200bc001806706aa04bc4f2816512fe24840be86e512ae25744b98919114e245c08d811d01ae01144ed858313ae16542b189d30b9a1cac42f87e113ce19f40ac89ab07e213ea0bec03713c2277c35886af0d6627a44ed89b310a604420b2c05d136e006c4e7835500c2268c0338103014200dc4f08003114a255408d86e501aa07ac4df412f80ba26dc00d89cf06aa01844d18067000e040c050800302ba045c4bf88a51222335c27d84f91366124407d41178e3e236c4be8b891451018602e89b70036273c002899f04ea01841098117134e0d540dc89e50e3e2a2451c819a822f01841098103014201744db800302ca255c4aa897312fe25c44be811713ca1c7c0ae81710fa202bc50689da822f02840308213020605944ae8919122e22ec0da8005133e04bc42f885313ce27a408b89d70332065c0be89ab025a06344d7417d8426028400d817d139d066610980a100ba26dc00d89cf005e0f641f889c7135605ac17b8251078e06644d7849108ba13da0cbc213000a028400d89cf005e08144d5817d85ee09140cc89b3094a13e208bc0a1042605944ae89191176267c02e89b70036273c01b89e1005e000c29f8105002602cc4d78251032d0186002899f00ba26dc00d89cf006e2784017806113ca045c1138233047208ec4d989af1356269c07382f7023e059c0da812113860a2c0d480a30182030c1f2867d1376275c4e9853f0e961c845668c0e822f045c03089e5000a06e44d381b502f906e601b89e10142040c00189df133e04bc42989e90d621b944ae89191176255c4b98923114e01744db801b139e00bc6378073023a004c05489d70b06276c66989d30e561f8433e819793560fc4102417d806e278405081030006277c03089e5000a267c097885313d21ac4372895d1232245c0be89af10be279c08b801b139e065c026836f06f626fc4dd84a308b613da0cbc0a1006e278400180a30186275c29f8104825f040c050805d136e00dc4f0802f13be000c0dd85cd13a62b3429c856b124225fc4aa812f0dc905f608b806113ca) (q (ReplayFast.packedGroup 6 0xcbe197833106be0b7a1cfc609073d190633088430dcd18ee22f81d08c7314fc05a827b003d184e3a387a70861133664a8b350999014e30880528c0f014c43b46018e4215aa2edc47f1521173e43887a0823b0d6403982750e360472156c2b50e0a0ab22e5c7af086116ee3aa88008a870974042837d0b76150a2dec241129116ee02a8b868aff029c104411d985a0472029c57f00a615d2154c47f055106960d2804f035516e622d874908e916be16882d306e20a322cec9db0c4627722c8c6210dea1be443586848ad31ea458b419f833e062a22ec69908b915762b588d10fa1155633483f70315154e50384d48a9f09645f8454d979a2b9c286454381162b1215fc251057d06a63d281a90f3d14e61df898d0fe906a642d8774834f06a40d3825302a114a620c837f00a10b362b58ad30efd014616a8051059913d634587a9126d11763d4845d09e9149e50282b48a3b09442564519810a097409344d189a20f0228bc68b0f5208f228ac2a50dc9088e1f883570445144e01d81848a2304dc0c5450f883e1f8208cc11902391436576818a8a13021412e85a48a0b198428245038906140a02cc05902451416316863316d5082e1c1820a8a071a9440044fd908e198431886370dce2c4c59f44f9943e0ad227bc13109be131a27ac3c3118e0742104caa7041113c63a0827b079913be26f818489d7238415740f584a203d2274c7d109cb2a1415b44e388622eec49b44e18e920f3226fc9371165137633484c689b3031402644b18d4212c2261c2570985135e1e188c689ab01dc0c542c180f20fd416044d3966a1dea268c5c90ad508fe073823f0241133e4bd826f0861133615b870b0f09131e098818a8987030c25ec61b0706013225ac235014e0d3c2b244b1819a2f02256c0c3095912be5198114895b186c1c0804c895715ac4688b3e89531a3411ec9370479129e1f98b3e894720ec3e8449d828a06aa24bca59030d125611581d0892710fc3fa448f84f61d2c1d2448d86ae30a223bc83f0fe911d621688ed05e511ce21f87fe88e30304242830888d721143e8409f8e5e027c2bf43a5874a0f32234c71f0871113e11d8355023910e61f9843888930e8c1dd44458b3610da221c707077511063fc848b0d5110f6431847d0ff506761f883570472067221dc357056d10e61b08a85167d10de15d83c0885b246421643c392320f0a1dcc91907710f1e4ad83c6874b256c1d242bb92e60aea1e5c97f07950efe4bf83be874725fc1d1443193162ed21dec997077910be4cb8c50885b259c38943cd92ca1c4a1e5c9610e250f1e49e8638878724fc31c43c1927618e21dfc9390c710ef649885ca877724ac2ce43b9925e167200fc891003d0e96446801e8747221400f415d86f60572111c06b044500de2fb8036874301ac56d43138cd20c4a108c34504210b0e15e82c2873f025451f431f8c2a0c7a084c40d02110d861aa8a88823f0d8408f426b87ca09aa1ccc1b50ce90e560448be6872302245f4438f88060f2a171c40105c504361bb810c87170af4565410f9832043a1c3c24b153d0e1633d8cbe86db06d462f436b81de2fea1b2c08716f90d8e0498b5c831b10340c6416590b60592025c40300950ce633d8932865718e438983a312750c4e3d883ef06262c543e843278a7a0c965d7818a86431a240ddc1bb0dcd0c6e228811a861b18e42ce830d12710c661d380ff81fe249a18bc8390e9a1fd2189c7b1026e18e20a0c1410ad50c46285856a861f16743c28ba512510c364bf892a860311fc066830881e703cc5c342ff87461c4a0a0c14112410bf609c81d085f302fc5f642f18c3202fc09442ed8e861e12174c86d0f450406206810085c70d945b142dd856e29542b542d78e7a1e12163c37319410b1637487128577222400f41198072046215ccab909f50aa606681e6854f21ac25b42a592ba1bcc0c542a38a9216ca14cc8b703150a1e095803484cb120c35281e6849f1d4c123424982aa0622123c307161a0c22121c0430227046c2c781128447255c4ae89731232237445d82b5008e062210bc11b00820622107c9191325082e43687a48413236415b420781861a8412c81e6840b1c7c6144203811e026c00341ff92fe23e2046c0070a9602342bc41fd86ba2f1a0f0c0750c0202940f0811c83f71d543fd403f8ad600fc2b041f58ad607ce3898aa5123d07be50d81d083d702745e741e1944a15aa0efc98b125216720eec2cf05aa101c15441d7800a2cb20eac6810fc1074e1c0812681f30af407c41cf8fba1f6c20f8680839b001c04d8b2c838321b410a41bd857a1cbc2bc41bb946604720dcc677154106c63b685848337089c14c86e4833315a40088560832f19ec3ef418f88fa05b20c6c479194503e61bf872f0f46175c3b68007013603e42bc840100660aa4167417d88021df20b8c41b020505963b58bf2822f120408b415d8b06098c438831d0f461e843a881650a561aac3ec80c102b905962c1826308fe0c0435581250bba1be20b1c6c502e90576259873882b3120c3fe414192fe2554373412f8fba076439b411f8252049c062810a822f1d443fd410d84ae0afa085c0f10b09041643685cc820719dc15340fb8cee21d2076c3af02c60eb205cc2a1190502be26e881e814319e4085405d8cf22852025c169061901163fc80b90ff9) (ReplayFast.packedGroup 6 0x236e13183770a5520ce115883291af1cf441b89fc91ab1cf453f48d387ca0ada468c13b1105233e39082dc919b1d0413d86d88b8f1b942e38c6e91970d7c59b81e89193094c0a180c904c9230e11884a888d309d4234439d966a27f217eca19027e1a3405282fd126e0e7455348c184ee029c55348bf8a8209d444548bd90da0e0c29548b986fa22d612b852a915f0ebc1d5847b02951536337818b0a9a22ec3178be0915b11f41d548a98b8a1b92453c5c70dc9192615e809b03ad067609a80770e3609d40ce42018bd6061432488b70b8a2cd410044d180f61994268457f869615fa450c27b06a629ea44fc26306fa14aa44dc353014e09dc53348998a821d0436c44a9827612a244bc93712a5225650f8360903b1ecc345823c88cf179403c8467031616fc40e4893942228ba21dc07704ea10ea448c229014a0c92447c8430cc21f42446c8430cc22c6217cc25d01220be2445c68b0e7a0caa444c47b0d95221e330823c910b1c7c253487b908e2c5a3cac275046a21ec38f879491070294530883491031c5c313487f86e6024a407c0cb06f6203a43ec75306ea1cb430b886b0f4921ee09a866909a91a6e330884714a22dfc34d8a2e90ef197c2f286008a03140437348758d3224da27dc35709f613344894873890a079a00aca4b192a2a4c00a8360833f2114334819e90b71c642b5484f874e21361e188fe906b02941178a9288971d0413d844a8c4f19a442283510e821eb431389fc8897150409f87b90895189e5a286ec84db0d3c0538071046a09b409a8a93114622945538bcd0c4e062a419c0b10649209e30b80bf04be04a2412c74908610cc638e83310e1913ce53a84f2903f17b425a481d940e333240cc61b017e16ca40ac251058d204e3a387b508611c3633285350e19072609887b904e60fac15b88df11b2070c1e38aa3031607241d342d7907a0b5a404c8090315201e2408a08889b11344034811827a1ee432f85350479203e30d864e901b03245b041298702024e0498128900f1ed41d3419d8cc60672402c0970069200e42f8ace9003151404a8576841b083437047ef90920d6c37285c7023514c62988747060919ae20c837f05a9088e11c8222858319c4160450d8cd21432255c66b09551ba634587ee89cb0fb427240d98cc20362102c27304091b0e33086e8842f019410b46858bda1b0a266c71b0999145e41c8516896b01c425a448f816a123a0e2c22b03891576332855c803b17a400e419b8d72066a1d0c3df0741113e039844e8bfb17f434244f58cc213d218fc089063d1c4e061871285eb024c17a454f8c32153a04fc61f013d0e3e150838e8fe7268c31189a48abb1c7429a87ad0ab90d7614e835c8fe319943e888d1007d1fbe33088390a711fae0da8bfe8ed3090416546438ed2190a3f3c6ff0e0e2cfa3f2c4df03151f3e38f87ad0f991536373854d12a91ace41c86b28f8f20b43de87ca8ceb198433a40d9908e08ec06c86758bf219d23e0c72f0c3e1e323dfc9e30c4627b23ddc72f0f3b274c31189d486bb0d74167479b8036188c4dc47998b0216722e1c71b0e2e26e406989ee832f107c0cb430186f20c0200ec5c9149601d400a801d022b04542e18562840b1ebc10247958f2a22da3cbc3eb031507fe27d89131222292c0ff83a7001a004c5494795992a0d82233c66d08cd1e4615d88fb074d0c063a983008f1f029c1a78a928f1b0e043cf478b84fa0f941ab871b0f0a1b644b7801114611e264c085c90acd099e13384fa82ff3064044817e8b7b09742de4787836a0314326478395461dba105c383072a082a3bec5e70e4e06623b8c37305191dbe22a8139074d145607982d289770cc42b5446780f2179428a443586ee049216dc46705b612ec21a476b8e0e1e122cfc457107e13ea2bdc57d0b3e15ea3b1c08516351d5e1c1851883db2d0c0f6474d846e1b7a389c25704c913960b0827309c912be25786de8303281c0c0470d8e3a15aa37cc5ed067e037403e46f7868227da322c0870c891bce0ad818885eb0dcc17a421783862d2c10b420184021e0a123c28106e2091a252c76110561e0a0f4c8330ec208040f4419b906a12940cd46098b06182458141df8d1214ec0ef46ed87ea11aa374c8430c6e18c43e88b130c81049612c80c1024915d604c8679183d113e2fc80a9089d088e42482230cad00de41e8036804f15d4013857c8c6718cc3e843b388f20a141d946b38bf21aca36bc82f0f951b462a280c900691b2e35080c915211b1e3d883e9167d1b160638308841f083c3fa46c381b61adc54546c18f620f5c3e8407d846e01f408d46758476211c33a46b18d161ac21afc6b50dc90cb61af832c8d7b12241d9452584b6149235dc45503a114be34b852f07751ace34786e689931b04264876f10ba2072358c6b5104e1b72357c61717b117463d285d10f391aae35a882d0dc91aa634a87f48d4f1a3411886408d3b20dc3d587d08d3718bc59f469384a2033a196c4bb06591a4657486568d0b1c8c58442e987060ba233ac6890dcd19760738bf68cb31ae411086e08caf08e437346498c920612329cbe111c1194612e864f812204a2175ca1305d51936074836f0245192e2c785990dcd19265e588ba8b8317043bf46478bce1d943bf45958b1e16542b5464581d20d9c0914643909a1e8a198c5b70acd))) (q (q (ReplayFast.packedGroup 6 0x1a242fc8443078110d6390856881db006c311800901d903de00485870a961e643cd8275003615043118007000627bc38f87ad01ee26a4075832d13a20fcc21a855702fe306454787350aee11a426889eb014231ec4d689f300ee04d44178c290b2e2c5a268c3f3108e1a2459f8b1713020034631446987e6188c199833d0692048c09389c1137a03043b689b10bc204ec34b86eb162e211c4f5443587e61eb438f879904ea1504311873913aa16541998357067a1efc4e081b50eda1e7c3d1873b10421bba196c01b0c4627bc3d6879b0e3e00242c3854b0f3215040038003065a0e0c1bb89ed0e6a26f40bf84f113aa294c03d85f30ad50cb600480070f3203ac00d862313de0cb44ea855718322a3c28c857716f61a0a196c009000e1e64075801b0f5a1c7c13a85410c46000c03d82a1135a04d424789bd09a227ac6088263086a01344d880a30d2e10da150c79901d6188c3a2808513da2dec39f81f513d503de00d87ad0f361c7c004879904ea15043118007000601cc07b89d107e60d542348795115e27ac4d6857513a903de3cd80730152006c3d6871f00121e6413a85410c46001c07b82a113aa0cb44d683f7026a0822196c79b00e602a4004879904ea006c2a08623000e000c2ba840f13d61a2421b80ed825604ec07689b0854301cc38f82750c4617d42ca870d079e0fdc1f08a53135a272446f816b0b120f2207bc01b0f5a1c7c311800306960d6419f89bd0f7e270407b81650eda0cb44f982a113920f843de87cf13020bfc315c73b0e8e29944f8462990da1cac3f145b78cce159c2db86008b37199419845958a7e09d4390807b0b2a18ac314859a8b2b09d403d8721056e237c529853f115e1654486492d85ba18ac10441f58a7e09d4390807b0be2197c0fa459b9852166c10448af9852163416e44d18d1217c4268451b8e620e4449180810a36052c1d641d5882222bc144847906ee0eb40a589230a9e0752495c75317360c1c184846d05c124a60a280ec924f155c60c873114690e4e13f83af075612140a540cf831a21e406783928d27021c07584150e5a06d452b8381117a05fc3f08123024e1a4c34048bd882a1cb448448b5917a21bc0eac73703a91bc633e8c0a8c3f1cac30f86068b9f0e0c2e7469188f622d22d5c6150e5e0e0402c8391072a1bc43d2409f92ea18bc348408f84fe03141b98a0a80b31854047872f0702027c2be85ab00b1249609d845901620bba484c27f1211248e061892184ae12ca02fc57b0d061844047837f0e5e21c456387a500be16a40de457b811e1cbc563805f0af5236e047858304c219e43088c0c8a2b1ccc28a489f86fa00043f98087081a00242a1825d0cfe03cc60882cb05a61d0c1d4873310e2227a1b3c08f0aae06f2074c36701d122564e8861d8c46006a2e7c6210b9d03a6074861c87270df41c94879828a0b2227fc879056111c612e82f7081e05ac24c83c901e60ddc27f8289075500663a88470802b01dc1aa8235002a004c00c88951525200e40189f08f8b097c0d2475788f2236a3a2c1b501d61d5a2fec34d0e8a17f23a1c0850f8a068203ec5eb06b201f2347c68f0e851b96424823b0dc717bc06b806706b22aa2312c6e30c4a1b92334c6690dd9171e33085c6914f198c49042a58d1208e433182a480fb01f411b88a6924320f4345823712411fbe11d87ee924301c40dd491b810a2d3a48cc23909a9171e5748b4b0476171a2a6c7b10a99245e09a83f709a913ce34584f2895f029434684ae85df1984346823305de149a26cc61b06f6136248ac229014a1592487c3d30565241609f82710f620e9a2c9c68d1209162614782b08a031a5433182391082243c2c985890a01244e20888ae921f1a543318841047214e42c6823c865f097c09342a189820a84197490d8c6e0822190c23b0641242e41087dc8433086422e490986ea01422b4c5f50ad513ce33088390ad1111e3d4844709e5221e29b87290ad5129e33688470e52129c58986568a9b210c443414187ee08dc39485ff0a9a18c40a042a5854a195a483c5ed1889241635b86de92030fb457e46718cc61adc0aa8221030618c436f40e18d6e03841de4633908618ca143c269050d196e33887230bce196c37648898292222247cc669098e2d7c25144dd8452137218dc22906361372289c4c70456144a020c041023523de41f89f08a1b0fd4286452784661a3451744fd87ea13f2282c3f100d6056c14a85268283197c282814091eb0cd41244641845a1a3432046338d861532286c6690a1a22dc45d85c90c651436334818b0a1a18d43c444fd908e08e427e463396fe18cc2b344df89be061a35ec1490d7923ce41c87d089471ea425148f18176096409444c78456131a27cc22d098d0ad609b8186849301ac15a8a050491035603580d5067e13e403e43b786de2cea1c4c389076d0abe05b82ae83cf0ccc2e940c78d46031c24581e691df1a2432041bf846606fa3cbc1370f2d1ede3db8137078123a614d89c08493088412448e7904627ca472c0951832048a3f6c7ab0fe91d0e3a187ec85db17dc41e82ec855f2e3c15746b3846e1aca293c3550a4e312a455c663047222944558bcd14a2062c318865690331a1c40c44fd89fa1532153c255054d005603b83f306aa08d426a8015116d238e06486ae91bb09ec05387410749) (ReplayFast.packedGroup 6 0x110c06e89ef01da26b403b813507e205ac380871b13da03ec4f5823902de1f944d8868b100505ae1f8813500ee188c10482b70146237c0e181c709a903b600d862301ba27bc00480070f3603d44ec80151352049454780b913a2110c2c1859d0a82000c20b867d014207640b580ed0fc227ac41089b10e2a1cac346852713da255c4aa85eb166a1dac1df40dd8012001c3cd801b0c4603d44ec80151352049454780b913a2110c60c82750a82000c38f83f301ba26b403b813504120adc05188df038615540e3c4c7043e26c411f89b481bb1e6c00d8623017227441f987ad0e3e002400380f513b200544d48125151e110c60c85830b3a09d42a08003014227ac4238b3f1302260c4bd8c9515d20adc293800d13622c5c27a80c304a2051411f8687157e27c205cc01b0c4600544d4812501ea27643cd8009000e02e420880ed01ba04140ea40b9824a006c311801513522a3c60c80f513b21e6c13a85410012001c00189ef0e3e1eb405c89ad07ee01dc09a826d04120adc61488df11c21cec0e183c716fe15543e881c710421fa44d8850313e109b600d862300060ccc49189b102de27ac1318be50b4a26f419a89c082df08b434687e481731e6c00d862313de1c7c09280151352306407a89d90a820024003850908e20284207825d138227244f580ed17ca0f8414889bd05120cd44568c9313e213d446c4015824a002400d862301ea27642c1859d0f3609d42a0800300e602e44e8835511a226c400a89ef02d626b409a823507e2135413688b7137a325403082b713e21c0438d87e513da1a2c07d89ea82d7105c49440158c461504039827506aa23444d8871f0f5a00541b0843907e626b447089eb04aa2dfc30886790d42325c3e840b9824a002400d862301ea27642c1859d0a821e6c00180b9082203b408189eb0bda03744d68913046e0a2423c83ad029601844f8881d104220f42e689ec81bb006c311810313d6000c33e81d90c521f8443189ed0e2a27c43d988be81731e6c039801b0c4603d44ec82750a82000c4f7871f0f5a02e44d683f7026a037410482b71852029c05288df11c226f44d883c716fe01843e887e913e1037600d8623017226b409a879b13de0fdc3d6871f00e603d44ec82750a82000c1a58359067e26f44f689c10ea629940b289f113e6208c3e8898113060aec0e181070aa902e63cd801b0c4627bc38f8073024a002407a89d90b06167413a8541000e103c076816f017227241f08209014e02944de89b108f22be205cc01b0c4602e424c816b1382124426283c901ba27cc147876709fd05be207801b0c46000c1a58359137a27b423c875300ba2be453289eb136227c42f682310a2d0496004801b0c4603d44ec85830b3a1e6c13a8541000e000c4ea872100f604944d4816f13a20ddc4f784bb0b92294c45b88df089226b409a83f1098e135415b89b104720ccc2a789ea8893105c0428443056e0ac41ec828f0d7e2722221c357067a0d244f689c10f0e26f21bbc7210036188c00187ad0b360fcc2e48981110a1f4425189eb108a27c453489ec82df006c3118125135203d44ec8009000e05bc20880ed05420754489886d05121f7c3ab868085431e6c00d862313aa01ec39080090b06167413a8541000e142419c825d138227ac2f28877123e283c553896f014612f44f6873712161bda0b7c01b0c4604944d4879b13aa01ec390800901ea27642c1859d04ea1504003800313de1eb42cd891f0b92294c218898111be1cec0b789ad07ee04d43e883c110421a1c3f487f913e105be2848471138227241f08291056504963cd801b0c46275403d87210012152407a89d90b06167413a8541000617a4300891f0b9203dc009813501da26b41e7840f125a0d544e840f7803615043118003154e028c05380a5137a26c403089f10f6610c41e0873b0e7a1a2c4f686af13d503d63cd8275003615043118009000e161c3cc854b01ee110c4d480eb01ea155c0bf8c19151e2c0c39586770fb219f44f689eb01da26b439f8689033a17dc03b844913a2028c059812104ae26c207ac01b0c46110c4d4879b04ea1504004800713aa1c8403d816f13a204942ca83cf07e20f6407689ad139202140b583c901ea0a3c4d882b1016618f2092c01b0c4605bc4e8879b13aa01ec00480070f32110c4d480eb04ea1504001833306ae0cf41a487bf138226f40da82a1135a04d41f8837713d604944d880b304560c921bbc3f100f617c411c85530c010a863cd807b0012001c3cc801b0c46110c4d480eb01ee09d42a08003082e021448d80ed024627ac05185f1003e142c300416f8f36006c31189d500f61c8422189a901ee161c2a0841101da0a840b78377087a26f44f887b3091d0a8607b841101da006c31189d5088626a43cd8009000e0a84489828908f20eb40a58257116a1a42150c07b0f3203ac13a8541010a097428c82a10ba6178c383862f01461122221c0f70012161c2a587990f3609d400d85410c46001c00180a900e6110c4e8835509a227542b489ad026a08d41f883248ad3155c00d86230006105c33e857503b202642bb89eb1042178c19044d18f36006c311844313a20d5403980a904ea150400184350b2a247c1e780ed154d110e3cd8073015203dc13a801b0a82188c001841101da007c15d83a30a1610d44ea810313d6)) (q (ReplayFast.packedGroup 6 0x6c31181fd135a049444a801500be26a412089ef0f5a02344ec858313ba15040048007000609fc0628373041e27b442286ed130225ec2e48b35011e10c44fe800f068a12ec4e089d518321912047c73b0e7a023c4f8420f818a06d449541fd824a225400a801b0c46017c4d4824113de1eb404689d90a82002400380030826326c4e483dd029626f413d81fd041e27b442287410ddd083e120801b0c46160c4ee8009000e000c0da851d070226c40588459041227ac534865d13e208644da4209908e0bba0fec01b0c4600540048007011a276402f89a90482104c0a589bd024a22544f787ad002604ec096c12d13620d4428e89ec829709fc062837303fa0eac3b4846d00ae0b845eb85a3060d049600a801b0c46017c4d4824113de02344ec8009000e10341be81250e2a1c7438b82d313aa27b407985ab0af6097434141258036188c0048015011a276402f89a9081a08244d8813b031a26f413d89ef0f5a15040018125029508261be8241000e130c12b89230a29052e31189b102960eb423e89f10e921a6419541258036188c00a818d137a017c4d4837d13de1eb404689d90a8200240038003113e21e412e855b11b626c41c889eb02761eec34689ed078e13c202fc01b0c4627bc3d6808d13b2160c4ee85410012001c001801500be225409289ad026a01c411a83f5031622dc45988bb179a292c2e489110f1e0cc44de89d504fe0e4c10183fb1392082438a87050e2e0d7455389ed1382028c3a9834309362bd4527420996fe0fd400d86230b06277400186ed0d36128c4f681cb93d629a44f8412580361eb4311808d13b2160c4ee85410012001c001801508260bec64d89c907ba04944de827b014e0d3c0e386ff0e3a1c5c4ea89ed039608244f88a690e9e27ac42385ed047608f4133868708e50826311883b08b61ba429c826713d61a641098679093a26c20e5c27b00361eb4311812b027618c41d689b1087e122417989f111da20ec10741c7869e029c13d801b0f5a188c2c189dd0a82000c2dc89f1038e27ac53489ed0bde211446641c7908e17b459f85c71305063e00a8413014e0d3c096827b0036188c04689d90b0627742a088d1074a26c43a48af9091227c2096c27b00361504311812b02760eb44d8843f091211d43a489f0824b188c09687150e2e24244f6405f8036188c4f787ad011a27642c189dd0a8200240038003002a10340c689bd04f6029c09289ad026a01c400f850b06622754093871700be27b2093c01b0c4600540c689bd04f615040538003086e1a1c1d288dd0e761d244f68a3d13e1049600d8623002a06344de80a704f602344ec858313ba15040048007000621e44d8813b024a236c4ea871d0181049600d8623136204ec3d6808d13b2160c4ee8541000627ac2f682310952145c410818f13e103062f480750395023600d85410c4600240038003002a161c3cc854b011a22540e389ad026a03044f78415072626f413d812513521a4c4f6892713aa1c6403c85f3062218e2092c071015208d419282bb07b622dc067c9c903060a7c5f540c18036188c0e389ad026a023444a80090b0e152c3cc8541000e000c00a87ad024a033c4d4824101d6049c06089bd04f61d2c247843100f225ec4ea86ed02fe1eec3df40c184fe0dcc060412787ea006c31185e3183218344ea89eb00f212aa060c6230246049c05180c1042626c40a5845d0762121c4f840cf87ea006c09a80090f32188c003800300e202a411a87e50b160b042b289d506b6033a0e3c08d112a00242c3854b0f32006c2a08623000e000c00a81c713de034c4ea820913521a4c4f685f30e320a244de827b016a0d44148873f0db218bc18742898e7e104c311827f075e0eac0958145087e121c4d889f10d2e20fc3d985388413006c3118015038e27bc06989d50826023444a8009000e000c05480750bea08244de874b069e0a244f68ad905232084424819713d50a2631180030e5a295c10a89eb10420c82104c62304fe22f41d589ed090e1cfc1ad88f715b1071e00d86230012001c00a8c9b1392023444a85870a961e642a080030f5a0f7409281c7137a09ec3a5843112f62cfc3e687d113d61ef442281d593e631ec3df41c78f5a104c311827f075e0eac0958145087e121c4d889f10d2e1d1c41d8538825b0f74311827f03fa0eac4e0848708da0d0c24d89f1139a20ec223408d8012161c2a58799003615043118007000600540c689bd016a1d2c04689ad026a04b44f781c713521a4c1b289ed0eb627ac2fb843d0d120c144f887b30781071e00d8623002a00242c3854b031a26f404689ad025a27bc09a840d0f32150400380710c72142c0e389d503721cc41018557146a27ac0de85e3046e22844f641c7800617d42b587190e2a07043df412d803604d43a5827b00121e642a08623000e000c3d68125079a123c1e380710d1226a41b289ea824b006c311871d0e2e2754067c3670f7d023600d8623002a06344de80090f32161c003800305f621e406789b1135204ec34b808d0f5a1ecc4f789f10672218c0c7408d8e9602d413d85870a82188c00483c1086e0c1417f80750bc61c544ea8557011903d634688970a4d03b63a0833b0c8d03760968832817322943c740158012000c00d80070f36188c2a0827501ea276409280151352306454780b913a2) (ReplayFast.packedGroup 6 0xb4400a889505be0bcc008800b001a018c00485810c3a16742c380030036152c3ce8557052206f44d48071135a034c2ba89ef13d61ec434485f907820c1417dc73f0f7d0b7e03c807505e6160430e859d135a0b7c30e8075001e004400585810b3a006c3dc87bf13521cfc2f9871906ca0f2c1dd868913d50bce3cd807300ee01ec031861d135a00242c0861d0b3a27544d485570c1219f41964015802a0b4630e80131389005600a889505a20c1c1bf85810c3a167417d89a90146090407581b502450b4616882f3060f02a417dc61d003604fc29e800304fa1ee421b86870d121a5434b89eb13e226c4438815885e7161c004854b0b0218742ce89d513520cb4395817e85a30b44001801b027e023e05485330f3609f404742d18b0218742ce82d1135a0b7e3a289a885a3006c001812d827e18743cd89a904fa1ee439083eb036a0b442c6812c802b1874009801513890a46101855700120d94304892718320a44341401585be00242c0861d0b3a161c13e8003003622543df854b027e1ee439f82d10e2a1c5c38c89ef13aa05c4069817f13d626b400a89a885a314fc16842ef8e7e1c6421642df8c3a004c001801b138a0b4e09f853d0c3a09f43dc87bf13721cfc38d82d185fe0e942cc83c0859b17cc39f871903e6027a160c08b04be074e07581b503a50aee22b87ec852303ac2de42898f5623ca0f3c0a303cd09fe39f827d0b9508161f68204823b0f9408e409d813a107c165427b907e332a133c45304cd09d6138820e84330b443b882d2841f0d5c46941fd80ee0fdc15b41eb81d6304419741e186ae17cc16e41cb8e960d2422c8af28383217c3ae41bb84f60d2446741a390ce1d720ccc35b0ac904ee38f85e70275063e4238b0516fe2834442413587ee04d40c786d50db62c5a0c7c3f700ee04d448b87e511761b4c5f0414b80f6221a09dc7ad0ad6157416e891f0ef210c2096c2750a8204d4333813b123e172455388b701460b7426a8333025904ee3338600825b084c02641258f5a223a084c34d119903a6420881c813f199c42d408f834610d2046c13507e2198c48c405f826a01cc13a85410bd216dc33380c10b920b7445b810709a900562a081350152007c33185f90d120ee438384368027002400a80030036001c3118541011a27642c189dd00be105404789a90482052c4de8109112a004c38a82151042027c4d680e9026a27b41a8871913aa06e44f585eb047220744f8884b119627ca04fc0130036188c04789a900be02344ec85410012001c00a80d313aa1c644f6851d024a04ec4d840138212225400d8623002a0024003808d13b2023c4d4805f082a09040a589bd04f6160c4ee85410006004c4d6813501d227b41a88741013e27ac0dc861913aa01e40a285e7059a028c3b286451381027e3a083510a8217ac4248785013e2332074c241082a160c3968a57070208543f082d310a61a0414e8775072a1f02009c109112a006c31180150012001c04689d9011e26a402f84150482052c4de827b0b0627742a0800301a62754009812513da0d443a085e7031e04b400580b1059a26c43af876515f2270423782df01d104b600d8623025a0bcc22c89b0831f179c47588ed14a62c142e08198825b006c3118af9087e122423a87b313e1049600d862301a6275412084150b062774001872d14ae0e040f5821513d603cc410885f0bca084c40e89f08027042444a801b0c4600540048007011a276404789a900be1054120814b137a004c09d86370259042600d8623011e26a402f808d13b200540048109024a27b40c789d50e32006c3118109135a002400a808d13b2017c04789a9031e275403c8007082a09040a589bd024a27b43a0813504f6160c4ee85410006051425d80b1123e26c4218847b11721ecc43189f0831f0df420a80070372146a0a2c079034612ea092c72d0381042600a801b0c46023c4d4837d0482017c20a808d13b20024003854304ba03cc5c382d30ed201543e981a107520422047c05f0036188c04689d90b0627742a08003002a023c4de827b014e049444a834f017226b4069814513aa1c542f4871900ea08544f6882110d6217c4f589f104761a2c0dd40b9814e04d40388235074602e20a2c125112a006c311808f137a029c13d805f011a27642c189dd0a82000c00a80d313aa01d40608637031d049600d8623011e26f4053805f011a27642c189dd002a049438a821510da21bc43189ed13d627c42f783530e32229c4ea812781a626b2092c01b0c46023c4de80a704f6005402f8415011a27642c189dd0a82000c09289ad026a01c4060812713aa1ecc0dc89f110c60202092c01b0c46023c4de80a704f6017c04689d90b0627742a08003002a21e406989b113aa04ec060408f802a017c20a801b0a82188c0048007000609fc0c688bd07260ebc44a89ed01a605141ad89d513621c6411781e080bf006c311808d13b2160c4ee8009000e00544f7805f135209040928895011e1c7438b89d513da16ac02c89eb0d06211c209851d029626c449289bc811f049444a801b0c46017c4d489ef011a27642c189dd0a82000c00a81fd135a04d404789bd0c4e27b410789b1045602c422c845d0412072a107c3810036188c4f789ad07ea04d42c189dd0012001c001854f095a27ac3418213108e016423389d4811f))))) (q (q (q (ReplayFast.packedGroup 6 0xe34004801b0c461ec409f814f05520eac4de416390ba058a0d0c38d0012006c31189ef000e1ddc0a889b104ee26b4130808b0832236c0d0873300b616ba13bc01b027e000c1f7827d0a8222420fec1a5071a002400d862313de1ec400380030eee30441318be5137a09dc0fe86a10a9e030c199837d0f360fb439282b711b223845518b7f05a61f4421f8821040e2ef43fe814f0cf21d6415141fd871a002400d8623000e06941318c1117ca26f413b89ef0b0616740a889b1016207f44d680a106f627543cd85e70a6e1c8c1f6834d125907f6004801b0c46001c0d2826318222f944de845f13de1ec4167879b04e21c941a681fd193e0b4a167c009071a001c1318c1117ca0a341be808706c203cc05182cf0e2a0d9e00d813f0c4609f42a083a504131d044de41a58036188c4f785830b3a27ac42181a5112a0fa400b89b10412210c00d85830b3a17ac3d883a904fa1c5c44c420987d20d441d4401780361ec409f800301ea115400b8208834b006c3118367135a27bc4f58843000606944d483910f360d641c943918012006c31185830b3a27bc1c889b1000e326c1d683d713910eb600d862313de1ec409f83a907571c5c2a088dc8753006c3d88623000626f413e854102de0e8e03089f08723210c2f5801b0f62000c2a088c2834b002400d862306ce26b44f589ef0b061674003808504ba06941c8867f13aa150c29b8723148e17244c082d10f350e460618843000618544918b57074506961c680090036188c1b389ad04ba27ac4f787b1027e001c0a889b1072219fc4ea81a50a6e1c8c1e7888c8723002400d862306ce26b412e89ef13d6210c00380030eee18541bd873507220e8e199839386421e6a1bdc25d06fa10643a143678036188c2c1859d13d617ac4f7817707de1a0c1b389b1072626a41bd88950e2e13f21c9c2370e2e18ca1bdc6230012160c2ce85eb13de001c3bb80c304ae0dec4ea86150112043c5ab873486f7210c2ae43678c82284415f427b8e7a09ea1b2c5eb06c9013630c825f018a0dcc02641398272220a1b2c84317ea223a1b0c08716b50d7604386190186314a059c0b30de90d0e39e87b507990cc63368466865f1ecc445419f87ea067a084c71b0211020e04185b681ab0a4c06a432d87ea23e20a0c1310a2501fe03f814086571c6c21d432787ea1e52190c71f09c90c463d486e8860f089434243058cc2145a127c379049d07161f381c4857720ec15d42f38cde1aca00cc37b0031049638b812481db1c6407642ef8a6a166a16fc83d0d1d0b4e1f6890485a31c9448042cd8c061a9a162c6610d8d0b062fb88ee857f198c27c42a78e2e235a148c617096109fe30783b684cb18844784203817a21fa0fac72f0c9107ae33d82a683a718544004199800a1fca0bdc4c109720b8209dc665027505be38b816e813f199c0bd809e82ff096c132416f8e7a0b1458e412d8cc605ba07ec71b18d502d612e841d034902ce42a86cc802b002400a8006815321343b7408f8e7e1c6c21684ea803f198c34482390fc90056168808f0152022c00f80150012160430e859d0b0e02cc00d854b0f3a14f409f85570aea06f406989eb0f7e27bc2fc868904761532059c0a902ee007c04780150012160430e859d0b0e26a42a5879d124e15d44f789eb07d204b2054c01f011e005400485810c3a16742c38003003626b42a5879d027e0f9c2ab8203037a1efc05989a9015208d403885fb033102ce2c0861d011e007c3ce82030b0e00242a5859d0aae06f43df8015135a006c29e8003124e05fc4f787150f621bb413f897a803f02cc047861d003626a405485f500ea03f44d6813f000614cc30e827d0f722a9c00f8437123e02d4344870d13d60e144f740fd8c3a02cc4d48075002a006c09f83e704fa07d2059c0fd011e005430e89ad193609f405983d1139102ce00a85810c3a167400d80fd135a023c04380b313d60b040f5837302671efc4de871901d7114c22540b38166002c00a861d0036000c07e89ad011e021c29985f10d1204fc30e87b907820f1c18288fd05f61d2c3b781b5070226f415f89b08167160430e859d003604fc00180fd135a023c04380eb0a6602cc4f58c110582097c09080a3003e02d63df87b905dd02ce2998689027e18743dc8437016602d44d88815137903f600a801b000601e41f38133011e021c2c0859d01d614cc13e87b9059a1efc0da838103a6048c10980a30649023e047879b01fa0a4413880150b0218742ce89a9135a006c05480730f3a14f409f83a30aea229422789ea852300541f28271026601dc0fac0150c3a26a4001801b015208d419340fd811e187407e81f513d626b4050879c83eb1e6c07e808f04e200242c0861d0b3a161c001801b13d6152c3ce8c110aae05fc0448b030e2a19dc4f787350f6214f42c0859d01d60054234816a81fb023c3cd801507ca03f4096c0150012160430e859d0b0e26b4001801b010a152c3ce853d027e1a242ab817f0c121c5433e89ef0f6221ea07ec79b002a0f9403b8015047204cc001801b0a7a1a243dc87e4811f18743cd807b0006006c09f80fd011e26a207ec0150f36006c1f285810c3a167407e89ad010a04b44f581eb06661652096c01b00061a2409f807b04e214cc3dc844503e903f63cd800300360a4407e807b02590a4603d82d2802b) (q (ReplayFast.packedGroup 6 0x22344c089b105fe1d041d440fd871a006c2c180090c461674003800d001e00440a7800313de26b43d7871707de05bc4f880fd112a220437683a912f61e0c4d840fd8c4600043f981a1136222344f5836110d21a7c2d887f8819f0d441334057883a097437840518c2a1cc420d85af06fa015c0288bd70519030664d879a809f10fc404401d8e3620fc46a4007802a006c31189d90036188c00185830b3a052c00e8895009e1e6c138835707ca03044ea8007135a19f406789b1022a27ac12a861118ce27c42a080fc822b09c400d86230b06167409f80030bd621240ed8061137a1ee43a0878a819f0f9400d862308aa033c4f580a1135217bc052822f0239033e2f58849046613ea003c3e504e2002400d8623027e001c0018087136206744f58611016626a411a818b116e325419540c18bce14dc39382dc8167096406186a10b06022433b823f01663072043c3e508aa08ac3dc8808809f007444a814b0012006c31185830b3a001c3bb804f1936034c4e489d507a2179c29b808713520d6c099827d0e3209ec09c80b593e2027603089b0810f002400d86230b0616742f38007193627241e8841f0116021c128809d13d619ec350835c813b002400d8623000e1ddc04e8227136a039c1638132813b212400d85370c46160c2ce85e7027e000c3bb8133103a0e8a043c38d0036188c00381511362021c4f5867b0f89021e42482330d1a2042027c01d112a006c31185830b3a04fc00189ad07ce013c4d485ef06b608d425a8915031626f44d88bcd00c224442cf89f0809f0e34004801b0c46000c003813f003a22544d683e7009e27ac0a7814b0b061ddc0438c11013a26c435082590186153c1ae823f157e0dcc0fe409d8012006c3118003000e04fc00e889507ce013c4f5814b0b06167422a84c704562f34488809d13aa179c29b809e813b06e439886770812043c3ed89c9049a20845bc89b4809f188c2c1859d0bd6212411c88ab033e062c4d888b71176172452886570c4a1fbc31685bf0d6e26a42b189b5010e030c4ea8615047d00760a580090036188c2c1859d000e000c04e89a9003a0f3c027879b06b20fac1e989ad13920ce424c804b098a27ac4da8307106227ca027c01d0012006c31185830b3a02744d485ef029604fc0038003009e26b419c80d313d6275429b80c110c6081c0b689b1090208c444d89bc809f0f3c1c68009003604fc31183d5139205f414f8655136a054c027821d030616bc45b87150e6217244ea85370975007600d8623013a26a40a5813f00061ddc00e879b04e202d419c841d13d6076c431812e816b0d64138838d0012006c31185830b3a17bc09f8003029e26b448a89b1040e076c4f586a104b60aa44de80a70241007600d86230b06167404e89a90bde052c00e89b1016a0ce406989eb13aa081c060c01b0a6e04fc311800313e209f438c832e816b0e34004801b0c46160c2ce801d1362106c09f8003029e02d443781710d42096c3ee89d505521c5429b89bd1182247c25d40b58c4626b420d800313d6020411b882110c6215c0c588bb14a228bc1af868b13e9007600d813f0c46000c052801d0672034c4f589d5046214dc17e88a3123e045200ec0a50836188c00189ad034a08a4437817103161f744ea88b70e2a14dc00e80c0813b052c004801b0c4604fc003809d0f3602d41e783eb135a097437882a0816b00240a5809d0f3609c41c6801b0c4604fc00180cf067227ac05a815103b6081e43186a502b102d620e8009000e02d433e82a0819f00240a5809d0f3609c41c6801b0c4604fc0018777029e26b406789b101861c4c0ed89eb10de304435085db177a07f63ac86770545076e31189f10e36150419740cf8012001c0a5809d0f36006c31180cf13d630441318be5137a02c4090c01b0e361ee41b340cf8012001c2c1814b013a1e6c00d86230b3a04fc00185eb0d1a0afc11688b7116622ec2e48a1914a21b7c2df86b70efa26d44ea80e704961854044812117ca028c31d89bc813b0e34004801b0c46160c2ce813f000e000c20d81c713d601540a789ad0102076c0d0882107aa26c4346822d145e25545e680ce80ab001c043841b06fa150c12e8b8701e6015404e82190ec60a343e9815108fe22e20edc0090836071c00d86230b061674003814f034a06844d841c7800e021c1be8c1104c62f9407981da834b188c4d6800313d60204410819e8343021c1be80c304ae2d5c5c385a101ce2aaa0cfc68d057e08b4449414b8036188c2c1859d000627bc3d8814b112a21141f481a10f36067c4d4835b034a26c41d48717038d069622a822f057220d20d0c3e9108a1c943298274833f002400d862313de052c44a83e9034a001c3bb8087033e0134050813313a9067e608838d0012006c09f8623000e053c4d681a11362153c0618207066608fc21f89b5043e067a0d0c3e900361ec409f800308aa08ac13e88088297069400d862313de1ec42c1859d00061ddc0fe89a90bde068439a879b04e20fb43928359056e237c47081c314a62dfc0a587d113aa2084308827704c219e430385a70df909de00d8623135a09dc26e89b08343002400d862303fa26a40d289ef0b06167409f80070006068412d82770832326c46d89d50a6e1c8c25d891f0b9223044c089bd08fe0dc429588210d82272213bc25b0d42) (ReplayFast.packedGroup 6 0x272200bc61d000e000c4f787bf009a1e6c0288895002e27ac5348053135201cc1aa8393107627c2029c0070c3a1efc00d87b1027e000c2c1859d001600043f980a104be13644ea89bd0a6e1ca403d826b01fe12ea00bc051112a001c30e87bf00361ec409f80030b06167400580010fe6005c02a89b11352094426c89bd04d6063c47f405184e2001c30e87bf00361ec409f80030b0600242ce800b00a227ac18e805d0a92275429b872900f612ec48f8a53154624dc55388df074e1a1c05182b705ce16cc3a989bc80a309c4003861d0f7e006c3d8813f000601444d480730a821c7c27989f10e9e219c3fc85030d0e26c4052843680a3001c30e87bf027e002c00087f3010a186c12e8383098614645f784bd1362039c4de80a30d1a117c4da82d30436231447e404d800e18743df801b13de1ec409f8003009a225402889d504fa1c7402989eb14d227c422b87930945014e30e858300021fcc00387bf0b3a002c00b8055136214744d440518c3a00043f9800b1936272400387bf00361ec409f80030e5e01444d4805513d629a433c80530a5a27c413e883b08ae0e9c47e88ff078e2dfc34c87cb13621ef412a84b710b227ca02ac0070c3a1efc00d87b1027e000c2c1859d108e005c2f6823b136209f42a080e9047a27c4343874f00c21ffc4de843f069e07fa028c0070c3a1efc2c1859d001600043f9851d0b5626c44f58017908e005a026c61d0002160c3f9800b000e1efc00d89ef027e00242ce838d083201342a489d500a227ac0e389a900ea17a413e870d0e3a247c2e480f680a3187400d80090b0600043f9838d0016001c3df804d13aa14dc20c837f011604fc4f780030b3a1b3c33f85e50a86069c4d4805b02ce01d456382cb136a1c5414680db0d6e089427984af0169013620c837f0116160c15e872f0a522f8c14687530351003e11d884108ae07fa006c34f014e2b8a005c583000e0e34004800300361efc2ce814f0c4604fc3dc827d0a8226b400589b905160fac00689d50a921c8402f8083028a26a448f80a30c36138a006c3eb00ee006c2a0827d0f7204fc31180070f7e000c00689ef01f627ac09689b1001e26a411b83250fca029c3458011874626f2007c01b0c4601dc1f585410f7204fc00387bf01f627ac09689b1057a09f42c1859d000600043f980890022030c11f88950c9a26d4046823913821adc25088b110121f940728ab5087e1a1c0f881ad03c900361f580770036150413e813f0c46001c3df80030e3e00344d48327112227444d883010afe26f2006c71f000e1efc15e83eb00ee006c2a0827d0f7204fc311800300021fcc044800d13d629a44f8800f112a05ac19683330a9e26c2007c089057a0fac00d87b90c46000c261826d039226c2006c0770c4600043f9812d026a26c427e84c313a1002e00d8623135a150413e87b9027e160c004859d000e1efc00180010fe6002c4ea854900f200344f7804d0e5a22541f3800f14d221f44f889bd08ae037405c8809136226a410984ac801f006c31189d513d6073c11c88210661003603c801b0a8209f409f86230b06167400387bf00060fbc177871d123e17240a288b701ee028c0c589a904260db2005c01b0c4626b42a0827d027e160c004859d000e1efc00180010fe60e3415e800b009a03ec007889513d626a41f38235103e17b40388891137a03a405a400b8036188c4d6854104fa1ee409f838d0012053c2c1859d000e1efc00180010fe627bc1f7800b135201c444889b100a229a435089f100aa26f406685db112a08d40064055814e11843c840518036188c4d689ef07de1ee4001868313d60e2c11b85ed0b4e16a44048305087e1ffc4f8404d883621b452b808080231cac105400f81121cac2c1838100b20e543d2879f0fae214c10c829d0ee9003622b8808801716ac3418058800f005407e80f3000e006c311800b135201c403a8073135a2754069879a8017006c3dc86230b06167400180010fe603cc003800d001e004400589ad009a1e6c38d807b13aa028402b89eb112a076c42483e501d603d404e89bc809b006c3dc86230b0600242ce800300021fcc003800d001e00443bb838d1936034c02a89c913aa22541e88719026601344f58849065e03d405a400b80361ee431185830012167400180010fe603cc003800d001e002c0088063071a01dc03c879b13aa1cc430a8051112a033c4f581b90cee02cc204831f1362272412681c502ae26d2067c3e700361ee431180030bd608e442480e901ea27c44d88061137a1d0406741098cc6212410040f3802a03f40798007001e00042c187f30036167431187b913de26a438b807100ea01cc4d689d50f36326c4e483d7022a27ac46d889506b6211407581090239045638b801b0f72188c003800d001e004408a4109845e11540ff40f3802a03f40798007001a00442c1801b0f36167431187b900ee1c6c03d89ef135a27541f680a113d6210c2f5888d021204761d489b081e7005407980fd8036188c4ec40f3800e003400880630eee0e3400480010b061fcc07e800300361ccc2ce86230f7227544f780790e3226b464d89c907ae03cc44a884501d604cc1d4804d136203d44f540f386fa097420c80f3043103f600087f3000e003400780110036188c07e87b913de326c05085c3139227ac1eb8115824a))) (q (q (ReplayFast.packedGroup 6 0x6c31189ef0f5a26840cc800313721c7c13980cf13e21a2c41c82891302260c64a81c314520ccc06d89a9183203644de80dd8e9211843fa40db800209cc00d86231342066452c8a290006019c19f82b300e6270414789c909820f1420182b5135903660cc8623000602f42598651042626b40358796819f000400d8623137209cc4f7871f0f5a26840cc80cd130225ec64a8aa314520ccc046803310ce1efc39a834d06820d644de89c11352025460c80bd0246075c085408d8c460232066c00104e61c7c00d87ad0c4626840cc8003024a05843df8821105a27cc0b289c1022e26f419a8a2911b22a8c019808d887e120c1d3813d136100ce3fe87fb0b5a1cec07e853b0861003e000801b0c4627bc4f589a10332000c50e8ae7011a225400789b90e3e00cc4e282d104e605841f687bf14522084416883913e627c40b289c1066a031608b89bc8067000438f8ae700361eb431189a1006603141e7817908fa11e44f889bd0e9209bc1e540c595ce00cc38f801b0f5a188c00181250fa21efc41c89f114ca1cec3a883cb04de26f2019c71f00361eb431180030a7603f401981250fa21efc41c8a7313e100ce000801b0c4614ec07e858313ba1c2431687ad1342000c1e783f707c205e44d689c9087e11f423d804b13e226c44da88390fea086c35b820c801f0004573801b0f5a188c4d0809b001e1efc4218125079e00cc4d683ef07c627144e48283194a05e40c682e3115a04ac21f8465137a27044f889cd0e920cec34587f505b20c444c7871105d500ce000801b15ce04941e788430e2e1eb431189a1000622744e286c11392012c4da803301fa160c4ee85eb01521adc05c86dd018a255c38484d28173000400d862313421a3434580b913610316000801b0c46000c01980fd0b0627742f589a1077e1b7409e839715d226c41a180b9919227c2019c6890a761cfc1df83970795003e04d8623000607d4397837f057a03f42c281010d1214ec4e283bf026e26b43358033050206f42eb800e811b0004573801b0c4627bc3d689eb1342000c42388850f36023444e89c507d20b143f381250e061efc0fa80fd0d120efc09e89b1017227c422b87f513222ba433a89a9018709441cc40b98002006c31189a10f5a000c442879b113a27141f481250f7e02e44de80c1891602d205cc0010036188c4d087ad000622143cd889d138a0fa409287bf03ea161407e82bd0136114c05c8033037a176402689a9069e036205cc0010036188c4d087ad000622143cd889d138a0fa409287bf058a1c5405c836905aa190c20389f30f8e272205cc0010036188c4d0889d138a114c1f480051382077419b838101b226a205ac37505021d44362408d8002006c31189a113de1eb400189eb15ce22143cd809b179a06644d6868307ea014c11c8125167e26c43df87150e0607d415e838b0afa03f42c280330062175c34483bf026e27141d783fb076227242428489011a1d743c689a88167000400d86231342000c3d687d10dda0fcc1f489ad0f3602c644e89c4815f00043bb85b506161dcc31189a10332038c2c080fd0006179c29a87190aa200fc48e8a0f077a25bc35680ed137a02bc4f580b3112a08440588821102e27ca059c0cb0616188c1b1824713521cec1a3877e81630d140f440af80021ab431189a103321ad407089f3015e26d2054c7650ec227044f9829b18f9029e3328b16814b0de4599409d8f52208c3e840918c06198c11b878112ea070c5748b4b008218c4373408d82b601941f18188804300b401085788083019402081828117094c0d540898cc61e5a042c5ed0c4a01ee519890680f3211c330823b0bda0d6c092871713060d9457488a880ef08ec1f3866300ca144203ac82915c101ce14a890e80e3198c3dc8279026e080401d880880bf171436e405b8cc6195a02cc65f043617942c940578c1e09fc1b780bd0f3e07043d1403d807a0aca024c06b002500f6024803d0acd015638e8535007d014e1fa814080a31c5c41587d0809b02441288cc4802f197c2f28ccc802b1c6c13981370741004e38d87d109d22604385839c801f1e8c0d1879e8003004c000400d8f4e2092000c0010036188c4e2400b8f662eda000c015000203f2004c5ff0955001e30782e8800300042c187f30012001c1c6800b0c3a167400b800300361efc09f805105161e6c138800d07a60f941e789c9112a1afc1c7886d051e07643ee89d50e2a14dc03d84bb123e294c55388df01460ac412789bd069602c44d484c313610036028879b04e2187400d813f000e1efc00180170016013444a85410f7200344f58a6903d627c44d886990151003630e801b0f72150402688950b0601443cd8271027e001c3df80170b3a002c02989a900e60d5411d800d001e04e405a89bc80a7006c2a080030b06167400087f3010a186c02989d500f617940dd88cf137a0cf40628cc11381014e00d80030cfa1cac02987db021e14b4410825101ea26c2029c67d0c3d014630e801b027e001c3df8003002e160c2ce800b01a61cb420f838513aa1f744f5853710a6217c2f287b913e627c434588970d61013630e801b027e001c3df8003002e160c004859d0016107443685cd0fba15244ea87150e5a14dc3cd827100f612ec48f85c9054203dc4d440178c3a002c4f7801707da0f5c00087f30182) (ReplayFast.packedGroup 6 0x26b41d98019137a17f43df407d8002006c3d680030c4626840cc805f00aa17244c08885112a247c557807d07da0fdc4e280c3135901f6000801b0f5a000c31189a10332017c02a85c91302221444a806f123e2abc092855d0f7e20e400489f1135a033406189c480bf17c42f28cb88013000400d862313420664037871d0a6a1eb41fb805f1352002403f85ff112a20b406a807993e605944e0405f80020fdc00d8623134206640378535036a017c2c189dd0bca0ddc2ae8895104220e41c187a50e9e27c202fc001036a0fdc00d86231342066403787ad01fa161434485f1094e157444a882d10720e0c4f9864313e1003e000801b0c4627bc3d689eb13420664001800f114a25544c6805f138a01e403e80fd0b0a1a2429d8019135a1a0c06c8895108e0fd433a823900b626a42c680e313721c7c03580dd162e13dc4de812b13620a144a540e3812a0af4397838b070215f401685d911c9037638f84cf11090366000801b0c4600644d689a10332001400180dd01b22084416883901f227cc4f889b902ca044408b871f07ee27044da89bd052623d206ec01b0c4618aa06cc001003614ec3d686231342001400180d913e2299423e88670ea205e407c89bd079e26e4137871f0ddd0366000801b0c4600644d686890f5a268400187f505e610fc4d48179012a0dac1c1839f136a147c283865902e627ca00cc00100361a243d686231342051c00c8895081e05e41d9843f08fa26f418b89f08033000400d8623134222744dc871f0a761a243d68003108e0fcc59f8675130225ec4d480cf0c260bfc4f8858d0e9606fc4de89b1050a0062067c0010036188c4d0889d1372051c1348a450e160ec424989f080fb000400d862313d626840cc80050006160c2a281f513ba26e438f807d1352025405f82c3028e0be401a889504d20a141f9818f137a23841a48a2880fb000400d86230b0627744d0819900ce01f44d680c3112a08ec1aa89068187000400d86231342051c3d6840f017205e41d9843f08fa26f44f888390e921fd203ec0010036188c4d0819900ce17b438f8003046e1be427e86ab138222540b289f280f3000400d862300be2714007896f12aa22944f789eb1342066400187bf0e2e210c03c80fd0b0627742f580c313520b344d88149019e26b4032807d0fde1e6c1648894819f000400d86231342151444e8099137220341ac828504121e12061c0050b0615642a280951832074c2bc8683113a1cd203cc7bf10861c5c4b789550036188c344853b05f60b042fb878504260eec19980a3020e12cc4d4405f8002003c4c689550036188c4f789eb1342017c1f683e907de0f5c3cd8895135a272404d804b136a01e43df88430186160c07e82c1019e08944d440c38036188c00189dd0b0a17ac35b80b90db901e6000801b0c4626840fa80d90b09017e000800f12aa006c31189ef0f5a27ac4d081990006017c44a884700f226e4442871f04e6260464a8a2906aa0d5c1a4833d13521efc4de89c1012a306405e811f04fe084c4ee8585145e15143a9881880f3000400d862313d627bc02f8895108e003c4c689550f5a2684001809b00f203f42c286890a7619d44d48c19019e1cbc1c080c30dfe0aec4f8864313e6037410986e10d7226d4077824502461a0c016838a81bb0e0439781290fd6176401040c38c46000c58b8313027a26b406189b0819f006c29d868912de25543df82fb0e2e0b042fb87850776084c0f340798002006c31189a1013627ac4f78847001e25bc4aa87ad000a000c2c1854503ea27742ac87bf0a4e1c5c03c863f136226a44de81d305022034341405f8002003c4c6896f12aa006c31189ef0f5a27ac4d08003019e017c06e80e30b0607d44ee87bf054e17ac38b8843024a0d944f88785094a25ec2e2870b0e8227cc55186dd137a214404686870b75038e000801b0f5a188c4d08005000603f42c286890a7624dc4bd81250f7e0dfc07c80d901c6219c4d689a905e627c206ec01b0c4604ac31a8137027a26b44d880eb01fa161406c87bf05f61c5c42185f70f090366000801b0c46268404d800501b1017e000801b0c4626844f5800f131a033c04d896f12aa27bc002833301c626a407289b101ce017c06e812b026e26b407580fd0b0a03b406cc72f01f219ac433828113e203644de40ed8bf2006c3df82fb0e2e1b0c08383ba81d7000400d86231342026c3d6800303ea1b4446487bf04d205bc4f8405f8002006c31189a100061c0c384853b01fa160c0fa89dd0f7e17ac421805f0ef5039e000801b0c4627ac4d080050d0e1a2c34489f101fa120c2c1854501721ffc2ac86830b4615da06ec9550f5a0014001893712f6049406e87bf0dfe07d407e85850bf203e41dd8821020e192a072c7ad000a000c346813d059a08c43df81f501fa161429d85f901f2208411e40e38002006c31189a101361eb40cc80031832039c4d880e50d1a04f447e898301ba1c0c3828937074e22cc22f80e31379039660c809b0332188c00181c301c626f413c80e481cf02ec49040e58f5a000c346845f027a0f1c1d3870311fe2dfc06e40e38c46080c0868213049609744d889b5135a04c40aa818481bb1eb40028003024a1f443df882103ea03e42c240db80362a8c04683a7006618d443384310e821efa06cc7ad0d1620e406e40cf8002)) (q (ReplayFast.packedGroup 6 0xc01f85c9116e00e41e7804b0f36107c20489ad139201b411c86f28097000401c83cf0036188c4ea8535000626840cc89eb00be00fc52988df0b9222dc00b889500de033201cc0010036188c4ea8535000626840cc89eb00be00fc2e48957123e005c44a800f01fa1a242c2854700aa24dc09580391042195c37381bf135a08ec11389b1135226d405d82f701de00d40268269036a0bec21840398002006c31189eb001e03f434489d50a6a000c4d0819900be00fc48f8055126e04ac529854700121f7c34080390096077c1e6879b014609a440240558002006c31189a10e0e1ecc3dc81df13e227140bc8489090e26c405b89bc8097000400d862313aa14d400189a1033227ac02f803f14a6247c00780fd0d1224dc0958039079a09a413983af138900e607e801b0c461cec3a3870b0e9627c44de84410065005e000800f01fa006c31189eb13aa017c29a8009134206640018039137201bc390860100fe005c48f8a53079e1f7400c8737138a1ee413984311026011e3a580c513e100e6000801b0c4627ac00780fd0d12151c4ea805f0a6a00244d081990006106c02a803f123e294c00b81cf01021cb444e809705f627140ef87b901460f341438936802f000400d862313aa14d400189a1033227ac02f803f141e25bc2e48957123e2abc00780fd0d120024410885710da218c36e89f30f7e0bec4f8877b0f66202c16f400f8002006c31189eb13aa017c29a89a10332000c2c189dd0aa201f41e78017112a00e43cd800f123e254c04585608073000400d8623134206642c189dd0aa227ac02f85350012000c03787210c0224742e48a5312ae00644e283d307d627244d6804b017226d436480590d6e03844d886dd0ebe081c41088170071005e000807d079e006c31189eb13aa017c29a89a10332000c00b89b900de1c8430083d907ca0fc452989c9138a26b446f8147075e09a414289bd06920ac4147804700860a4c1e483c5138205a426d89b5033627ca03ec0010036188c4f589d500be14d400489a10332000c03e8895016226e403787210c02247c2e48a0f14a62abc45b895712de237c04980cd0fbe1f74340873701aa27140a383af04d20a14514834913790356000801b0c4626840cc827314520acc039835506920a3c4e489a9137a0f240c9880e819b0004004801b0c4626840cc8089135a102c20b80c393922714139807281130004004801b0c4627ac4d08199000608e40448189138a056c1ff89c88163000403e88950036188c4ea89a10332160c4ee855113d6017c29a80090006005c20f8409082a26b44e489c500da04dc11c815b0302158a00bc0010036188c2c189dd13d6275402f80091342000c00b891f0b92283c557895712de022c04981cf01021cb444e87bf138a212431f87b90a4e26f44d8806113e21a2c39e81948127006c311858313ba27ac00188210a4e26c401d87bf0c7e26f403089f10d161ecc39e82d70dce13b43fa403b8012006c31189eb000600ea045c01b0c4627ac02f800900061c5438c87dd0f7e00ee42f8853007327c435889f2802f000400d8623134206642c189dd0aa227ac02f85350012000c2b080170e2a1c640368069007200ec3ee87bf135a26a442981b5017e0e044f98093033609144da407d8002006c31189d5134206642c189dd0aa227ac02f85350012000c03f879b0836003c48f807c80ff000400d85350c4626840cc800300de1c843008a5311be00644e2827300e60acc4e4828f052610141e284c113810066000801b0c462684208817908fa11e44f889bd0f6609bc270400f8002006c31189eb13aa017c29a80091342000c20d800f02f22274652847d08f626b4040812b13e226c4410822d1039003e000800908362abc00d862313aa26840cc858313ba15444f5805f0a6a000c4e287b9001e1a0405c8937027a26c410389f1003201f62b080558e2a1c643ee886d0f7d006600d87b90c4627ac4ea805f0a6a002400185c914a6255c35889f310ae073c38a872d0f7e20f41a1873d07361fd2007c00100361ee4004841b0c4627ac02f85351342066400187e10fbe01f438a8863135a00fc4f885c90d161eda004c0010036188c4f589a10332000c4f787ad001e275433f85350e3a017c02a891f0b922604004879b003201fc09287f1167e1efc4108839112a27c43a7811714ca1fec4de89c5087e09e406d407f8002006c31189a100fe22541fa82c5016226b203fc001079e006c3d68623134201f44d683ef138a05e4652847d025613d44f8407d8002006c31189a10006227404b80b9138a24dc09e812b011626c200cc0010036188c4d081990006017c02a891f0a6a1eb407e8689126e04ac00c83cf194a27141f783e9027a26b444a89b1012e022a00cc0010036188c4d0858501fa0664001805f00aa17244c0891d165e247c38e85350f5a04943f88b3f0f7e20844168839112a27cc4f8816502e6044408b89c10922131425f89b5137a037c4e489cd0e960a5c16c81df08620b9418a40098002006c31189d5134206644f7800300be01542e4898112ae247c55787ad055601bc39c8885112a01f407e807f024a15743df8839001227c44d680cd0032271203fc0010036188c4d081990006017c02a891f0a6a1eb43448937025617244c08885112a283c4b78957155e0f3c1f683f7138a) (ReplayFast.packedGroup 6 0xe6000801b0c4627ac01b8895109200b400f83cf134206640bb806b011222dc26685f7009603f201bc001003e002400d862313420664001841d080a104420d803710da26b44e489c5137200543df402d803e003c004801b0c4600e43ea87d7005a225420d886d0a3e26e43df810f06b226a2016c001003e002401c87d70faa0f3c007801b0c4627ac4d08199000a000c01689ad00aa1e6c04d8409082a00ec0fb89c9138a03f429687b90d12010202ac0010036188c4d0800506ae0d541a4833d0f7e26a44de89c1057a025405e827f185d00b6000801f001200e43eb87d5001e006c31189a1000a034c04c89b903ee0d5c1aa833d0a8a00b43df89a9138209fc2c240398002007c1e7800f0012006c31189eb134206640018037112a00e43cd8731081210544e489c50f7200ec07e86890a76049c020c23902b604dc277403b8002006c31189a1000a07d40e687bf18320d6c4d44039806e2254199800f0012006c311835706920cf43df89bd13821cac15e87a30f4a1d4c0d840378002007c1e780090036188c4f589a10332000c20e84050822106c4d689c9138a26e4035815b0f7209cc09b818703220e84459843f0e0624dc343868b0ffa27c200fc001001e002400d862313d626840cc8003003e225408287bf00761f7c3ee81d90ae61cc42b889ad137201ac01b8333069a0d041ac89bd138226a405e811f021a0e1c4728213136206cc4da80d101e204c416d815513ba27340c186b7035e07b201bc0010036188c4d08199001e002401d87dd0e6226e40ec89ad00d61f7c2b88715003e225408287bf13d6000c01b883d106227c44f9803902e6206c0fc89dd0b0a1ab436485eb040e0e1c4d889a90d1a08b403d874c8073132c26289b513920a541ef8248806f0004007800900761f7c3ee856f0e2a15cc00f8895020a1efc00d862313d62684001803713e200e407e86890a7617dc17d830f0f0a028c4b68055126e0a1c21840398002006c31189a10332003c004803b0fba1cc44dc81d9135a01ac00f889513d6000c2c1820713ba26c40b6819f08fa0fac4e240378002006c31189a10332003c004803b0fba1cc44dc81d9135a01ac38a801f112a04143df89eb00061a2c01c89f3006e160c02589dd05ae25d40e18ae90ce21b744da86ad02e900de00180fd0b0a00dc0b98221099626d201dc009001e007c44a81050f7e006c31189eb0006208442b886313e627c434587b30e7a00ec3cd873101a626b400b804100b203f429d85f7103a0efc1098237077626a4051837d09650166000801b0c46003c00480d3135a1cc44f589a1033200142c181cd13ba30643b0809113510106000801b0c46268404d873d0f660014001833305aa040414089c5137a11841a98539135214ec60c81cd01f900ee000801b0c46002400f889510c627c442b89f31042003c08287bf13d62684002803906660d341a08359137a27044d480bd012a306447280f10b0a30bc3e981d68073000438d873d00361ecc34586231342000c01c89dd0b0603f429d85f705da1b644ba826f04e60f1c4de89c502560eca01cc5eb0d622cdc4fe401f8002003c004801b0c4627ac4d08199000a00e44dc801f008203f42c1854513ba01343df872b057a17343f08b75007619f4031809512ae26b44d48a4b0472035c1aa811a809b000400d8623134200142c1855913ba003c00489eb0332000c424871b06ae01344d481d30cfa26b411c83f100d6088c2668631053101361ab884900ce08ec37285c501090106000801f0036188c01c89b913d626840cc80030d1214ec02087bf05f6212438d83570f0a088c4b689ad155e01542188273019e2712020c001003614ec31189eb0d12007c00780091342000c39585cd10be1f8441089f10cfa1ecc3a389ad0472016c0748953026e2abc4e287f5087e05e200fc0010036188c01c89b9001e00244f589a10332000c02089ad04720fc4035804b01fa1614344853b0bee17e42c687bf1352173442f8095104227c43d9801f09ee04dc4d889c5017605e413f843f13820cf42af404b8002003c00d862313d62684002858313ba17ac2f687bf1352025416140418002178c00780090036188c4f589a1000a026433e8c2f0fc2160c39580fd0bee1efa01cc001001e002400d862313d62684002809b0e62034c3ee89ad002e00e42f181cd01fa17dc2fc87bf1352217c1c089f105aa1ecc280828308ae271201cc0010036188c007800901a626b400b89eb04721cc43ee88211342026c0cc8005000600e44e281790506329421f82d502920ccc4d8868d00b6255c4aa895314962f3450c804103a226a460c815f039a26f405b80fc80730004410800f0036188c4f589a1033200e4316853b00b603f44aa81d7179a306403b89a8807300041f3801b0f72188c4f58239104200244d08199000603a411e89f10d1a1a2442f89b101fa1efc2c1806113ba26f41a8845300e1005e000801b0c4626840958137194a2712007c0010012006c31189eb1342066400189d50a6a017c00780fd0d12005c44a80390e2a1c6439087010dfe1efc3cd81cf1042217c4f8804b0fc21a0444e89c508ae1fd429c898f132204f42988ae91362192c109823b073226a2025c623079e107c20a89ad138a01b409b82a48073000400b88950036188c4f589d500be14d400489a10332)))) (q (q (q (ReplayFast.packedGroup 6 0x22dc45988bb0b922a8c5bf82ef13aa18140fa81cd0f7e1c5434e87d113e2208434f87fd0902023401cc279137900860008011112a006c31189a1004200e4134826f04e626f466789c48073000400d86230012008453489f1002222542c18039135a015c00a89ef0e3e26840cc800300b6271444483f91362272409883a080b7000400d862313de1c7c4d08199135a01ac15583cf00120014001838d026e109c02489f3013a01664c08983192a070c24b404982c613140b28cae8043000400d8623002222542c18039135a015c00a89ef0f5a002430289a1033201ac15583cf000a15644ee80030f7e1cd40eb8021012a008c4d487c901ae0d64024831b106e26c40bf89f0802b0004004801b0c4626840cc800301f6101420887bf139200544e240578002006c31189a10332160c0088895007226b403589dd0006275429a87210976294c46f805713de101420880c280af0004001801b0c462754390858313ba26840cc8011112a00e44d6806b0a6a12ec52988df0b92260448f82ab079e00243e187ad0fa21ce4410804d04d209bc13989bd138a11e444483b103f626c4095887513e101363d687210a6a04ec51484310f7e0ccc39d8b8c8073000400d862313ba00244d08199000a0ce4201840f13de27244e2871f04e6007c4ea806f003a2954039401f8c0a026433c8c2e803b01bc177401180020f3c004801b0c4626840cc8003002226b400f89b9003a29a44f887b3009a27bc38f84a3107626044bd8c95155e00e4514826904de09cc4de89c5028e033c1d88699090a26c201cc0010012006c31189a106660d5401c404d8036188c004801d14d227c43d9801f137200444d683cf0006105c0f580fb138a26c44ea827308ae1a6409e8535109d0076000801b0c46007c4dc8011135a0f3c2c189dd001226840cc80030f7e1c6c1ab804d13e200744b78a1d15ce28a458e827313de105c4e2404d86ae1c6c2c180050c46000c34f8a45145223845bf804b13de19ec43087db0ff21cdc2d18099185d012e3d6846a803f000400d8623002226b41e7858313ba00244d08003083e22744f789c50f5a007c3df8717108a1f444c0897b166a2a8c31f89bd00960a9c4fe89f10e761c2c34f80610ffe26c421f813d074d012e00080090036188c4d0833306b600e62b689a8803f000400d87ad0c46160c4ee8009134206640fa8a6913aa27c429a871d10761fc42f488271351004600083cf0036188c2c189dd001226840cc8003003e272401c89c50f72004420489ef00861efc0fa8a6913aa27c429a871d0aa201b43c484a28087000400d86230b06277400489a10332000c38b88810dda26f44c08983166a070c0a089b100c227c4153804186660d6c4d4824104b20bc2008c0010036188c01c89c5026e1ee40bb84e7079e160c4ee89a10332000c4dc842b00d609cc01d87bf0e36083c04388d911c226c45518b0504d60074008403b84e6006c09b87b90c46160c4ee800914d203ec4f889d508ae14d43908319010500e6000801b0c46007c4e483cf0b06277400489a10332000c1ff83fb13de26e43d6871f00d600b44ea854500721efc534803713e21c4441d832d09d226c41a48291137900e64228357002500de000801b0c4626842c189dd033201ac01689d50a8a1c7c3d68009000629a44f884a3065a26044d888e305221cec4de826f05fd00b600d853506ed007e000817709ce0f3c00d86230b06277400489a10332000c1da801f138a00b44f784290f5a00dc4ea85350e3a1544036865b0ace1efc2e48a691302128c4f840378002006c31189a105061eb42c189dd0012066400280030c0a151404d81f5039a1efc38a88810dda26f44c180cb038600d40a08149136100b6000801b0c46007c4e283cf134200142c18559001206640018415137200b44ea86050cee009c0e987150a0a26a2016c0010036188c4d08199052a01ac0ad858313ba002400185350aa21c840418505123a172452989a9085e22dc46f80bf084605040c3818904de26c40958213137a1a84439401f8002006c31189a10332056c1da817709ce0f3c2c189dd00120014001838d0f7204dc2108425001e275429a855100da061c45d850b0976333438c87050bd21efc0e289a904ca26c2007c6050e620732004c0010036188c4d08199000627ac004800f003e0f3c0168037112a00e43cd80d3081210544d689c9138a08e40ad8137007603f42c181f513ba04243df403b8f721a2429d8040807300dc44a802d003e0f3c00780090036188c4f580390f7e1cac01d80fd0d12010c4d6867d0816105c3ed8c7f13922714410885f13e61ee44f8849f08ae1d1c64c807480870004025801b0c46268401d858501fa003c00480390f7e1cac01b8895005a007c1e789eb033208e40358089116e292c64a82ad00860a4c08989c113521db402b404b800200ec07e8037112a00b400f83cf001e006c31189eb134206640018063012a02644d489ad046e17e40448217116e237c5258243055900ee000800f0036188c01c87bf057a00243958037112a00b400f83cf13d626840cc858303ae27740318095013226a44d68237120e11440444039800200dc44a802d003e0f3c00780090036188c4d08199000a00e44d680990816105c4e489c5052a1ee4139867d007603f42c1804d0bc630ba01dc53b011d) (ReplayFast.packedGroup 6 0x2431189a100060ce44d6800f13aa1c8400383cf07d627140bc801908fa11ec4f889b10f661a5409883c6801f006c3118009067226b400a8102800f0004004886f06720aac00d8623134200342c280fd0ab601fc2f185f50be626a43df826307062ffc2ef85dd0b9e001c37d85910fb2057429587f70eb9003600080090036188c4d081990006160c4ee8011001e26e40108895005a00344d6806b002627bc08189d50a6a1c8404185c914a622dc46f8019138a0fac09b84968027000400d86231342066400789b9001a26b4035802d004222542c189dd0012000c3e187ad07ee00744ea8605003e1efc39a81d7012a008c4d480d70f920d64009831b106e26c44f884830d95007e000801b0c46003c4dc871f001a26b41fb89a1033201ac0168021112a00240018a6913e2007c46c897b056602741498078803f000400d8623001229a44f88021112a21c400789b90e3e00344d683f70f5a00b400889a10332000c5518aaf003e271409b844d074e0e844e6843f08c6272425c85251361007e000801b0c46002453489f1001e26e438f87ad001a26b40168021112a00444d08199000a000c4448179136210fc23c81310d3226f41d0874913921fd402488e6803b1f0c2ad8739005d0036000802d0042225400d8623001e26e4008858313ba00244d08199000a000c19c801f13de1ce44ea871f0a6a007448f802f07da27140bc847d08f227c400689bc805f007452988df0b92260448f806f0e3e1eb43e88821009900b60008021112a006c311800f137200444d0826f04e626f44e2847902f10086000801b0c46003c4dc80110b06277400489a10332001401089ad003e2754037802d005e27ba010c0010036188c00789b9001226840cc800307e201ac01087bf14d227c401a89d501f627bc38f8037094618d43888058806b000400d8623001200843df8a6913e21ecc4d08199001e26e403583f10022160c4ee80030a6a1c84016808313de247c2e4803b116e27140a081791362052424283af137a09a441240218002006c31189a10332003c4dc806b07e200442c189dd0012000c3bb802113de00d441087df0fba19dc39b40358002006c311800f13720d5c38d89a1033201ac1f8858313ba000c01a89d50a6a179c56b870b05b900d6000801b0c46000c2c189dd001e26e41f889a1033201ac01089ef0e3600440028559001219dc3ef81d310aa26a44f982350ec21b8a010c3570f5a2114009400f8002002400d8623134200140108895006a271444e89ad007227540fa800f0f7e27bc3d683f5008500e60008021112a006c31189a1006a271444e89ad002232940a489b1045604ac2c189dd0332000c29a806d00721efc2f38041013e17241ed88b71392060c0548153015e23a41e440398002006c31189a1033200d44e2889d135a01b42c189dd0aa2008444a8011194a05244d8822b0012295c53489ef13e21c7441d850c806b008444a80110012006c31187b900b6275429a8035136204f401c87bf14ae29a44f789f107d21c7441d8699014d00e6000801b027a14d43dc86230b0627744d0819900061c64020891f0b92015c49b898113e21a1c02f87f90e761d5401c843080bf002400d86231042218405989ee806b000400d862300b6275429a87b90b06277400489a10332000c01a89f114d201843df89bd0e32010413c874103e5016e000801b0f72008444a85830012188c4d0800503ea003c00f87bf13de26b41f48042806b0004008801b0c46160c4ee8009134206640018535006a01043df8a5704ca27bc4d4806905dd010638c85e7007d00d60008021112a004400d86230b06277400489a100061724507898112de00d44f78a570f7e20fc39e8719008227f201ac3e90e3a128a010c0010022006c311858313ba00244d0819900060d8c4d4802110e229a452b81f513e227bc4ea87b30e3a14d42a880690bd2158c48f8035138a015c4d8825b014a26f413c800c80af04f443a40358c46000c4448ca5136204ac43a40218002006c31189a10332160c4ee800906c626a406b80110f7e1f24010888902f222740c68ca5136210fc23e89ad137a04ac11480ab13e201941a9811b0d3207ba010c0010036188c4d0800906c626a43df87c90332160c4ee80d7000a000c4e287b9004200d44de874106a6016c4ea860502e2151400f89ef135a01941f7831b13621a8406485b30eb221a40ac40358002006c31189c50f722684004836313521f24008858313ba0664002800305020dc4065880713e21cf402d89d50a8a026c00f8035029a1a8423f80570605016e29a855100d21c640f9856280af001402f40218002006c31189c5134200241b189a90f7e1f240088583000a09a4382870b0e2209e44de83710196201c4f8802106120c0c2d685a900ae27bc41b805b00bf026c00f82cb006a053412d81e30a4210cc19182e080b7000400d862313de1ee44d0819913aa1ccc3f882d507de025c4d640578002002400d862313420664081833910de27544d6852b0a4601b400b821302f6027c1ea89c88043000400d87b90012188c4d08199000610fc23f89b1027a1a6429c8937106e247c4f7803f02062752008c0010036188c2c189dd001226840cc800500060f3c008889500421e6c20d83630832100420689ef135226b44e489c50f5a01940ad8137030e)) (q (ReplayFast.packedGroup 6 0x4c4ea897b0016001c3cd8009026e19a44f787310cee1f6c410886113e21a5422b853880330004004801b0c46000c4d08199001a03f429d891f001e1efc00989d50c0a22cc00580070f36162c2fd89a9014226b400a89c5026e0f0417f8279137a080c1318259112a26c41f38140802b000400d8623000626840cc800d01fa14ec48f800f0f7e004c4ea897b000e1e6c0048011112a19a44f784150371004e2f9803e8023000400d86231342001c3cd889d135a0a0c005800d01fa14ec0048003081a06344568179002e26f44f8843f08f61a5429c89b1077e20dc05b89ef077606e42f989d4801f00044bd891f1166001c3cd801b001a03f429d86231342161400481990006182c63d89f3001e271444e8283135a004c1d78a570052008c0a489ef1362014c44a837f16b204044d480110f75004e00183cf082a10344f78895105e1f42007c0010036188c4d0800d0b0a002463d89f312f6247c003879b01fa14ec0cc8003001e04dc09e89ad13620e1413289ef135200444ea805d112a20bc5b8400f923e002400d8623002627c4432800e80270004004801b0c46268400685850c1625ec48f800b000e1e6c07e853b0332000c34a83c30782231c17f826904f226f41ba8013007e00442c789a90482099410180bd16b226c410986bb1129004e000801b0c4626840068585001231ec4f980070f36000c4ea87bb013603ec16a89ef079e0272008c5f5007d003e000800b000e1e6c00d800d01fa14ec00486231342000c00789bd04f20f341e386870d2e16643fe89b1087e0994241847513520d3c44a400f8002002400d8623134200342c2860b000e1e6c07e853b0332000c3a883750f4217442ef87bb05ea00fc2fa89a880170004003879b0036003407e853b0c4626842c280090332000c39d85970b1a1d1c17d86ff0e0e1d2c4f88865137a1fec243848b06ea27144d885d1027a1eec49b891f007d001e00d800d01fa14ec311800713de1eb438f800b00222254007843100260bea007c0010022225400d8623000e27bc00789ad07ee26840cc806b00161c7c00188b311b229641598187051e0a4c14a8137138227244e284c107f20f12009c00910e2003407e801b0c461d1c02340118036188c00389ef001e26b41fb800b0e3e1eb400680fd0012000c00989f10032219400a801113a90066000801b0c46001c4f7800f135a0fdc4d0819900d6002c38f87ad001a03f429d87bf05f6123200ac0010036188c00389ef001e26b41fb89a1033201ac005871f0f5a00342c28009000631ec4f9882f09d20d541a4833d135226f44e08095017a09fa007c0010036188c00389ef001a03f429d89a10b0a00240cc8003002a271400788950032275433c80a100aa26a4033820506420bec417801d98f627ca00cc0010036188c001800d01fa001c4f7871f001600544e283ed001e225400989f10f5a14ec00489a1033201bc0f0801110ca1efa007c0010036188c00389ef002a27141f6800b0e3e1eb4155800d01fa14ec4d0858500120664001801913e221a400e89d5001e2a8c0468032803b0984302867900ba1bec39a85d5004d0066000801b0c46001c4f78015138a0fb4005871f0f5a003407e853b001226840cc80030c2605bc00787bf00ba275200ac0010016006c311800713de1c7c3d6800d01fa14ec00489a1028e00541e783f302f20ebc44a843f08f211f423d8025005609844de89f1136206ac3a58695016e19e41e583bb08ea27542f185f50666193c4d440158002006c31189a1028e002c00389ef0e3e003407e853b001206640018015112a103c1308179075e11f401289f10356184c33c800f13a90056000801b0c4626840a3800b000e27bc38f87ad001a03f429d81990006004c4f88015050a26f43a58349065100561d783b107fa10fc4e48295090e12244de89b10e960d2415740138a76184c4bd84a28017000400d8623000e27bc38f87ad001a03f44d0800304d209cc4e2800b135a051c52283af13e20f3c2078695112a20ec2518b11019d002e000801b0c4609cc4e2826f137a09a400389ef0f5a003407e853b13420664001806b07ee002c44a847902f20ec41fc812b029227244d8815b0d2e137a005c0010036003407e853b0c4626840018012800f000400d800d01fa14ec31189a10332000c0038895001609a413782730e1e26f44e28673135a0fc40358013802a0ec40a489b10d2e004a00ac01b001a03f429d86230006121c24289f113621a54009c22b09ed002e0008007112a003407e80090036188c4d081990026275407d86770f7e0bec02a871b001623644b68a29079e0fc43ef89ad104202843c285fb1351002e00080090036188c00989d501f61efc38d800d01fa0bec33b853b13420664001800b086227c431b87b9002a32c2009c001000e225400d800d01fa14ec004862313420664001806f0e42004c1e781e10f7e21ac00886370f7200564e2841707fe26b41d089c880270004390801b0c4626840cc806f0ab6001c44a82ab001a03f429d8009000628ec33d89ad07e207843df886b00221ecc3dc89f1138a05e42438489137a26c405b81ca80230004001801b0c4626840cc800d01fa14ec390800f0012161403781e10f7e182c21888af0e760ccc19e87a10eda2702007c06f11b2247c01e40078002006c00680fd0a76) (ReplayFast.packedGroup 5 0x11f424488951362008c34b813109ad003e000800b000e1e6c00d800d01fa14ec004862313420664001800f0f5a1ecc3dc89ef13e2271420a828302f2295c0dc86bd090e1efc4ea89b1137a004c2f980b7141e14ba007c0010016001c3cd801b001a03f429d8623134216140048003001e10c4134801f135a004463d89f3002a271413c8137137a24dc34a869713e203044d8401580022abc50c800b000e1e6c00d800d01fa14ec31189a10006008465283b1082a103421f89ef112a20bc01240118002006c311801f135a002c00680fd0a76003c2188269155e2864003879b1342000c3df8015138a004444a8021194a0ec420a843f13de2114012c0230d5227c2011c43f0c46121c24489bd136202dc34b813109290086311812b029224dc34b89b0802b00043df801b0c46007c4d6800b001a03f429d800f0862001c3cd8009134206640018279026e26f449b86870b161a5434b89f113620114410886110d227bc44a83e90fe200544ea89a90c0a0964101401f8002002c00d800d01fa14ec007843104d22abc003879b0c46268444e89c504f226f40108023112a00943df801f13e21a5422b8476803f0004001801b0c4626840cc800d01fa14ec01089d5004a1efc00985c91302003c005843104d2001c3cd889d138a09e44de8023112a002400f805f126e1a1c34b804513610096000800f0016006c00680fd0a7610c413486231342001c3cd889d138a09e44de8021004622544ea8aaf0b0a00240cc800318f60e144f989ef105e0fa400c87f113e2162c00f89368047000400d86231342001c3cd889d138a025c00680fd0a7600240018261067210641b882d50e6621c405281171362015c4f840218002002c003879b0036003407e853b0012188c4d080a11352008c44a805d004217ec3df40238002006c31180070f36034c4f78009014226a4005800d01fa14ec0078431134222744e28279137a2abc00183e9003227c400f89370b161a5c00a89b101821efa00fc623025604f44d88255018d006634a82ba802b0d6c4228b650095003e00080070f36006c31189a1001e271444e80151359003e00080190036188c00189a10332003407e853b123e003c3df801313aa25ec481800b000e1e6c2c28009003e22540b889ef004226b41f787d100a220844f9816302e613244da8491098a12fc4e081551392273414b83888043026c311800304c2028433c8419035626a4095814313621a5c056830c803f000400d8623000626840cc800d01fa14ec48f800f0f7e004c4ea897b000e1e6c00f89ad01a627bc1f4804a803f000400d8623000626840cc800d01fa14ec48f800f0f7e))) (q (q (ReplayFast.packedGroup 4 0x1a8c43080b500890016000801b0c4600444e2800f0e0a1c04003879b001a03f429d89a10b0a00240cc800500061c5c38e87bf13aa005444a83e9002e26c4132800b135226b40328235026e013c00940178d2e04f422a884e8017000400d86231342003c38e89d5000e1e6c38b87bf001219e41c580310e2a00342c2860b004e00444e28005002a22541f48c7b13e6026c380800b01fa000c12a8abd03561a8c20389f1139200643de898d15ce1b5a009c0010036188c4d08005001200342c280070f36003c38b87bf0e3a275400a889500222714382870101fa14ec0cc8003026e0fbc00989b104ca26a4032823510121f9422b84530d0e27c44de87510ffd005643880f88027000400d86230022271409b800f0e0a1c0400680fd0a7600244d0819900061a5c1e383c311fa22ec1d3814108c6117c44a89f1137a21a408b40118002003c38080070f36006c00680fd0a76188c4d081990006227414189ad002205e41d88415081a052401089ef112a26c445980528023000400d86231342001c3cd889d135a003c380800b001a03f429d85850012000c21f801113e21a5400987f50a72263400b8ae7079e10541fd89ef13921c5c0db87bf0f7a0072009c00f0e2a001c3cd801b0c4600342c28009104208544f7871710460752008c6230006) (ReplayFast.packedGroup 2 0x2e33d850e80030004005801b0c4600144f78011138a003c3828701000e1e6c00680fd0a7600244d0819900060e9c47d88fd14960f1c343858b0d2a16644f88861032e01143fe89ad04ca122c4d489bd046a0d3c08c400b8002006c311800513de00444e280070f36003400489a1087e115c22989f1137a)) (q (ReplayFast.packedGroup 1 0x144f78001112a106c43787dc8003006c3118011138a0024003879b001e1c5400289ef001626b409b87050e02003407e853b00060f9c00080171361) (ReplayFast.packedGroup 0 0xd86230012001c3cd800f0e2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok54326 : (runProg 6 (evenMask 217) (s54326,get4 s54326 0) p54326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2104 := (m.upC 40 1 [41, 56] (by decide))
  have Z2108 := (m.upC 40 1 [42, 56] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3912 := (m.shareC 4 0 56 1 (by decide))
  have Z3914 := (m.shareC 4 1 56 1 (by decide))
  have Z3928 := (m.shareC 8 0 56 1 (by decide))
  have Z3930 := (m.shareC 8 1 56 1 (by decide))
  have Z3942 := (m.shareC 16 1 56 1 (by decide))
  have Z3948 := (m.shareC 44 0 56 1 (by decide))
  have Z3950 := (m.shareC 44 1 56 1 (by decide))
  have Z3954 := (m.shareC 52 1 56 1 (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4451 := (m.outerC [2, 41, 50] (by decide))
  have Z4458 := (m.outerC [2, 42, 50] (by decide))
  have Z4682 := (m.outerC [7, 41, 50] (by decide))
  have Z4689 := (m.outerC [7, 42, 50] (by decide))
  have Z4892 := (m.outerC [11, 41, 50] (by decide))
  have Z4899 := (m.outerC [11, 42, 50] (by decide))
  have Z5082 := (m.outerC [13, 41, 50] (by decide))
  have Z5089 := (m.outerC [13, 42, 50] (by decide))
  have Z5253 := (m.outerC [14, 41, 50] (by decide))
  have Z5260 := (m.outerC [14, 42, 50] (by decide))
  have Z5406 := (m.outerC [19, 41, 50] (by decide))
  have Z5413 := (m.outerC [19, 42, 50] (by decide))
  have Z5542 := (m.outerC [21, 41, 50] (by decide))
  have Z5549 := (m.outerC [21, 42, 50] (by decide))
  have Z5662 := (m.outerC [22, 41, 50] (by decide))
  have Z5669 := (m.outerC [22, 42, 50] (by decide))
  have Z5767 := (m.outerC [25, 41, 50] (by decide))
  have Z5774 := (m.outerC [25, 42, 50] (by decide))
  have Z5858 := (m.outerC [26, 41, 50] (by decide))
  have Z5865 := (m.outerC [26, 42, 50] (by decide))
  have Z5936 := (m.outerC [28, 41, 50] (by decide))
  have Z5943 := (m.outerC [28, 42, 50] (by decide))
  have Z6002 := (m.outerC [31, 41, 50] (by decide))
  have Z6009 := (m.outerC [31, 42, 50] (by decide))
  have Z6057 := (m.outerC [35, 41, 50] (by decide))
  have Z6064 := (m.outerC [35, 42, 50] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6109 := (m.outerC [37, 42, 50] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6145 := (m.outerC [38, 42, 50] (by decide))
  have Z6173 := (m.outerC [41, 42, 50] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6190 := (m.outerC [41, 50, 59] (by decide))
  have Z6191 := (m.outerC [41, 50, 61] (by decide))
  have Z6192 := (m.outerC [41, 50, 62] (by decide))
  have Z6200 := (m.outerC [42, 47, 50] (by decide))
  have Z6210 := (m.outerC [42, 50, 55] (by decide))
  have Z6211 := (m.outerC [42, 50, 59] (by decide))
  have Z6212 := (m.outerC [42, 50, 61] (by decide))
  have Z6213 := (m.outerC [42, 50, 62] (by decide))
  have Z6219 := (m.outerC [42, 61, 62] (by decide))
  intro h50 h121
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u121 (R u105 Z2104 105) 121)
  have u107 := (R u121 (R u105 Z2108 105) 121)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have u33 := Z3893
  have u97 := Z3894
  have u5 := (R u121 Z3912 121)
  have u69 := (R u121 Z3914 121)
  have u9 := (R u121 Z3928 121)
  have u73 := (R u121 Z3930 121)
  have u81 := (R u121 Z3942 121)
  have u45 := (R u121 Z3948 121)
  have u109 := (R u121 Z3950 121)
  have u117 := (R u121 Z3954 121)
  have good : Claims4 f s54326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3210 u122 122),(R u1 Z3 1),(R u1 Z3 1)⟩,Z766,Z1444,Z2049⟩,⟨⟨Z160,Z3330,Z160,Z160⟩,Z921,Z1560,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z356,Z3572,Z356,Z356⟩,Z1141,Z1654,(R u50 (R u49 Z2524 49) 50)⟩,⟨⟨Z586,Z3862,Z586,Z586⟩,Z1246,(R u37 Z1892 37),Z2864⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3264,(R u65 Z62 65),(R u65 Z62 65)⟩,Z784,Z1460,Z2076⟩,⟨⟨Z187,Z3392,Z187,Z187⟩,Z979,Z1580,Z2370⟩,⟨⟨Z401,Z3654,Z401,Z401⟩,Z1181,Z1672,(R u50 Z2644 50)⟩,⟨⟨Z612,(R (R (R Z4205 u51 51) u107 107) u115 115),Z612,Z612⟩,Z1329,(R u101 Z1952 101),Z2890⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3280,(R u1 Z99 1),(R u1 Z99 1)⟩,Z806,Z1520,(R u41 Z2174 41)⟩,⟨⟨Z287,Z3454,Z287,Z287⟩,Z1023,Z1603,Z2416⟩,⟨⟨(R Z481 u9 9),Z3716,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1208,(R u50 Z1751 50),(R u50 Z2747 50)⟩,⟨⟨Z681,(R (R (R Z5669 u51 51) u107 107) u115 115),Z681,Z681⟩,Z1394,(R u37 Z1989 37),Z3018⟩⟩,⟨⟨⟨Z139,Z3302,Z139,Z139⟩,Z822,Z1537,Z2235⟩,⟨⟨Z318,Z3515,Z318,Z318⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1619,Z2458⟩,⟨⟨Z530,Z3778,Z530,Z530⟩,Z1230,Z1858,Z2795⟩,⟨⟨Z719,(R (R (R Z6179 u51 51) u106 106) u115 115),Z719,Z719⟩,Z1422,Z2028,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3224,Z35,Z35⟩,Z771,Z1448,Z2063⟩,⟨⟨Z174,Z3334,Z174,Z174⟩,(R (R Z932 u81 81) u114 114),Z1564,Z2340⟩,⟨⟨Z368,Z3578,Z368,Z368⟩,Z1147,Z1658,(R u50 (R u49 Z2528 49) 50)⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,Z1255,(R u37 Z1925 37),Z2870⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3268,(R u65 Z66 65),(R u65 Z66 65)⟩,Z788,Z1464,(R u41 Z2120 41)⟩,⟨⟨Z260,Z3397,Z260,Z260⟩,(R (R Z988 u81 81) u115 115),Z1584,(R (R Z2377 u106 106) u109 109)⟩,⟨⟨Z405,Z3672,Z405,Z405⟩,Z1196,Z1676,Z2648⟩,⟨⟨Z616,(R (R (R Z4689 u51 51) u107 107) u115 115),Z616,Z616⟩,Z1350,(R u101 Z1956 101),Z2958⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3284,(R u1 Z104 1),(R u1 Z104 1)⟩,Z810,Z1524,(R u41 Z2184 41)⟩,⟨⟨Z291,Z3460,Z291,Z291⟩,Z1035,Z1607,(R (R Z2430 u107 107) u109 109)⟩,⟨⟨Z502,Z3724,Z502,Z502⟩,Z1212,(R (R (R Z1781 u97 97) u106 106) u114 114),(R u50 Z2752 50)⟩,⟨⟨Z687,(R (R (R Z5865 u51 51) u107 107) u115 115),Z687,Z687⟩,(R (R Z1410 u89 89) u123 123),(R u37 Z1993 37),Z3074⟩⟩,⟨⟨⟨Z148,Z3306,Z148,Z148⟩,Z883,Z1548,Z2239⟩,⟨⟨Z332,Z3531,Z332,Z332⟩,Z1116,Z1633,Z2462⟩,⟨⟨Z544,Z3823,Z544,Z544⟩,Z1234,Z1862,Z2821⟩,⟨⟨Z724,(R (R (R Z6192 u51 51) u106 106) u115 115),Z724,Z724⟩,Z1426,Z2037,Z3172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3235,(R u1 Z39 1),(R u1 Z39 1)⟩,Z775,Z1452,Z2067⟩,⟨⟨Z178,Z3338,Z178,Z178⟩,Z941,Z1572,Z2344⟩,⟨⟨Z372,Z3616,Z372,Z372⟩,Z1161,Z1662,(R u50 (R u49 Z2532 49) 50)⟩,⟨⟨Z597,Z3878,Z597,Z597⟩,Z1315,(R u37 Z1929 37),Z2877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3272,(R u65 Z70 65),(R u65 Z70 65)⟩,Z792,Z1484,(R u41 Z2124 41)⟩,⟨⟨Z264,Z3432,Z264,Z264⟩,Z1012,Z1588,Z2388⟩,⟨⟨Z472,Z3680,Z472,Z472⟩,Z1200,(R u50 Z1743 50),Z2674⟩,⟨⟨Z647,(R (R (R Z5089 u51 51) u107 107) u115 115),Z647,Z647⟩,(R (R Z1358 u89 89) u122 122),(R u101 Z1960 101),Z2962⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3294,(R u65 Z117 65),(R u65 Z117 65)⟩,Z814,Z1529,Z2223⟩,⟨⟨Z300,Z3465,Z300,Z300⟩,Z1039,Z1611,Z2444⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3758,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1216,Z1791,Z2775⟩,⟨⟨Z697,(R (R (R Z6009 u51 51) u107 107) u115 115),Z697,Z697⟩,Z1414,(R u101 Z2006 101),Z3078⟩⟩,⟨⟨⟨Z152,Z3310,Z152,Z152⟩,Z897,Z1552,Z2243⟩,⟨⟨Z336,Z3539,Z336,Z336⟩,Z1120,Z1646,Z2480⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3829,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1238,Z1880,(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z748,(R (R (R Z6212 u51 51) u107 107) u115 115),Z748,Z748⟩,Z1430,Z2041,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3259 u123 123) u125 125),(R u1 Z43 1),(R u1 Z43 1)⟩,Z780,Z1456,Z2071⟩,⟨⟨Z182,Z3343,Z182,Z182⟩,(R (R Z962 u17 17) u51 51),Z1576,Z2348⟩,⟨⟨Z377,Z3620,Z377,Z377⟩,Z1173,Z1666,(R u50 Z2640 50)⟩,⟨⟨Z603,Z3883,Z603,Z603⟩,Z1323,(R u37 Z1933 37),Z2886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3276,(R u1 Z89 1),(R u1 Z89 1)⟩,Z796,(R (R Z1515 u89 89) u125 125),Z2143⟩,⟨⟨(R Z269 u5 5),Z3437,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1016,Z1599,Z2392⟩,⟨⟨Z476,Z3710,Z476,Z476⟩,Z1204,(R u50 Z1747 50),(R (R Z2678 u114 114) u115 115)⟩,⟨⟨Z671,(R (R (R Z5413 u51 51) u107 107) u115 115),Z671,Z671⟩,Z1382,(R u37 Z1979 37),(R u50 Z2966 50)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3298,(R u65 Z127 65),(R u65 Z127 65)⟩,Z818,Z1533,Z2231⟩,⟨⟨Z308,Z3509,Z308,Z308⟩,Z1044,Z1615,Z2453⟩,⟨⟨Z519,Z3762,Z519,Z519⟩,Z1220,(R (R (R Z1836 u97 97) u107 107) u115 115),(R (R Z2782 u114 114) u117 117)⟩,⟨⟨Z710,(R (R (R Z6109 u51 51) u107 107) u115 115),Z710,Z710⟩,Z1418,(R u101 Z2016 101),Z3098⟩⟩,⟨⟨⟨Z156,Z3318,Z156,Z156⟩,(R u50 Z901 50),Z1556,Z2267⟩,⟨⟨Z346,Z3566,Z346,Z346⟩,Z1128,Z1650,Z2485⟩,⟨⟨Z566,Z3858,Z566,Z566⟩,Z1242,Z1886,Z2855⟩,⟨Z760,Z1440,Z2045,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3211,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z767,Z1445,Z2050⟩,⟨⟨Z161,Z3331,Z161,Z161⟩,Z923,Z1561,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z361,Z3574,Z361,Z361⟩,Z1142,Z1655,(R u50 (R u49 Z2525 49) 50)⟩,⟨⟨Z587,Z3863,Z587,Z587⟩,Z1247,(R u101 Z1908 101),Z2865⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3265,(R u65 Z63 65),(R u65 Z63 65)⟩,Z785,Z1461,(R u41 Z2085 41)⟩,⟨⟨Z247,Z3393,Z247,Z247⟩,(R (R Z984 u81 81) u115 115),Z1581,Z2371⟩,⟨⟨Z402,Z3656,Z402,Z402⟩,Z1185,Z1673,Z2645⟩,⟨⟨Z613,(R (R (R Z4451 u51 51) u106 106) u115 115),Z613,Z613⟩,Z1331,(R u101 Z1953 101),Z2891⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3281,(R u1 Z100 1),(R u1 Z100 1)⟩,Z807,Z1521,(R u41 Z2181 41)⟩,⟨⟨Z288,Z3455,Z288,Z288⟩,Z1028,Z1604,Z2417⟩,⟨⟨Z496,Z3719,Z496,Z496⟩,Z1209,(R Z1753 u33 33),Z2748⟩,⟨⟨Z683,(R (R (R Z5767 u51 51) u106 106) u115 115),Z683,Z683⟩,Z1403,(R u37 Z1990 37),Z3052⟩⟩,⟨⟨⟨Z141,Z3303,Z141,Z141⟩,Z823,Z1538,Z2236⟩,⟨⟨Z319,Z3527,Z319,Z319⟩,Z1095,Z1620,Z2459⟩,⟨⟨Z531,Z3780,Z531,Z531⟩,Z1231,Z1859,Z2796⟩,⟨⟨Z721,(R (R (R Z6189 u51 51) u106 106) u115 115),Z721,Z721⟩,Z1423,Z2030,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3225,(R u1 Z36 1),(R u1 Z36 1)⟩,Z772,Z1449,Z2064⟩,⟨⟨Z175,Z3335,Z175,Z175⟩,(R (R Z933 u81 81) u114 114),Z1565,Z2341⟩,⟨⟨Z369,Z3579,Z369,Z369⟩,Z1148,Z1659,(R u50 (R u49 Z2529 49) 50)⟩,⟨⟨Z591,Z3875,Z591,Z591⟩,(R (R (R Z1280 u9 9) u17 17) u57 57),(R u37 Z1926 37),Z2871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3269,(R u65 Z67 65),(R u65 Z67 65)⟩,Z789,Z1465,(R u41 Z2121 41)⟩,⟨⟨Z261,Z3399,Z261,Z261⟩,Z989,Z1585,(R (R Z2380 u106 106) u109 109)⟩,⟨⟨Z459,Z3674,Z459,Z459⟩,Z1197,Z1677,Z2671⟩,⟨⟨Z617,(R (R (R Z4892 u51 51) u106 106) u115 115),Z617,Z617⟩,(R (R Z1355 u89 89) u122 122),(R u101 Z1957 101),Z2959⟩⟩,⟨⟨⟨Z113,Z3291,Z113,Z113⟩,Z811,Z1525,(R u41 Z2185 41)⟩,⟨⟨Z292,Z3462,Z292,Z292⟩,Z1036,Z1608,(R (R Z2431 u107 107) u109 109)⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3725,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,Z1213,(R (R (R Z1782 u97 97) u106 106) u114 114),(R u50 Z2753 50)⟩,⟨⟨Z692,(R (R (R Z5936 u51 51) u106 106) u115 115),Z692,Z692⟩,(R Z1411 u123 123),Z2002,Z3075⟩⟩,⟨⟨⟨Z149,Z3307,Z149,Z149⟩,Z894,Z1549,Z2240⟩,⟨⟨Z333,Z3533,Z333,Z333⟩,Z1117,Z1637,Z2468⟩,⟨⟨Z546,Z3826,Z546,Z546⟩,Z1235,Z1863,Z2822⟩,⟨⟨Z734,(R (R (R Z6200 u51 51) u107 107) u115 115),Z734,Z734⟩,Z1427,Z2038,Z3177⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3236,(R u1 Z40 1),(R u1 Z40 1)⟩,Z777,Z1453,Z2068⟩,⟨⟨Z179,Z3339,Z179,Z179⟩,Z942,Z1573,Z2345⟩,⟨⟨Z374,Z3617,Z374,Z374⟩,Z1164,Z1663,(R u50 Z2548 50)⟩,⟨⟨Z598,Z3879,Z598,Z598⟩,Z1317,(R u37 Z1930 37),Z2879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3273,(R u65 Z71 65),(R u65 Z71 65)⟩,Z793,Z1506,(R u41 Z2125 41)⟩,⟨⟨Z265,Z3433,Z265,Z265⟩,Z1013,Z1589,Z2389⟩,⟨⟨Z473,Z3683,Z473,Z473⟩,Z1201,Z1744,(R (R Z2675 u114 114) u115 115)⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z5253 u51 51) u106 106) u115 115),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,(R Z1359 u122 122),Z1976,(R u50 Z2963 50)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3295,(R u65 Z118 65),(R u65 Z118 65)⟩,Z815,Z1530,Z2228⟩,⟨⟨Z305,Z3467,Z305,Z305⟩,Z1040,Z1612,Z2449⟩,⟨⟨Z512,Z3759,Z512,Z512⟩,Z1217,Z1793,Z2776⟩,⟨⟨Z701,(R (R (R Z6057 u51 51) u106 106) u115 115),Z701,Z701⟩,Z1415,(R u101 Z2007 101),Z3095⟩⟩,⟨⟨⟨Z153,Z3311,Z153,Z153⟩,(R u50 Z898 50),Z1553,Z2248⟩,⟨⟨Z343,Z3555,Z343,Z343⟩,Z1121,Z1647,Z2482⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3830,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,Z1239,Z1883,(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z749,(R (R (R Z6213 u51 51) u107 107) u115 115),Z749,Z749⟩,Z1431,Z2042,Z3182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3260 u123 123) u125 125),(R u1 Z44 1),(R u1 Z44 1)⟩,Z781,Z1457,Z2072⟩,⟨⟨Z183,Z3345,Z183,Z183⟩,Z967,Z1577,Z2349⟩,⟨⟨Z378,Z3637,Z378,Z378⟩,Z1175,Z1667,(R u50 Z2641 50)⟩,⟨⟨Z604,Z3885,Z604,Z604⟩,Z1324,(R u37 Z1934 37),Z2887⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3277,(R u1 Z90 1),(R u1 Z90 1)⟩,Z797,(R (R Z1517 u89 89) u125 125),(R u41 Z2171 41)⟩,⟨⟨Z284,Z3439,Z284,Z284⟩,Z1019,Z1600,Z2399⟩,⟨⟨Z477,Z3712,Z477,Z477⟩,Z1205,(R u50 Z1748 50),Z2734⟩,⟨⟨Z677,(R (R (R Z5542 u51 51) u106 106) u115 115),Z677,Z677⟩,Z1383,(R u37 Z1980 37),Z3005⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3299,(R u65 Z128 65),(R u65 Z128 65)⟩,Z819,Z1534,Z2232⟩,⟨⟨Z309,Z3510,Z309,Z309⟩,Z1070,Z1616,Z2455⟩,⟨⟨Z520,Z3763,Z520,Z520⟩,Z1221,Z1837,(R (R Z2783 u114 114) u117 117)⟩,⟨⟨Z714,(R (R (R Z6138 u51 51) u106 106) u115 115),Z714,Z714⟩,Z1419,(R u101 Z2017 101),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z157,Z3320,Z157,Z157⟩,(R u50 Z902 50),Z1557,Z2268⟩,⟨⟨(R Z352 u69 69),Z3568,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1134,Z1651,Z2486⟩,⟨⟨Z571,Z3859,Z571,Z571⟩,Z1243,Z1887,Z2861⟩,⟨Z761,Z1441,Z2046,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3216,(R u65 Z19 65),(R u65 Z19 65)⟩,Z768,Z1446,Z2061⟩,⟨⟨Z172,Z3332,Z172,Z172⟩,Z926,Z1562,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z364,Z3575,Z364,Z364⟩,Z1143,Z1656,(R u50 (R u49 Z2526 49) 50)⟩,⟨⟨Z588,Z3864,Z588,Z588⟩,Z1250,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3266,(R u65 Z64 65),(R u65 Z64 65)⟩,Z786,Z1462,(R u41 Z2118 41)⟩,⟨⟨Z258,Z3394,Z258,Z258⟩,(R (R Z985 u81 81) u115 115),Z1582,Z2375⟩,⟨⟨Z403,Z3658,Z403,Z403⟩,Z1191,Z1674,Z2646⟩,⟨⟨Z614,(R (R (R Z4458 u51 51) u107 107) u115 115),Z614,Z614⟩,Z1332,(R u101 Z1954 101),Z2892⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3282,(R u1 Z101 1),(R u1 Z101 1)⟩,Z808,Z1522,(R u41 Z2182 41)⟩,⟨⟨Z289,Z3456,Z289,Z289⟩,Z1032,Z1605,Z2418⟩,⟨⟨Z497,Z3721,Z497,Z497⟩,Z1210,Z1770,Z2750⟩,⟨⟨Z684,(R (R (R Z5774 u51 51) u107 107) u115 115),Z684,Z684⟩,(R (R Z1408 u89 89) u123 123),(R u37 Z1991 37),Z3065⟩⟩,⟨⟨⟨Z146,Z3304,Z146,Z146⟩,Z825,Z1546,Z2237⟩,⟨⟨Z320,Z3528,Z320,Z320⟩,Z1107,Z1621,Z2460⟩,⟨⟨Z532,Z3782,Z532,Z532⟩,Z1232,Z1860,Z2797⟩,⟨⟨Z722,(R (R (R Z6190 u51 51) u106 106) u115 115),Z722,Z722⟩,Z1424,Z2035,Z3109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3229,(R u1 Z37 1),(R u1 Z37 1)⟩,Z773,Z1450,Z2065⟩,⟨⟨Z176,Z3336,Z176,Z176⟩,(R (R Z934 u81 81) u114 114),Z1567,Z2342⟩,⟨⟨Z370,Z3614,Z370,Z370⟩,Z1151,Z1660,(R u50 (R u49 Z2530 49) 50)⟩,⟨⟨Z592,Z3876,Z592,Z592⟩,Z1307,(R u37 Z1927 37),Z2875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3270,(R u65 Z68 65),(R u65 Z68 65)⟩,Z790,Z1476,(R u41 Z2122 41)⟩,⟨⟨Z262,Z3413,Z262,Z262⟩,Z1010,Z1586,Z2382⟩,⟨⟨Z470,Z3675,Z470,Z470⟩,Z1198,Z1731,Z2672⟩,⟨⟨Z618,(R (R (R Z4899 u51 51) u107 107) u115 115),Z618,Z618⟩,(R (R Z1356 u89 89) u122 122),(R u101 Z1958 101),(R u50 Z2960 50)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3292,(R u65 Z115 65),(R u65 Z115 65)⟩,Z812,Z1526,(R u41 Z2186 41)⟩,⟨⟨Z293,Z3463,Z293,Z293⟩,Z1037,Z1609,(R (R Z2434 u107 107) u109 109)⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3726,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,Z1214,Z1784,Z2754⟩,⟨⟨Z694,(R (R (R Z5943 u51 51) u107 107) u115 115),Z694,Z694⟩,(R (R Z1412 u89 89) u123 123),(R u101 Z2004 101),Z3076⟩⟩,⟨⟨⟨Z150,Z3308,Z150,Z150⟩,Z895,Z1550,Z2241⟩,⟨⟨Z334,Z3534,Z334,Z334⟩,Z1118,Z1639,Z2473⟩,⟨⟨Z555,Z3827,Z555,Z555⟩,Z1236,Z1866,Z2823⟩,⟨⟨Z746,(R (R (R Z6210 u51 51) u107 107) u115 115),Z746,Z746⟩,Z1428,Z2039,Z3179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3257,(R u1 Z41 1),(R u1 Z41 1)⟩,Z778,Z1454,Z2069⟩,⟨⟨Z180,Z3340,Z180,Z180⟩,Z944,Z1574,Z2346⟩,⟨⟨Z375,Z3618,Z375,Z375⟩,Z1169,Z1664,Z2628⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,Z1319,(R u37 Z1931 37),Z2881⟩⟩,⟨⟨⟨Z87,Z3274,Z87,Z87⟩,Z794,(R Z1513 u89 89),(R u41 Z2126 41)⟩,⟨⟨Z266,Z3434,Z266,Z266⟩,Z1014,Z1590,Z2390⟩,⟨⟨Z474,Z3684,Z474,Z474⟩,Z1202,(R u50 Z1745 50),(R (R Z2676 u114 114) u115 115)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z5260 u51 51) u107 107) u115 115),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1360,Z1977,(R u50 Z2964 50)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3296,(R u65 Z125 65),(R u65 Z125 65)⟩,Z816,Z1531,Z2229⟩,⟨⟨Z306,Z3500,Z306,Z306⟩,Z1041,Z1613,Z2450⟩,⟨⟨Z517,Z3760,Z517,Z517⟩,Z1218,Z1802,Z2780⟩,⟨⟨Z702,(R (R (R Z6064 u51 51) u107 107) u115 115),Z702,Z702⟩,Z1416,(R u101 Z2014 101),Z3096⟩⟩,⟨⟨⟨Z154,Z3312,Z154,Z154⟩,(R u50 Z899 50),Z1554,Z2249⟩,⟨⟨Z344,Z3563,Z344,Z344⟩,Z1122,Z1648,Z2483⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3831,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,Z1240,Z1884,(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z750,(R Z6219 u107 107),Z750,Z750⟩,Z1432,Z2043,Z3184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3261 u125 125),(R u1 Z45 1),(R u1 Z45 1)⟩,Z782,Z1458,Z2074⟩,⟨⟨Z184,Z3347,Z184,Z184⟩,Z968,Z1578,(R Z2354 u45 45)⟩,⟨⟨Z379,Z3652,Z379,Z379⟩,Z1178,Z1669,(R u50 Z2642 50)⟩,⟨⟨Z605,Z3886,Z605,Z605⟩,Z1325,Z1950,Z2888⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3278,(R u1 Z91 1),(R u1 Z91 1)⟩,Z804,(R (R Z1518 u89 89) u125 125),(R u41 Z2172 41)⟩,⟨⟨Z285,Z3451,Z285,Z285⟩,Z1020,Z1601,Z2400⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,Z1206,Z1749,(R u50 Z2745 50)⟩,⟨⟨Z679,(R (R (R Z5549 u51 51) u107 107) u115 115),Z679,Z679⟩,Z1384,(R u37 Z1981 37),Z3006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3300,(R u65 Z129 65),(R u65 Z129 65)⟩,Z820,Z1535,Z2233⟩,⟨⟨Z310,Z3512,Z310,Z310⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1617,Z2456⟩,⟨⟨Z521,Z3764,Z521,Z521⟩,Z1228,Z1854,(R (R Z2785 u114 114) u117 117)⟩,⟨⟨Z715,(R (R (R Z6145 u51 51) u107 107) u115 115),Z715,Z715⟩,Z1420,(R u101 Z2018 101),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z158,Z3324,Z158,Z158⟩,(R u50 Z903 50),Z1558,Z2269⟩,⟨⟨Z353,Z3569,Z353,Z353⟩,Z1136,Z1652,Z2487⟩,⟨⟨Z576,Z3860,Z576,Z576⟩,Z1244,Z1888,Z2862⟩,⟨Z764,Z1442,Z2047,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3221,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z770,Z1447,Z2062⟩,⟨⟨Z173,Z3333,Z173,Z173⟩,(R (R Z931 u81 81) u114 114),Z1563,Z2329⟩,⟨⟨Z367,Z3577,Z367,Z367⟩,Z1144,Z1657,(R u50 (R u49 Z2527 49) 50)⟩,⟨⟨Z589,Z3873,Z589,Z589⟩,Z1251,Z1924,Z2868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3267,(R u65 Z65 65),(R u65 Z65 65)⟩,Z787,Z1463,(R u41 Z2119 41)⟩,⟨⟨Z259,Z3395,Z259,Z259⟩,(R (R Z986 u81 81) u115 115),Z1583,(R (R Z2376 u106 106) u109 109)⟩,⟨⟨Z404,Z3660,Z404,Z404⟩,Z1195,Z1675,Z2647⟩,⟨⟨Z615,(R (R (R Z4682 u51 51) u106 106) u115 115),Z615,Z615⟩,Z1333,(R u101 Z1955 101),(R u50 Z2957 50)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3283,(R u1 Z102 1),(R u1 Z102 1)⟩,Z809,Z1523,(R u41 Z2183 41)⟩,⟨⟨Z290,Z3458,Z290,Z290⟩,Z1033,Z1606,Z2428⟩,⟨⟨Z499,Z3722,Z499,Z499⟩,Z1211,(R (R (R Z1778 u97 97) u106 106) u114 114),(R u50 Z2751 50)⟩,⟨⟨Z686,(R (R (R Z5858 u51 51) u106 106) u115 115),Z686,Z686⟩,(R (R Z1409 u89 89) u123 123),(R u37 Z1992 37),Z3073⟩⟩,⟨⟨⟨Z147,Z3305,Z147,Z147⟩,Z826,Z1547,Z2238⟩,⟨⟨Z331,Z3530,Z331,Z331⟩,Z1109,Z1625,Z2461⟩,⟨⟨Z543,Z3783,Z543,Z543⟩,Z1233,Z1861,Z2807⟩,⟨⟨Z723,(R (R (R Z6191 u51 51) u106 106) u115 115),Z723,Z723⟩,Z1425,Z2036,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3234,(R u1 Z38 1),(R u1 Z38 1)⟩,Z774,Z1451,Z2066⟩,⟨⟨Z177,Z3337,Z177,Z177⟩,Z936,Z1570,Z2343⟩,⟨⟨Z371,Z3615,Z371,Z371⟩,Z1154,Z1661,(R u50 (R u49 Z2531 49) 50)⟩,⟨⟨Z594,Z3877,Z594,Z594⟩,Z1313,(R u37 Z1928 37),Z2876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3271,(R u65 Z69 65),(R u65 Z69 65)⟩,Z791,Z1479,(R u41 Z2123 41)⟩,⟨⟨Z263,Z3417,Z263,Z263⟩,Z1011,Z1587,Z2387⟩,⟨⟨Z471,Z3679,Z471,Z471⟩,Z1199,Z1742,Z2673⟩,⟨⟨Z621,(R (R (R Z5082 u51 51) u106 106) u115 115),Z621,Z621⟩,(R (R Z1357 u89 89) u122 122),(R u101 Z1959 101),(R u50 Z2961 50)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3293,(R u65 Z116 65),(R u65 Z116 65)⟩,Z813,Z1527,Z2195⟩,⟨⟨(R Z298 u69 69),Z3464,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,Z1610,Z2435⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3746,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1215,Z1789,Z2774⟩,⟨⟨Z695,(R (R (R Z6002 u51 51) u106 106) u115 115),Z695,Z695⟩,Z1413,(R u101 Z2005 101),Z3077⟩⟩,⟨⟨⟨Z151,Z3309,Z151,Z151⟩,(R u50 Z896 50),Z1551,Z2242⟩,⟨⟨Z335,Z3536,Z335,Z335⟩,Z1119,Z1641,Z2474⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z3828,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,Z1237,Z1877,Z2833⟩,⟨⟨Z747,(R (R (R Z6211 u51 51) u107 107) u115 115),Z747,Z747⟩,Z1429,Z2040,Z3180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3258 u123 123) u125 125),(R u1 Z42 1),(R u1 Z42 1)⟩,Z779,Z1455,Z2070⟩,⟨⟨Z181,Z3341,Z181,Z181⟩,Z953,Z1575,Z2347⟩,⟨⟨Z376,Z3619,Z376,Z376⟩,Z1172,Z1665,(R u50 Z2639 50)⟩,⟨⟨Z600,Z3881,Z600,Z600⟩,Z1321,(R u37 Z1932 37),Z2884⟩⟩,⟨⟨⟨Z88,Z3275,Z88,Z88⟩,Z795,(R (R Z1514 u89 89) u125 125),(R u41 Z2127 41)⟩,⟨⟨Z267,Z3436,Z267,Z267⟩,Z1015,Z1591,Z2391⟩,⟨⟨Z475,Z3708,Z475,Z475⟩,Z1203,Z1746,(R (R Z2677 u114 114) u115 115)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z5406 u51 51) u106 106) u115 115),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1381,(R u37 Z1978 37),Z2965⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3297,(R u65 Z126 65),(R u65 Z126 65)⟩,Z817,Z1532,Z2230⟩,⟨⟨Z307,Z3508,Z307,Z307⟩,Z1042,Z1614,Z2452⟩,⟨⟨Z518,Z3761,Z518,Z518⟩,Z1219,Z1817,(R (R Z2781 u114 114) u117 117)⟩,⟨⟨Z706,(R (R (R Z6102 u51 51) u106 106) u115 115),Z706,Z706⟩,Z1417,(R u101 Z2015 101),Z3097⟩⟩,⟨⟨⟨Z155,Z3317,Z155,Z155⟩,Z900,Z1555,Z2266⟩,⟨⟨Z345,Z3564,Z345,Z345⟩,Z1127,Z1649,Z2484⟩,⟨⟨Z565,Z3832,Z565,Z565⟩,Z1241,Z1885,Z2840⟩,⟨Z757,Z1433,Z2044,Z3204⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z3263 u123 123) u125 125),Z61,Z61⟩,Z783,Z1459,Z2075⟩,⟨⟨Z186,Z3376,Z186,Z186⟩,Z970,Z1579,Z2369⟩,⟨⟨Z400,Z3653,Z400,Z400⟩,Z1179,Z1670,(R u50 Z2643 50)⟩,⟨⟨Z611,(R (R (R Z4198 u51 51) u106 106) u115 115),Z611,Z611⟩,Z1328,(R u101 Z1951 101),Z2889⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3279,(R u1 Z92 1),(R u1 Z92 1)⟩,Z805,Z1519,(R u41 Z2173 41)⟩,⟨⟨Z286,Z3452,Z286,Z286⟩,Z1022,Z1602,Z2401⟩,⟨⟨Z479,Z3715,Z479,Z479⟩,Z1207,(R u50 Z1750 50),(R u50 Z2746 50)⟩,⟨⟨Z680,(R (R (R Z5662 u51 51) u106 106) u115 115),Z680,Z680⟩,Z1385,(R u37 Z1988 37),Z3009⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3301,(R u65 Z130 65),(R u65 Z130 65)⟩,Z821,Z1536,Z2234⟩,⟨⟨Z317,Z3514,Z317,Z317⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1618,Z2457⟩,⟨⟨Z522,Z3776,Z522,Z522⟩,Z1229,Z1855,Z2787⟩,⟨⟨Z718,(R (R (R (R Z6173 u51 51) u106 106) u107 107) u115 115),Z718,Z718⟩,Z1421,(R u101 Z2019 101),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z159,Z3329,Z159,Z159⟩,Z920,Z1559,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z355,Z3570,Z355,Z355⟩,Z1138,Z1653,(R u50 (R u49 Z2523 49) 50)⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1245,Z1889,Z2863⟩,⟨Z765,Z1443,Z2048,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p54326 ok54326)
