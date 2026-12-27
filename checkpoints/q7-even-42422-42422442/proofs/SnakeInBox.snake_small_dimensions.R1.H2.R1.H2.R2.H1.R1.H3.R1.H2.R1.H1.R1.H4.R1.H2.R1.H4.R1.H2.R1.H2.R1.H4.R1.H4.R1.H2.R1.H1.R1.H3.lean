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
private def s47811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250849) (lf 57349) (lf 57349)) (lf 53330676293661) (lf 68723839311931) (lf 123709622395033)) (node (node (lf 40134926016521) (lf 3424565) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 140200551866527) (lf 9445746396616225063072)) (node (node (lf 82208726765350394861289480) (lf 3375481) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 62126769446959) (lf 8560262142083443769540) (lf 70926084153393)) (node (node (lf 6789122479188201341064) (lf 17046683732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168998) (lf 62128917192781) (lf 140754468831420))) (node (node (node (lf 10000343173) (lf 3358983) (lf 10000343173) (lf 10000343173)) (lf 123705863938201) (lf 103916399665325) (lf 68725718556701)) (node (node (lf 7379454317793297612932) (lf 3375433) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12483657899) (lf 106115691421857) (lf 62129454243881)) (node (node (lf 29138736029701) (lf 3473791) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 5167947789) (lf 9445818464106941382832)) (node (lf 51129237069837) (lf 35737953542185) (lf 132506252353741) (lf 115457101795695841518534718))) (node (node (node (lf 2617368583) (lf 3490073) (lf 2617368583) (lf 2617368583)) (lf 95119098552453) (lf 35738356244535) (lf 69825364418639)) (node (node (lf 112710479126669) (lf 3391829) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 46734412161093) (lf 1941613)) (node (node (lf 17044108140551) (lf 86868264402974) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497320616) (lf 1695823) (lf 70926621122617)) (node (lf 52229017165847) (lf 136902151184567) (lf 5704818709) (lf 70927023808625))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617059377319) (lf 69823216607263) (lf 70925010329633)) (node (node (lf 43432789794823) (lf 3514795) (lf 43432789794823) (lf 43432789794823)) (lf 131403384938639) (lf 56630687883271) (lf 62129856897071)) (node (node (lf 100065759912070) (lf 12482936890) (lf 100065759912070) (lf 100065759912070)) (lf 103366442524836) (lf 16040714439) (lf 140754200363192)) (node (lf 1318945) (lf 9150449853405299277976) (lf 66526963769431) (lf 141304359002361)))) (node (node (node (node (lf 872488965) (lf 9482770506747171700960) (lf 872488965) (lf 872488965)) (lf 53330676293649) (lf 68723839311925) (lf 123159866572952)) (node (node (lf 110510650499207) (lf 3424567) (lf 110510650499207) (lf 110510650499207)) (lf 128105521225897) (lf 140200551768223) (lf 7047274567)) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695672361) (lf 8560262142083443769480) (lf 111225898279995991998988336)) (node (node (lf 7969822190145161576584) (lf 16107044950) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465886920854) (lf 53331750363153) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3490055) (lf 11074117765) (lf 11074117765)) (lf 106113677861009) (lf 106115557138605) (lf 139103053652125)) (node (node (lf 42332338626565) (lf 3490121) (lf 42332338626565) (lf 42332338626565)) (lf 90671650296583557193433100) (lf 141300197744817) (lf 66528037642313)) (node (node (lf 46731190509573) (lf 8859074564) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607919) (lf 100344827939109294114897932) (lf 66528305913909)) (node (lf 85837127537679366701088780) (lf 66524279119913) (lf 123709085524113) (lf 140203773386943))) (node (node (node (lf 4765048839) (lf 3391773) (lf 4765048839) (lf 4765048839)) (lf 98967322140804) (lf 35738356211743) (lf 140202833862863)) (node (node (lf 112711552835717) (lf 3539285) (lf 112711552835717) (lf 112711552835717)) (lf 91277957943850287122169894) (lf 112713432342661) (lf 68726792233005)) (node (node (lf 47830433718279) (lf 11543412780) (lf 47830433718279) (lf 47830433718279)) (lf 33538661834773) (lf 5436465167) (lf 66527500640313)) (node (lf 52228882915343) (lf 106115288703145) (lf 5973401671) (lf 70927023743041))) (node (node (node (lf 40133315338247) (lf 3375405) (lf 40133315338247) (lf 40133315338247)) (lf 95668787273862) (lf 140200686117051) (lf 106390194929471084095471648)) (node (node (lf 96216999387271) (lf 3424615) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715651726) (lf 13826056326) (lf 69826438291503)) (node (node (lf 48929945346057) (lf 13422461000) (lf 48929945346057) (lf 48929945346057)) (lf 1499191) (lf 16040714383) (lf 69827377979451)) (node (lf 53328528793629) (lf 67623924949019) (lf 66526426882073) (lf 141304358969585)))) (node (node (node (node (lf 1409392645) (lf 3424517) (lf 1409392645) (lf 1409392645)) (lf 88521357598865) (lf 33538661785629) (lf 53332555767885)) (node (node (lf 84122371432581) (lf 3522875) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 70922862534705) (lf 7449927719)) (node (node (lf 7674638247921714299016) (lf 3375485) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 1687756) (lf 141303419363505)) (node (node (lf 155035032076315) (lf 138546787434582) (lf 155035032076315) (lf 155035032076315)) (lf 31339772813337) (lf 132505178595529) (lf 69827243728991))) (node (node (node (lf 13221798021) (lf 3440913) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624773784) (lf 139101174472877) (lf 138553297830044)) (node (node (lf 24740957888517) (lf 3457357) (lf 24740957888517) (lf 24740957888517)) (lf 130304812884139) (lf 141300197695665) (lf 136905372803273)) (node (node (lf 99516339658901) (lf 9664380944) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 14027432077) (lf 66528440279095)) (node (lf 85837127663781805736230924) (lf 66524816023577) (lf 6241853525) (lf 1153061708313116862))) (node (node (node (lf 11208302727) (lf 3359007) (lf 11208302727) (lf 11208302727)) (lf 56628003282983) (lf 69823350956063) (lf 139653010940110)) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 13691822212) (lf 139104127393965)) (node (node (lf 47832447049751) (lf 11677646894) (lf 47832447049751) (lf 47832447049751)) (lf 31339638464533) (lf 6375989263) (lf 113643491687329514818043960)) (node (lf 86441664369572614550765582) (lf 136901614280873) (lf 7986733143) (lf 70926889590849))) (node (node (node (lf 13745036271621) (lf 3522861) (lf 13745036271621) (lf 13745036271621)) (lf 31339370061863) (lf 106115691307167) (lf 141302345490593)) (node (node (lf 113811198713999) (lf 3375473) (lf 113811198713999) (lf 113811198713999)) (lf 26941189365801) (lf 99135164195684672269221896) (lf 132507191861423)) (node (node (lf 84628054252196339615170568) (lf 13825114190) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93694038668630720082395158) (lf 62127843434569) (lf 68727732019293)) (node (lf 35736342749201) (lf 105015911211163) (lf 66526426865737) (lf 141304358904001)))) (node (node (node (node (lf 4630683653) (lf 3490053) (lf 4630683653) (lf 4630683653)) (lf 123705863954577) (lf 106115557187765) (lf 53332555702301)) (node (node (lf 110511187370117) (lf 3473729) (lf 110511187370117) (lf 110511187370117)) (lf 32438747504683) (lf 96718788228421268288176160) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 7315529805) (lf 9445818464107210014928)) (node (lf 12483543195) (lf 66524816023607) (lf 132505178595473) (lf 115457138711704186634747998))) (node (node (node (lf 1543577607) (lf 3375385) (lf 1543577607) (lf 1543577607)) (lf 24741763391493) (lf 139100905971869) (lf 53332690001951)) (node (node (lf 86321394720901) (lf 3440975) (lf 86321394720901) (lf 86321394720901)) (lf 6936768500368374268044) (lf 9445602264933595480224) (lf 136355549880520)) (node (node (lf 98966516727957) (lf 10469687324) (lf 98966516727957) (lf 98966516727957)) (lf 106114751733905) (lf 15906611405) (lf 69826975031351)) (node (lf 8117288054694580748428) (lf 101717107974297) (lf 6241820741) (lf 70927023841401))) (node (node (node (lf 13355835527) (lf 3522847) (lf 13355835527) (lf 13355835527)) (lf 30239724199943) (lf 69823216705567) (lf 1843297)) (node (node (lf 25840603766799) (lf 3408225) (lf 25840603766799) (lf 25840603766799)) (lf 96218744414351) (lf 56630687899719) (lf 138554371571884)) (node (node (lf 100615582834823) (lf 12214501430) (lf 100615582834823) (lf 100615582834823)) (lf 93091568025198314593337380) (lf 14966989007) (lf 141303956185273)) (node (lf 122608365592727) (lf 136902151184537) (lf 7986667543) (lf 70926621089889))) (node (node (node (lf 40133852209157) (lf 3506479) (lf 40133852209157) (lf 40133852209157)) (lf 89464347790445215167578120) (lf 105015911309471) (lf 8302034753247350751392)) (node (node (lf 113811198828687) (lf 3482023) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 99135754527527676485861384) (lf 131957436039342)) (node (node (lf 101715631349909) (lf 835668) (lf 101715631349909) (lf 101715631349909)) (lf 93696104730989123407757334) (lf 62127843434513) (lf 114852675792886373586534460)) (node (lf 35736342732825) (lf 104466155389082) (lf 53332287234073) (lf 141304224751809))))) (node (node (node (node (node (lf 1106053) (lf 141303956250817) (lf 1106053) (lf 1106053)) (lf 35736342700049) (lf 68723570860085) (lf 136904298930329)) (node (node (lf 40134926082057) (lf 3506485) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 105015642808479) (lf 2900070)) (node (node (lf 82209907356971112272592904) (lf 3408249) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 62125695688721) (lf 7969930299079227113608) (lf 111225898279995991999184976)) (node (node (lf 7969714099905612644488) (lf 15033172054) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954168982) (lf 53331750395921) (lf 140754468700348))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 106113677893777) (lf 103916399665309) (lf 139103322218701)) (node (node (lf 1155085) (lf 3408201) (lf 1155085) (lf 1155085)) (lf 12483674283) (lf 141300197744829) (lf 66527500755017)) (node (node (lf 46730922074117) (lf 3506559) (lf 46730922074117) (lf 46730922074117)) (lf 97318524493969) (lf 7315628109) (lf 9445818463007429755056)) (node (lf 18143888187405) (lf 35737953542169) (lf 123709085556881) (lf 141304358887647))) (node (node (node (lf 4764852231) (lf 3522841) (lf 4764852231) (lf 4764852231)) (lf 99517145063557) (lf 35738356244511) (lf 52232641437727)) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (lf 26941189316623) (lf 42336097181701) (lf 68727060930637)) (node (node (lf 30238650343447) (lf 11274977320) (lf 30238650343447) (lf 30238650343447)) (lf 32439284441139) (lf 5436465223) (lf 70926621024345)) (node (lf 52229017165839) (lf 101717107875993) (lf 7852433429) (lf 70927023808609))) (node (node (node (lf 1122313) (lf 3506473) (lf 1122313) (lf 1122313)) (lf 96218610196615) (lf 106115691405495) (lf 106390194929471084095537232)) (node (node (lf 43433863536647) (lf 3539297) (lf 43433863536647) (lf 43433863536647)) (lf 131404458745999) (lf 113812943986823) (lf 69826572574799)) (node (node (lf 100066162565254) (lf 12482953274) (lf 100066162565254) (lf 100066162565254)) (lf 103366442524820) (lf 13893165199) (lf 140754200232120)) (node (lf 18144022470681) (lf 67624059232307) (lf 53332287348761) (lf 141304359002353)))) (node (node (node (node (lf 1409359877) (lf 9482770506747171569856) (lf 1409359877) (lf 1409359877)) (lf 88521357631641) (lf 35738221912093) (lf 136354476007576)) (node (node (lf 92919001325703) (lf 3473719) (lf 92919001325703) (lf 92919001325703)) (lf 6789194545579406164104) (lf 7084410014100092207262) (lf 7047274535)) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605713) (lf 8560262142083443753096) (lf 111225898279995991730552880)) (node (node (lf 7969822190145161560200) (lf 16643981398) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 62127843385361) (lf 70927023726687))) (node (node (node (lf 13221601413) (lf 3522823) (lf 13221601413) (lf 13221601413)) (lf 123705863905425) (lf 106115557138589) (lf 138553499295948)) (node (node (lf 24740957921293) (lf 3539273) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307651596) (lf 141300197744801) (lf 66528037642281)) (node (node (lf 46732801187861) (lf 8993275910) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849681) (lf 14027432133) (lf 68727329169461)) (node (lf 85837127663781805736280084) (lf 66524279119897) (lf 132505178546321) (lf 140754603065566))) (node (node (node (lf 79187223900077411688054791) (lf 3440925) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 98967590576260) (lf 69823350956087) (lf 123710025097375)) (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (lf 91277957943850287122169870) (lf 13691846853) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 11543429164) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 6375989319) (lf 113643749955258445950943320)) (node (lf 86441664234464075638292494) (lf 106115288703129) (lf 7986683991) (lf 70927023611969))) (node (node (node (lf 22541666164743) (lf 3391789) (lf 22541666164743) (lf 22541666164743)) (lf 100066833784966) (lf 106115691372719) (lf 106390194929471083827036192)) (node (node (lf 113809185431687) (lf 3457383) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 1646665) (lf 61029808201775)) (node (node (lf 84626873552489231146975240) (lf 13422477384) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638441930775) (lf 8781650092566125265038) (lf 2072701)) (node (lf 18144022437905) (lf 67623924883483) (lf 53332287332425) (lf 141304358969569)))) (node (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (lf 106113677910169) (lf 68723570810925) (lf 68725987057749)) (node (node (lf 92918464454789) (lf 3375425) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 96716463925156082222497824) (lf 7986798663)) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446953) (lf 1679437) (lf 132507057856689)) (node (node (lf 102815008792731) (lf 139646433280086) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 114912858284177) (lf 69827243728959))) (node (node (node (lf 7231862348606289805445) (lf 3457297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624773776) (lf 139101174472861) (lf 1826911)) (node (node (lf 42333143932933) (lf 3490125) (lf 42333143932933) (lf 42333143932933)) (lf 103915728511141) (lf 7121298999747529801888) (lf 136905372803241)) (node (node (lf 99516071190661) (lf 10201235480) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 14832738501) (lf 66528440148023)) (node (lf 103914386186389) (lf 66524279021593) (lf 5973385285) (lf 1153061708313116862))) (node (node (node (lf 13355786375) (lf 3440927) (lf 13355786375) (lf 13355786375)) (lf 30239321546759) (lf 34638576148527) (lf 123160269275294)) (node (node (lf 17043571204103) (lf 3539287) (lf 17043571204103) (lf 17043571204103)) (lf 131403519221927) (lf 1630279) (lf 138554573168844)) (node (node (lf 47832446984199) (lf 95664357425198) (lf 47832446984199) (lf 47832446984199)) (lf 64325255864357) (lf 7449731087) (lf 113643749955258445145505848)) (node (lf 86441664369572064459407374) (lf 136901614280857) (lf 6376054807) (lf 70926889525345))) (node (node (node (lf 22541129293829) (lf 3359023) (lf 22541129293829) (lf 22541129293829)) (lf 57727649128457) (lf 140200686117039) (lf 123709890961569)) (node (node (lf 96217938911367) (lf 3408241) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622125) (lf 99135754491495030974873608) (lf 140203773255855)) (node (node (lf 84628054252200188107210760) (lf 13825130574) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855654) (lf 44535523123217) (lf 68726792364093)) (node (lf 53328528793617) (lf 104466222637226) (lf 48933972287513) (lf 141304358772929)))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 123708011454623) (lf 106115557187757) (lf 68725987057693)) (node (node (lf 110512261111941) (lf 3506497) (lf 110512261111941) (lf 110512261111941)) (lf 163831125229611) (lf 96718788228421268019740704) (lf 1908841)) (node (node (lf 15944596496389) (lf 3359103) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783085) (lf 5436448781) (lf 9445818464107210014896)) (node (lf 1286173) (lf 31339772715033) (lf 123709085556937) (lf 115457138711704186634747966))) (node (node (node (lf 2617319431) (lf 3408153) (lf 2617319431) (lf 2617319431)) (lf 29139809902597) (lf 139100905906333) (lf 69825498701903)) (node (node (lf 95117487743109) (lf 3457359) (lf 95117487743109) (lf 95117487743109)) (lf 8707655931444491223180) (lf 9445602264933327044768) (lf 136355549880488)) (node (node (lf 98966248267908) (lf 85768752775196) (lf 98966248267908) (lf 98966248267908)) (lf 132504104607913) (lf 14832738445) (lf 65427854778423)) (node (lf 8117414157133615939724) (lf 136901614297269) (lf 7852499029) (lf 70927023841393))) (node (node (node (lf 11208417415) (lf 3375401) (lf 11208417415) (lf 11208417415)) (lf 56628540203047) (lf 34638307647519) (lf 70925010329693)) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (lf 131403384971431) (lf 56629748359175) (lf 1957999)) (node (node (lf 100615985488007) (lf 12214517814) (lf 100615985488007) (lf 100615985488007)) (lf 93091568025198314593222676) (lf 16040730831) (lf 141303956054201)) (node (lf 7010483411371519295630) (lf 136901614182553) (lf 103367511432038939215052822) (lf 70926621089857))) (node (node (node (lf 40134925950981) (lf 3522863) (lf 40134925950981) (lf 40134925950981)) (lf 89464347826474012186542088) (lf 140200551866551) (lf 9445746397716005191840)) (node (node (lf 927837191354310790) (lf 3506545) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941189333009) (lf 128106595147913) (lf 139654017433774)) (node (node (lf 119307817394325) (lf 16107044948) (lf 119307817394325) (lf 119307817394325)) (lf 93696104730988573316399126) (lf 53331750395977) (lf 141304224653501)) (node (lf 53328528777241) (lf 1548349) (lf 66526963769369) (lf 141304224686305))))) (node (node (node (node (node (lf 1097860) (lf 141303956119745) (lf 1097860) (lf 1097860)) (lf 53328528744465) (lf 35738221977645) (lf 136903761928345)) (node (node (lf 84122371432583) (lf 3522869) (lf 84122371432583) (lf 84122371432583)) (lf 101716705222823) (lf 140200551833775) (lf 7449944167)) (node (node (lf 82209907429028706310520840) (lf 3424633) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 35737416605737) (lf 8560226109437932765320) (lf 111225898279995991999184944)) (node (node (lf 7969822190145161576596) (lf 123152148201558) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167352037526) (lf 62127843418129) (lf 139104060407996))) (node (node (node (lf 13221568645) (lf 3424519) (lf 13221568645) (lf 13221568645)) (lf 123705863938193) (lf 139100906021037) (lf 123709890863261)) (node (node (lf 15944059559941) (lf 3424585) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 106115691389105) (lf 66527500754985)) (node (node (lf 46732801155093) (lf 3539327) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 6241755149) (lf 68727597867093)) (node (lf 33537319477269) (lf 66524816023605) (lf 132505178579089) (lf 141304358887615))) (node (node (node (lf 2617434119) (lf 3293467) (lf 2617434119) (lf 2617434119)) (lf 99517413499013) (lf 69823350956091) (lf 69825364418591)) (node (node (lf 95118293049477) (lf 3473749) (lf 95118293049477) (lf 95118293049477)) (lf 61026184060943) (lf 46734143692805) (lf 68727060930605)) (node (node (lf 47830836387863) (lf 11274993704) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 6376005711) (lf 70926621024313)) (node (lf 52231030448159) (lf 136901614297257) (lf 102762974726248130400518164) (lf 70927023808577))) (node (node (node (lf 13745036271623) (lf 3522857) (lf 13745036271623) (lf 13745036271623)) (lf 100616656707719) (lf 106115691405487) (lf 106389051217826615441096736)) (node (node (lf 43433863667727) (lf 3195235) (lf 43433863667727) (lf 43433863667727)) (lf 7010555477762724118670) (lf 13826064583) (lf 62129856700463)) (node (node (lf 1253401) (lf 12885590080) (lf 1253401) (lf 1253401)) (lf 101167217803412) (lf 16040845519) (lf 136904768684216)) (node (lf 18144022470673) (lf 33539064422427) (lf 66526426882121) (lf 141304359002337)))) (node (node (node (node (lf 2483101701) (lf 3391749) (lf 2483101701) (lf 2483101701)) (lf 88521357631633) (lf 68723839311917) (lf 136354006106264)) (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123428) (lf 1581121) (lf 7986864231)) (node (node (lf 6493974569610265067656) (lf 3539321) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 647245) (lf 111225898279994892218925104)) (node (node (lf 1269787) (lf 16912449622) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 62128917192721) (lf 70927023726655))) (node (node (node (lf 11074183301) (lf 3375377) (lf 11074183301) (lf 11074183301)) (lf 123708011454617) (lf 139101174472885) (lf 123160135041180)) (node (node (lf 42333143965709) (lf 3391821) (lf 42333143965709) (lf 42333143965709)) (lf 90673421238059478307602444) (lf 141300197728441) (lf 62129453998121)) (node (node (lf 46732801122309) (lf 8993292294) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766697) (lf 14832771277) (lf 69827109511271)) (node (lf 85837127663781805736280076) (lf 35737953443865) (lf 132506252353681) (lf 140754603065534))) (node (node (node (lf 9597689991) (lf 3490077) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 35738356146207) (lf 140202833862815)) (node (node (lf 774704907479523460) (lf 3424599) (lf 774704907479523460) (lf 774704907479523460)) (lf 91277957943850287122137102) (lf 112163609419908) (lf 139104396091565)) (node (node (lf 30238650327047) (lf 94564845797420) (lf 30238650327047) (lf 30238650327047)) (lf 64324987412501) (lf 5302181903) (lf 113643749955258445950943288)) (node (lf 86441664369572614550798358) (lf 136902151184565) (lf 5973401623) (lf 70926889590897))) (node (node (node (lf 40133852209159) (lf 3440941) (lf 40133852209159) (lf 40133852209159)) (lf 100067236438150) (lf 106115691372703) (lf 106390194929469984315408416)) (node (node (lf 96217938927759) (lf 3506535) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959233624260750) (lf 57729796874249) (lf 140203907735759)) (node (node (lf 84628054144109948558278664) (lf 13690896460) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772698647) (lf 1712209) (lf 68727732084845)) (node (lf 35736342749209) (lf 94905178124558541550600218) (lf 66526963769429) (lf 141304358969537)))) (node (node (node (node (lf 4630618117) (lf 3457285) (lf 4630618117) (lf 4630618117)) (lf 123705863954585) (lf 68723570810909) (lf 53332555767837)) (node (node (lf 110510650499205) (lf 3408193) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034107016) (lf 96718788228421268288241712) (lf 7986798631)) (node (node (lf 7674638256168252850312) (lf 3416479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 5436448837) (lf 141303419314353)) (node (node (lf 10604478619) (lf 1144052852273938518) (lf 10604478619) (lf 10604478619)) (lf 35737953558569) (lf 132506252353743) (lf 69826975227967))) (node (node (node (lf 1105927) (lf 3490065) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 103915996946589) (lf 53332690001999)) (node (node (lf 42334217674757) (lf 3359055) (lf 42334217674757) (lf 42334217674757)) (lf 130304007577741) (lf 9445602264933595545776) (lf 132506789159081)) (node (node (lf 99516339626117) (lf 10201251864) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607917) (lf 15906480325) (lf 69826975162455)) (node (lf 121506572181645) (lf 106115288719541) (lf 7852466261) (lf 140203706269886))) (node (node (node (lf 10134610055) (lf 3473695) (lf 10134610055) (lf 10134610055)) (lf 56628540153895) (lf 69823216705591) (lf 139653010940062)) (node (node (lf 25839664226311) (lf 3318163) (lf 25839664226311) (lf 25839664226311)) (lf 131404458762415) (lf 56630151028807) (lf 138554573168812)) (node (node (lf 87421443301511) (lf 12080283700) (lf 87421443301511) (lf 87421443301511)) (lf 33538661720085) (lf 100949364644900102929432590) (lf 113643749955257345633878072)) (node (lf 122606352326807) (lf 106115288604825) (lf 7986667591) (lf 70926889525313))) (node (node (node (lf 40133315338245) (lf 3440943) (lf 40133315338245) (lf 40133315338245)) (lf 89462576903014139050622984) (lf 140200686117023) (lf 141302345441441)) (node (node (lf 113810124955783) (lf 3441009) (lf 113810124955783) (lf 113810124955783)) (lf 26941189365777) (lf 99135754527523827993837576) (lf 139654084813006)) (node (node (lf 84628054252200188107194376) (lf 704596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855638) (lf 62128917192783) (lf 114852675792889672658419804)) (node (lf 53330676293663) (lf 104466222637210) (lf 66526426865689) (lf 141304224751857)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3522821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88521223381137) (lf 106115557187741) (lf 68725718556749)) (node (node (lf 92919001391241) (lf 3522881) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 96718788228420168508112928) (lf 66528037642343)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526737) (lf 6241755205) (lf 8892402629997261095088)) (node (lf 15944730714125) (lf 66524279136297) (lf 132505178579145) (lf 115457138711704186634616894))) (node (node (node (lf 4764803079) (lf 3424537) (lf 4764803079) (lf 4764803079)) (lf 29140078338053) (lf 9298023808193998979228) (lf 53332689936415)) (node (node (lf 112709673787525) (lf 3490127) (lf 112709673787525) (lf 112709673787525)) (lf 8707709976289488486540) (lf 9445602263833815416992) (lf 131957033337000)) (node (node (lf 98966516703364) (lf 10603888670) (lf 98966516703364) (lf 98966516703364)) (lf 132503030800529) (lf 15906480269) (lf 13798732086115580952630)) (node (lf 8117414157133615890572) (lf 106115288719529) (lf 6241820693) (lf 70927023841377))) (node (node (node (lf 13355901063) (lf 3408169) (lf 13355901063) (lf 13355901063)) (lf 56628003266567) (lf 69823216672815) (lf 53332690018385)) (node (node (lf 43433863553039) (lf 3473761) (lf 43433863553039) (lf 43433863553039)) (lf 131404458746027) (lf 56630687948871) (lf 69826572574823)) (node (node (lf 86871620378758) (lf 100062403936310) (lf 86871620378758) (lf 86871620378758)) (lf 101716973625493) (lf 14027448463) (lf 136904835801273)) (node (lf 8191210140627843104910) (lf 9150449853405433594024) (lf 1777753) (lf 70926620958785))) (node (node (node (lf 22541666230281) (lf 3375413) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582280) (lf 105015911243935) (lf 9445746397716005126304)) (node (node (lf 26940249612303) (lf 3539313) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688745) (lf 128106595131529) (lf 1974385)) (node (node (lf 101715631349897) (lf 16643981396) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091751) (lf 62127843418185) (lf 139104127525053)) (node (lf 35736342732817) (lf 35738222026805) (lf 66526426767385) (lf 141304224686273))))) (node (node (node (node (node (lf 1089541) (lf 141303419248833) (lf 1089541) (lf 1089541)) (lf 53330676293657) (lf 35738221977629) (lf 136354476007624)) (node (node (lf 92918464454791) (lf 3359031) (lf 92918464454791) (lf 92918464454791)) (lf 128104984289447) (lf 140200551833759) (lf 7986815079)) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941055115281) (lf 8560262138234951729288) (lf 111225344864161882050265136)) (node (node (lf 7969822186296669536392) (lf 835670) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552431766) (lf 62128917192777) (lf 1153060608667254972))) (node (node (node (lf 10000375941) (lf 3457287) (lf 10000375941) (lf 10000375941)) (lf 123708011454621) (lf 139100906021021) (lf 139103322218653)) (node (node (lf 24740152582149) (lf 3457353) (lf 24740152582149) (lf 24740152582149)) (lf 33538393350157) (lf 106115691389089) (lf 57731273269289)) (node (node (lf 29139004465157) (lf 8859058180) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783057) (lf 7315496973) (lf 68727597867061)) (node (lf 85835946946058649289785356) (lf 31339638497305) (lf 132506252353737) (lf 141304358756543))) (node (node (node (lf 4764917767) (lf 3375389) (lf 4764917767) (lf 4764917767)) (lf 94569275629700) (lf 35738356211759) (lf 69825364353055)) (node (node (lf 112710479093893) (lf 3490133) (lf 112710479093893) (lf 112710479093893)) (lf 61027123585039) (lf 46734412128261) (lf 62129722466349)) (node (node (lf 30238247673863) (lf 95669054717996) (lf 30238247673863) (lf 30238247673863)) (lf 33538661834789) (lf 7449747535) (lf 70926620893241)) (node (lf 17044242358287) (lf 136901614297241) (lf 6376071255) (lf 70927023743073))) (node (node (node (lf 22541129293831) (lf 3309867) (lf 22541129293831) (lf 22541129293831)) (lf 100617059360903) (lf 106115691405471) (lf 106390194929471084095537184)) (node (node (lf 87420906365063) (lf 3359079) (lf 87420906365063) (lf 87420906365063)) (lf 8781442908838841073806) (lf 13423403142) (lf 69826438291535)) (node (node (lf 31338296188951) (lf 12885606464) (lf 31338296188951) (lf 31338296188951)) (lf 103366241058964) (lf 14966972559) (lf 1153058409375531192)) (node (lf 35736342749213) (lf 34638576050203) (lf 48934106505241) (lf 141304359002305)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 123705863954589) (lf 68723839311901) (lf 1810525)) (node (node (lf 110512261111943) (lf 3522871) (lf 110512261111943) (lf 110512261111943)) (lf 8560081976655523119240) (lf 35737953509409) (lf 7449927751)) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672337) (lf 1695949) (lf 132507192074417)) (node (node (lf 32437673631771) (lf 17046683734) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813353) (lf 123709085573321) (lf 70927023595583))) (node (node (node (lf 13221666949) (lf 3408145) (lf 13221666949) (lf 13221666949)) (lf 123708011454609) (lf 106115557073053) (lf 138553499295900)) (node (node (lf 42334217707533) (lf 3440973) (lf 42334217707533) (lf 42334217707533)) (lf 103915460059277) (lf 141300197728417) (lf 66527500509225)) (node (node (lf 86321931657349) (lf 9664364560) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 15906513101) (lf 66528440279127)) (node (lf 85837127663780156267462668) (lf 66524816023593) (lf 712789) (lf 140754602934462))) (node (node (node (lf 10134560903) (lf 3522845) (lf 10134560903) (lf 10134560903)) (lf 25841275035655) (lf 69823350956079) (lf 140202699514015)) (node (node (lf 918828892453707908) (lf 3473751) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943849737030778894) (lf 13423386756) (lf 132507057627309)) (node (node (lf 47830836371463) (lf 11677630510) (lf 47830836371463) (lf 47830836371463)) (lf 33538930286613) (lf 7449862223) (lf 113643749955258445950812216)) (node (lf 86441664369572614550798350) (lf 101716973658265) (lf 6376054855) (lf 70926889590881))) (node (node (node (lf 40134925950983) (lf 3457325) (lf 40134925950983) (lf 40134925950983)) (lf 1384489) (lf 140200686117047) (lf 123710025179297)) (node (node (lf 113810124972175) (lf 3539303) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 99135754527527676485877828) (lf 140203907735727)) (node (node (lf 84628054252200188107210772) (lf 13690912844) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638307581975) (lf 53331750412361) (lf 68727732084797)) (node (lf 53328528793625) (lf 103916399583387) (lf 53332287332377) (lf 141304358904033)))) (node (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 106113677910161) (lf 68723570745373) (lf 68725987057741)) (node (node (lf 92919001325701) (lf 3440961) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 96718788228421268288241696) (lf 6912794663)) (node (node (lf 7674638256168252833928) (lf 3441021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 6241787981) (lf 141303419117745)) (node (lf 12483526811) (lf 35737953558553) (lf 123709085573265) (lf 69826438225983))) (node (node (node (lf 1006706695) (lf 3522833) (lf 1006706695) (lf 1006706695)) (lf 29140078370853) (lf 139100905971885) (lf 69825498701911)) (node (node (lf 42334217805837) (lf 3408207) (lf 42334217805837) (lf 42334217805837)) (lf 130304812884109) (lf 9445602264933595545760) (lf 136904835670185)) (node (node (lf 85772108734596) (lf 10469670940) (lf 85772108734596) (lf 85772108734596)) (lf 132503030833297) (lf 13758931085) (lf 69826975162423)) (node (lf 6936696433977169445004) (lf 101717107974313) (lf 5973385237) (lf 2105473))) (node (node (node (lf 11208351879) (lf 3490079) (lf 11208351879) (lf 11208351879)) (lf 56627600613383) (lf 34638576082975) (lf 139652943691934)) (node (node (lf 43431850270727) (lf 3375457) (lf 43431850270727) (lf 43431850270727)) (lf 131403519221903) (lf 43435608825863) (lf 131957301805228)) (node (node (lf 100615985504407) (lf 12080300084) (lf 100615985504407) (lf 100615985504407)) (lf 64325524299813) (lf 14027448519) (lf 141303956185305)) (node (lf 122606218043535) (lf 136902151184553) (lf 5839052823) (lf 70926889394241))) (node (node (node (lf 22541666164741) (lf 3457327) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678582308) (lf 105015911309487) (lf 9445746397716005191888)) (node (node (lf 113811198697607) (lf 3457393) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688749) (lf 99135754527527676485877768) (lf 139654084812974)) (node (node (lf 101715631349911) (lf 15033172052) (lf 101715631349911) (lf 101715631349911)) (lf 93696104703966975552176150) (lf 53331750412305) (lf 114852675792889672658288700)) (node (lf 18143888220177) (lf 103366643761306) (lf 66526963769417) (lf 141304224751841)))) (node (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (lf 106113677893785) (lf 139101174472891) (lf 51132995575837)) (node (node (lf 110512261177481) (lf 3547567) (lf 110512261177481) (lf 110512261177481)) (lf 11678351531) (lf 106115691421873) (lf 62129454243913)) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 7315497029) (lf 9445818464107209818288)) (node (lf 51129237069845) (lf 66524279136281) (lf 114912724066449) (lf 115457138711701987074490430))) (node (node (node (lf 1543626759) (lf 3473689) (lf 1543626759) (lf 1543626759)) (lf 99517413531813) (lf 1564735) (lf 69825498701855)) (node (node (lf 95118293082253) (lf 3539279) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 1613893) (lf 136355079848104)) (node (node (lf 1237015) (lf 10603905054) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 8707854109071898083468) (lf 2039929)) (node (lf 1302559) (lf 106115288719513) (lf 7852433477) (lf 70927023841345))) (node (node (node (lf 13356032135) (lf 3424553) (lf 13356032135) (lf 13356032135)) (lf 56628540137479) (lf 69823216672799) (lf 53332689952801)) (node (node (lf 25840603750407) (lf 3490145) (lf 25840603750407) (lf 25840603750407)) (lf 131403384971407) (lf 56630151012359) (lf 62129856897103)) (node (node (lf 100066162573463) (lf 1144014369366655030) (lf 100066162573463) (lf 100066162573463)) (lf 103915996881045) (lf 14966972615) (lf 140754200363224)) (node (lf 8191210140627843072142) (lf 9150449853405433495704) (lf 53332287348809) (lf 70926084087873))) (node (node (node (lf 40133852274697) (lf 3391797) (lf 40133852274697) (lf 40133852274697)) (lf 89464347826477860678565896) (lf 140200551866543) (lf 9445746397715736690848)) (node (node (lf 26940249612301) (lf 3211639) (lf 26940249612301) (lf 26940249612301)) (lf 35737416622097) (lf 128107668971721) (lf 62129722499121)) (node (node (lf 119309428072601) (lf 16912449620) (lf 119309428072601) (lf 119309428072601)) (lf 101717107859607) (lf 44535388905489) (lf 140754468831452)) (node (lf 53328528777233) (lf 35738222026781) (lf 136904298930377) (lf 141304224555201))))))
set_option maxRecDepth 524288 in
private def p47811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282411f89490616124c44a8899101e205c4358833055a285c085851916d325c45b3c50f12d928261fd8979124e250c12386a5086e28243e8897e856716dc4ba85cd0b96005c005897907160acc4be85e112ee08b410a822112ca24f449b812712aa0f3c1dc894312b20c44352825508922d965ae827e85670e2c00b800b12f20f641ed83d3078e25944a1895512b20c4412a812704ea24dc42d820b104624f4443844906f105de00185b702321774042892712ea05dc0c38183045608744bb89370bc2049c4be83d312a905de2db81190006249c005801716c225a45b18975010a177402e80550a0614245338b590a6e08ac10e8177022225dc49b85e1024e25f44aa86b706ca0d8c159824696c7164c2cf851096c325d42e685cb12f202142ee85e50bbe25f44bb822b0306062c0aa815907160f641ed893d12b225944a1825508921a9c5afc27b16bb0de457a885a96b7165c2d1851095d7217c57582ac96b3140c5338b578a6e043a5aac27f10b6217c4118813110e225c1a4c3750692124a5a9c47105d52d461e8823f05292d3e10c8114969b24245a5ca970e152d260ac8386968f03045054b4581862d0a59bc3db166d2d0e19f85a5022d2cf60618b3c967f167c29e8535167e04425a0c59f1416045429b8b3f80b2141259ec33314152cee33c86810fe6195a52fc0e9064e297c298811496730c8459bc26305252cd656d8754948f0f6c5234b338d2a1d4a598c6250a7d2cbe061832f02212cb611f828a9657138c58f4b2982de2c9e409883c964b278c3354b23867e166408a4b2184c60a2a58fc4d10a092c4600180bd04522c4258ec6cf0a7d2c6e35082770d221c2a58cc117065603ea58bc62514752c56407887f06b52c4e19282ea870f11ac1c34b11821e045c19380fa961f1bc43904b0d8cfe19e43ff8630961709041474aed86720f541148aed05292c264348850960f214448e884693f3204c4fc4b0590a22c0e48e88d6960321ac57fc91511e52bf633f86790eb21fdc0c58afb825e18c257cc18b03060efc0b14af792022bd648e888695e72a3442d4af18ac6140a434c91d10d12bbe2dc866c95db00a42ae4aeb920e21b2574c2230ab92b861928ae09183203c46085c495cf0454298810c95cb1ba434c4ae386462b86131828e95bf1b843854add8ea62b6e40f890c95b303ac19c8ad7845e165c08a4ad58892125a569c4e90a092b4640d884c959f09841754acd817a08ac2d1811695971d5453d866c9593207c41b4ac7825e00ca562c1430e6205bc3a98ac3908223844854ac1817a2afe2d1822f157b0ce408b4abb906a238447d4ab994e2125a558c59704562ac255bc853156b241c4444ab38b2e08bc558c0f102292abe40d8834955b29ac3854aab81721572554ca4f11e92a9e546882c8aaf141c2ab850a954b208c41c816e95471f743aa4aa18e162a7e54b8898953b03c40884a9b8cda1c3454cc8dd152f23e447b4a958bda1f6433685bb0ea92a4e21782be952303a41338060951f205c43b4a8d923a21ca545c7dd089a126a544c22d077e0622543c22903012a1608885690e392a0e34784ee9503185453fc7550b8a29f64818915118129ee52788da94f3244c53bc915120529d620d82a294e7126c538c81f113929be1e5818a94db207c43d4a6b903e23f2534c91d1201299e268850294cb17b43ec87290ea9298e22487df093529864d9883a94bf03a4193810c94bb1cc43a94a5b8b861d5252cc87714af23e442a4a2d945a21ca52ac66d14a7226c528c8e111bd293e48389048abb04342ae8116949b126c525ca2d110d275e4eb88489493214c48388cc948f08ac0c44a45923a23c2521c223142604324cfc99f10c129060128004947f229451ec90711e928ee11285a30d0128e619d8292884f0f540c441b9837a06e42138198946f157c2ab8678946b0c441ca810b092628ce41988f9113128c602581011437286c4104a2f82a211240e8849b10a228b648e88929457054422d81d2945306e40de841d0331289e1008407092e0d6c44a8a25922a21fa511c6b70ec9288629584d0943f04242aa882d123a22d250ec851143724744164a19820626ec27b4a17820215240854a15844e06f2509c089012a0012508c6350aee283e33589c7021128361d7807304fd282e08b804d022528260fe831100e609fc4e8849c940f2184502c8f9121126661898998940724544354a01821627fe00e882f13fb245440649fb8d9627ba4fcc9050ea527de1cc87330ea527d61cc873302a61d4c2ed890113e7247446549f18d96188c3fd877e93df10b43fe878093db10b43fe878293d7218c4f4c8e11151279e4d8879e93cb219433489e3903e238a4f0c8f91065277e424891511b127762fb856f09f1276e192871c93b321ac4ebc9151129275608d817493a7126c4e8c85f139f241c44b49cd934e19aa4e5c08f0a092726084866d138f20cc47c88dc938b206c46f89c38cce151433649c184020ebc24e49bf84ee00ec13f49bd821213cc4ddc8a51373241c41849b7906226d6483885e9367245442449b191ae26be48e891a90df205c43749ad907a241c46d49ab91c6072c40f8858935313e44d3c8db134b241c45249a3886e0afa4d0c8a7133f23e441f499d8a8214424cdc30d13331c342a387048dcb0c04372870a932f0cbc12080bb057d) (q (ReplayFast.packedGroup 6 0x24bc1158b898cfe2e1e2b3855f021e2ade01585029463143c4b6838b1256286c4ac8a31030619fc32581629463078410a893d01a62ada50dc97509c20f0c50d89430306095c033831103c20854110893d126e034c0568a3094af001404c8b750962143c4b6838b12ea24ac270878d125e295c0c181e1042a088449e893701a602b455b89590786250c12b8067062228c255bc25f08920de455b81d096eb166c2c7851094af24ac50d81630f6e001404c84b116ea143c325856114ae25b250dc3c3078e286c5c2c9430d4a25f252bc7b7071624ac4ac816304be295c3428b8112f61fbc4c0844b06f21e7c4448b83920e247a5c0c69d0d4225f41ed894294af097c3db838b12ea138452b894307b60f3c4be8955170625ec18b8b8097071edc3f787fb130225fc225872706f22bdc3a64b818b0a2dfc37086dd129e260424487b496eb001404c84b10a1e25b41c5897512561384284869b143625640b1825f0c96295c4a186b512f60c5c2c28b7516ff1a643858b7d948a239a5bac6db0dc215ac07c894e94af019c1594a1b871625d427083c302ae250c49e825700ce0c4406987478e8e09f24dfc91d10411e360028099045616a40c184b1069a058c1e183c70f1a00ac08b810f0ac6142438ac7150d751e362ab85030d76158c38a81148963001428884e90992140a1a6c0ef022a043c01585570eb21c54144c2890d75075e0ce838b02ee001408c85b716e602644ba85cd0b9624ac2ee83d907aa0f2c1df897d128625544ac85e112ee08b40c18163069a24bc2d481d70cfe19e425887ff159a045c05c863083af192c0eb85110b4f02f4087434d84ae1a944ba84e100ce10f41a6827d04f60c541a5897b06ee169c445867f102e192c413897101ae012a1a6c85b10c2208c40b888711ce24241bc83770d3210fc1a686db0e9a1eb43c68980887b201c3f9897b13020c5436e835584fa1a640cfc85b123a239a0cec177000a04642db8b73013225d42e685cb0b8e24ac27085dd0316061c0f0819d12ee17844be87630eca288c34d86b1128625ec12b819f12ca08a4109892f127a019c2c683150879067e495825712ea138408c8313033e0fec5ba8363126e255410e820b07420d54497893d137e019c069874790c60b66025881b1051067e189892b04ae1edc4bb81e1000a02644ba84e105b224f40cf8937043a24bc033858d087b034c0258a1b02110b660f0821102ae24bc4ac8067072a0b4624e89d104f9067e0cd8313091a24ac12b87b712ee07844ba84e1000a046449e8163046606545b1874705a207440e6849901c2067c44d89711036143c46f896d0b0219a2168c48d087e110c228844d070225844c0894f07ea0fe43f082d105b20a74088843d00520d923a3c31310a2214c4118813112623a424c849d0d3210fc221844d07421b7c1c08961129e25544b883f901e20d9416880290221067608c8177000a16dc5b980990bba062c0f0818712ea17342e3892b09c208ac1168215044224bc4b2893d02c624dc0698b750e8e250c12b8067062228c4025819d104e295c0e547478b6e1774511897d16f21d1c1778317061625ec4a486b516f7090414a47478b6e25d42e685c703a22144411889302322ddc3a3849296eb0fec2038b7496f310fc226838104c2253a5bbc1d110a2208c449849b09320e941fd8b7586c625525b9c9750b9a172c2e380050bba25a42f285df12fa25dc5b9876316e220143fb87eb012e25944bf8981031607841158215044224bc49e893708a2103c5b64b73925600141c583d9078e0f6c4b289591286095403786a7056624bc048822b0306058c0be882310b609f417782f9159a253c558851082fb25d42708821110e239c02583790d32154c21f844b0db605f2159c25512ea1384188827d10b6208c410888711ce012c1bc869901a6035c21f844b0db624f40bec9711302192c3da41778b6e177400181770566018c027808b011a01345b98927125e25d44a18969002e172c2e686a70bca177c4be897716e20e2c0be83d907a60f1c4b2895512b20c44093825510d609fc49b893d10b6208c4438379087e11040ed819312c12dce2db897896e31d8c3b288010d792dbe4dd810a96cb14442c78a6696ab166c1a4c6250d010ace0bb80030b6e04642ee8927125e25d44bc800b002e172c2e485cd0566060c0c5815500ba05641c5893d12b221ac4be85e50bc225a44bb834912ca0f544a186a504aa09ec42d8823110e239c1bc8699087e117c36d89810fe61eb21a4c9270016005c435897d071625e422481f116aa250c1e7895506920c5c4bd86b50b4e14221a4c9270022002c5b2882d1066208c40b888711320d225b2ca17021625c42b6850f14cd2d5618886a504aa2d92435c38b12f20f641ed896512861124188825516ba09d2159c5b712ea17342e58003124e005c0058177125e04642ee81e10566061c0aa8159127a2564435897d0eca1a6c5b78955024e24dc10f822112ca25dc224838d0bbe25a4511894306222d525b7c5dd0ec616dc49e81e112ea172c2e3892f02320d941b183fb095e25942248b6d12ee08cc2ef843512d2288c1234b6d8f6e25e440087eb12f6260418b86dd09322dae3cf8a09935e224a435c5b7124e0acc0f08011002e002c4ba81190bc225dc116822112ca24dc2248399024e25541b2836307f6) (ReplayFast.packedGroup 6 0x1894098867912aa0f74326823b130209fc373885b1046239c48d869917de1e7a5f8c943062225f4352892700e62f7c246838b17e225641ee8255026209f449b885f014a204c4188a1697e30e2c49383b912aa04f411d862504fe19e442d885f0c9a208c409898111ce225c373849b0d322fbe21f824d07112fb649389710a222f7c5f583110d4a01cc1c58b75127a07c438a89590772255409e823b0c4a2d5413f867910c2195c40b87e5121225fc393874c97d70c44352807303c2088410a8937127a029406d87150202256441883b91026255442f823b14192f860468b6512e214444be8003124e2f844a180730d4a2f944b2831117be0ebc5f3818903c2088410a8937127a029406d8715020225644188385102609345f4c85f04f92f9e188815517aa07c449e4be5811a2d942888b75045a062402e85090a061aec2998be3900e1a025f0c08d16ca14445ba8be112ca08b459dc42702aa0174281853316752f865ec8959011a2d944b8851116ea25d41cc8bdf17c206240aa805d127a14240f880db0d6a28bc18b897a97c325d40f08215127a036c22481d110a6204c4448a2f06f20bbc18b824d05261ad44bd4bdf8f6e1f443ed897f12f62f763118bdb8d961dfa5ecc15917af09941c249d193a2250c5c6c3db144527460468003124e01cc4e8897716ca25c45d6896506222e340f08221042a24dc49e80a501b6285c416882310a2074421f844912b20f1c5e34bb3900a1d8a5c6c08d06222e340c4876302aa056449e895903e21edc38a4b8d862202345b285110006249c039838b07a60f1c4aa89590476095413a886b10b624f44118155110e060c1bc813d08962d543f5898093a3023400189d1171a25941888b8b04122f540c4818307160f4c1e38b61027a256449e8255149a10fc220844712c22ecc4a74bd582aa056449e871512b12e361ec81890ec61d940ac87b710061fb434d895912f6260412a858d062a279636e8b7e93a3000c493807303c227444b283d9043e084c3b18937032a24f43db84af0956200c3f680a507ea25ec4c089610b1a0c5436e845902161e7c4d7882c93a3000c4938311171627444ac83c702b20e143b2824d04ce1a6c358894f12f61b842c68b7e93a30c440f0807304aa0e5438a8a4d127a112c1058981126e27444aa83d30ec61d943f087e90d3625fc4bd827d0c3616344f249d1880e08ec24e89d104e906d600189750b9a17242e585dd010a06d40f08229045608444b28977127a17842ef897d12d22d8c5c58b8d0eca142c28483c707b6134429b805912b2250c08882ef0e292e365c580030d361ac435b897b12860c4c5b0871512b205641c2824d00be099c533894f0a1e1b845c6471584aa0e5438a4b6187160f1c4ac82550e2b112452641b5810a000c49389750b92172c2e385dd0e2a25a42f285df12fa25dc5e88bd50ec60f4c1ed895512861af411d807b0b5a2d840da868097ab000c493896917a21a6c04287b70eb220143f5880103122dc44b2898112f6055402a81590dba24f44ac84490f3e247c40988e90d32096c4a7832315622b9c2884bd18eca1d7c1c583d907a60f1c1ed87b70fd620044b2895512b2250c4c0897b04aa08ec35386dd08960c4c13b879f135e216a38ac085000617745b187150a162d765ab84d08e2b17745e5838b0006249c4ba85cd0b92172c34d828912ee17844be83d907a60f1c1ed87590d6225944aa8959128625ec5c5825504760c4c13b8b8f16b90a265e58b63010a000c5b28511179e1a0433c87590e2a2f2428180e70a6e195c08b87ef05111c56042805917a204541e7871496af1424285805916ad2f4e042800316c6142428584d117a30214001805d00b2060c08780c102792f3e299853b0a06016408741b5800604f431281b5179b1444075810e97970214001818900ba01545e4cb6316b12f1e0ac8382978b0f2c5e1cb550d0204f4299818300ba140a5e0c107001204225b2c0030a1e138c5b24bbf875e126a5dec4490732126a5ddc435177304c41b14bb78fee189c3404bb58da218a43c24bb381e6064c0ed4bb1906a09fc40d8862975f1ac43af4bad900a0f643b14bab922a244a5d4c00501322dd42584ba7948a22d25d2c50f0ace19fc33c87f70c612e8e2b1810e95e32d8c2588af1021d2e86484874c82ef16dc499817712f12e7e410804a973b1fac326867e9737221c1bc4b998e1a2e2654c86688f1b001404c8b63096208ac0c5878d1711287606981d1143a04225cbc6490f55292e37987b4869b1ad4192828f069700c428541d79496125a0ceca070e9905de0bb80050b6e04642ee892b12ea171c2e585cd16e602640ce838b03ae259451889770bc225f41e983c707b625544ac894304be2e2c5c88b93149a10fc2248441127a25841a6892f00ce0d2c24e83fb080e0fd45cac193126d0d2e44988971046204c443885f06ee0d2c13a434d84220d325c9c00505de0c4417c8305125e253c4a48b6301762a742584b9183c208241a6892e971f10fc224844b127a26043d787ad0c9e1b6c5c6c9710aea2dfa526ca4d06f12e2e3db87df0ebe295e358897a869b001404c8b630962143c4b6892b078e256412f897509c2060c0b1834d01de1d7c08a810f0d361ac4177802b12f6140c3ef85810abe15845bf87ab0dba2602518c00501322dd42588a571462))) (q (ReplayFast.packedGroup 6 0x143c5cd867f0cf225bc4c787b7100e1ffc39689890c622bec4c6869d0dba04bc1ea86c30f1a1aec4a289310a12095c2c284d316f905f60bb85dd126625e44ba81b502fa259421e89690bca177c4be85e1975a25da21ec92b172600144ba85c90b96171c2ee8099146225f42f08977045a2ea45ba850f15f219fc33c88070ffe25ec3188afb0d3a04bc1c583d50f1a250c497806708792be65ba8ba9045a001404c855f0c96140c0178af897371fcc324867e96fb1a645be870297331b0436386c3129225fc21887ff0f012e4e126825d04be253c4ac83bf172311ac1c04a31800a026449583d9175a1d8c3b28a2312ee1edc40187f90fda1a6c4a1897b12fe260412b86dd17361a6441188e911ae23c4409891f0f322ddc5bf8a3105de0c5418481e1125e25245b18b8f8176045a5bbc56d0b022d9c2584a318e061dc4334417d92f206d4495800512ea17342e485cb0b8e17740be89770bc2177c4be89691716026442387630eca288c34d86b1128625ec12b8b93146e25c4287896d0b022dfc51886dd13021f844bf86c30c2e2e62518c1e1040228c40c54a378aea1b7c5bf4847800a02645c5892b07160f1c1ed89591286097c5c98a37149a112c4c08b6112f61a844234b618d621fa43af4847878e25641c58a4d089626041e98955171e1f844bf8409093a224c41188e70d321b6c36f884712e128de0028201172228c60978936908f0f6c4a183c712b20e2c5268b61087e24f41a5c64f0f6905f60da800512f225d42e685cb0b8e17740be897d0bca25a404c8ba916ea143c4b6834b1462009c017812f026605e42ab8503126e255451b8af10d36157c203860f0c6224bc33f81fd015a1edc3fd87e5036225ec4c0884916e6161436e880f11e61c2a1a5c97912ea06d40be897d0bca25a45ba8005013224ac2e685c90b96171c2ee88470d361d0c352869d0a16250c4bd8031005e0a541a5818b064a078410a894f127a037c2268b76908f2ea42878b75000a026449588471046239c5de897b0fb62dcc5df89810c922fc434c86db0dc21eac3da894f0fca10fc2428afb12b207841cc8a4c97e3093412e825f129e25642428380977f1b745cd4bbd908e208c4288ba90a1e25b45ba8005013224ac1a58bef13021f145cd8691177a009c017812f0266155c281893712aa1ad42af8563074a101c4a18bbf112a225c4078813109224145f8874d0ff61c9c4bf4bbf97de26043e28b7501322efc424880f10ba09f424e806703c2043c4974bbd800a0264495878d031624bc0f08215127a114406981d0908f2dd45d48005013224ac4238893177a25ec1a58bef13021f145df4bef8dda2fba1a5c00505de2e4c4a186b506960a525dfc50f16ea02645fa855f0c96140c284893d005e1ad4228818b128607845df4bf592da2fc43fd897f15f608545f9845112792bee0c58afb0cf12fce0f082210932103c49b4bf18cfe19dc0f0822b04420854307892f126e24f405680d308a206c45bb8407026625525f7c7ef172d2ef647888930fb62dcc5e186db0dc21b744a789810c921ed42448485127a058c4ac818903c22ef25e1cb730a1e25b45e18beb8a321c2a5b9c2ef06020c5c5b94bc38a1e25b438187050b0a0bbc1808b73925e2ac44a7417d925600144ba85c90b96171c2ee817d0ec61d943db87eb10021a6c4c0897b0dba0acc4b48b7316e200840168b9b104623c45e1869911d2204c48f8be78f3e10fc228844b127a25645e8c15707052f0e126825d0516253c17783230e16162c4974b9b91ce246c34c879f049a097c21f886b87022562159c763100225ec3f589810dba1fdc4bf87650d361edc4958ba91446143c4a1896d04ae0c4c361869916fa1c120bec00512ea17342e585c70bba05f404c8ba916ea28c4287802f02f2155c281855f15f905f649583c712b2097c1ed8943071600144ba85cd0b9617744b48b7300de1a9c0138021025e05e40be897b0d7a0c4c3af827d0fd6216c4c0882308962e6a0bec92b056624bc12f85ad022e043c177832b174a09f407d885b123a05f20dac97912ea17342e485cb0b8e17740018927036a24bc5e189690bca177c03a897d12ee2f445d6869b12ca21ac4b680a9098615fc27988a3114a203c409880d11ea00745f383d307b6255411d894297cf1a6c5b887630d661edc3f5897b13020c5c36e870a90d72eb44b28003124e25a45e8869b0a1e25c42b9886b16e21d8c5ec86b30f6e1fac4ac897b13020c5c36f844b17c31e7c3858a45948a246a435cbad12ca1a6c4b4807507160f4c1e383db0eb225544ac89430d7a08ec12a85a110d609ec49e885b042a208c33f88870c9a0de42258980978706d44978003124e25d42e685c90b96171c2ee808d13a225f42f0897716ca2dd42888be107162f9c4b2822d07aa0f2c1df894312b201cc3528255087a2f0a5f3c9d117c20e2c0468b6512e214445ba897d17be2f9c1e783c312aa25645f7893d042a2faa5f7cb7512ea07c406d8449145e0744177830b062e21444a4897b10461b3c35a88930e46125c3fd8bed881225fa5f5c955000605540c1813d0c4a19e432689810dce112c3cf891f102622241bc837504b60d0c4a7896101e6064c23e81da97cf27444be808d16ca14445ef848d17c20e2c4b88b750006249c4a180730d4a0c445f38beb03062fb45f881fd126e) (q (ReplayFast.packedGroup 6 0x2d942888b75000624a44c3843d12620c44039819d0d761e9c4ad8bb70f6e1f443408ba18c4626323d3c43d12620c441d789870d4a02345b28511000624a40ac83b90306255c09e823b16aa28343db87ef10c2263c40b872d174106760018929087a24c40398311075e261c352808d16ca14445ba850b0a1214cc02e805f0d0219e43db8bb712b60ee41c489570f4e08ec4c78a0d0e5a06725dbc6a50e6209545c4c74d15e3281c13e4a8991f2218221ec08d16ca14445ba828985122d5a20acb75000624a44c38b8d128a10541c583d3078e255c4ad8255087a2a24498828917a52a2611d831100e609d442e880f101a21fc00e835b014a102449c8bb7131910f611d81e1045608844988939062201cc052840704ea06c44d9885c882b2e344a2808d16ca25cc0018929130e1d8c3b287b70fd620043fb869b131e26244c686dd062610540f0822b044224c449c8579014a103c38581b1136623ca20acb8d128a0c4c3b187b7011a261c20a8441031224c44ad813f02aa09541ca844b0e6e29340f8893e846705f42d78935036a259c2d885b502ee17744c185eb0bda25ac4c58233087a2e344a2443d800624a421e89890d622d843b2875f131e0e2c1e983c70f6e1fd44ab895b131a08ec225840906b621fc4078895092e07841048bd3126110f60018929011a261c3ef86a1062610f40f08af112b60f1c0ac876307060e1421f824d00be099c4a886e1171224c4039858d15121c2c24c849b11ea0fec1d0881312ae217c1b0823504f12e260f087df16c60844533893f0a1e25cc2ba863d17121b92578c1e10626261c3508255072a2bc44988211127e298c44b8bbf9026217c5dec27d001a09da578c395130e09540f083130d4201cc2c6827d10be204c41888970216298c052893f041624e221ec0031252023420a89310882256c1ca843c88830f1c0ac8188887b163403982090626261c35087df04aa09f442f88131062225c46d8bc10216126c531866901a2029421f8441127e18cc49c81dd0326258a20ac313130e1a840018929011a2d8c5e5838b07a60f1c4ab895b0476095413b885d101e21fc1ad83fb080e10242028939131a252c5da80bf179908ce0be85af130617b44c585eb12d624d40da89670b6216d40bb85dd000a24b404c82330ec61d7c1c583d3078e0f6c34d86b112ae256c4a289890fbe10f44988b630962143c4b78581082a19740c1816301de043c01580bb0172140c4a589390abe158411b87ab144e112c4c7465d800a009c0178af0882b0c4c3ef898703c2084449f814d14c61c5444c868d169508ce0be85af125a00144c185ed131617ac4b58935036a259c2d885b50bba1edc20a81e10cba1d94511869b0d6225144c48313177a24c4033858d15122efc1fd8233041624e4203895702660d8a119c92d1262019c4c3825703c200144b38233127e04bc06983630212255c41883a117c3204c5f44bbf83c2259c24e8499177e0e84119893f12ae04bc22183630846258a544c58d0f6e226444d8817103620cc47b88df02122a24334855117a325bc2878972977f127424c8395087e2f444ad4bbd882a07843db800501322d8c108821d096224fc49c850f12de160454488f311ee203c40b891311ba19a431f898f0fc226342078ba38d861de25cdc49b093a10fc22183fb17270fd44b14a898f6e261c385870d0dba1b0c4c787e1131919762ee817d0b5e16c449a81b512ce17ac4b585ed131610540f087b7000a026449689870b6a05dc1c583d3078e0f6c3ac895712b6251412f865d12622d8c108821d0962142c284893f127200ac2b1814d0892101c5138111092e08dc177889312961c54411831d0d1a21cc4a880df059919762d7898704be1edc2f6898b0b620c44033843d13121fa43fa898f131a112c39b8409092e29344498897113200fc4118813102e246c42f883304fa0424342865d0f3d10563db8005013224b44c3841507160f4c1e383db0eb2255c4ad894504be1e4449882090622019c21e89890fd21fd44c7898d08961cdc2048497149a226409f803f102e060c419802f021215b42854791800a2d8c258850b0a1200ac5d1443d8626261c350825f04121634033827d10be204c44b88db11ea126c334870b087e112c31986db0f6a263a20ac005013224b44c387651446062c34d86b1128a009c017812f0266262412b8af11272255c189893103fe0e84203806705a106d62d789870b6216d42ee81b5130617ac2f6896b13160f643b1876514461edc40187f90fda1a6c4a28989131a263c36e8a89087a0014496809904ae062c013802f025e04cc578893912ae24c40ff84150b1a019c18a870b11e623dc47d880f102e206c48988dd106a1ddc33481090f22010c5bf4a89930e1b740f08229042624c449f858d062a18fc33485e595321c2a21ec08d130e1b740c48bcb02aa0564498893f12b6163418a845f0c7e1cdc5f041b58b6a16bc2ee8bad045a262c2f8896b16ea06d4001808d16ca144421e868116aa14cc281805d0312060c1e5813c887b06d40468b650a222dd45d6898b045a261c3db88070fe626244c7869d0dba1cb421e85330cf2195c0aa81891512109c1c5895b0d7625143a682550a12240426985df9046239c34c443d811a140c285805d084e1aea0dacb75175a262c1168987000a24b45d48af90132) (ReplayFast.packedGroup 6 0xbbc5fc8931062e0c2c17f8989129625443fd86cd0de21c7a5fcc00501322fe23a4c00501321e344c58ba9181a143c4b78b75125a261c3a4894504ae2ff41d78c0910c2205c484874d0e5a263c5f787e50c921aec3d585610a1130363ed87c5180326245f7898e8f1b1fdc3b14749800a2f4c4ab80971446262c1d28749025e24e4203878d0cba24c40fe80ad180212723c6c1e1045612744988895015a203c42481b08e9300145e989571446262c1d280970f1a062c49881e10442085449c8195127e101c0568c0117351d0e2d7892d000a06d44b389870bba1a6c342868b0eca262c2f887430e921a9434e896b128a26245ba8ba90132142c5f78031005e263c14a878d03160bbc192893103c2088410a8951032a24fc06a844f173628b651682cc8eef05e4002823302fa16bc49a81b512ce261c2d881770bba1ddc34d8765131617c43e887490d4a1a744b5894513122dd45d4809917a6142c2878957006200bc4b78409052a1e340c582ef066224c40f082211296127449c80af1803226c5ffcad103611dde2d7892d000a06d44b389870b6216d42ee8777128a095c5ff89890faa0c4c5fe8c0910ba217c4078813122623d4600898f181a1b6c37086df12a225cc287864912de1ed4361847f0ef210044b14c0d8e0a1c2c361896f0a1e2ea44b98c0b8ae225aa600c85f102623d44968987128a095c36e8c050e5a262c3828b710d8630045d44c0984fa09e41d0823512ae301e0998364980b261c42d885f1046204c47388f50d321c1426f8c038d862f42600c50f12dd2ff6496806300de019c5fe896a97ff16bc49689870eee251412b8005036a259c2da85dd137a262c2f887d1075e25ac5d4809917de263c396874d1212205c4308ba304fa019c5fec93117f308ac32e878c97470bbc17c831112a22ac44984777800a16bc0da8967130e16d42ee809717a6255c2048777131226f44c585f10fa20e944b58b7517521ad45f7850b131e00c4017872d052a062c3a682ef03c229c64868a71093926f640087628eef16bc0da89670b6216d42ee8777131e26f44b585f113161fac3b149bd8faa00145e989570812025c3b58b751752143c324896f15f61b0c11587791262244c18b8585101e23cc38647778b5e06d44b387d5000a2f4c4ab8409125a261c2d885b50b6617743bb898b0be21cb41d2896b0e9a2ea4481850f101e25bc4898ba28eef2f4c4ab8409012e2e344b589bd03160624013812f0eee0bbc18b8931159a1e4e2ae85108eef24e44de898709b61b743ea8bf912622ff43858bf511e623dc01d880f102e2dfc48988990e6e1ddc4ad879302ae12640f3893e97fb15b42b8810f174a25ca5fcc0690b162fd62798bd9947e1c2a4dec98709b607841158215126224fc034858b062e034c4de4bd382661056121836482f308cc0be85af126a06d44b389870b6216d42d981770bba000c494817912d617c44c584150fd620043fb898f1312263434f8bd316e21edc4c38bd912b61cdc22586dd0d3e000c4948bf5071a255c5fe8bf917fe24444898823101e246c479879b0ed2258c210894b061a1b143824bff8eee1de43b486c512c610844a54bf997fa0d8c1b08131046a08fc49c894b01620c3436282ad16021c125fac98717b2256c39b844b0dba2fd44ab8bf917fb0fec2078363026224e25fcc98717b2256c39b844b0dba2fe444988951046203c48d89130f361de43b486c512c6252c2108bfb847e0d825fcc08b092e12540f082ef061a06244a5805b16592fd6045800312520d142048bf5101e225424b849503c20bbc18b830d03160624498894b027a01545fbc0bf02192fd620489870d3e21fc489835b0ef208d400686c312de143c4b984d50ae213cc45088a51046204c47388970d32125412682ef05152f4e4c3838b07a60f1c1ed895712b6251411d840904aa01ec1ad827b0f4f21fc48a885c882b261c3b1875f07160f4c1e383db0d36255c4ad89450476095403d827b10ba203c43f835b07f61024203898d12720a26313878282f3000c4948987011a2d942888973082a262c0bc8945033a24c45db895b0e620e645ee828917a626241e786b512ae1e9c0f08221042a24e449f80a5080e11244ebc1b113ae125a5eec7b70fa21f6c4c68bdd13112f4e5db895b0732261c398819d126202345b2897316ea0a244c486b50a121e9c02f81e1044208541498195127e0bbc19280db173611244a8889904b61bac5e6ca8f05990a2618b8288976f0f0c5ec487d8e620e643a647a7833a24c40468b6512e614445ba89870a16142429a853300ba017c340867903121edc319838b079e0f0c4ab895b0e621e9c1778317051e262411a87ef0ff61c744c7898d0db6112c204879f06b6246c48e887c8f4f261c39887b7051226243f787fb131e2634373844b08121e7c504849485131a7436f8579169a1d320cec08d16ca14445ba822b051105e60bc819d126208ac5e5419d82f210544c583af011a2d944b9851116ea000c4948987062201cc0ce818900ba0564281895b0a662edc3db8680833b01cc0f082211272029450b882f101e2034424801d036208d411d83fb06c2255a0bcc415011a2d944b98003125206740f0822b044205e44988939062201cc0528a17105e203c4068849003a06c411a823b087b0fec1b38956833b262c1d7826f011a)))) (q (q (ReplayFast.packedGroup 6 0x2e8429f4c118c9603e42b587770de61f244c74ac9930e093412b8255125a256c0278483071121264c3878d13121a845ba8c131592083c49c884918221f244c78c0f8de612243d64849930e25cc25886df0af2000c49480a5142e20bc41a880f1036212447d81b10e161c1c1fd86c1181d2b265ba89870cfe192c326851112e612c44c78b550dbe15e400187c912721c2c49480a511fa2b2450b4c13930e1e344c486a116ea1edc3f58c11131e25cc25886dd0af2000c385892911ea23ec409881b10be20d413f8013142d30464c3877716ca095c4964c0f8f6e1f543c0898c912b0d04602894502ee0eb42ee89750bde260c2f9896b0bea262c3c6898916ea16c42db8a13043203b408a810f063a028c4a58a35127207e420581b11092203c44a849d0f6e1f245f4c67f0c9a263a51aca1301720304002891396ca14421a0cc05128a05dc1d6848d0bba25d42f789830be625ac2fa898b0f1a2dd44a88be9181e24fc48981e1040624c4509834101ce03bc258434194262dd46088115021e001405d8340922730144a28177075a25d42f789830bea262c5f48c0f127e261c2ee85f312d61e344c486e10d42244c3db87d50f92263451a898e98232dd4509821916ca043c08a851101860d02607c987180a251412885dd02ee25d42f789830be625ac2fa898b0f1a262437086a1181e24b4001892900ee09f442d882310e60b3407280d912e624c45098b64981f01ac06f827d15e72bcc1664a35980a25142ee817712ea17bc4c185f312d617d44c5878d13122dd432686770cfe1ebc31186270432121c240896f127224c44ad89630b0a02b403e83ff14692fa621f844d089e24fc4c78b5d8c9a1fac3d74913930e09441d6849b1126225c411881310e6217c166827d006e01dc43fc92d000624a20b4c9870bba05dc4ba85ef130617cc4b585f513161e344c48c05128a1a845ba85b10b6a16dc3af87650f6e1fac3fb88050716263c4c6896716ba21fc489840912a2255c128844f0776126c4ad88970e6e2934409816917d12d760bb89750bea262c2f789830bba1d7c40289670be625ac5ba81e1040624c43c8ca130f22142c0018b5c922705dc4ba85f5131617bc4c185dd0ebe20144b387f7131a1fac4c7876507161edc60289450be625ac3c6898916ea16c42da85b7130e21fc1fd8409081a10044ab894b12c60eec14e83f312b610fc23e82550e6e24fc0a18a4c90ff261c36e876507161d7c3db86a1093a224c44a88991046203c40b891b122621fc47b877912ae1c2c36183bb12de256c2878737089625cc2a2879e90ff21fc489835b0ef208ec361892912de000c264850f181313a42804c058bba05dc4ba85ef130617cc4b585f513161e344c485b10b6a261c35b8a2307a20f143af838b07ae255c4ad87b70fd61fdc4b3898f131a1b7439b844b0812301424a8893112a2264411880f102e21cc443891b122623dc3cd879f0ef21da436186c512c625bc4a5850f12e61bd42a286470aa21c2c49f868b06f20b340a38951125a0c6414e80f304c60b9a602c17712ea17d44c585dd0be625ac51183d112ae0f5c4b385ef13061adc3af87f7131a10241e2895b0fd6263c22589870e6e1edc1c5878d13122dd42da85b705de0c5c180893112a2284c60281e10432125c49f8893112a050c411880f110e21fc1bc835b049a301e11a828e980b284c3c880e902292ff64e7883c97f309f44cf816a97a7188c3bf4bc587a6301a5d4c50f1752000c5d185a1045a201c5e28be4975f2be433f4ba3813202340024a7794ee21fa488c3db137921f6294882f0e872454456434d8f3e08ce4d78900836b19fc0018af8833b0f3c5e9417d81d20c740884179833a2fe20bbc17d0b6216d42d985af02ee177449a8987036a259c1198179000a24b43a1838b069a25ac26d85f113160f4c1e383db12ae256c4a2825f0d4e2ff443e8801122209f442e8863101e206c43f88a909e615b457e894b171224c41158a3d0cfd2e262bf857317a128f619b8a3c95fb08dc202835a947b024408a8acd0ace1442488c2ef06220c14498894b012208ac2d68b8e90fb25ac4c389450d4e097c4c486bd06261d7c13e87b70fd61fdc4c7898d0dba1cdc602434d871624b4002898716ea2ea404c8bf90a1e24c41a6898b171a0f4c4a2895704ae2ff45d1878d13121a843bb827d0f6e1f2442f875f131e204c32487af112e2bf421f81e10442124c20389388f1b20045d747778a1e25bc4c386a10b0a09f43bb8749947a217a1a6cba90a1e25bc5fc8931071600144c38c0d069a1d244c4869d0b0a1ddc47a881310be241443e874d12b61a541e1894517fa09f23bbc50f12de261c386870b0d861b6c36e898d131e1f945cb474997523034002809916ea0e2c496898717de263c3968749128a0f3c1e186b512ae256c28485570896157c017877704be0de4526888903c2204c33f88970ff61254204898c8eef04fc0a68183042a24fa3a4c92d130e1a9412b8bfd17110d36606809916ea0e2c4c382ef17460c5c18582ff128a26244a58951079e0f0c35a8bef069a1bc44ab895b0aae263c126871d0e62112c01786c10d9a263420487791222244c411880f110e22541bc8497027e07840c1474382f208cc0be85af126a06d44b385b10b6a05dc2ee8777131a1d0c3c6898b0be225ac5ba8ba90e92) (q (ReplayFast.packedGroup 6 0x172e11286791476043c3f585c981ce195a2e3c08f16c905de05c810e82d305dc0b485e90bc616bc2ee897912ee25f42e68759128609544ac85c712ca20141e087628b8f05a42d785cd049a25e43ac894304ae24ac128894f04aa25643bb893d0bba05dc2f189770bce25a42f4897d0f1a25ec38a892f062a2e1c34885c90b96171c10183ad112a26043f584850f5e19244b8857901b6287a3bbc48302b60e223acc1690b5e1c5449781770bd225f42f189770bce25a42e585c70bba1adc51183d1078a1d7c1eb895512b21fac3fb8965130225fc101844b08122db22e6c1690b5e1c5449785dd02ee178c4bb85e712d217a44be878d12f617342e587590f6e1fac402898112ca080c18b87771286288c1e2838b12b2112c526477782d216bc38a892f0bba05dc2f189770bce25a42f4897d0f1a25ec3ac880512ca0c5c4bc87eb13021b742e485cb0d422e1c424475982d216bc38a892f0bba05dc2f189770bce25a42f4897d0f1a25ec4bc85c90b961d7c3b18b9b0d361adc1c58943170e0c541aa471582d216bc2ee81770bc625dc2f389690bd225f43c6897b16ea25e42e485cb0eee1c543c8869b0d6e250c5c3875910fe1d8c5cd838b06a921fe0b485af02ee17a44be85e712d217742f1897716ea1c543c886b712861d645c3869b0eee1e344bd89790b92172c3f588051302259436e8849875a0d523acc849049a1c540b485af02ee179c4b48a130bc625dc5ba85e912fa25e42ee825704a20954495894f12b2000c0748b651792144402e8b570eb20e12424c71502d216bc0bb85e712d2284c2f1897716ea17a44be89790bba1d7c34086b71286095c4958b65179e144238ac77702d216bc0bb85e712d2284c2ee85e312ee17a44be878d12f62dd44bc85c90b96171c0f0822f043208944b2893d126e21244a186a1075a21fc5c38b9b112a1c544c087d512fe0d54126825704a20954495894f12b22d9424285110712188c02e877f0a6a140a5cdc9790db61b7c36e8971172e26025c3c1690b5e05dc5b5c07700d62b22409c00312551c560bb81690bd216bc4be85dd10fe1d8c4248943075a25e42f189770bce25a43c6897b0d4217342e485cb0e2a25641dd8955023a101c24e8893112e208c40988e7107a1a640b5803b00ee2b264958003124d22563e4845116d6126a43fc17702d216bc4248943075a17742f189770bce25a42f4897d0f1a25ec4bc85cb0b8e1edc3f587f7130225fc36e8451081e1e7c5048492909305dc0b485e90b5e25f42f189770bce25a44bc85cd0b96171c2ee86b714460f441e2875f071625544ac87b70fd6101c2248a4d130212743488b6a8eef05a42d785dd02ee178c4bb85e712d217a44be878d12f625e42e585c705de13f40f0822f043208944b2893d126e0c4c4a186b714460f441e2875f071625544ac87b70fd6101c2248981092e1b745b544fd94262dd408a8117146a2e9428884b10a6e0164281416982ee17744ba85f30bde17d44b5898313162dd43c68989180a25140b482ef062a0c4c17e83091262259c4a8894b142608bc08b8ab3018614420b4c17712ea17bc4c185f312d62dd42fa898b0bba05a44b3880509fa14443bb8931142608bc2588bcf0d011dde27e851102ee25d42fa898b0bde260c0b48967100a17cc4b585dd0eee07840fb8b5512711dde4c38c05128a05a44b3817712ea17d44c585dd0bde260c40287630782256c12a838b0be625ac3c689890d4201f413e8861102e20fc42f88131062216c41188e709fa25cc2bc86df16ea16dc0b581090286153449f869904361cdc5f444fd930e30144a2816912ce05dc4ba85f5131617742f78983100a1d8c1e0895b04aa0e2c2f9896b0f1a262435085b70a1e25bc1a0893100fa161413e885f10c2204c40b8831107e13f40b5810b028e02a443f44fd82ee25d42f789830be625ac5ba85dd03c207ac33f864b127d0d065ba8a13045e2d9433f8b87000905a64c385dd02ee25d42f789830be625ac2fa898b0f1a262460289450d4216dc1d6834102d224fc0f684fd0eee24c45098b65125a01ac12b814117f11dde44a893f03da0eb44c3807d0eee1a4442448958f6e1f244c786f3172d2126287896f0b0a261c35087770e16095c44a887e89fb05dc0b4893f03da261c2ee89750bde260c2f9896b0bea262c3c68989180a251435089730dbe13f4424893100fa15e406d84fb89f61c2a424c4fd130e17740bb89750bde260c2f9896b0bea262c3c6898912e61b7c2888169127e07b41a08c05128a0eb43508b75142612c4001892900ee212444a87051576252c362898d0fee2f4a55dc0c302f9225649f88f511ee204c40b885f113209fc5cd849d093608e40cc83fb087e252c14e83f29093000c49489870d421b0429e870502fa23d44a588130472217c13f44fd930e17740bb89750bde260c2f9896b0bea262c3c6898912e61b7c2888169127e07b46028945075a1a845ba87b70faa2634311877f0d021e0c36086d107f6252c27e8931142608942588939000624a403b823901622bac13f44fd80fa15e406d870709f72aec0844169868230144a28177075a05a44c385dd12ea17bc4c185f312d617d44c5878d13121a845ba85b10b6e2254498807d0406212427d84fd159209f442f8813106223d4608851112e61b7c2bc8a170e161c1c05187d50d82) (ReplayFast.packedGroup 6 0x25e44ba81690e6a1b9c2ed8699027e33fc12a8bd49a0325e44bb897502d2143c67e89810f7a18dc39a897f0bb633fc25b84bb08661c4c316877e99ff04fc4bc89750e6a33ec4ac825502a21a6449e86e908e2253a67dc97912ea1cd41c2846b15cb0934572894e99e7229c47c88cf12ea247c67d897119fa260431b8cf299fb25e44ba81690dda331c65687ab127a11bc31989590e7605442ed4cfb923e22e44ba863519e633e64c08cf70aaa33e43d6870f097533e62398475129e039449e4cf792f21b6c37587ad08e6253a67ac56f0af62da2679c97912ea1cd40b488a711f2233c2ed836f0dd2253c19484bb08d611c44ac815112790dbe4bc89750e6a05a445388f9119e176c09f88a911c223b43cf8699087e0dbc5eac38312b128c64bc897509b205a43db88030fda20144bd898112ee161c36e85e197b213da168c9790c0a32245d1818b0f6e17842f28005125604bc0998257126e25541688965175a28c44bb42d18742101c1684a3192f225d449584e10c0a1fb44c086370e6a28c22f2c5e112f218143b286b112f62e8c0c4813f19121edc4ba81691796110449789590e762f544b287ed175a26044bb86370dba16342f2866a8bc32e8c3028189031617840aa8bcb127a24bc0f981f112ee2ecc4b245e197461814002865d025e24bc49b81fd03fe17844b24cf188761b5a5dac43b176933be3f48cc699db09341c04ceb8df61c72674c435048d339e271850499cb1acc1494c2984c230a238bc00504ca2edc1c282930c12017438b8b1e96a30cbc5a84b8d8c0a2e32671c13103013386653808f0c11337e08a80c301761444075800499bb0c8c2f480ed1046045457380b90a2200142ad826305d60b9c23e82a099b7092c14548238646208a66cc04f0009335e2ce85910a213356283855709d1334e28780050962132430586b115a5334605d811094a70824188866b14a6126a55cc201080e2ae2667c74904fd333604880850009328665b8c5d067a328255ccab90cd5332e65686f90f59208e076810c86e30ff41a184951126208c44383710bb20dca55ccab911c5273e44489cf092527664ec82ac992712246494cc997fa05ca663c64f198b1bb43d54cc3933e05d2660c893092d32fe3f18bda997b19b465dca990e1117a604385e8997318643364cb78b3216942884cb594261afa659c6530f6932c6073810e995f294c24e4cad8f5e15943d64cab867e0ccc36b4ca986520c6c36b481f8f061e0429c862c8807207c442435988060d6253bcaa90e051cce636800486b30d0c1c9873306b229dc3a74ca78116025c0024ca584c20e02651c77917562362650c11501ce001264fca1316c6045a2e6cb63022e00a405e82950a221adc30585cc993b0e0c1c0805b02b9326e38a81150052326602b8004992f07ec30d8666983b30744474c9588ea1eba0d0c1a10395324e37787ac9923035c0348c8f8aaa13dc45a8c8d923a2282645c2290ab9316e35a85910e42316c14a4c658ec631943b04c898c0a1d8a643c1590709321640f88aa99071d8c3048c818d621d8263fc17518fb042c4dcc9b910793146628817491632cfc391481791ba14a440b88b098f713e44fec01d13fa228a63cc61b036131de57a883898eb11b41c14c7393be06c2582cb0503a131c646c866c98df063c0e64c6d86c200b41b14c6b84860a52634c1ff01562862619cc3318cf11ac1344c658d6e1822631c027022d31862ca85a10a21317e1e8876098bb02e438a4c5b8ac200c42824c598c8a176a62bc0b9022d31563f987ae87eb119c1fa4c39879230e2629c08716b60cf438a88010d66045439180eb0a7a1442628c9a109f1313e325856a989b03e40ef4c4b94ee0d6a624c26502b60e124dfc0bf022d21464df8838903720e442088231036214448581d10ba21d3a1fac19307e9311e5fe849c988b09941de8380988720e40b94c41845e30fe19c8114987b1d44503827a96db201c5b64c3b864e03b451d4c3988560d8a61bc64d0f5d30d628784c915a530ce1c2838108da0572618c35b144a20ea617c8f50e0d30b64008c2b8d661d82614c3850702120c0ae480f934205d2406c80f101a0072613c38300b60e02612c055009e0452143c60d078220143b083830702057410d84bb050e09a419486bc959b02445664c2391f2229a610c2650eed307e00e89fd10b930762ed881f11a5306e40d884102e130660b98c17903e210a60ac005013612c2609c6230f052ebe35d8bae9823035c0844be5842a077a5d7c73f16ea0e2c1d98933174608b45f2850b031600bc0024ba993de10b44f686cd0c4e091c09b836692272fa43c68ba31752244c5d74c05840605ca5fcc44b06f12fa65ba8ba50d6a201c19d87210e4614d428884d10ac22f3e04d8508974b1ad42858ba5011e00125d7cb75100e08b45d74bc981f20baa5d2c6b50136142a5d0c8e110810d262d08348970f06740024b6d885e12e25abc6810ab219ea586c4730f592ade23884ba9477044c00f8114912b00744fe883a8e8714a43a188a290ff1d2c424ca05114d17265ad833910920014505808715b20454288853b0cf21724340484986722d6c0498117022a2b0405c85110ace2c323acca8904fd1c5619e8a0b022e17a604980048bcf012c4df88a08bbb144407680c30225173608a81170ac62ada2e4c7f30b91))) (q (ReplayFast.packedGroup 6 0x25c419f8577125d2a2e4bc825512ea05a4688465f8cb625e44ba82b312fa1cbc0b487dd075e1d4c4828909121a241c47c889f112e236c48f886111d6223c545865f12b2095413b827d001a249c001892b09c200e434c8d0f13e92a2e3ee865d12f619644ba8169127a18e40fa866709362a2c28b843f08a2253c4b689810a1e1bbc659465f92f2055c1c1843f090e120c24d8981129e197c63c465b92f225d4159897d0e5e05a45ed865b03c22ddc4b287dd075e080410481f50ea624dc497893d121223e44308d19049a094412a8257129e25643bb892a9a33333413b827d046a0034387892712d204bc05c8b63021e00cc07784c90a212dde159897d17b6196c32c897516ee25645ea893d0c7207a449b8d1512aa0ea468bcbc71a0f1edc3e18d0713012f1e4bc89750e5e05a43a989051a26241c270891f125633c45e34d1588562ee2689c97502d22414485890711c2247c4688cf10bb604fc1c14b7792f225d43978169073a09545bb87b70ea63446484890b121a23e4470889f10c223ac468888f04ee09f40068927000624ac27080390d32176c687c3790db618cc31b843f1a131ed44c04b7792f209541ce89750e5e05a46878753120a2424485890711f2238447a886111a22ddc6844d0f92f209541ce81e112ea1cbc0b487c30cc21f644c0897b1a16247442d827704fa003449380031256138401c80670bb624bc469833f113e12ec4478d0d887e0de2685c97912ea221c67e85d709ba0de44b8843f195933f647388cb12f21a6467e8cf712e12f6e32c897912ea0acc4be872f02d2237446d88d711f2241c48e8861119a241448d8bdb1a0a1edc3e187dd130225946838959073a0954684c27704fa003449380031256138401c85da9a0f2f542378cad0ca61eba682c97912ea1cbc0b48753075e0e744b2895919e20e0c681c13f02b233e62ed84e1125533c64bc843f08de11ac4c0894f18f31ba43cf4bdb91b6241c48288dd11f223dc4bc8975056625f439781690c7224f45bb87b70ea60ebc1ce896512b22f560ab8c7496ef25d431b89810c6628443d5897b0db61f64385465b82d20b4432d866d0f6e1f64508897a8cb725e44ba863512e2143c4b6863713021cbc0b4865b0a46185c4bf8b1b0fc61f9c4bd89650e1a0ebc502c8f7140a1d4a58dc9750c6a25c4287896d0c3224dc30b897f0c1e28442f2c77f19e21e0a168c1690cd619943db87c30f9e1f743ec860f130225fc4b2897b197e1e0c4b684330c3224da159c26f12f225d40b482d103c20acc4b48b7109b21c3c4bb8cf509ee2294483883111b623d42f287610d7a284433586650c1e2c6c4b68b7717b625fa5bbc7d70c36259410f8936963707842928619021624dc10e892e942325d431b86350c7226044b88cc71279179667a897502d21edc67c866b0c6e2602159c2d103c225e44ba81690c0a32245d187650f6e1ac44bd80350bca24ac12b84e1056625dc5bb883313021f844bf8a9112da143c4b884b10b3e24bc06b8a1095231b0c30b8a9a93cb2a6433648338e6a2792159c97912ea24ac2708c890c0a08b43f5896513021cd415945e585a2181464487b712f21d94358897b006a2e8c0f089750006249c2f2892f106625dc10a87eb16ca24f44c0897101b6190c37184dd0af2287a419c7b703c225e44ba81690b1a20cc47c88dd0cda19ac31b8639130224f43f0820b12fe186c49b48339066218447b810b0e16004c34882788bcb000c4938ba303c225d40b4822b04520874108897712ca24dc49e86390cba19ac2f288e3046a005c11d82390026227c4aa8949109e0d8421b83fb18f225fa01acba303c225d401a892b0006249c0068073125e08ac114821112ee259449e86390bca19762ba858116d117964bc897502d219ac46e88db11f2241c43088f7119a1c2c58d868f0d1a1b7c37083950bb625c44a78959027e138c5484035974607844bc897502d200d4270803900ce24bc115821112ee24f45bb86390cd6237446d88f9120e23dc466870b0d1a176a168c2d100c61c3c4b486050bca062c495865d00ce24ba387c07b00de2b22168c26f12f225d40b482d112d213645ea896516e225dc67a84f7114a241c46d891f0e1e260431b87cb06de19ac36e86e90dce08244bd894f12e224bc078832b196e340a387c97912ea0b444b484d902d209bc5b8897719ea13dc452890711ea236c43a883117aa2594387843f19f21d8435e8d050a2225c431a8d0712fe1f5c3358201041207d449b892f127a32dc66680c10912043c4a780d10dd609441664d0782d232fc30786290cca080449b4d0592ea05a42878cc70dda25b449e87ab0c7207d42b385590cd619943eb860f0a4a25fc085877f125e1c4c681cccd022933e64bc87b70fc21fa467c897f12f61c3436f86c316d12dc63018b708e1f25a4681897119e61c3c67c86330f5d340e2878cad12da1edc3f087eb0fd225fc4bb897b0d8633d4386470f92f225d44b484d902d233cc67c87630e1e180c4bb8cf5191d340648388b899f31edc3f587e912ee25ec67a870a99e725e436d86df0f5a26763f4897a8e1f03444ce87610f5a1af438786ef129e03744978ccd15cd2f564bc897505a225a426c826f02d228c43b087630d7a180c4bb8cf509ee229c45488a111f2238448e88cf11da229445a890719e634044b8863519f2) (q (ReplayFast.packedGroup 6 0xaa41df895904aa25d439d83d9071609bc67f869912d2134c5d18b750c02244c35d8508855306d41c5897912ea0aa44be83c707a6180c4ac89550e76095432d8cff12d205e4497834713021fac682886110b623e448e888b11ce1a642eb8d0d19e1341613b827d0476340e0338ac8868f25e4154897d0c0606d41c58975078e256439d82550cb633fc4b4878d12f60f4c4aa896508961f2425b88fd113e2194447889d04ee0dcc1a3849499ff25e44ba84d90e1e0d5232dc97904aa05a4347865b13021b9c36e897112f6143c3c6896d12d21c3c436c27d10c62384454865f89ea145427b465b92f21a3c36d825512ea1cec0b487eb05662e6c3d5875f087e25ec32686490d6224f44b8896902a2151c387837909ee323444342a992f225940da838b12ea05a43978baf0ea62414484890711f2225c47a886111d60aa44c0865b092a197c348827704fa1c3c0068969124e18040bc8003125e019c495465f836a25e44ba84b712f62fbc288897113e213744bf8699081209544aa83b912b1196e21f82b3096e25ec3f787af0f5a1934377893d089a253a25bc7050e162f6c28c896912da18040bc850f125e15e44b842b392f21b6c3d687b50fde19244bd86df12e10aa60da838b12f225d4397816912ca2ebc3a9890b11c2234448488f911d62184482890711ea225c39f82a912b20ee44aa82b3092a10fc228844f127a253c0ab8389049a099c13e892b09c200e434c87970bb50ace4bc83fb080e1024202893712fe252431387850d821b344bd86dd0e090aa64bc8965036a0e2c137836904aa112c1ee827704fa125411a800d07f60d9c0998926836b0acc4be865b12ee197c4ac81b513020aa44b2844b1a090aa667f8979036a2604159897d0cbe25641ce865b12ee25d43978169045a340c42f8861120e23e443689090ea61edc3dc87c1097612dc4bf897b07f6107c216843113e20ca419f896112aa25244b6894f125e02bc11b8299055133fe4bc81b51302197c4ac8255056625f41ce865b12ee25d4397843f1a0a2594681886110b623e448e888b11ce0de42eb8cfe9a0725e432d8977045a197c4ac8255056625f41ce826f04ee09f4031870f001a25a449386011226000c0c586bb005e33520dac9790cbe256412a82b312fa0e7432d897712ea1cbc681843f1a0e34144b2822d08ea24f40a88379110e247442d827704fa1c3c0068969124e18045ba81b49a0b25e412a839d12ea1cbc0b48baf13ee2414484890d120e23e444f889710c2223c24a827706e60fec1a38d049a0f25e44ba872f02d21edc3f987e50ea625944bf89051212241c47c889710c2125413b83fb0812341611a836112a9340e32f89590cb625dc4ba8d03027e05440a9893d1256085432687af0f6a077c3f780f501e61be2681c9790cbe256412a82b312fa0e7432d897712ea1cbc137816919e21edc3f987e50fde1d4c4b286bb1212243447c889f10c2223c13b827d06f2018c387800d089225a4493893d16ea180400182150c9a30d457d4cf192f225d40b487af0f5a32b431986db12e21374659c5db0d32233c5efc8f911d52f1e02d826a8cbf196c4bb82b312fa09bc32f87b7175e25941168bc707060e0425d815904d20ca4169897b0f5a1f044c04bc792f22ebc4b289ed17aa24f44ba872f04de11bc2358981129e1ee43e086e912fe25ec48989f112d225b426c870f178e1a641c288ed11c223443228ae4978f25e44ba84d902d209341348003124e130c34c84f5191a239a5d7c7db17be1f144bd851114db2fbc4c0465f92f2196c4bb8975056625f439781690cbe25941d78753120a2424485890711f2238444b886111a229b45728383070a10fc126849b04fa0784387806312d22dde300818895cb25e44ba81691a0529b64bc82b312fa25d439781690cbe25941d78753121223e44758905120e225c32d89770c66173c572898114da1f944bf8b7707021ed412686db0d312dde21f847b092a10044b04ae592f225d42e78645127a055c1c1838509062b92536c97912ea173c31987af0f56121436d894f04a21a6232fc65b12ee25d45ea893d0cbe18cc322898108de315232fc9790cb625dc1168975056625f4397826f178e2ebc4b486bf16ee15b45ed897b100e197c288896d17de15fc4c0892f199a29b232fcbdb12f6201c2b6850f12e2197c2b98539125e0cfc3914bdb8afa15c45b44baf92fa09bc3008913175d2dde4bc897509b21c3c4bc89750e5e05a468984f7114a229c48388f9123e233c68249138c02244a4f6c979049a09441c0846b129d197e4b8856d17aa08b4403867d0d02195c300846f12d212ec2b9833f125d196e159897d12ea05a432d865d12f6197c4b28b7707520e744aa89591a2a2f5449b893d03d218e45ed8cb30cce183c30d89ed12fd32ce46d88d7120e2474466890512363412631c5770b062da2536c979067e12ec08a843f08d633c4068894f124a1ba41288a6d05992f6e32c8d0696ef197c4b28659056625f44ba8b77127a18e468b8b7712f2197c4b2865b19ea25a45d1865d12f615b44ba82b312fa1cbc0b4895904aa2a2c3a987b70f862604685891d10b609dc13e800d124e000c495816300ce24bc114833f18c606025bbc9790cbe259432d865d12f625d4159897d0e5e05a41098bd512b22a2c3a987b70f86260423a8cc70976) (ReplayFast.packedGroup 6 0x25d40b4846f08da11ac4c0893d129e051451884d309ba13844b8892b0a1e25b432a81ef17162d9c3b08c8109fe1bdc2b5805700aa0e125b3c1690f6e1fe44018b6697170b1c4bb81690eca1d8c35887b70ff22d9e4bd897f0cba2a42163c5ff17650aa600c8035126625e44ba816905520014495825709c201ac0a4827d10c62384420882902e6012c0f082c70e6a1cbc39d898112fa25645ac8b67195a121c237893d03da25925b3c0d10a2225c406b892f0b4f2d8c50985a696b31fb43f58965040e25da163c97912ea00d449982a912560524270806b04ae09f443188e11052012c0b4884102e6218447c89091116234400c83550bb61b6c31981c3127a0b1c4a783df0f6a260436e878b0c6e25ec3a9897712fa2a2e2ff878c87bf10fc241834d86f22562163c6db12f20b1c374837913020f744ac42a9803200d4499826f12f225d40b48003124e01dc1a684d30baa175c26e869712e209f4431886111c223e4420888b121205cc0b881e10232046c090893712aa06d4154895906f210fc545893d01ea0f7c2158b6707ea253c229896087bf24cc0b481710232249c08d8937024225540da817303c225941ef8c05040e24bc4bb8b5b142617fc5ac4b67836a05a41e6842b12fa0d9c3a982470f6e0c6c25c4a8b83c2112422d81ef03d625944a78977125e03dc5ba8a13064e04521a6c035126625e4001892700ee25d40b4834d049a094412a8695129e25643bb893d028a2a2c5b3817302e207b40908965076a25525b3c035126601dc41f884111f22384430890b04fe295c11d8954951725d40a28169184e217c2428965130207b43228a3582e627ce2ed83e193e620e21a6c035126625e4001892700ee0064137897504fa218c43088e111f22104484834d027e052c0a285d912b224f41aa83e10706121c2418a8a87c3000c493893302d2295c4aa812102ea07841f083c112ca07e41038203126e25dc4978b750bfe284c51a8cb087c3295c36d897902d225f41f0875308da1edc1c487ad04ce2a2e4c086e9129d295e0b483b5077625944be8753171e0a1a1a6c035126625e4493807704fa218447c89091116218c47088d1108209bc4ba816902e605c408c811b024224dc4aa81b50552256439d837906aa176c21f86db0c661e5c68442a992f225d40b483b5077625944be82070e5e1d4c143cbaf12ed06d61b28ce906c5006601a893312f225d40b4896909b21c3c1a681b504fa218c4708829115213d427b851512da143c4b885470a9233fc2ec801900962b220dac97912d20d34154897712ea136401a893304de0e2c1d6839b036a25944ac8a5718660a1a52bc97912ea05a442f894f184e11bc2368981127a0514518c7350dd21914659485f84ce2e421a6c70f12f225d426c8035126605a4126825104aa095c4a789591256000c3bb8927127a051400c838b075a27b44b24019869a09fc43188e1108222a40b8801909e90d3600b801b02e20d1e4d084f4855325e44b4870f12ea136401a893302d2196467a860909ee22ac44f884310ca06d413e827f049a094412a8257129e256449580030eee249c49e801703de05d20dac70f006a24cc1c583b3075a25f44b28a310ec500d64bc897502d206d41c582a912ee0d1c4b2834d006a25a426c870f19ea0da613e89eb09ed00d60da8847055225dc1a38965069a0e2c0b4803504fa217c430890711f223d44458909171e25f41e3860512b22e2c1b48379087e112c4c08b6119e225ec3f0865d12fe1c2c38686c319e62da21b4c26f036a25e41548977068e05a41c58965108e0d3401a827d10c223e44848b8f12fa0f4c1e3895906d218145c5885f120e23d446d8ba312ea175c1aa8a3712f62d8466b86b11302142437384e312e128de4bc89750ba6175c0b4865d146e1c3433189710a462d9a1b4c9751256054c1b4484792f225d4397873b12fa0f1c4ac4035868e25941548977036a0e2c137816915162e3c4be83c707a6256401a892b00720da201ac1b512f20aa44bb834712ca0d340b4838b15162e3c4be83d312aa211c42f8907123e23d444b860517160f1c4ac8ba30006249c039892f16c6295c4c08b6112f6197401a870b0dc21b7c4a7897101d2138c5ac4a5796c625e45c589750c6e112c24d879f03c21b7452b8790971f1f743a94a8b836a0aa44bb834712ca0d341c58909151623e44ac88610772211c4aa434d871625e44ba8169049a094412a82570d2a1a444a7895912560f1c0ac877712fa0e2449e87dd087e121431c8753069a2602423c34512f20d1c4b282a912ee06d41c5826f12ea05a413b823b124e000c49584e100720da44ac83c712fa1cbc3ee87531212242c47c88e111d6234434c85db0db618cc31b8639130224f41eec4870f690da64bc8975125613844b283690e760f743028846868f25e41548977036a0e2c4ba8169077e0f2c1ec895912aa25f439d825515161d4c3db87c30fb226044bd8d0b123a216c13b827d1a0a08dc11d80630e1e24bc4a4892712d208a45b1833f171d0aa60da838b12f20aa41df83cb12b2255412a834704fa3414387892f12d2196e3008178868f25e44ba81b505520efc4ac873b07b225f41e58955071605a4431886110b6238447c891d1152242447387530ea21edc393897f068e1a3c5cd897b122627c44b4896d0e1e197a1a3c979036a))))) (q (q (q (ReplayFast.packedGroup 6 0x110c174829d12c106864bc8cb7199a30cc108893d12ea14444b8865301862aec26e8111125613a4068814f0342074421f845113021bbc3da41a192f2095c4ba816910aa214c47c8907104e233402585db0e1e1cbc4b4897d0c0a1ac428440a1806a24cc00c82ef01422524184830705e225ec497894f196e3334114811501da03c4074851116220012050c03512660064177897912ea05a40be894f163602841c58271191e24bc631831512f6337c10f8213126e24f431c8cff12b211ac42f8383125604fc27080d300962084412891d120e20b446b8853020606843324cff87160e741c7897d12aa200c214876302f60d8a66fc38b19be11ac4ac839d071e25f44aa8803085212f266fc38b097612cc401842912fa0ea44aa4b5382ae2f1c5a94c8f92f2006401a893302fa253c1778b1b01420e2c137897502d233341148c8312f619745d9850f01e215744b68115017e02ec2c98937000a25a435e861910be136427b8959114a0e74483897d11b61d843db866c976719744bc897502d214444b880c315ce137431a86df193e034464789689637018c38789690f2624bc1148b631766327a3c9c0731a0505f617782fd05f625ec4978ccd196e08a466f8116814325e4050897f006a24cc00c82ef04de25d40b4879312f60c5432e87d3125e08a458d817d12fa0f643f689810e6a18dc36e866b11ae247448d879f0f3210fc3b484b3083625820bec97b0cba25fc32c89750e7e05f440486330c6a33ce2398cb1949625c258dc97912f61f4c32e897502d232c44be82a902fa241458d8ce9920e236c3364cb187b2290e3b08c890d791e4e4bc897502d2290c5088793085e24dc30d8c83125e318c0be866512fa23741ec88f91912229c4b484d909ed320e6668cb7045230ce08b8bb3822a030c5c84a4392f225d40b487b710061fc44be8981055218dc482817d120e15b467a8c6311b625a449786671746186c54d89368f272844521856d19ea318c4b4892f174608a43c98117022a14f45c84a4392f225d40b4817d12fa0f6464484b512d210fc239846509b213dc4c08961114a1cd43de8769120e247c3ce417d92f225d40b4817d05511e4e6668cb70452045438f82e30971028621880a112f61ff4212c6cd0f01028621880351266196400c82ef062a19744978425199a08a440f8bb5017e1e4a01ac01905de2dac01a897b06260c5417e830912ca24bc4a789490e6602845218b63142625fc54d8bb28e670e2c1cd83a712b2255442f84290e652ece00c803512f60c244a4831312ca197432c8431103e10943fc83b312f92a6e11189be9487197454d81690fa6290c3358b1b0cd92a6e4ba81690f6e10944bf8a430cd619b431a8a578c2e2da2521c97912ea05a447188db113e241c421890502e60aa40a5814912fa256449583c110bd10963db897912ea05a43fc87e712fa260439787530c6e05f64858a5105a100d65b581650cb200644bc897502d22e2c01a80a1148625f4397817d125613840a481731072210448e88e11196242c2ed87530f6e28420bec97912ea0064521897d0e5e335c32c816902fa1edc3f187fd0ea626044b289050c6e0be41828311120e253c4a4892f11b6284c33586671576145c4b6417d80060bbc1378a570d9a1e043bf8425087610dc218862d0492259429d82bb06220a8c0be892e94af000c66b82ef12920c1418382f112ca24bc4a78a1301d2044408a8223019e1b2c29d877e9487335c17787f50d621c8439186cb0d9a14444a486f105e2253a050c1650cb225e44ba816912d2182426c8cf509ee229445588a7120e227c47c88db108624240b98175029605242ec85d312b224ac168866b000625f43db89270ec6048452b8954806b059400c82ef04de25fc5218949006a0c1418382f10c1e186c30b8965125e253c49b896d044632dc06081170226282c64f80a1004203b45144a438cb22e2c5b5801905de25e44ba8169153624dc521897d05522414485890711c2236c4208173028a05242e9893d12560b442b68cf518c625a44978a1301ce083408a4a4392f200641778b6b0cb22e2c54d893702ca25d40b489ed14861edc401896505f20c444a7892f017e05f44b484d919ea273427b417d996e284c0be811119a62e460788510948727b400c82ef16d619645c58a9b126e2e4466b86b10e421c8c36785110de215a44a782f905f6259449780bf14852e460b2865912f225d40b489690c12136467a876309ee22944558907113e236c421866b02e61f5c0a58965078225625c5c16507160ecc1d6897d12ca200c6414a9b8c3625d40b48a9b02e605d40a4811b15912a6e4bc897502d220f4420890711c2236c48582a912fa27b433386650f6e1ef42b68cf5130225a435887210e461bb4367851093db25d431b8a1109ff1fa44c042a98e5e1f3c3a9403592f225fc0b2801912ea05a44a4830512ca00d44be872f07661f3c3a98905120e236c333863714221fc44c0403592f200644a48307125e0c144b2865905de25d40b48803142200d44b484d90e1e33d427b89a70cc900d665b8a130d621c8c36c8b3f19a5006601a893300320aa41c583b3075a0e6c1d3897d12ca25644aa89ed058e25dc27f8c27000a31b4216842b085225fc49b894903f6186c54d897b16cf200c6404a9b82d219743e986c5153513fe4bc82c712ee) (q (ReplayFast.packedGroup 6 0x1433e865708e212e420d82af032e0b9402d81da833f00641778979006a25dc4ba89810e6a0ac41f7896504de1df449783071292337c37885110d9e1e4c403897109ba1b6c63082df05c612e4214819f0576032429d80050cfa03cc32b419f84de25e411a8249000624ac12b8699033e09ea3bec8070de21444630877d0e4614f429c81130cfa03b432b477d8a221df458d8113142614ec35f867d0d02195c3ae8ab68efb144407680e905c6195c00284bb0cfe02f43ae8671993e1afa1f7c97912ea1bc44b884dd0a2231840d082ef060a0c444a4892f0d9e030c1f78c331416044c00282df00460aea1f7c97502d208ac10c8933127a2dac1d68846856300d44bb8c6113020064177897502d20fbc15881e10ce21c7c3be8965060a0c444a4892f0d9a08ac10c822512fe24cc49e89370f7e103c5b583ad028a114466484968efb0bbc63082b10ce21c7c0f08981034225d40b4822d045e089c10d8933125e24dc49e865716d60514183856712921b34399897f02e61df441e82e9120e0a74429896108b231ba158cc6113020bbc1588949060a0c1c4b2892f100e2d4c38f86570a1e159c36c81131476033c428c6270bbb10cc3c142b198c225e44ba873503420bbc0b482b112ca0c444978c3300c6284c6668969126613641d68847127a192c2ee484783da051451a42b198c2201c66f871f0d9a1b3c4bf85110ace192c49e877d09720ac4174477d92f225d439a8169087e11ac232895912c209540a8876906f22224446890711c2247c46887a10d1e176a1f7c979006a25dc63089750e6a006417783ef12ca201c38f8721108e19f433f85390efa1b344288631127a10bc23884b88efb14e428882ef04de252436c83070efa24bc25e8ab30eba32d2428c53912f200d44bb880712ea1cd400c82ef02d21b3466f897f0c6210bc25c84bd087e11ac3ae895912fa09540a887b906f22bdc3a9484785de3184403871f034225e44ba816903c208b4117821b126624bc49e8b6b060e05144a486cf0e6614440b98839123a232c2ed84d309c215ac07b892a87df25e44ba873503420bbc0b483050622252449783ef03c208ac10c8933127a2dac1d68451028a05cc41e8839120e247442988cb03a2176c06884d309ba15ac4b843ef92f225d40b48c3300c6284c6668969126613641d683ef01a20134076892b127a095c0a4804b03da21440b943ef822628ec06180050a22014c2b541a185de25d431981a112ca0c141898311129225ec4978cb706ba26043228641127a25c410c80f90de230cc51d856b00a600121aec7ef0dde1eaa0d0c975034208bc10d892f127a0c54321864512f60d665368970834309c431982ef04de25d40d087b513021914320893d12e203e417482eb03ba077c5e3837f09660fbc150842f032d09c64ba847308e22604322893c834318cc4ba81a112e2190462a8980834318cc17789750ab61bcc2b486f1130225ec3228315127a24bc61d81df19b22aca01ac01912ea00d4050896504e2068431986370c6a33cc4c04271814225940f082ef129e0bf417d82f112f624bc4a48cb702fa24cc0f781fb127a24dc21780bf15360fd450582a3000a008c15c41a1803200d4050896503c20bbc4ba8169034209c449781f303fe081418a8307127a24dc499897b129211c4378842f0a220fd425984b90d9e032c5da896107960efc1ec87b7057e25fc4aa895912fa08d4393835884e3068436d8019006a02844b281e105de09c449e80ed08e22c6c666893303f624dc1ae897b196e1bc4423811286bb25e401a8ccd126607ec49b8975142625a426c8063003202844b281e105de05a432e8309129213dc4528907085e02fc46d88f5096612e43db87030cc61b0430782bf037a008c1ae813a96370454573855b0a2109c600c8035014225940f082ef03de07a44998937199a2e444bd830912922c6c05f8270972332dc3788117108f030428841a1803200d4050896503c20bbc0d0894906120c1c4bd892f196e211c49b8b53127a07bc4998ccd022e04540608b9096a703b42388c3b022a0bac0288004908f07840fd81e9126624f4666870f81da04520d0c019006a02844b281e105de09bc0d0893703f607a40ff8933127a24bc58d8ccd190603b42388c3312f62d4c5d9855903bd06864bc8019006a02844b281e105de05a421781a1125e07cc1028315127a24cc4bd847107ea337c25984b912c2211c1e583bf07b21edc3f8895512b225f44c0834304aa11543a98af706e5071e44f888e834325e400c80350142259421781e105de25d40b480bf193e25a426c870f19ea13dc452890711b606844bd81c7127a07bc4998ccd04e315745d941c782d203b4238810d05d612e402887b7000a198c010860f037906860f08c83196e24cc08981ef01da24f2050c1e105de081c182831306220804499894912f624bc49b8cb7199a26fa01ac65900320bbc4ba8169006a24cc050896505f20c141898311129e25244bd892f196e33346198211043a24f449b81950c72068428786f101e225b40888619014602ec0028271191e199c471889f10b2213c67f81c7039a063c4b0829d07f20b9c23f805f0caa15aa0e3c97502a2071c4ac81ad04ce0ffc175847712c133fe4ba81d1039e05440c7895912c211dc14e83f8991f1edc3eb871f08871b344bf4271887e) (ReplayFast.packedGroup 6 0x4fc0a58061194e24ca414c3ef12f225d426c86330032250c0b4851112da192c2bf893d05be24cc27b88a711f2233c2ed814f02a21df64958bb712b10fbe034807515910b7e0a2807f0bb613dc64688ca83b325e44ba80cd13021cd43198035125e00644a1816916ea0b2c4be82df129e1ba40ec85110aca192c1f7893d1266118406c814503d6074442a885310ae23e448388e110ee233449185db0f3e1a5c3db87c1059a25ec17786b50e4107664bc80cd13020b7c4a786e90032250c165897d12ea1cd40b4850f07d225c432b84dd08b224cc0ec873312b20ef463a473384b60e7c338c6990ea629a447345c9877a31220ecc63312ea05a409f81d9084a176a22cc21b16ea116216fc9790032250c165897d16ea25d406689810e6a18cc01a892f05be24f410d84710c9614444b884dd0dce0fa422b893308b3329c3008c1502aa109a22bc019128625d40b484250bb605240a5892b18422562212c97902d2232c467891d11f224044758699049a1d4c1c5839f10d50fa63e087b912f627c44bf42df864225e4165897d12ea260439a863302d206fc32b85670aca157c16f82eb087e11ac232895912c205441f7893302be0e7c0f583e90bb61384495808f00c10fa646688d3120e227c429891f111e0de41ba81cd0d220fa43d043ef994e18045b28af885bf06fc4bc89750e6a05a4126826104c625640b180051256054422f809b09c2034c2ed88cd11a6241c44f8853111e07441bc81e103d60e2c5bb8932819b18cc4bc8035125e00644a1897502d21fcc324864d12e224f426e8cf701b6073c4b480cd12f60b2c2bc897d0aaa1cbc45f88b9113e241c43d88cd11d20a942ed869908e6093415b42cb87ae0b1a15bc975027e0544157c38912b10a964bc897b129e332c181843f08de0b3412d8958819b00d449786330c9225c43f98cf70c9a24f406d81cf12d22dd4288801912860cec0cf86b5019a1c8c3678948839f25e44ba84dd02d215cc6488555125622d4001891d124e228403a84f6833f1bbc58640cd92f225d400c894302fa25f439787f30c9225c467b84dd0c9a24f43198169129e0334001892b029e0974659417d87ae30b2066c979006a24bc4a782f5054a0a7c324851113e225fc63089710c9a24f406d87f319ee25d426e8633124e029c0668937032a079420b817d07f225840c784570532073c52c82ca82fb25e400c8943067625d4234846f0f5225844ac871f05321cec0cf40cd92f200644a18035054a03344978927014e0bd4630833b12ea19244b884dd0a2219343f982270c4a28a40be84bb097a30b4234846f0f520fec4be896112b21c7c3978299033f096c36082ab10d233f20bec3c907aa04ea066cc610676192428887f30a7a0334391871f044e0d2435982ae806b00644a189750bd22d6c1178339022a045c2e480d1014600d4288897101862b04060853b0a7a2524002893701d2039c49e864302fa19f43bf865712fe067c62987230e3e0abe35a87a90c1a0f5425d419f882e253c4ba897b19960bdc362846908de25844ac818f053228ac58482aa82fb25e44ba803512e200644a1833916b608bc2f481150a222b0400280e7127a190c074894f0dd6045c06189490f6e20143f987ff100e25f44c0897f12f61cbc23082f70d8a1e7c5228704806b25e400c894306722d6c11785e9022a25d40b48ad901e203bc2b485671256253c49e84e1029e097451889810fe61eaa00cc26f00320bbc01a8977033e253c17e82f905f60bc44bd8965125e25246308807045e0abc158850f02fa19f433f82b70ad2044c05f82dd8c620b6e2188424856f143c117880718c21c8438f86cd056e12f4318875d017e19c20bec01905de067c4bc894f05fa25ec1788949006a25dc63082f912ca201c17d892f055e0ac44c0817d126609444ba81690c96159c49e8ad7028a284c51884d912d10ade287822f085e0adc31881130ace19f2158c5110df61b3c38f42af845e201c6308bef0a22030c505811301f606863268c94833f00d44bb8019033e0abc4bd8313062a06844b2822f125d0abe1778c610fde2fbc37785110e3e1eb4367847312920c144b241a1833e25e401a897700320bbc4ba816906260c541848965125e25243f9847316b630cc3d78cad097612e40318a13199a19344b8838b085e25a4499893d09ba15c449b814503c613dc4d08172833f00644bc803512ee0684177897502d2260439a819f12f60c4c18a83090dba2594497894916b608bc6198063142633344b4893309b22f6c27b88a7115223e447088cf11da176c34c8149028a052c126892b127a1ddc4ac419f92f225d44c08735003200d44bb81a102d20ac4378897109ba0fbc4b2819f03c208b4117821b126624bc49e8b6b060e05144a485db0e663064469419f92f200d44bb801912ea260439a82b107de259440386f112e2137428886db18c20684177826f0efa24bc183879312921b3c66f819f055e0b6c001892b04ae035c34c88e911da241c47088b9105215540258573029225a4489893285b7006418389490f2600d44bb81a105de09bc002892705be0b7416d829d097225841fd842f085224dc0cb8955014a08ec0938a6d127a036c0f28459031e33fc58381a694db25e44ba87350eee076c4ac813f04aa11545af42df85760af42148248855f144406580c90a76))) (q (ReplayFast.packedGroup 6 0x1c3a16fc16905a2198c0f0861b05bd0dae4bc8981054a09c401a897712ea18dc39a87b702d21bf432e86dd0e06202433186c10c1e1e1420f84ad12c2033422a8958854b09c44bc803512ee25d431b87350f6e00644a183d710061fe4066897b12fe256432e86dd0e06117422a86c5129e25844a4829d08360fca138c979006a25dc4ba86370e6a1edc00c894302d223ec47a88e1120e237c468890504e210fc152875312fa0f5c40187f9019a25ec4bf89590cba117422a866b0cc6253c4b081e10c360c8416fc4b3083a24da152c97912ea18dc138843f11f6238446888df0e6a1edc0b4838b01b203344be895910061fe41b5897b12fe176c32e84dd14ae198a138c8f711f2248447d88e111a225e44ba87350f6e05a43cf879d0db61a3c37486e70dba176c4a7897112f621ac19087fd125625fc13180f70ed20bac0e7c46512c103661c5897912ea1cd421f80cd12b211741cf839308aa117c4a7893312aa258449e83210832084c25940cd92f225d40b48383184e04fc67c403592f200644a1897502d2073c2ea85cf09b21374270868f12d225c449582cb0b8e25f43008933006a23d447b80d9120e23e43db87f3120a24843a9898107160e7c3cf8959087e309a01ac97912ea073c26e89710a1e25b426c89690032250c2698b7509c224ac00184d113961ad44bd8b99059625f401a892f14b21a3c06687070e060c0c3e0894f10d2260206cc97912ea073c26c89690032250c2698b7509c224ac26e89710a1e000c26889cb0d6a25ec01a892f124e171c300893300e225b405482cb12fa29642ea80cd02d223ec47a88e1120e20d448280d910d221544c089590f820e7c3a940d992f6253c181810501a203642b5893d192a1bda0e7c01912860b7c4b48b75054a143c522897904e2253c152850f12da10944ba801912860b7c4b482cb12fa1cbc5ba80cd006a24bc4bd8b990dc20c0c38388f5120e23a40e786990dee093412d825d12b224ac1de838509c601542b54271854a25e44ba801912860b7c4b482cb12fa1cbc5ba80cd02d221a44c0845911f623d4470890711a223a4482827109c6171c42a80f70c0225642b589330de20e7c4bd87c10ea511660668869130200644a18321054a0b7c4b48b7508b214e44bd86b5161d14e622c82a50a1e25b4212801912860b7c4b482cb12fa2e645cd87c10e0511664bc82a50a1e25b421287b70ffe201c4bf897b0d861b7438142a5884a25e44ba801912860b7c4b482cb12fa1cbc01a892f02d225c415287b70fe61ffc403898112fe25ec373864115f2253c22c85db1196233448e890711e2240448f87030e961db43cc42a592f225c4288842512ea00644a182df12d20b2c4be872f019a00d449781690a7225ec36f8a6d156e26041f48af9129e116419082a50bb511664ba886b125621544ac814b02a224cc22c893c95f303741818555174e1c2a55bc8690df21eaa536c9750c82190c534c981192a24f2152c97912e200644a18035125e033416f8969084a14e44bd86df12ea0b2c4be872f119a233c48388f911d61a6412682a501a2036c06e893d129e11c443486f505d50a9643a88b912f225ec36f89750aaa19044c08869054914e64bc89710a2225d4165897d0e5e2dd40b4833b0d6a244c390872312661b6c29c867d043624f40a2864301b6176c2aa8d01119910964bc89750032250c16f8969059625f43978b75019a00d4497816914b214444b885450af2151c2a4897b0676201c4f886b5122625fc39189330a7219f40f0821b127a05142ed88cd120e214c0e8843f0f5e10943dc898094b32dd4287896d0b0a25ec522c33b100e1ad43908a2b8ac220ac45fc00309a2272a415c33b0d6a1c842b086f1000a026c62d8505077a00c4136828e85bf00d449782df0afe15cc5b442df92f200d449783ef0032250c0b484f71156229c454889f11f2238441588cf11da0b7c495886b04e2253c12e80d5009509c64bc8019128624ac43580cd12ea05a4190886913021cd413885db0c8a190449e8971043603e40ef88bf12b2058412f83d50d3212ec36e880712f522fe1de8bd5185121ae4ba8149029e054c499893d12b20f545ea427192ea05a4235827112b2054c2ed48698fe620a623987ae85bf25e401a892f07de05a427b88a711f2233c0668019128625d4414893305be253c42a8959029621a439d85db130209c462a486992f200d449783ef02d213dc414893312ea00644a182df129e21544ac814b04c60c840018927114e23e446788a5120e23d445780cd0e6a176c13886450c8224f44b8821b01e6143c175896d0db61bc42ad80a9098625ec5cc87030a521edc307867c90ab0ef442f42df92f200d449783ef02d213dc4148933115223844768019128625d40e789810e6a07644ac85c9127a191416f41cf819a25e44ba87f30f5e1eac23786db12b21cec0e748299152238447680cd12f200644a18975045a2edc4ac873b105226043f987af0f5611cc36d81cf129d20a64bc89750032250c5db89590e7622a447088ed114e23e4467816903b2253c272893d02a23162272c15508e203cc0ef41d98dd2073e12d8698819b25e401a892f0032250c4ba81690c6603344c0873503b225a426c83ef1052143c4b8865709ca1b9c2b981cf192213dc06880dd1256229c4a785c911f2098c4ac88cf0bb6) (q (ReplayFast.packedGroup 6 0x249a16fc7c70f860b7c4bd445992f200644a18035019a0a944c082a912ea1cd421f897701b205a41f6897d0f861e7c48d8923123a238446b890111a21d4c2ed8393073e13744aa893312e206ec0ce8d150a1e033c49b896d07e3186433186670ada197463181e112f61c5449743ed92f225d439a897702d231943b08b8d0d6625a44bd84d906f71f1c1b5c5db0f3e2e0c46642a992f225d439a843f12ee03640b486910d1e1ba436e894f12f611ac238846512b224f44b081510bb623344698907113e247c447837b06f20d0c4aa82a905bf30ac4be42a992f225d439a897701b21f0c1cf879d12661da468a897f085a207a152c43f12f200d44bb80cd01b200644a1897502d211cc23a846908de253c49e896112b21cec0a882a90f56194c2ac85670abe143c152868f0dc2176c4bd88cb06761c8448e86b50d66235c450896912fa33d427b82d100c60fbc0f08115125d0a964bc896d04b625d439d803512ee033406c8019128605a465984d909c225a4495800309a2272c35a86b712f625f432e87d905490aa64bc894f04b625d439d803512ee033406c8019128605a436d8cb309b213844b4892b0006134c26e89710dda143c2ad897b09a20aa44e587d90d6e25f2154c6db12f2253c12d89750e7600d44bb80cd01b200644a181690dfa197437c850f12da0a96138891d10e6221c1bd834312aa06ec4a482f705320b22138c8d711e2073e33185230e0503664ba86330c6e18e453440cd92f200d44bb8019128625d43db80cd0fe21f9c3f6897b12fe25f432e872f01b218cc2e786390c6a24f44b884750a1e1ed44b686db0de61b0c5be894f04b609744ac8c45125503664bc8975019a1fb44be872f006a25dc3f8897b0cba1f9c4bf87b70032250c0b480d911ba236c47c890711ee233448287530e960e2c39389550376252436287030e1a1b6c34786e10dbe0bbc2ed894f12e221ac239870e837710a45fd40d992f225d406687ed12fa1cbc01a89770fe225ec32e87e712fe1edc00c894302d219ac33181e10c2e25b4287897109ba1b7c0e781bb01b20aa448289091216241c47c88e1117223d447588d10aaa1c2c34c85db007e0b0c07e892b129e24bc2f48a5e837725e406687f112f600d44bb87e712fe19740b487b70cc6185c4b6850f12e21b7c4ba84dd0c3624dc307866b03c211cc23a84690946253c0cc8af90376030449741cf92f203343f8897b0dbe25d426e803512ee19743db801912860c8419c894f15f224ba06cc38b12f203343f8897b006a25dc3f3897f0cba05a43db86630c2e25b428789710dbe25d426e861b126e19ac0f087ed12fa1cbc25982df085625244aa86c507262df46768958819b1edc4bc803512ee00644a1897502d2260431b827106d60e2c0e780cd12fe1fe43fe897d12f6197436e870b05de036433581e1096610b42198955126e0eac1c981e9126625645ea893c81b325e44ba873511b6235c483891d119a246c06c879e819b073c1b5838b12f22604138803512ee25d431b87350f6e03344be880312f6197436e87030e161b14177894905be236c46b8907123a233448d82a50f3d0b7e0b4866b0cc6078430d84ad096503363b581cf06d60e2c4bc803512ee25d44c086370e6a1edc00c894302d21cfc404833b08b203343cc879f0ed203644b088cb123a235c48082df0e9625643938c2712aa001420c8c6c819b00644a1833b071600d44bb81691236248c48e88e111ae2404468874b019a1c9c4ac8955073e0fb4499856d19ea318c6538969125e1ad411483f1052911664bc89750c6e1cd40b486db0d1e1ba4373894f12e2143c4b686170baa0014495886b0bb6232c48e88d70cce198c0f0856d18c624bc14bc0f11475073e1b58979130209c401a897712ea18dc39a87b7087e12a425584a3052e25ec3fe880312fe25f40e7838b006a25dc00c894302d2246c491891d11c2235c48088d10e961c9c4aa8c6d06c200141f6856d19ea318c4b4892f0d6a023c1f8cc9b14710fb61c5897912ea05a416886630c2e186c4b689370a1e34544b8893309ba059c2ed4297887e25e44ba86370e6a05a414b436b92f22604138803512ee25d431b87350f6e05a41b5843f095212ac251845912f60a5e32e86dd0e061e7c360891b124a247444f88d71122198c30785230f0a25b44bf86c50c361dc43b98949126e032c0dd82bd031a0fc414b83ed12c1116621f8979006a25dc4ba86370e6a1edc0b487fd100625fc4be8753120a241c48f81cf8f3e1e743748769039e253a1b5c9791302116401a897712ea18dc39a87b70032250c0b4836b0a7225ec19d880312fa1d4c4828907123e1e7c36d868f0dd21b9c2ed894f12e221ac387c92b0bab098c07b82ea8a7309c44bc803512ee25d431b87350f6e00644a181690cba1b74381870b0f3e0bbc48d891d11ae240433586630ea607844be83d70ff212cc4bf86c50c362524256c42f126d11661388979006a25dc4ba86370e6a1edc0b488cb119a247448388d71202247c3a9897d10061fe44bd897f0cba1b7438186630ee21e621b5c979006a25dc4ba89810c6e1cd43db8019128605a4152897d0ea6241448388db06d625ec19d87fd12fe0b7c4ac83bd01990b7e4ba86370f6e05a422e845508be253c4b0893d084a198c16f861b095a0fd449b44258ada318c49785e9042e) (ReplayFast.packedGroup 6 0x79c08e81b0884b25e42128974869b25e40668977087e05a4251893d095a115c4be8753120a2434483889f112e223c38786970ed60d32387c4ad02d225e422b897d0ea6242c47088d10a721dc448488f911d624144838897006a259400c894312ea1a642ed825b04ba190c38789588ee70c0424d477192f21b6c37087ab0edb1fbc4bd476b92f200d44b28019128625d426e84e10e1f25c44958bef176e25ec499830103da126a29cc97912ea05a431986490e1d115e25689790032250c4ba81690fd614e430d83c512b20de4446845711c218cc32488d10e1f25c426e85da8c3725e401a89650032250c4ba8c2d0ec225ec35b8301173625a426c8bdb16fd14e64bc803512ca00644a1869104b609744ac892b078a2edc6168761126625ec35b81ed060225a424d8bdb154112b64bc803512ca00644a1897502d20e2c1f6897d0fd630b43b0876312f61adc3018301173625a449984d917b61c2c5bf88fb17e2238449588a9000613dc03c8926894725e40668977087e00d44b2864d090e256412d845706f20e2c1cc839712fa24cc247c7eb08b3180c3b1445792f200d44b28019128625d40b488871116247447c890111d627dc4be87eb0f561b6c34c842589b21374270896912e224ac161c5ff0b8d033621f8979006a25940b480cd058625f41f68b8f120a2434483889f10a6236c44783f1127a121c4ac825b06f10fc64ba81690c7207d40e8866b0cce152428b8b6887db00d44b2801912860e641d883a512b224cc162c955176e2e1a161c43f019a25e401a896512ea0b0c1c582c506da0fb431c89ed127a25ec24383010dc2256412d8b7e87db25e401a89650032250c4ba81690bb6232c48e88d711e219ac0f0820703ea08042478209126624f449b892f194e328456f897a86db33d432e896912f61fa464042c58cb225e401a89650032250c4ba816909a6136426e84e112d225c44958b8d0d6e143c001808f126631944b684d1040e1fa43f0850512f625fc2b6830115210b0e21f80cd0cb225e401a89650032250c4ba816905a225641e28487127a18e40fa82c309a6136426e84e112d225c44958b8d0d6e143c0018265011e31944b682930fd21f8458f82ef12f625fc2b68a908587176c46588cd123a241c44988530936074416282c319650b46066897912ea096c1bc888b11f223ac15485cf13da1a64370897a8553223447088d1110e247446b8979006a259400c894312ea05a42ed84d309b21374270896912e224ac5c686b70a1e000c047893309a20a9610385050ada19aa066c979006a259400c894312ea05a43db87dd0fbe25f44bd86b31422317c3b0895507160f141ed89591266096c1038379110e223448e88e1107223440b785db02421384564403592f200644a1897502d200d44bb80cd01b20a941c583bd07aa0f5c4ac893312fa1cec0a582a9087e1294168894f04b60de4443888d123a238448088d10ea6176c3ec87c309b213744bd898112d225c437686b519ae1c82168c2a9087e25e400c8943054a0ef44ac897507aa24cc0a5873b07ae25f41e48955071600d44bb816908e611944c089610f860d0c3a98af706e90aa64bc801912860a941de895912ea0f54499814b0e760f5c4be80350c160e2c4bb80cd01b205a4154894f06420b442ed88cb123a24043a987d90f8625ec0cf898085a325e44ba84d309b21374270896912e224ac047850f000617542ad8a66855325e400c8943054a0ef44ac897507aa24cc0a5873b07ae25f41c5803512ee033406c816904b633c44c0845d0f861ba43cf82330ea50a96066803512f200644a18975054a0aa44c087af195a194c168894f19960cec25d81d504260e0c49989590e76096c0a58cf085a325e44ba80cd054a0aa44c08cad12e213743d780350ca61eb436d897701b200644a18321033e12ec4bd81d504260e0c4998c6512b225f439d87d908ad0aa61528979006a25dc06680d90032250c4ba81690e6a0b7c16882a90d1e1ba437385db129e25c446583210a1e247425d896d11ae078433385170cd50b464bc8019128600d44bb80cd05be0a944ba813f0bae0e0c4ac8151029624f4499821309760bbc190833b129e25ec12d865d10650aa64bc8019128600d44bb80cd05be25d439a82a501b205a41548cb30bb6093446588cd119e0e0448e890711f2256446b891f11d607643cf894f08be0c8449e84bb084a078433542a9854a03344bc8019128625d426c84e112d224ac0478003184e2564154845508ba25844a7832104c612d4145841b0832092a154c979054a25d4270892b184e256426e89710a1e25b40018019128600d44bb80cd05be1cd406c81690f3e0fb448d897d123a235c480875307260e7c4aa89330376345406783f1126d0a964bc803512ee033406c8019128625d40b4843f054a260439a82a905be1e7c48d8923123a238446b88d1094625f41b684590bb6256426984d909ba1384236896912e224ac49e808f0a1e000c5db89330c1607bc533856d05a10db64bc8019128600d44bb80cd054a260416f82a901b225d439a843f0f3e246c48e890102d2128c4be8753124223e4475813f0bae33ec34c836d12b1128e4bc8019128600d406682a513020aa44bb80d912ea1cd421f82df0f3e246c48e88a102d231941f68b8d0bae21ac4b4892b19ea13dc2778003001e)))) (q (q (ReplayFast.packedGroup 6 0x329c10a8603033a06240aa800485530dbc4bc848512b203344a781cd087e25d40b481c707160fb4154897c838f071c348868f0bb330741bc41c786d61e7c34b8925038e0de2154c36f12f212144ac80cd129e073421f803512ca00644a1897502d217644bb82a90e2e0dac26c869712d20de45c6839712651c5e4bc848512b203344a781cd087e00d44b2801912861a4436e837912f60e5c1c683250d6624cc4aa8ca7033a0a4c131800486df25e42428959019a253c00c894312ea175c2e98153029624ac4998263194e1c5c4be83db171a25a438784ad114a241c48f836f0dba25ec1928ce48e2f25e4066894f090a25644ba8151127a11f44b080191286052c4998ca702a624ac07982630ba6073421f83ed092224144868907113e247c447879f0db61a4436e837312f60d0c192895505ce0f3c59682a0890b25e4066894f039a10fc00c894312ea05a4242848304c2260449e834d0c8a1c5c4be8491120a242c48388e1123e23443cf868f0bb604fc0a28385078624ca38bc97912ea03344a784851302120c49e8645069a00644a18261039a10fc01a896502d20f141c2813f0bb225dc42b85db15ca134c26c84dd0d1e30a4632896912e21e7c001804f0d6e288c287891b09a20a4c38b891d13960bbc4bd88f10ada1c2a42bc8cb119a247448388d710a60fc22ecc97912ea05a42128c2d06d61b744bd41cd92f225d439a873b130212144ac40cd887e25e401a89650032250c4ba8169019a1a342e886950bb21cd439786930e7626044be895908f6121c1e28961127a21a40e68bb7171a24ac4b480df0e1e0f94247c48f12ed0f960fa8b050cd5073601a89650032250c0b4893303da07344bb8c6506da1fa4335897b11ba0c045a541cd806a259400c8943185a1fac4bd876106021adc4b4870f0e1623ec47e88e1113e215c43d889d039a0b241f2849890d300d44b28019128605a43db876b0ec224cc63286b70d6607b44b4897b0e1e0c043ea897f10d2241c452861b09ee204e493806d102521a642988f5039a1c1c0c786c1126e115e313877e819b00d44b28019128625d40668457050e25f43b589330f3b052c0a2814912b224f449583c518911dae01a8965050e25f43db801912860f6c3b087630d66180c4bd87df12ed0a1e3ee828688af25e44ba80cd0ba6175c21f80191286115c4be8491120a242448388f911b6247c475876b125631e44c0883512b2096c34c86e10dd625ec3ce8970906b25d42438bb7127a0514499477192f225d42eb813f0032250c3b886990dc21bac4bd89710f3a2f5c4ac479d97de25dc287896d12ea174c01a89650032250c0b48151029624f44998cc7194e1f8c4bf86170cc6199c63181e1040224bc65089368ee325e4126825b070a25623b5c97912ea03342eb825d029e054c34c893d12b21ba42438980895b25d42eb81690c3613dc49380391025115e4bc8975019a174c2eb813f087e00644a181690946260422b84ad12b2054c0a8814b125624f4499800307b62e3449389690e1e186c45488e111da1a6437086eb12f633bc4b8470f99ea2f6c4bb8c2d12f5186e27b800f09dd12b609f8975090e0f1449e8385029e0994495445792f2093412d8456894725e400c89430dd21e7c49088f911d61a640ec824d08af2564152c3c50709033621f8979006a259400c894312ea05a406689810dd2115c26985cf09b21374270896912e224ac047850f00061344251879f1236247446b8901092225f42128b8d0d6e25dc1528932894700d44b2801912861f2c3e28977084a25f222bc979019a2604374843f006a259400c894312ea05a422b8699196623bc31b889f12ee223c25187c90f8a0d344bd897d12b230b41c58378894725e406689810dd2115c34c88ef113e223c4748907123e239c48e890111e225d40b48cb30c8225c431b8977146224f421f803512ca00644a1879b092225f4251895906f20e2c1cb8c2d126625ec6538bc2894700644a1847912c21da44bf83c50fee186a248c16907da1d4a22bc979019a2604374843f006a259400c894312ea05a412d825d12b224ac5db80031266249c1a6836b0c8a24f4624847907160f141db896112fa25543a983fd02422414485890711c2225c4208497092a05c40f081f904060c040318937125e32844bd434d806a259400c89430f921f2c3e2897b12ee25f41e28c2c819b10fc4bc803512ca00644a1897502d203344bb834d175e25f4212845712e2128c495849104b625642438bb7127a24cc072864303da176c52481d0892325e40668977069a115c4b886eb0032250c01a8965175e25f4212843f12ea05a434c8cb311d223bc32185510921128e4bc80cd12ee0d3422b89710dd600644a1803512ca2ebc4be8425087e25d40b4825d01c61a6465988e911de190c248c907113e24f443a888f090e0b344ac849106f1115e4bc8019128600d44b28baf12fa10943db843f0c922fbc3b887ab12f6156c2b483010faa25fc22b80051256097434c88e9120e21d416682c901be035449e892f090217a410c810f12c202ec14c894888af25e401a896517de25ec18086490ee2143c4b68019128610940b48003124e0b0c4b48bdb098613bc45288a9120e238442588f511da1c1c34c86c10a461b1c293825b0efe1e044a489590c4e0fec21b8487176e24dc4aa893d1266) (q (ReplayFast.packedGroup 6 0x81c4e5856d0b222d8c4bd892f0fbe02a403883170cd60b464e3810a83b325e401a89650032250c4ba816905a2260439a82d512ee0d344ac844b03b2253c1b784ad12f61b74251892b0006249c29c8969171a0b0c499897102960e5c32081c68a7325e436e89750e6a00d44b2816917b6186c452890711ea247c385879f062e2244322892f043224f2251c979006a259422589750e6a05a412f8153094632ca256c97912ea1cd40b48325185a1acc630880107b61c8449986db0de2052c1b5864112e10dbe168898105aa25dc1a6895903b2253c01a89650032250c3db87c90f7e0dbc4bd41d992f200d44b2844b12ea1cd40b481d911d223b448388e1123e23442568c790bb61dac0a58932895b25e412d86e9006a259422589750e6a174c251c64510e61c5c49e434d92f20b544bb82d11302033401a89650032250c4ba83c505520e041a68c2d129e09344bd830110662f6c23fc96907cb17fc51142d585a22604066803512ca00644a183e512b20aa44a7844f05a90f961688981006a25943e589750c6e00644a1816908960b544a783e502a6052c49589330006329c1ed8b8d124e12144b4870f139a186a1f2c979006a259422587cb12ea18dc39a80cd0032250c0b481c706d60e5c1c686db0dce1b74499895512e225ec0ce83250baa001216ac97905a2260401a89650f9625d431b873502d2128c374813f06d50b460668979006a259400c894312ea11fc4a782d512ee0b443b583db171a0db44b483e512b21cec12d84ad19e21fa44bd83010dc22dfa256c97912ea1cec0a984ad12562294454890711c2236c476877087cb00644a183db06da1dac066803512ca05a45db8383125604fc0ab893d039a113406f83e485a325e416a897708fe253c066803512ca00644a1897502d224cc10382d112b20f141c0836d18ca09343db87e912f60c04370870b16fe23ec2e8848f91c2237c33542d192f200d44b289750e76052c1cb844705a10b5623f80cd0032250c3f58b5d199624f461683c507b6256416a893288ff03344bc8019128625d415489590e7611fc4998ca70ed60f6c5c689690e1e123c066897502d20f8c24283750cd6269c2564485806a259400c894303c207d41008209127a24dc497832301da043405f8cdc88ff25e44ba80191286033415489590e7600d44b2816902960e5c16a893d16ba25dc10383e30bb6232c48e883902de05cc0058927000624ac12f8cf10f6e1fa41ba865d12f50f8e4ba86330c6a32c21bac5db0cd60b8e58188ca85ab033401a8965039a03da154c261078a0e020e6c9750c6618e43d787eb12ed03de1cb844912f225d439d81ed028a05a42ed88471196233448e89071072214c0b781d1001600dc56440cd92f200d44b28019128625d40b4843f019a253c0e6848512b20aa44c08489127a054416a89770c720dd44be80f70bb6234c42b889f0f6e1dac4478c6505c60e2c348837881ef25e44ba84d309b21374270896912e224ac0478b8d01ee098c0af806086eb25e4066894f05522604244893d12ea0b544bb8639090a25640a881cd087e00d44b281690fba0fb42488857121a176c44f8697111e0de216ac979090a25644ba80cd129e0aa44c08489127a054423f8961039a10fc01a896502d20b541ba897d07da1244482890b121a241c470889f112e2344447853906f20d7434b897b0bb6190c4b886f30f561f944bf8401092e12540f0889086eb03344a782a91302122449e8019128625d421287eb07c625ec5cd82e30c66190c3d586f312e10b8e4bc848512b225d4066894f05522604244893d02a211fc4b081cd087e00d44b281690bb632cc46588d304be247444f892b1142223c001892705c625541c6834306e90b8e00c894302d20f4462f86b712d21c3c30d42d592f212144ac8975019a253c1548981091224f40a881cd087e00d44b28019128605a43db82870ed625f44998425072e0f8c4bd87d5173625fc439825f1256000c49388690f561bcc171851112e2188c321877f108e14f4031807100f225a42cd892f05aa0442434c1ed12ea05a43198539108e232c0058aa487c71bbc19286b318c21c82154c0cd129e00d44b2801912860aa43db82870f921f2c3df897d12f625dc1b7c97f064a1acc63089f10e421bc428842a9890a2564066894f039a10fc01a89650032250c4ba836f055218dc3228977127a11f44b0871707c612444be886907b60f44499895506860ff41ba8887123a224c24b849503c207e41018891126e24bc4bd88e78bd232821f1c979090a25644ba82a90c6e25dc322893d0e2e03344a7847d12c219044b880f906de073421f803512ca24144868907113e225c48f888f06f20dd412686910f361da41f1897f092e12540f082ef112225ec3788c610ff60b9c38f86cd05412246177803512ca00644a18317061a24bc4a485e916b630ca434c979090a25644ba82a90c6e25dc322893d0e2e19044b8850f12da03344a780f90b9e0dbc0e6843f006a259400c8943185a25ec36e8869126621cc12f892b00060b0c493896909861c3c03c8bf505de0c5c4978b5b043217a408a487386f21a645ef888a90d325e400c8943185a25ec2428959019a253c0e6803512ca329c5c682150c062dcc4b481890e1e05545bf825f12551c5e01a89650032250c1c583ed072e0e344be893312aa) (ReplayFast.packedGroup 6 0x1a740e7857912fa24cc5ae814900ca25dc256863506ea1c0450f403592f20064343868912ea05a401a82b312f61a8434e81cf128625f449982a912b20d644c08b5d0de625dc4b8865d0c6a12b41ba87b70fbe1242256c97712662d64103849198ca0f5c4b2435992f200644bd869f12d21a744be86a112861a1434386890d3625d40b487890dea156c2b08565058625dc32e86370f8e0dac1ba845503c207ec4b08b9503b90b0e16185ff179e0012159c97900321a2c34386890d3625d40b486f10dde14444b889810c82176c469889f111e0acc1ac8933194e0a4c1c583d5078625945fc895886b325e44ba80190d0e1a240b486410bb6234c44f888f119e23e441388cb123a20e4345835900061ddc4938959090a0de41f6844b125e25942f4821714bd121600c869b072e0e441cf896512aa25f44018c5e87db01c40b4817302e230140fb81190242259449b8c3912a90d664bc80190d161a24002892b069a24bc06b806500950d362f48cb7017a0442159c97912ea0064343868902d225c432085db11a6227c44788cf11f2209c465891d10721444345869b12861a9c352896912fa335c0ec893316d60acc002892b186a012c50982e581ae24ba159c97912862dac00c86a512fa1a2c343816900061ddc4938959073605c41bc81190242046c2258955126e25941e681b483b314444bc80190d0e1a2434d8ba30c0a142c258853713a20444497403585ca00644bc8975027e174c1c489590296054c499892b039e25ec37886ef006a259410984e50ca2244c403896909761a9c1ea8942839f006434d89790d422e044a18ca7052500d600c869b12f205a437886ef0a222604225803512861a9c352839512d225f466b8ba30c0a1e34285875f12ee14dc3db8111125e03366318a52806b112c001897900321a2c34286870d36329c570829307160f6c1e7897d12aa092c143829d0f3e25844928343113e223c1b9401992f225d40b48019128600d44b280cd03b225f4397828709222414484890b120e23e4470891f11d623440e782b312f60d3434c824d090a253c1928359127a128c4b883ed05d61bbc4c086410bb61e7c09f844b055d0fb64bc8359127a12144a7897503b225f439781cf006a25941438491121223e4475834d0d32093448588e110820fb4066816901da03cc497892b04be011401d8959180a0e240ab893289471bc45e4435992f225d40ec897d0e5e073c01a8965050e124448488f911d60d3434c824d056625ec48588e111a203340b482b70bb618e4321864506b225da242c97912ea07644be872f039e00d44b282870922242447c88eb069a1a64126890b11c221041f680cd0032250c0b4825b04ba256449583890702000c5db813f02b60edc4938933127a25540f68425824205ba1a6c979056625ec4ba81d912fa1cbc01a8965050e1244482890711b603340b486db069a10944a786e90dd626044b88bef195a1ed428789770fc6193c4b6897f127a185c0fa8666884b25e44ba81d912fa1cbc01a8965050e124448588e111a2073c0b4834d0bb604fc36d82b312f6033400c8943064a0dbc4ac89f502a224ac49e83e384c603cc175436f84c20e221a6c9790d221b6c159897b12ea07644be872f006a25941438491121a227c44783ed019a00644a186330ba6153c3da8971130219143748797127a253c1bc80f9064a2b3c4ac42b3839e25e44ba81d912fa1cbc01a8965050e124448588e111a2241448388f511b603340b482b312ee19741a6870b0d221b743708a371302253c1f185da869b25e415989770cba25d40ec897d0e5e00d44b282870922241448388db019a00644a1816906020c5c4a7892f0bd21214335863707c62602159c1cf12f225d40ec897d0e5e00d44b282870922242c47088d1120a241c47a80cd02d20acc1a6870b06020c5c4a7892f11220864115893d126605142ed86330c8619144b88a4b13010d361a6897912ea07644be872f039e00d44b282870922242447c88eb019a0acc34c824d121623844688905120e23d40b486ff0a3212dc4b689330a1e25c42a285db027e052c157434d819a0acc0e7897912ea07644be872f006a25941438491121623844688905120e23d40b4870506020c5c4a7892f11220d3410c822b12e224f44998643028a176a159c9790dba0acc4c0434d92f200644a185e9039e25d40ec897d0e5e00d44b282870922242c47088d1121223e44758905120e23d406681690d321c145e1824d05de0c04499894f112203c410c82eb127a1bcc0a28c591301073e4bc897503b225f4397803512ca0a1c248890b11c22104482890711ea0fb400c894302d2134c2eb84d909ba1384347896912e224ac047850f000625b4268892705aa25ec0e7897716ea2f0c499834d0b0a1464497870501d60bbc08a81e102de002c0b9434d92f225d426c89690032250c270892b09ba25c4269808f0006143c26882d512f6073c4bb85c712da1a3c0ec897d0e5e00d44b282870922241448388f50e161c0c18086c10d86253c4bf88910cea19cc3bf42d599ae1ad428241cf92f225d426e89710a1e25b434785cf03b225f4397803512ca0a1c2488905120e23d446d81690cba073a0ecc979006a259400c894312ea05a40ec84d30b9e136426e84e1084a25a44b8892b12ee2e3435b850f000624cc4b684d1124e))) (q (q (ReplayFast.packedGroup 6 0x12dc07987210ec20ca4195838b12ca24bc22580cc81e700d44bc82a912b2071c4a184b705a6175466b897713da0adc49e80190d0a1a1c344869b12ea05a440187f512ca25fc225839506d61e7c0a58153123624cc495891d1746181407988930eca14241e9805f12aa0bac20482ef0929071e16985d519ae25e44bb89ed00321a1c34d897502d20c945c6872112661edc40184850296259422581c68bab25e44bb89ed00321a1434386890d3625d40b489690d4e250c19285390f6e200c4b2844b06d6052c0a989331256329c59b45398ec21d7c1ed860885a7006434d897918c22a2c40089690e421a9c1928942855300d400c8979055225ec16989430d4e1a944b4897d0baa14e44f68a8b12ed17564ba813f07120e0c13383c70b9f24ac0a489328a7325e400c86a712d2335c352897d096e1a1c344869b12ea05a42ed88cb123a20e429c87210ec20ca4195838b078e259449789330f26301229cc97912ea0064343868902d2176c4668907123e232c48e88390d4a25f43428803100225944bb82e112660f1c5f342e182d22dac1d6820702e50b4e154897b056e24f401a8975064a09841b784a305d61ddc09f851112e203440768641092224ba154c01912f21a8434e8943055225f215bc01912f206fc170898108be256416982b7128613b6350897a88bf25e44ba864500321a2c34286870d121a6c0b4815108be176c1b588d30f6e227c447837907161d1426cc76112f90ade4bc897505c2260432281bf006a006434286870d121a6c0b482d312861a9c352896912fa335c15b84b706d611444b2880306521c8225bc97900321a9c4b48cd70d4a25f434d87b70e421d7c19485ff12ca1f2c4bb42b792ea0adc0a7826712550b860df8035003225e43da87ad0c6607644ac82d312860b5e35286a1133a25f2169c035003225e4154826107120e041e1897d02ba1a7402a8b1312f507664bc81cd12ca1edc00c86870d1225d40b481510bb603dc224893310ae13743b68976839b00644bc87f10fda0aba01ac97900321a2434d8035127a07644bd86a10d3a13744a1897d12660aa44ac82d71302073407b89650fda0b4a16bc97912ea051400c86850d0e1a2434d81690c8a117c07b836b12ca1edc169c3d70ec107664bc8035127a006434586850d0e1a2434d897502d21bc4377851112e2260432182d3056e176c46588cd119e247448388f9107222e441384d905ae0764002892b01c2155402582b380c613b415942d792f225d432180190d0a1a242b685a50aaa036c49741d992f225d44b8864300321a1c3448169056e176c469889f111e1a2c16b804f009a0e240ec89591286117c6538379090a24ca16bc97912ea25c432180190d0e1a240b482b70bb6233448388b90d0a1a6c16b89430d4e1a940ec896912fa034407480590a12155449785ff18c625da16bc97912ea0064343868902d2176c469889f111e1a2c34d829307160b5c4ac845f06f10b5e4bc80190d0a1a1c344897502d221541e2896512fa0a1c228836a83b325e44ba89710c860064343868902d20adc2ed88d3113e223c34586a70d4a25a44be81d912662dac16b895907020e2c1e0884712c90b5e22f839b06f10b4e4bc89750de225c432186ef1302144400c86850d0e1a2434d816905c20b4c27282d704c6099c028894312b21a9c0a8845f12d20dac66b87b70a0a0b9629a872285af25e44ba864300321a2c343868902d2001449580e1029e12442ed892f119e32dc05e88f90222209c031804a806b006434d8979006a0b944bd86f105ae14444be86a50d46250c4b4826319ae0d66002809b18690b9601a82e1096e25e400c86850d0e1a2434d897502d21a8434f894312d209841318959000a24ac0a9809b06b2176c2888971119a30d4483856d0b3e22e4172855485af00d416982e1096e25d437886ef0a2225c416b894304c2098c4ac80051256054c1a685ce85af13944bc89710a22006434386890d3625d40b486a712d2335c16b893316d614e42ff865117161744133805b12b2077c0a581e1146917464998cd712ea24ac66981491426173e49780d7092114e6284850100a22902272c05f09d10b5e3028ba30a12017c258403580321a6c4bc8975006a0b5c09f838912b2052c49984dd12f60c9438889430d4e1a944b4897d0c0a1d7a26ec01912f21a8434e869f128625f45c6896885af0b5c25b897900321a1c344897502d2176c465891d10720d644b884d912f61bd4350869d0d3e250c4be896906420c8c5ae8b8d12ca24bc4bb84ad0af21f7c1ba44d980321a6c4bc816906520c94388832b12ca250c49786a70d4a1e4c4b4897d0ec21d7c1c58605180a24ca1acc01912f21bc4379897b13021a8434e869f128625f44b482a9171a25641ac8932896f006434d897912ea12dc4b886f10de6156c2b0897b13021a8434e869f0c6e250c4be8969058625da25bc01912f225d431a864112ee26045ae86ef055f25f40e7c69d12f500d600c897912ea00d406880ed01f203cc497851112e224ac15784910c6a19044bb898116ba073c5c242af92ea04fc0a982ae892325e4495800500321a2c34286870d121a6c4ba81690bb62334467890711f222e44138555009615b42b98063056730d44b441cf92f200d4079892b01f225c4076892f01a2006434286870d1225d40b486ef12f6) (ReplayFast.packedGroup 6 0x24bc077841c891f034406a8455925e107610c83f9867a04521f1c97900321a2c342868902d2012c4108825123a241c41c8875059a30140b982ef125e07841b7c0ef14750b7e403882a856f00644bc869f0d4625ec616897c856725e44958005034e00d44a780190d161a1434386890d3625d40b485db119a233c48388f91172209c15b851112e2038c2aa804b0ada0aca15bc1a712f225d400c86870d1205a42ed88cf11f2209c15b88cd120e247c0f38285006a253c34d834b130231e43db876112fa1a8c34e828712d225ec4b282c999ae20aa15bc979125600140f38285034e00d44a780190d161a2434d82b70096034407180d512e224bc2f4834b1302113c4b28339042e0a54014810c856f24ac00281e7050a24cc01a894f00321a6c031806500da24bc4b48b63186a144407782b712ca113c1a58980856f2d8c19c821718821732142c93d055232744ac41e7834e00d44a780190d361374653897b050a0adc49e82a912b2309c002892b01be0b240f3896506760a541208949053e076c23089810fe21eb20edc97912ea0064343868902d2176c466890710ea214c01a894f0d161a140e981db059d079e4bc897500321a1c34481690bb62334483885316f207440f081f503ce07c44bb8937125e318462e42c992ea18cc3228d08856f25e426e897b194e253c00c868b0d0a1a1c34d815502ae0014495826d12b206741498a3912aa0bbc19e8965125e111c1c680d506f20b34444890710e90a164bc84dd12f6329c0d38035129e006434586870d360e0c4ac82a9127a0a14001819d04da2554149829114720bbc198802d12ca25240c08447071a10140f089cf06f10aa622f89810f6a1eb431981d8850b00141c1895909ba25ec0d380190d3606cc4b282a906de0a12154c9750c661ed44c086410c6e25c44bb80f517c906ce0028ca71472015c0d9428592f225d400c86870d1205a42ed88d3113e223c4668907123e13744bd8035129e1a2c342844717ce0de44c083990f5a1fa44be41a792f200d44a780190d161a1434d8975027e174c066895902a2052c0a9893d126624ac26e8ca7000625ec4938285056e015c16f81b312ca111c1b8820b126e065c1b28361052a04641fd82ef067a0cc44978949053e07f405284991132226c47c88e110ee213416481a703b70a640c683f912c1065e6538035129e05a411f8949053e0bcc154819703c2084410a8499125e25dc44d8c63091d065e105818103b60d7c1f981968417082c671437192f200d44a780190d3613744bd81b312ca111c653868b12ea25541c683e3041632840ed892f03260bfc1b8896087c725540b48937027a06041088215125e25dc6318ab88367329c19d8213052a12cc0c081db03660d7c09e42df850a25e44ba80cd12b2052c49984dd12f6006434d87b70f5a1d844c0897d05be1a8c143897712d2244c4b242b7850a25d40668959029624cc26e897b194e006434d8a3912ca0adc1b7c7b7050e136215bc975019a25640a58933050a006434d84dd12f6329c51c896505260cc44a481531256000c148824b055200d44a78447067a24bc17785d3027e0adc24a8499073208244be82d7985a25da15bc979006a253c00c868b0d0a1a1c44c889311f2247443b891b059a1e7c06880dd130201844b8855f0f690aa61fd840b177224da142c97912ea03344ac81531256000c493814b126613744bd8ca702a224f401a894f00321a2c34d838b07aa0f3c1ed896512aa25f414384470d4625a414282a905de0cf41988371125e252414f8961014e10141fc8495031a064c44d893711c207f4093884d034d0aa666b80030e3a0a3c12586cf16561442142ccd70006017c14282d50e3a14d426840cd827e25d41c4838304ca0f0c2e74035806a03344c087ad05ae250c154813f056e0dbc4ac42b7819a260401a87ad05ae250c15482b7127a25d40a58153126624ac26e83e3064a25ea16bc01905ae25e2154c979056e24f40668981006a1ed432785110f5a1edc3268633003203cc4bd87e9064a25f41f186a3000a13a44b4809b09920b52079c97912ee0064343868912ea05a434e84dd0cba25f42568374819b25e415b893d006a0064345868712ea0aa44ac80cd12f61a8426e89431266052c1fa87b701e60f8c177832106462594497844b072e080c52640f385522564066897b07ea25d426e893302960adc49e816101e6034407680f9125e14444b8864109210fd64bc897509ba24cc0a580190d3e25a434e897d0d42250c34286870d121a6c0b487610ebe0f5c2ff896512ee1f2422582d38c6e0daa079c97912ea1374499814b00321a7c4b4869d12fa1a844a186850d0e1a240b487b701e60dac2ed844b08aa232c4b28961123a0b2c3fc88d712ee25fc64b8937038f10741fa40f38f6e25e44ba84dd1266052c00c869f12d21a744be86a112861a2c34386330c6e077c4bb81e1043219d4402892f144625941c5844b062e2932066c9790552256415b893d006a006434586850d0e1a2434d897502d203344be86a50d46250c4b4832519ae1c8438e87b707c60014495809b02a630d428880f905d203cc1b5863712ee201c3fd896512fe1b641cc829d06f225844448769120e247c3cd40f3889611544b289610ffa0a7436c40cd8552256401a80190d3605a4169897713da175466b81c71286)) (q (ReplayFast.packedGroup 6 0xa3c14a83c304d905fe0d3897900321a744bd81b30e221edc0ed89770d4625a466b873f006a253c34d89750a2225c437d83590c6a07343d187e30006023c4b2897f03ce14dc1fa85090c162edc0aa8959088e0e640bf8293052a015c0cbc19706e105fe4bc8035129e0064345868502fe0f3c0ef811712aa0344497840905fe28b424a43f58a22006434d873f12f21a8c4b4869d12f6076c0d381b30e2200d437d87a303ce14dc66b83590006249c0e68965011e25c43db8977129e139402c805d052604441c481df071624bc4ac81e105fe318c06e844707df126c5198bc083cf335c2888359011e142c16a860b09ca016402e829302fe077a0d9c1db12f2006434e897b0d4625a466b873f034e1a6c0f386ed0a220d64001808f07de259419d87230a6a142c16a860b00ba0f540d943ef92f2006435189690d361a744bd8cd7034e079c376851106b2023c001897103b625dc508873f006a253c143841d09ca01741c48959088e0e641f7850b0c160fd4391828f05261b3c1e7824a87eb25e400c86850d120bbc19e83f5125d0fbe508897900321a14344869b0a6614d465f872312fe0cf4198892f1292082463180dd081a0fbc24b441d850e25e400c86a312d21a6c34e897b19ae0d64047897714221cfc34286891396142429a860b0e462edc177833d12b224bc223839907eb082463180dd09360fbe2aa889911f222ea0f3c97900321a744bd81db12ee2844351896919ae069c01a894f0d0a1a1c344869b12ea05a44c086fb0f86143c2b088bf125620ac4b2844f06d603340a9895883b725e400c869d12f61a8c4b48cd7034e00d434d81e712ca201c0ed893d186e1bec2878a2a83b725e400c869d12f61a8c4b48cd703ce2594403869b06761c8c5f48035034e05e449983e3129e25d40ed89810df6117c322882b12b20fa461341db8676201c0d38035129e1bb43d7851112e218cc33786cf01ca12ec4a4829f077a076c22d895883cf00d40d3817912660f8c4bc80190d3a25ec4a78975050e0fbc49e844d03da079c0e787ef0c8a26021f7c035034e05e449983e312f2006434e897b055e26043f78c36855f25e400c869d12f605e4499834b07620a1c4a786850d0e05a43c4844f0df615a415782a90ff620f4420897f120e238444b891f1216125c3cd876f0e9d0f8e4ba80cd029625621a5c1e1040607e449788e7126d0abe22783b1050e25e400c869d12f61a8c4b48cd70d0a1a1c34d8169055220f4420890711c2225c48f890b0936125c3cd874f05de0bcc3b7872308862522154c97900321a744bd86a312d2335c0b4816f02e6002c0318927000624ac032845483cf00d44a78975028a11340f681cf0c6619143d78980839f25e400c86850d0e1a244ba816906d6176c4c088cd0dda241c4b8885301ca07420bcc97900321a744bd86a312d2335c4a7869b12ea329c489860112ca05e45d28509050e24bc2b082ff0a2225c437d84b10a6603743f78bb70cee1a044ac86330c9a07841cc8a2f1279069e4bc8035129e006434586870d1225d40b481a7039e0e2c0f3893309ba0f0c1ea83cf07b625ec4ac896512aa25f41548447050e1a8c49e837912d2221c4468cd7123a238448088d10e9e176c3938633069625fc4bb87fb042a180433f41e7839e0e2c0d38979006a253c00c868b0d0e25d40f382af13020fb41f486450c8224f44b882df12fa0f141eb83d112b225944aa8379110e247441c889307c625ec1fa87c906021fdc5f6849487c7006434d816918c22a2c40089690e420cf449783ef18090b7e00c89790d461a744b4897b16ea0acc002892b05be026c24783e312c90abe00c89790f5a1fac3f782ae87d325e44ba80190d0e1a240b485db11a6227c447838b0d161a141f6837906d625641e283bd12fa0a1c4b241e7839e0e2c0d38979006a253c00c868b0d0a1a1c344897502d225dc1a585db11a6227c44781e713020fb41bc836b12b21f2c1f443ed88ba113c4ac83e9877a25920f3c1a712f225d400c86870d1205a44bb834b0bb6232c48e88d71072073c0f3838b0d361eb40e687b712ca03cc103897b02de05cc1ba866719ae018c0058517124e25b41bdc00318690d2e4ba86330c6e34220f3c97912ee006434386890d3625d40b489690d3e1a8c67a897b12fa0f5c4f6853912ca1edc1038374839f006434d897903ce073c4b486a3056e25f4142c6090ec9073e4bc81e7050a073c62489590006069c01a894f00321a14343868912ea05a404783e912ee0fb428784e3069613444c082d508ba18dc1bd897a87db25e44bb8c4912b224cc00c86850d0e1a2434d897502d225c431a85db11a6227c44783ed12fa1d843db841d12f603cc4c0845d06d510764bc80190d161a1c242880306f2111c4b243ed92f225d400c86870d1205a44bb89710c6a176c465891d107214440478003124e24cc39f869d073e182c4bd83ed19ae24bc5d280e7067a14dc08843e992f2079c14281cf189225640d38035129e00645ba83e512fa1a744bd82b30a2225c41f489810fde1eb21f4c97900321a14343868912ea05a422e864107d20daa159c0f509c6313a0e7c1e7050a24cc0d38979006a253c00c8975056618cc3da89810c8218dc4b88977056e25a41f28b7512fa073c00282b712d2026c4958c2d12fa0b7c4b2844f0762123c1f1c3e300ca) (ReplayFast.packedGroup 6 0x31840d98019122225f43518969174a00d434d8bef02f214443d485350e310ade01a843f12f2006434286870d1225d40b4836b08be053c3be41db83b225e426e897b02fe25dc63080a11286329c00c869b036624444be86a312d214240eb8035087e1a14343868912ea05a43f787fb130225fc1b5879f027e246c48e890111261d3c3938955033a0f3c002818900be2fcc177829283b325e426e897b02fe25dc63081b30142250c00c891112fa1a8c4b48ba503ae329c01a843f0d161a1c4ba81690c66174c0bc89810c8219144b8893d0a1e08544b6867f0cf21fec4bf86311942171c4978005125606740178afb12aa286c39389590e9e2bdc1bc41b3803225e4300860312d21a8c4be417989ba25ec00c869b0fde0d743d58179036505fe4bc80a11286075c65384dd12f600d421f80190d161a1c4ba80cd02fe126c44d889311c2247446f891b03b2174c31c8637149a24f44c0848712b107660ec8035087e25e400c86850d0e1a6c0b4866b0cce1e7c2b68c6319ea145c4c0892f12d225b43d2833d06b22cfc38e41d980321a6c0b48a110cd6199c2b68c6319ea145c497896912da0cf4458835883af006434d87b7050e06ce4be83db0ec105fe4bc84dd12f602844a18ca7019a00d421f80190d161a1c4ba817f0ba618e45088637127a260424384810fc625644b0897f032f0de420081d682ff0bbc26e897b0142250c65380cd02d205fc49e81b30cd6199c2b68c6319ea145c4978969032e25b20d9c035087e25e400c86850d0e1a244ba816911b6235c483891d119a246c2ed879f029e05444c081a7925620d44ac4197994e13744bd80190d360d645db8b3f12b21c8c22f81d9130105fe17784dd12f602844a18ca7019a006434d816902fe19ac333856d18c633d428b892f12d225b41088b4106b105fe4bc80a11286329c26e897b006a10fc00c86850d0e238c46b889f123a227448d84970f3e26042448481129e258417f83ff125e24dc1088ca0819b0784100820903ea24dc4978ca1127902864bc84dd12f600d421f80190d0a1a1c34d86a70d4a25a44be860515161d945b0875f12ee0f4c4c087b70fea27b44aa879f12fe246c204891d112612540508496806b25e400c86870d3600d44a780cd12861a9c35286a112d225f44bd8a8b12ee27b40bf8981032e25943e5844f05f231e448d891d1126069c49986050eca1d7c1c583d30fea12545f68954834f25e400c80cd12861a944be86a112f61a9c4b48a8b12ee27b40bf8981006a253c0cb8965089e1a1c3e58c791236247444982f91716081c24d419792f205fc4c08019019a250c352897d0d4225ec3538969151625dc4f68035129e1a2c34386890d3625d40b488030ec20e2c1ec83c11266256422e814b0bb105fe4bc8019019a250c352897d0d4225ec3538969151625dc4f686870d121a6c4ba81690fd22d843b08cad0c0a0e2c2888971126617445b58003124e05fc4b283c1079a25644aa814b0242176c1f0817082ff25e400c80cd12861a944be86a112f61a9c4b48a8b12ee27b45b086050fd232b44b885110ba2000c493893316d61a6c3b0838b006a253c345897502d20be410380f7029625641dd895504760484661827481ef25e400c86a512fa1a844bd86a712d22a2c4bb89ed0d0e1a244ba81690bb60f8417040cd806a006434d81a7019a25f407b855b0a221bec37c85a10fd2335c29c40f792f203344be81a7006a0064344869b032e25a434f897b02fe1bec3f487610a721ebc1ed83c507ae30dc319893312b2259407b893c82ff25e400c819712d21a7c4bd817f125603344be81a7006a253c345868702d2143c376896d130206cc15b817d07160fb41ed83c512ca24cc4ac83e300da117c1bc893d110e0d2c48e8c42836725e400c89690d3e25ec343869b02d225dc29c8cf513da1edc40187f512ca25fc227861718f226c4331419782fe0014066897d034e00d44a780190d362e341ac809b126614444b683e30ac20b0c28289770062065c37689ed13020fa43b087110529065e4bc8977019a25f40d38035129e0064342816912f61bdc665865d095a1edc0e687e112ca25fc18086170d8632f20bfc1a7006a006434d897902fe25ec37c869f0a1e158445f896882ff25e40018927019a25f40d38035129e006434286870d121a6c4ba816902fe25a40d989810df615a40ed8c27185a1d843b2895912ee1edc40187110c12338422f845d13da0dac4b28295127a04fc0cb41db92f203344be8035129e0064345868702d20e2c1f683db078a0f44499895912aa0f8c03c83790242306c44641b392f203344be80190d0e1a2434d87e90ec214e43d7838b07b60f5c61b893312ca24f41f1886882ff25e40018927019a25f40d3803500321a1c344869b12ea05a45c68a8b06e224cc4bb850f07c627b437d85db095a1fa4465876118be24741c5895510721092066c1a712f200d44a780190d3625d4351869d12d225ec66b81db12ee05fc49e863903660dc428786fb0ca61ebc3db81d9039a25644b280cd03ea11340e743718a22158445f41b392f225d431c80190d3a25ec351896919ae1a1434386890d3605a44958359029e1444376898108c21f0c1b5417f83b625e400c869d12f61a8c4b48cd70e7e069c01a869b03661c440bf850f0ac222fc002809b05aa1424018860b03cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc08345d589ee21243a945d1907a241c41884548b9f1a7c26d858709ed173607681de8a57032c0de44ff90020d2227ec8e3182e05d225bc4cf0a7d12b61328060892310cc31481bc891f1b3c23c4489828205ca024c27d009213da242ca8911b91206069810888f30aec53a82be88ab042428d81008887237447188f9113e2184421827d008a05ca212c109083b00fc0b94401966a210a1fec625041e19f21fac8030e450fc642e827e87db004c13f43e9844e2d521f1c46d03bd0f86403867c87bf1a5c13e43c3940a1c2a1c6c6d10f090dd60608625044a06f21b8c08f013600121b6c90711010dae361870286bb180c33d434b88960e3424b42e390fa042a170c7df04120b7e38685270215023600284d1011a141216bc3d10bd20a52169cbc1154e0b32162c31916410b0e12b830704f90ade2c5810a855f1b443c0403d89f200f427742a9881606c2143cb6f09ed076e2f888f111422404385868f0d1a076627785bf0e95075e298852b0065073e14980230519069e4f58278832f0bfc06a820900d227220bcc915115a14a20b3c4d7192103ce4bc80a112ca006434d838b01e6250c35286a112fa03de066897a81e70e2c4bc80a112ca00d421f80190d0a1a1c344869b12ea05a4079897b0d3a1a7c26e897d12d224cc3b082cb0f6e07344bb89810cba18dc1b5816702fd03ce1c589790142259400c869b067603cc4be86a30e8a25a466b80f70e461c840bc8359105614420bcc979003203cc4be86a312d2335c05089650d36023c1b88a390a6a017c4e540f792f20064079897d0d4625a466b80a112ca0cec01a843f0d0a1a1c344869b12ea05a40e68807130225dc31b836b10d624ac001808f14722ce402f8b1f0a0a143c29a8cea81e702844b280190d36033640187608143006434d8979014203344a180f312d21a7c351897b12fa03dc1c581498eca30b430440f7829225e400c80f312d21a8c4be80f70d3e25ec0e780cd128602844998035087e1a2c343868912ea05a40b98839123a221c46583790bb625644f683c505ad05260798969014224cc03c881281e725e40668943014224cc01a843f00321a14343897501e625f434e8287076225ec0e781790ba605240a58145034e24ac4ac893d1302312423c879f076e258448d8955123a0ff4660417992f20064079897d0d3a25ec0e78179014224cc1d88287019a250c01a843f0d161a14343868912ea05a40cb898106d619043228971127a075c07c83df18ee0aa20ebc97912ea0064079897d0d3a25ec0e78197130205a43428687050e1a2401a843f06d6191449e864112e205e40508933076203344a1894f055e0b7a0e7c0cd1286028449981ed069624f20cbc97900321a6c066894301e625f434e897b19ae05e45f7851106b2000c49389f112fe25c43f780a112660ec41438035087e1a1c3448975032e24f4321886906ba1eac0e7894e832f028449983b1050e00d421f897900321a2c3438487090225640cb896082f325e400c80f312fa1a744bd8cd7014224cc1d88287019a250c01a843f0d161a1c344869b12ea05a44bb860b040e2e940bc8981034e075c0028359182a026c018896d0dda14242af87ab0fc625fc30b81d90c7224f4243848912b209b452682ef051d07662ed82e30ccd075e66b8ba512f2006434386890d3625d40b48003011e1344284850f0a6e01644b8863506ea318c497833d0221069e0668943014224cc01a89750292052c0d3417992f20064079897d0d3a25ec66b80cd128602843058ba5126625dc1038287006a10fc34286870d1225d40b4863702fe0dac6318149028a24bc495893d0bd20cf40738111000614dc26840f392f203344a180a1126600d421f80190d0a1a1c344869b12ea05a407b80f307160e5c3b083e512b21edc4bb820702f20b4c4c0417980321a6c3b087b7006a25e4343868912ea05a4243836d127a18e41ba40f380321a6c0bc898103ae03cc2ff87eb0ebd03ce07b8979019a250c0508035087e0064345868712ea25dc25681d90fd225ec0798639127a121c2448959129e0c0452641d992f203344a180a1095a25dc07b8035087e006434586870d361d8462f83c512aa25641bc88871112247448388d71126214c24b83f107fa24f4240896083af03dc4bc80cd128600d421f80190d161a1c344869b12ea05a43db87610ebe0f142ff895912ee0de43ef888d12f623844f681b391a2176a0bcc0190d3605e43db87cb0ebe17fc4bb417981ee25e40668943014224cc01a843f00321a2c34286870d121a6c4ba816906d618dc4bb83e50bfe0f141e8875f12b225543fb837912fe221c204891d1126125c24a81e104060bbc27e892e81ef03344a180a112661e744ba40cd814224cc01a843f12f20064342868712ea1a9c35286a1075a03dc4b4897d12f6174c0a581451516256449e8977090e120c1038981129e1f2c3cf82f914e62492050c0190d3625e4050838b019a250c35386a512d225f43028764819b02841c5897909ba25ec01a843f00321a14343869b12ea05a465381d702f225f45c68761185a25a44bb8cf5019a13fc0bfc63713ce19aa0bcc0a107320e941628958814325e426e897b003202844a181d702fe25dc63081b3122225f43518969174a07640ed817913020adc49e82150cfe1a0432585330a2105e64bc84dd12f6) (q (ReplayFast.packedGroup 6 0x2de60f0810e96ef024408b4b7381d20cac0884b6f86460baa292c51b0a4a19b25b5c9eb04f52da63ff86270cf92d7e3ed83b109352d760738219021d2d663f187208a87150c27a431b8482031401942ed85d60bb418d82a0925b08643b6492b925a16bc4954b5381f211c40ef4b4b8bda1f643364b49882206c257cc2fd15f12d1e2198431019d2d0e3f6875e968305140b74b3f907e05b259bc25504f529063508a40965b08d4500405380a63022595c42f14292c963a98b2195522bb258ec9e30ccd174e5448c2304fe006c27a441b8216106c41b85d31649109e114808506722c742134b1f8bd230fa58ec05515cd2c6e1fd849c9627333c3854b118b422f8a285cbb10215014e28580530a012c3636787228a5710bc2954b09934e198a583c185009e062a582c29105260cb412549a993521992581c9710b5e25ca57fc72514fd2bf62f9812304062bee4078a9a95f31a8412886e104fa1d263a48aed97d61c12572cc4702e926ee4dd810a909f18844274ae38bea0ecc0ba4ae18e5622ca56fc1230be6247c41f8a89184613142f986a7156e09f256cc9a1123d2b3e36e8bf495971c2c34687529593130426d86a709e92b162be8a1a95832ccc13e4ab9844a2d1a55bc69709e92ace2e084f4954b2c9c5278a2a9543034c45d44278116109a54dc5f311992a4605a830d0d8e2a160bc88f314fb1c3453ac6850e1126fe10e89be940b17ac5024a738e4629cc38e49179162245c3bc4a738fe21bea536c189030e087c09e4a6987aa0cec1464a638d821e1252ec7df062e0b423acc83f00261d6251fc4f9147e1c1a146c29500a20a3252cc6130e4a230252bc729117d213e392840f109d294e4cf827c949b08745a34a4b843a23ba524c08504520452523c9e7148b184c39288ea9483094413c41c5838a0b3251ec6c70e0d110e1d68313088528de2e18a35807205ba3dfc7bf0cd90b864f08a9705c128ce1ed87648baf175c0854a3195b61d42517c12b036128b633688db164e293c51186871457296c0ba4a2382ea170c3a74a1b89822332508c0850452297a4f3c5ed13cd2836189827c940b19b44d388cc916b0e6c45a49d1886627424fbc5bf09e927d602c811093db1a4c27a49e78b7216fc56543f5867e0fd24e8c6290f0d273e35188dd11b6308c52784ef0d261d4a4e6c7dd0bda16f42e1866d14f62a8a4e4c9b704f926ee4dd88cc938317144858750913f0cfc1118112909f227c42781b087e320341f849b1843a338a4cec8c1107524962fa890e9243030c505490d8446243248fc07702e9247603c83b118a1246e4188108922b039c106810e92231694505490f823e05d2486c0c1120f169419f8a0a920b080c053830b18fd23f60658b1c91df030447748f9938e040a47bca990e0523be2d2833d141523b627c8849154523ae4608c7091d30ebc55148e78fa21d52472c72d0ea5238e05a8239101923862d48a130a05237e026805105cd23560f5810891a70e2c3b148d1828605c2467c7db0ea9233627c868909e1232e35a809f0a1523261c58174918f0824188810a918b1ccc40c48c38ff210b43c048bf8cba22ca3a0c74102e922f61fd81b085c30c5c17048b584aa09f22eac4db0e621752422c8d510891a0e4878682913f227c45a41b391c206ca2e2c8e10b89155647085548a532384294481191c2204234cc8f90d3122be47c88ae8cbb23e432e48b7920e22da2edc9070bb522c648388b08097241c0254733920e1cca40ec91d103922ee48e8b9e8d3323ac34c48b991da1a6245bc8e90d311a0e47286828bb723342ed45c5918e171245ac8c90b8922ce46285c49163230c2e24555917a1552457c8bb0aa922b645c8554904b22dc2aa481d916a1552294c8b30a512066457852880972094025401d903a0072408c81900391cce408801c8e331cc4399467b82821c6218cc3190cf5110e035844283b71a7c0ed41978b12065a141c283193522ae2c08a9084e3160413848a998c228f2453c50f1621204e2fa88128587019c16148a599ae334a44ac5991509224e0fa8a6291231f744e0488f86222832444c20d19410d3619e834c910f0e8457e4881996e317243ec089167d21de04e8a4690e702245a0486b877e2d22434c09d15d91e6e196879a853b0c6c14e486186662a6a159c58f0565215e66b8ba48f232d8c3c84855842e30ea426c60312211c5665b8714908f0c9c5594841810e2b8a41ec08715b120d60498ac083770f240dd419f8fe2067a419c3bf17a91dde13387769057180c5d648138e520eac4098a7d0ea9209e2638821912a05d2168c2d10cd9205656181748f4b171429487a51185100e20188aa90271ca409285c48f1b1e3427c47bf91ba23e4453803c873f0e7c56247a98a521c3457f88ac8f4b241c45747a3885e032c15f479d99322b9a3cdc23f08520afa3cbc7ed0f551e4e0f9866a8f1b33a44524789872629723bec253071e09f23b8c12703611dbe05e8b428edb168c05e81168ed71b0c386474590061c8239dcba111f51cd61e48c6a8e3307ac06981731372040a20dcc7d02e50ae623081d0853b106c14e82b88e2f10bc29782be897310cc25c4711900e168433e470f803613e2380c27f13d613e237fc32f17ed1bbe47c8827009519ee149829504c60904002465d902a0072328c51f0e191766557810a8baf) (ReplayFast.packedGroup 6 0x25c40548b0d09c605a44bc801912ea134434d89cb0a0a02344a18063126608ec352812112fa2a2c4018c8112ee03641e0820512b2052c28e4b0d92d205f64bc8019156a1a9c586897d02fa250a586c97900321a6c353897d19c6250a55ac9790d4600623ccc37312d908ce3a982330f310dce1b989f289cb127444c889713c20db41ad800b0022285a1b9c50f12e200140a2837312f20064497869b0ae615dc4b48977100e2c3439186a509c90dce1b98979156a2c36403897d00322a2c34d89690ec21a9c1eb8942956b143c002897906e6201c00c869b0d461a94391896909cb250c3678535011e092c4e584e5051d117e2aa88b886e7249c4aa814501e625e44bb83730a1e25c40b48035003225d4497843f0d361a2434586850c6a2ad44a7819f08d611c44c0895908be24f255ac50f12e2037445782d311ba0bd433589490f6e2c321b9c50f12e225e401a801912ea24bc21f86890d0e1a2c3428635040a07fc0f98933126e24f441981c708e225644b0894f068603741b98ab511591e8e36787a299db0e842f1c2750d1609fa156c23d0559106e2f1841a96271a845894ceb814e0c2c50b4ce9867a1c72156c405055919764848c2309e905160a280048a3b05b441f88430cba278c28a851d0cc9339e61188cc93b3276424e48718d8e160418682ad10e229ac53e4a0985e6113c24c8a0918f1339618283f0828b051428780a112f2006426889650d3633844b486a30d4e1a7c4be894312f620f4671c8030a7133865b1808919cd337e4cf891e99bb273c3364b1f84522c7a66cc3130afa330413f4cd389e61a3c3854cd18f9607d424d4ccf866e310a660c9eb09e505160a28cc10a21332636f83130fbe1c2a661c56f0c35330605089790032259434d86a50d4e1a844be896912f62d8c65fc33f10fa0fd2628c68718a132f62b886ad0c3511061e38159010a110465e818699670cbc125414592aa05142888cb3128532f610e813c996b101c093835a996717a405080191266259434d822907aa0ce45a0c79d052505160a289f3814225922a1c54309f1206e26a869f0ae2186a0a2c511128617a419c881b028a2b9c01a8019094e1a6c59c894e9037249c090881b028b03cc02b83390bd214444938121028a006434d8977051e2d6c1178b3d04950516073893d03de27cc0a2897493e725c44bc8169003224f44ba816f0d0e1a2431e89f290370ce42f4851112e231c4573822f044607840b2816901e600d421f84a709561284632881f127a25f44ba897712fe0514072872716821f3c40d4cb1878212ea650c67f0ad617fc2734a2188121f5424e45078a1228842834a87810a2a1a64ec8dd13c2175a64dc229010a1576199855c99332d6c0874c97867e292264ac08104f93246301867e84b3037c12c88ba991f21243a8406184c603a42f48060941b1a845064c8d917620e246ac0d311a9320e102866498fb0f5c3f684ba8923088c24847738fb61dca63bcc3511ad31c610b833915cd31be04f8504916b0c5445a4c6b91f21992223c44704b60b32578caf10ea531762bb82fb01ba2fe262dc25118b31a9c13e42df93c22a5c16f489386260e5444941cb8a8a072a27bc4db09ed31563e088e498a7093c17e827c98a31a5413d4c4f900e165433f4b6f8ae6020427b407f80fe17f427b4477865e3342173c26106462dbc173811108ee02ec1504a0d84ae2832212cba1155e1092622c30f0e0d162e2c5806909ed2fee3ed83990ea511e6120832d08f12d060f78b4094e31f3420783b103f229c433b48cf8a1e164c53346778762233a017c67f17f619da010c02f0042140a53dc7d90b8616f43aa8a7b1695310e11280bf02252d965d1860116c930fe4c386a70d4a1a844b5898b18772a2c4c44c358dce18ec40e4c338d0e1d3a615c5830152231a614c60504221e42610c98704ae094412a892b12a2217c4ad4c1d800624aa0b9c04b10a505ae0b985b702d5306e22786e905993016101816b0b6e301253ac5df12021d42170c2050fbe297418b8b830a4e237454b8a7505c1110e3ef8443170530662e0817491571f4c45545018a020094284474d8b7e1d522dac5b50e99186621483350979119630c80ad05a106f610f81bc809b01342324b0b865a2c2a5edc58317b5305e102866a953f2a7c24e4a158c4a031c50a4aa38e520e94551431b812e0c6a0c2c1890042061260ac0c5057d283e06d863d141d302639483930ea92fe61028bf897f7089c3184bf980fa04221c3c267070d276e37889da973708243ee8b9a97ef1f2c5f44bf38c262f525f8c1e107f612f25f6c42f09652fae309866c97d318ec3354be787ae0a320adc15b09592f96097831a8327064c0ee4be38c3e130440c4bdf8f9a1c325edc6170cd91ec632484730de61fcc3d8410b91b620c4102852502152f5631d87bd0cc52cc62d08b30837b10bc0de4bcf8e46156c38d4bc38c2a07fc5a54bb38ab60baa5d8c5bb15452ebe10e80ce975b08444114ba7842e208a5d2c4290541237e5288b8288cb237c175846505412e7e19980bf0ab91d1619f8744972316045c84b9b8c2219b23d9c4750f652d3e0738b4e9733030448a4b958db620725c8c86310ca2944535866d0a461c325c5c21701f52e1e10b836e970b192433e4b83840e19b2556caad10c92e0659a886496fb0a3c14a83c504d9))) (q (ReplayFast.packedGroup 6 0x2e0a5fac7290476351a27fc22109fd17865fa85b30bc134d603b83af0622080c48f8d35107d348e0fc8d22868f0d1c4ea4bc1874209fa1f7c0db08920fba59bc5bb0bed154633585511781049e093880c8ee30e3c59b4357936604b430a80a50ee223041ab880c91d308f4053880c87db1a942f683af0aee08241f688dd1212270c2dd88e89ad7200c19f84bc9ad30ce46b3c223097935961b28361085604da59ac5fb02ea2a9442185bb1669358e216836095c3308c3098ae08bc708e418285e29ac3335c04d837a9a5b34b446e4d5f845e0ce425e4d5d93fa23326adc14306f1356618780a7047a28026abc071061e029c63f48f98aee18f406d88f8955b2ab413e4afb8bde048c26280790ade2bea625c69f06262a7a4dbc8c111b1223e4db888e982f101462544a5840e15bc2524635935a270a2d4c635182d027e04f85a9188135563ec85ed0ea9354e3ec85ed1aa334ac6a7caa918652a063ec85ed1501353611480910edd2dae54d82550d4e2daa50ac42b1429352e4cf816a9a9317d430987cf1549351e352883f10862a2456d8c510ea1347e2628c8f8d46323c68f4c1f940e35142df8c1e940f1cc43528d45140e1d426a2c2550d4a09ea4ffc07313fd350e2f688ea93ff0c444ff4d418fba29fa4ffc0a513fe34c269fc203024615dc2f783ed107e247a39dc6a10246081c2f78ac90e76247a5dfcbbf11e934f61978ce2918f1b3c19886b30b42200439143ed80e60c444f08a891a7a231c34583ec9a7b01cc18889e11512231c009827493bf06c44ef89c29a77048c2fa891e976317b43ee89e315b62ec44e14ad3813e16a45694ca3994619b2523c5750bda29ec5234d398e4a30ca69bc621118134d64f08a89142e004c4474ae58fb617d457244a5894a05d2699c4c51a3d01fe351857300fd34c605281fd142d27560fc89d486db127444d889714a20db45c185bb06b52a7e36f84c50ae2135403d8bf493370c3454f899a9a5f2424696ca971a571b7c34e870a9a532aa433b4d279456218c2d989e909e529563eb861314aa1272692c99f19d9348e05888209a4313142f88d1f89aa347635184f497fb12745fe816e9a37185410089c49a3316ec6194d178fba260a625c12d047a1ca46258c328bfb081c09184c50ade1a8c2fe4d158aee2412637c6b518dd344e3d38cec9a2301dc08d83f09a1f31fc00b850a9a1b08ec6764d0b843a1bfa684c225021d2b3e3e48ace9a0f1b0c0bc88f30e0530c61898bbd0d222bb238bc3330e2d29be0998a6e914f02444534861986205d238bc71710c134162178223036d340e4f38a7e958f031c5634d0182ea33e65618c3299e70cf4671c093022d280e50182aa99b3025c0c54cd18c66199a47cc8f90cd5332626480950a0531563ef83170cd615440844c2b87aa0cec14a4a2b8d4e33e2511c6ad19b10b862c682e08887081c221491d8bea288a2fec5fd123923b62fa8a2a8bab1a8c2ea45f78bee23b2438c7df10e10b7e2c282de94f717b453d442580ca1092232c1ff08c9042e2c1810a941f15dc5074a5d84122972522c7cf1489174e03d85d295bf020c56f490580e224124aac57312a905f603c817c8883000c2204ac98aea3322173c09305cd19ee0378ac88507019433d428185020a0a0b3c57302cd22a611588a8804b168c01246178b02185a52cc3bd19e511462288cd084b3053412c48d580ca2352520c69d18a901460398c2a809b0144026497185fa2902321c5ed14b105464bc80190d0e25d423f89810c8a1a240b48151036600d421f80f30d1618e6446837888ff25e400c80a112ca00d423a893d12ea1a1c237895902a21a240b4868b01e610fc1bc888d036618e44bb864312e22fbc4bd869d12fa1a844a183d70d3e11fa248c0c109210dce1b989f288ef024c23b4ab98b462ae25cfc223173d2eb604e8bac96d3089c5b448cb8b56232a444c5e9111121de301887690d7099c43548fd80b6338a012c2250c4a0cdc47e80250ed9185e361861702f133fe396869899fb17c43aa8849007933ee03684f699f3135412a836899ef27ac13e4a7794ee302239cccb71475117639c845d06f133d612b806b0e8d2d663768b58986730cc3aa4cf388de1f9c19684b4933b26740ba4cf183f62752677c5ed171d2a963368aa511b5339e3e78bda883b019446e88db13c22c9c20e810299c70dfc0b04cd38bda2e6e2c18b9a88b325e42d78986839b261c34f869d12d62e344c5414587b6116206cc14501b2334c497893319c6143c4b88169014200d44bc801912ea259421f86850d0e25ec2bc869f0d421a744b4894312fa0b2c1eb8977039a3192671c96d01b2051449780a112ca05a401a8979003225d421f86870d361a144bd85850d3e1a8434e8969128625f416583d70ec225dc0e6c7b7039a08140bf898099a7036426e42b780ea0ada586c83714d620c44d2869f19a5137626e897a8f470cd43d149559846278403a801300361366081854d09e1036606c89f282fb04842fc817481b305f406c859d12d213643ccc9430a3b25e4353801889b305f406c859d12d2168400c8ab50d36338c4be417d81b225b428689710b2225a4050817d12c91296673883e81b30364050897912ca0cec4a18373806a006425484a50d361a9426c414b874e05d206cc373000a051449380a10f32255449789650a1a) (q (ReplayFast.packedGroup 6 0xebc3578b369c0b080c2c186110bde1f2c1684e039022218c13a4e018c22160c10487dd05a126ee2bf89ba80931a8c1d787dd009126ee03a80a91375337611d801c990b15ec66e401d80ea1314054857f003a321450d4dff8f6e1d8268cc8010cfd23963e288e495bb1a8c2fa81750cba210c3498adc966f1f7459b45bd86620a322a2c7dd040e17d40ba85bd108615144f18adb1a32199a687c5831a1d08ce3dc82329a8f006c2df8d46954f2a9c22a4dfd8e5a1f0c3a54c5190c631426fdc7c30e5a17b4351857b0ea6212454d4df984a20bec13e4d7f898a35fa57fc5ed0f9e2bfa6fbc0bf141537d62f8857f119937ce12882f915e134fe1d68d3e87db1f741f642d385f60b4a6f8c9e910c62694418807301ba094417d8279002604126f7c4c50d5e13e26f6c6a51a69203e2fa812300f2203c69949cf8c2217d4260857b139d2cc60608b309bd710fc1fd84969a871f646a14d6f876235ba40ac43f0f6916f62de85bb145913f627e8b828b7b17bc1d88a2d186616f440a45cf862e1a7c2e74c778d422b22608c5771821306635184f6967f18f43324a65875a1f746e74a55881229524e2c6a50fba081c5d8884302ea271460c486f8c7a379c437445f8c761b9c396845e92370ea453246618dde2cfa2e7c0d709be15e436f85eb0b9e375c0b389a50cc2246a5eacc7717a937a62f7863d028207bc0b685bd0cc9379e31e80e11039173610b85cc8e9b1f643a64de5817a167c04a81169a2708dc68988868b6715c42d94d858d4236126f1c25f028e35ca2d9c69f04ae0c4c2d94c5984ae31626dec13f1919177e3518a750bbe16fc6de4c8d991a05c26c2c2571b09371e3738dc69bc3097c39885de8eeb1dd43aa4a15826a2852561c5f51b822b0c473492583ee24926a7c69d1a9e1c2a212c5790fb60c5c10184251a5522be6e081f91469010636f869d0aea1a6402088ae9bbf1ab4189870a80870c4410480429bbb02f404882110b4a0cac08b41d98be21a642ef8909114207626edc5bf09dd376630a8d029baf01a42f04dd5876219726e9c067041228dc5d888649ba3080430a89c29b9f1a9453c4dcd84562dda6dcc6df0bc1362e1d88d6c93f31a544fc4c198d4a23b259bc04913ce2cda5fcc8db164e17cc0368c191b712c3e1948b0e94f336dc13e4425884a23ea023c06b04fa218c5d0804715651e361d68d7517f101262f589e70f19010e037804910620424021804106d1012603789a5136a01223baca790ee92d2e101806d09b61a9c1d68ab310c628da559c5f3174227a455981748b67362c2d98368966b07ec30a8b4a8e9b29ec59a465d8bea197441f884318461d3232ec5f502ea23b42e0865c9adb1f741038d6c9b9705040f5816a9b2b1a946ca4dc98dc20c0c2f04c5b8be2218c43289e90e9b2b6c3a684f495072a0c38149eb81060bf454d89eb18b5273e1d887dd139d371e39685de97bf1b0c5ef4dc5844e12f26c6c9a51062308c41f811f015a07dc6c6816c9b871c943e7875491cf1c944734db98be601b46dc41ad835a3702679c0b9044a33ca6e0c1f9121d36fe0fd890e9b7b228427a4dbb8dc20bf45764da5898215ec6d24db991ba236c6118b2709e2011e023816a9b4b18441038a049b1701bc6d24b2980d6362c13e499f80d609f44cf8488939301ac06a82fb13922fe2516c5f514592aa63818aa595521d2a51bc257062209f248ec5f51136225c5d08a4f123a28dc6194039840e0ec42fa869d0fb618444e68b4b154a236c01c8b289b6f218c4328ba115b623b2590c69d0dba2c845204db58d3a1b745a68a409a531f6c2fa86c30e4a34a43864db3916e21d2241c21509052a761958a9c8a4301a44f0852113c2308c22a804309e121b6353886c9b631f5c50245218a42175a681c7dd0bda27346814daf865603c439c455d817615720dbc6c717c5031606281b69b571a7c6d54cc18d1e33026d6c31309821a7c3ed85f1075e36ae59284ef1846269448488f51b531d4c3468aec964b1a3c3498b249b4f0e4c3a84da58d5a136c6608a0c9b471b845764c4d8c222d2a241c483189912060f884809973080465c4da18bae367e2938a7c9b3b04ac459414b824a052a6cdc72b024a22ca6ccc46f0f5d2a8603281411541365e2e181749b2b2bc43468aac9b2708043364d91875a28326c7c69d06260ebc576868d19dd2c2658484f6834f01bc0d34d8d807e040a244c1ef0911362e212886297c31094485410b8bf61a945f0810a90db095c26d886c9b1302545b18110961b0fec0d747278e4e1de2143c0af050d194641b8b0d14d619425c2c1fd1b110da6037836895d70e3c3a3486f91ae198a433c5810fa61daa422caeb04ed0f9e117829685571fcc5c2429b8dd219c20d6ca610361064641f883b164e21bc4d98897055606b424983e70536064442288669b1302b42eb4d87862a2dfa52cc43114b1361618a827c852f0c9c14b4d838fb20ecc18a8753149e042a404c4bd0966202423484730545069e12b86a7034e360635384f69aff16244664d7d8d3e13da6bdc1fb197135e641f8bfd984613da083c58d062e041a08ec11d17f935de06b8317021135d62f78207106220dc59389e302ea16f45c14d73991a05aa6b8c30d14f935be10385ed0fba15d434e89cd17622cd44218a34938b242c2de89c49adb273459a49cf939e) (ReplayFast.packedGroup 6 0x335c4f78a670d9a284c026894b1262254417885fa80931a9400c85af02d20f2c6108c310092256c1388931192e1aec67042718e620e7435280a900e6170c60f4049803218442d781691066309c435893f087e11bc4a8898f0dd21cb43e1863f18f2248c4d78a5104e2198c4c485830e1d00be00380050a2201240b286bf02d20e1c38d860d00ee147435384c50b5e048c4b7898b076616244c1802f12ce388c606898913da2b7463082ef06220c140fc8931129624e40758c42805f0ecc2d7896f02461314353807702ca001c01783df13da2b7c3db81e116ae183c4598725131a10b43138939026e02cc688823506cd00be2d7896f005e262456282fd1846254448487b10acb29044c7402f85de31844038b0f0e461c844a8856505e200bc366894a8b13048c2d784c50af635b43088dfb0e82259c57f898f03de263449f87e708ea32b2024c5110d7e05a438d83870a3a01ec02485af098a25bc49a898b0b12259c1d78c0d13da0bbc18882f912622ac44a845898a3a13142d7807b0d4e05a41e58c211862162413c886313d22b146fa89890e1f325c49845898b12262418a82fd1262254404288468b1308b41e58c61192e201c4988b0f0c320bec1838946870f250c2d78944809305a428e807b0b5e13144b78983126a262c308857b070e0ebc3ee85891b5a01244f689311312078417780eb010a32dc08a438782d214742d7896f130615ec03d898b1bde27a443189350d4e259c1e58c21186209ec13c839d0e1e256c4c48159070e25c44a84c31846a08e41b0842912951c6e4b485af12d51c3e17781690a3a01ec2d784c512de260c4b38935131618442bd8c971bde24c44d280a905f620644a886c10de221ac38d895b0f6e1c3a2e9c077023607dc70e44f98ba613e22d4ca510b511a5e2be869f098630c46608dde89e726944da869709e5174e611883f13a90f7e353807b15120f7c2e949bb8986080c4dd42b78d3e1f7c2bd8209015201d415b45e3875a01dc2f14d8384562c1a55bc3af0d4a37ca4f6c6a313da2b0455b43c38d4a0f0a5d2c419174927b63528ac113da2bc2687c2091ba9325e65b80eb192d17ee10280770152343a085c5fb0fb21a9418a8d8302150d561288354809b0ca402643558dd60d5271ac085184a0602232c58308c938ce352839d1c610136378804c8d2f1a5c5de4e3184aa1cc45784d838d2a360a715cab704f51c3e352839d04aa1cc43a989091512308c387827a9bab130c4dd4425876210922e7c0690b9d13ee3ef82090af213ea6d4c3b30e9913ee06b8067062a13ea6cac69d107e210c54b8adb1b512b2e34e883f10862a5c56d8aca9923136c0368dd491db080c18b869d07620b7c41f890911d92cce1158c908ee7161430885ef1c5511363ed869d089a1dcc44c8897151e293c59982cc94e317d43928a708a9b1b7c38388f511e222dc546854d059919ae34f85eb17b119a60fa863d0b6319a42d8866a99ef17d433b4a858faa2a1227ec611040e17bc27e43c387863652577c5f30fbe081c38588fb13d2294457784ee810715f40418cf71c5938be03785eb1b0138b62608a9a9c570814714c66d05be237248bc72b122d38863e98613040a2a0a65dc5ef0c261b1465d8b829c37131470d4c5584123152683c61d1a0d2a1630e86c3150919462c2861d0d860b8a15bc651056d376e11a8d5a950701c416841798d3e14a40bc88fb11462a0a6adc0791ab9353e03d85eb11992d3637082cc91a30e6c4684ab1810a2ac20bec9a102f929ee34e86df0e1623ec4f485f109aa376c6a7469186262d343488e20889311246ad49f98dbe1a744fc407d87661f6434e807d040a29ec5164a958fb61c0c47d88f514a2293c54a4e27840e247a2fbc5750bda1aac1d787db098a01ec4ee85f7184626942dd88dd11ea198c2a78dde8aa3294455785508eb31d640ba473b875a1cea560cc2313d224244318ac097b31b7c40d857117b12a561d88207152915461048550969b0c4c34e87db169a1a743ed83af16663882170c07105c12fee34e873117f5368e1808da287871a4434a83c29c4b048c038858d1459388e2be8dac9c431f6c1d78d948eb31d6463f4e1d8b0a02a470e4e1f8c3a1c9436187a49c3b0c541d98c7e9b6b1f046da4a2d8bda28b40ba85bb19f11d0609180790e81267639483ab13391d062f68a9b140a228c61188c1107e1d0270dc0751409350e3948d428f531b1c17b87a893f334ac55689f911e9386661a88d717ed30660348c189a4f017c1474d1f80f2347a64ac61315fd31ae052861518d531f610b847518f902062b984d50d4e020412a83951a4e3252223c5ed0c2a08046398dd081bb03742234afd80ea131457e49218b4a0cdc4904afb875a081c57d40e581ca111a70bc0e906560452686c073062234326d8c6131b6138560fb80a518fd191e323881c99471a8c2f5856f1945384e096823b0e520d6a59fc615167d328e31d890911ba37f43e185bb0cc523ae30e85ef040e1f5c475851f0a2a328a708c03f02d5383e09589d69c1b0f346b2429b8e5a0a6a705c067075e1a9451b45898412162459b48eb8c3a17bc3eb8207122e14644754d7f80ea35fa3a1c4c700ea15fc3a18df49c13048c10288ea9c03160c2f78c7e987b17b405480730622380245ec8bd06cd170e00b85c31879381e1158114966f)))) (q (q (ReplayFast.packedGroup 6 0x5fc0dd85111aca08d424f801b010e20f4305827107fb1c6c27188ce84e305a403c8ab50b5e048c262894b130625bc05a857b1ab9006e24f83c9000e359411a84d10a2206ec138871b011e138c16a86d700362dd44e5869b003216bc091894b12622624038896f0b5e05a42638017016a16144628e1f0c1e0ff44c6401b8c16006a138cab50a5209c200dc00709a2023c2ab801b0d3616bc00c452982d22ad42d78123003a24c224fc9350b5e24ca1fec42d0f0905fe003808b0376144402480cf07da05fc5b2871b156a16bc4a5896f127224c405a80170c3e1d0a1f6c339191505fe0b4801b0b5e1cbc497847f003200d44bb893718c62604342843f00ff07fc3e1817e8037001c26881bb1296260c4b78931002e006a024c1311871006e4ba8611016a131c2c187430a5225ac47d84e305aa26243ec830f14f9005e36086c90d8e26344f789888023000400b850f12560e1c0b4804d16061a9400c85af0036259c1d78049126a048c03b85450022260c4988bdd16b601fc4b58a1304a236dc1efc1f903da24e45cc893e84a3000449582510bc60b4a158c0010a1e24ac35280190b5e2c0c0b480111262048c03b83af0a8a260c5ee807f12d6284c4f8898d1586239c49c890901822a245b983de80ff01dc1d785af0d4a000449584d5101e312c62d81e11312178c490894a80930ebc35280190b5e143c5818001125601244988ccd00fe260c5ee822b16b6196c38d807b09aa312c62d898904a201f203fc6a5003216bc0248931199a0ebc2878b0302d2000449587dd0562256c12a87310ea624244858a89152e294403f8bbd1592374403d82ef131224e44b58cd7149901fe39887dd0d4a00642d7850f160605a4000892b00fe25ac2cf8e33156e0f2e18282d392a22aec4a542b1875e16bc3528159077226c41c2893904ce08044a88bb110ca094203fc7dd075e1a9400c85af09aa15bc2fb8b3718b626240f08251196e01f670b895080930ebc35280190b5e143c5818169000224ac03983ed0622260c5ee8ac11c6234cc4ad896b02b20ee46138ba30c020e140c4843f049a07844e98bbc8037005c000892b070e013435280190b5e05a4003804900fa24d41d9812300ee01fc4988b5b045e2cf400d894b048e262411c83091aca09fc1da886310ca256c5d08adb183e38cc4688a4101621edc49f898f12720abe32683fc80ff013435280190b5e24d403b83b30a1e2c0c0b4807f0b36006c4c483150af227e4144c7b70f9a26342168c1280371a9400c85af126a01dc09183b302d20004287892b000e27c4403898d0e4a0a244ad8731140e08d400d82391382252c31087a312710a261da8c271aca217c2378247066a0ac203fc04d0d4a00642d7893500ee0ecc2878b03000224ac38d860d09aa15cc03f880f13d237c40f081eb03ee218c4a8893f12721ddc312895b162222d44c4407d8092005c000850f12560e1c02686a5003216bc5818169079601f46108c31126201cc144895b073a1cc450385c30e4a307c4c680a70ffe10b4157894a851300642d78c211066217c613893f12a210fc06d86eb05f62bcc13c4049802e143c1c3804d0d4a00642d78b0302d2260c024893100fa24d430583b300ee0a244b582d313121aec2ba874d03c21e42169c07702460ecc2d786a5000224ac486893919e218546a38aff13f62632144c123076616bc262856f1a9e203c4518c2303f6190c6518939131a263c21586290fce1e0a03ec0170002143c4958387009a1a9400c85af000e2c0c0b483cb0452284461089510dd601f44ad839d0e620a244b5859f167a252c12382f11ac62ef44c688650e4a28c2144c07b09aa177a03ec229199a0f2c0ac8c27070a1e74199849f048e0d82024c6a5003216bc2878b030aee01cc0248935076608146a4807d131a27ec4c4404980e61a9400c85af0a1e2c0c0b4800112560f2c6108c31005e256c1ce87311a8a281c2e1885d10ca1c942df880d15b626340538753085a252c3db82ae805f30842bb883310be309c49f8951087e036c0f986eb05a5005e003802f0009004603b8311040634d40088017111e285a017c00709a20e1c024802f0a2205a45ba804d09c62d9435280190b5e25bc49a80770512259c60685891262284c07588e119c21aec5f7898f0e5a2adc4a886f11c2e19bc2b5458980ee0ecc2d786a50622080c4768dcf13121a542c4875285130e1c02686a5003216bc1448931142603ac1178ce116461aea144cb650d4a00642d7893500ee048c1d984c702d202a42fd89890b0a0c542e98e1f078624e44c687b708560a222fdcb650d4a00642d78935076605a40038bef131e1cb42c487530f722ea44c6458980ee0ecc2d786a51212242c5448ba11bf234ec4a881eb0de20acc49f4049809211ee4b682718b5e25ba024c00709a200bc2868b0309c605a402686a5009200641d785af130618443ee8c3d12622d8c5098ce114ce1aec305810b19de24244858a8914a209c41efc95104a30be41288bbc84e303ac3788e170ad60784668410b8fba18442d7872d0e62263c4ad815907720e0c4d8843f08f624e44b180b3025208041ff89d6809b262c2d7897c8093001c2868b0302d2134401786a5003216bc263898312ce184402489350c160ecc091807715fe263402689890d76042c6708930809b001c2868b0309c6) (q (ReplayFast.packedGroup 6 0x1c08c8129036a24e2085c6b10b560fd203fc6b10b56014a030c5810fbe13f202ec42b1acd006e2158dc480230004008801b0a1e24ac0268169160601fc05083990b5e01f438d808f00ba127c091810b02b6167c1af8bdd071a262434e86df00c2252c18683df073e0c8c4a883cf1272102c538899b093a263436088970c461dfc52787e50ac90f3e060822516ba043c49f80d108990e7e1ef8ab9169e24e449f840b073e12744ad889b04ca0edc5d08385027e05ba030c0a10b5e0e344c4859f011e0e640b48b2f01862aec19780d100b2039c64f895100c224fc0f0844c871b167c35a833d030e21cc43e86750e450d7e24f80a10b5e0e640b4860b13061f74103818713121a7436f8575148e2a544c686c10416252c1868d2b1aa623ec2dd88de841708fc061832f1345061e2cf808f0d6a0cf446585090a6e27d2085c0a1024616bc2878b0302d2080c03881750a8a20fc421898313c22b6c5ee8ceb1866252c392898d0c4610dc1c6405d814216bc2878b0302d200044958bb712b601740ad859f0cb6260c3ee810b13122fec2ba890912162a5c5288d2b1ba20bbc526893882171f741e785af000224ac35a8a4b04e224e44a58129081602c4223405d814216bc000850f12562edc4ad808f160605a4085898317ba01744c483170af234bc5fd405d8b3618041e780011256023c05085af02d21ad44f8827110ae14244c6894b097e017405381870312046409881e1109e24e2085c0a10b5e0004287892b176e256c39883cf07322c0c0b487dd0216082c34d869d129609c44c4420b841215dc18583ef0aa224fc44d8155093a082c205893884e308fc2de410b8412143c58185770fba02842d7816913ce042c4e6890b148a29442a8898d1ba20c2c49c815f976a252a03ec0a10b5e0004287892b07322c0c0b486a309aa131403e849f0bfa01e44078983068e07840f68203127224fc0ad80c101ce021c64c407d8a1e2c0c26a86a3014216bc000892b073205a40458bb712b61cc40858909184609c440d861b130626242b68b890a8e056c34c822b04b601f2085c0a10b5e05a4677875317ba260a03fc01b000224ac0268011000e042c0bf83c9037601fc0ad833902be127c144813706c60fec216835f0b5e006401a869b094221ca1afc0010a1e24ac19c82890b3e023c0038b0302d201344ba894b024624e4058898d0c420d7c4c1822f091a2d3c439879d184a262449f869b070a1f340f1839f12b50d7e0fd87cf13bd0a260608223193d057e2cf833903760f24047850f16062edc114865b142221cc64f879d1c6a1a6c35a853b0a7a0a2c1af801909661e142d7843f131a252c4ad898312a2262436287310aea096c17b854c80ff0f24000892b000e01fc14485af00321a744bd815f091a182a144c007079201fc6b28235093e06ec2878b03000224ac4a580a707fa12344c4830f051215e434e8975024601c40b48d2b11f623d45578811149e285c2df81eb0e9624fc3988c4912b512362cd808f06761ad44038a390e46017c29a82d487fb029c24f8975024601c40b480070c16260c2bb820502be262418787d9150616e4500415f811e1ad451c805f0a0d056e49885af125d01fe000850f12560acc0248b0302d2056c2d7872f08fe006401a8977126e2604342843f0aee01fa0adc0010a1e24ac159804903762c0c4ba894b1272260c094815b13120c3c0af42b3811e143c11686010b362cea0afc5790fb234b45e1415b809224e44ba83cf011e05a435a89131472260c02f857703fe0b5425f8535148a27bc4c6410b800e006c287800112562c0c0b4804d00221c6c55a85af098a259c1e481bb1296042c49880870672056c24f8d65024601e411a8d33114620340588939121a088c35c8b4082b70ce4000892b010e0f2400384270452181c3ce8b5b05160a4c71a835f0d72201c6af410b956a16bc0dd894b079213140b480750ae6029c69988a3021624e42158c3900920d8408c8ddb093d042e26285af0252357411a8d63131a1c9469b401b800e00140088007009a006c246816913e6144426885af12de131c1cc82e1126203ac043810b181a165c294849f02460ff438d8ce109c6171c637869b1312056c159856b0db601846ca8b21164a05bc4c7813f0de612b42e1895080c3021c177830d06022d3c4a58951047e018416283b702bd0ace2cb866f0c9204544c782ef1641056e2718597010e03ac0f081ed022a24fc17783230566056c59289510db6170e38c895a87fb048c26385af00f22b740f083fd022914a62cb808701d605a41158b65022a1c6c1fec2ef067a26242be8daa821712344f985af05c224c404380071306042c24f860b139e0ff2085c48d13e616bc4c186110fba0b8449880870732131c0b483cf021614a45b18ce109c631bc34d89890ea61604548890912962a5c11f8da3058a2542294c7dd0e36181c64281e103ea06240aa893e85c30e6424689f30b5e0b844c18c0d0a52127c091820300e22b74476871b1312162604784e305a914a626385af02d22edc5b2895b0e361cc435180750ea621246fa4399891a27cc2d783b1073214a2170c48d13e616bc0b487dd0c222e6c104858311b6386c527871b011e138c16a898905c22fec294c935176e256a138c6a309aa330a00dc04d003605fe4b385af13e5006e00883c9000e) (ReplayFast.packedGroup 6 0x25d4000850f12562c0c00d815b070e05a465b804902fe017424f8077075a048c09883bb12b6095411c871b142606d41ef891f107e2a242f18275129608d406183370d9e2aec15d82bf08420a8a11cc3ad00ee25d42878b0302d2000449586a7098a135427a8afb068e27a44c1893910c62ae41778bbc826325d409183ad196e143c5818169000224ac0988a1319022a2c1ef87b70fd21fd44c1891f131e2634421863b0c262c72098c3ad00ee25d4003850f160605a4000892b099e1c6c35384c509aa2bec1a3898312722ae44008b310e261d8202ec0010a1e24ac581801b02b632dc4ba816907a60d7c02e83d30002143c4958387000e2c0c267871b00f61a9c26284d509ea228c133824712960d9411c8131101a02c449c4267810a030c19b86cf124226fc29f822b0c5e1fd421b8780836b0be41e5404992ea0004287892b1606006c0ad838702d20f34618880306be1d843b18c810d361c6c03d84c509aa13d4451880d0146241c114822f0c11006e1c3801b009216bc27680188093006c1c3807302d225d44c486a10af20c540ac817f0092127c1d6820302461d62024c38700e6006c4c48579062a05640bf86df0d4225d40b4800707a6012438d8c890f6e1c2c47d8aaf1a6224e409881b482b31b7c3508169079a3084618827910c621944f48a6b10361c1c385871b0d820b1c461898301071f4c4c6401b803616bc00c89f30d360f34066401b870e05a44ba801b02fe0c44041849f075a080c69f8adf13062a2c38d408387a6012438d805d8c0a1ac43b24049862201cc35384c50ae623340408df112b625440ac82670709006e4ba838700e605a41e68c3110060d7c64087610ec61c6c34d84c50ae623346ae8df1014e02944a8894b12720c7c214801b1772182200bc01100ba11ec00384d100021444495816907a2005c0ad82b7087216bc4c4804902fe0e6411f894b016a0c34041871b0837138c5b186b71395020e24f8123098e16bc003857d1ab62a1411a8083131908fe11f836506c210d409b4399898e16bc000892b07a22e3438d857d0732252c05a830d150a263420d848d898e18443ef8a908733131c2d78087047e0b141b2836112a204c421b8301127226340598a8480930004288800709a2005c0ad892b056e10e42d7808707a206ec41e80490dae127c6b28c65118608d43db87ed073110e6000892b003225ec34d869f19c21c6a1ccc001125605a44ba89891306252c4c6898f098e048c2c080b50dba356c683871b0d36138c5b189ca809306ec02480cf07d90ade04380eb07a21acc65b8c2d067a03dc6708765022204545d78608802f0f4400380a90732005c4f9817f0b5e131c4c48585062e2a144c682b7093e020c038820302462cb215bc317171a1c6c15b841b93061fdc0a24017873202a41e8800703761b5c4618439093e35940388235002e16bc23f801901e625244bd897f13021a6c18785850f76317c4028977040a106a00bc071015225d44a5898d1312131c09180170c3a1614462443983760e64054804909ba2e3441585af098e1c6c4c1894b131a262449c807503fe0c3c328439981520004495816907a21acc61680f718be1edc40187f513e605fc2d784c71306252c4c686110b060824364881717b509c634f8bd881ef0f44359827081070d941b08439026d017623d800709a2000449583870a22004402e89f302fe16bc07b849f00ee048c1d6839902b603ac04184e319c22d8c5098a670d6217fc4c480611305020e0088387093e0e640ad83ad0b5e1c6c35384ad0776256c12a848d13120c4c041448d8b5e05a424f83fd13062d6c1d6812300ee131c24685170a3612cc667894b04720c1470144b3893e05a40038137127207e44ea8821107608d44d988bc895b0e1c38d86a70022127c1cc815b075a01dc26385af095a262435e83130afa1d8427987b711ea1a5a256c5af02d2127c1fe898316b61a9c1d6812300ee131c246851b095a333c4a5823919c912b624f8169000e04dc49c836503f208d4410448d8d4e0eb40918077098e16bc71684f9114624e4471844d999e252a1fec3ad0246131c103857b15b2353a1ccc3ad024601dc2d7816901520c4410189bb18fe380438d85851876260a07bc0010a2201744f985af02fe24ac008800707a60d7c1cc815b01d6021407b84e316c6181453340f78b5e03dc000892b070e1c6c353807b010a131c2d786110af6353c45189a51366238c47a894b079e262435e83130fbe219c5768761131a1b743f0898e879f19642d78cb7066e045408889bf03c2028c49c8db1140a06c44c687b707f6207a1ccc5af000224ac1c38169015201cc188839919122d943db89830c22160c10482d087330e1c18881690e36343c07bcb71130501761c38011079a01742d780190d361a8407b405d80220f341c3800718620d7c1cc849f1c1a091c2148363026e0f3c0ad8333173e088c02e8a131ad62014142c6bd05090f3e03b8975098e05a4054801d101a1c6c46c82c7130618442c18205140219b418a87b7190226221ccc975098e0f346188001125605a441589830732056c64b8229131216041cf83cf07eb1c6c1f7c60517950f3e03d8d5c873f028c05a8c9b12950e664ba882b1306184426383cd186205a405480730b060074462871b0d8232244618803131a1b0c4c4435f92ea))) (q (q (ReplayFast.packedGroup 6 0x2c0c22c8387126208ec1d380eb196e0d1c40681270146227c49c43478d4e21744518e2a848f10e40088957068e001c28684391606144c4b38989130e05a44ba84d1098e04b4123871b0732056c223898b0d3a1ca42568935176e2d944ad898307261cc430889c0895b10e44ba812d0152131c4c4858502d2387c4c68729075612b411e894b086212bc4c187ff0f061e0430786c10f4912be2c284c70c221f6470444ad815210e44ba84c702d2144c45f83f50c1e187c4c189390ffe1792223c0070a1a10e4581851309a20e640ad858501520dc44ba816907ae1adc1658b8d16721d844c1893512a21edc308820506062a0a1ccc37109c6001c41e88cf08362d8c206860a848f10e44c48975025a131c0b4898709d61a7c2be8ac51146308c4d283991212252c196824702b602a400e8235088e262c35c8729051a0e2c1de84ab8ea212a6398895a888f25d40b48513073e230430786110c3a187c4c1898d127220142f2439f8b761cac40c898d0d8210c43fc8780848f15f421c8975025a131c0b4850d1606144c2f4883d173e260c49c862d0c2202cc5f188b30c2e1b04394898d009a10c41234347887200444ab83470a1a10e458184dd02fe131c09684591312251411d844710c62044054839f02b5111e35089710ee22544435895a868f10e4008897502fe131c4ab844708b226244a2893501521a841a34447800e143421c8b0312ea131c008813b0a2613440b48249025a056c22c8989128a24d407586a104760e9c223871b16c633842718089119e1aec3ae8c2104f6218c5d088110296028c5bc4447887225d426381690afa356c5b589eb014602cc05a895b12a224e44a58777053a066468244398022001c21bc5af01b110d61e387628853022c11583f981d632dc1fc417d80f20e8c0be88cc88431024393440d81d62c7a1fac0a9040a20821e5c2250cf90f0e1778c4287770c5403983a90785049e0598126873308f405a880c86c7193c3d94347824208ec18a834686bf03ac0448ad6868f0e9c1f84333862e0ccc3508458866708ec1d080730a150c7e04e83db05150ab605a830d0d8e0ab4386429384760c62148c29119660a4a18cc31317810ab658082ac85af01dc1d9827e857703ac5ad8e06856b0ad436b42b7866e37da151c3370d9a1c7213ac7fd0db1099e18b8c7e84a301ec6f742478ff21e1a105c6d10415048e09183ad0bde389a11fc1e10b6108e631989a88023004422c415980f227f42a140bf814e048c03882030e6602fa09bc7dd088d04a629a85330efd046e2b9807518f5042e30a89b71ba1037608d8d22817f20c4675405d875a048c03b85af07e209fc05188631742247c6e081ed127624544a04049875e16bc17782f9060a044408a8953129a02fc378893b0ad604a430f866f14fe1f744c2401b90061ac43b340178e0216dc1f840118002004400b850f125605a4581801b07a201242d7847f003227cc01a89810d361a1c342843f0c82317c3b287b71006201425484ab0f3e13744bd89770c1221cc491849f0aea16a40ad404987a2001c2878b0302d2000449589750092262436f80dd02b6021c02e817f02161c6c1f28b8d16c6260c632849f047e0f7c2ba87df12960c3465d898d0fc2263c31d8be911ba235c54b89af0e161a1c3cf843f0896309c4ad410b800e143c58186df12ea0f440b484c509aa1a7c2b8810b093e08fc03c894b061a2f6451f8aef0f6e0562085c69f07a2143c5818169000224ac08589830b4608ac0a288770f6e30941778bd8821705a440d8c2311ba1a7c4ba87df17b2374418689391776252a02ec0dd02b60004287892b000e2c0c024898907a206ec19c894b00ba042c38d83e5171a1adc439828918ca12bc09b836282170004287892b010e2c0c36f81690d3e15c440d89a511ea1c1c38182f70f6e25445088a5f045e319206ec50f16060004495804913121b7c4ba83d102d215e4085817f062e03dc38d808f07ca2e3435b8983093e1f7c1048071024615445078879127e31244ad80dd072e25444828319129503de18b850f160615e436f897502d21a7c5ec80f70f6e1f7c0acc7d50d82260c5e9898c821725d41e881690376252c053830f00ba03dc38d83e5171a260c24f8c651c421fe44c640f7898a01d434f8a3e80bb1b0436288c3131901264ba83d10d6630b407b8c5f1306252c3db88030fd21fd40bf898f131a18ec309840d0092056c0438cb7067a0a4c16b826504c60a044ad895103c21cdc504404992ea05a42bb82090616029c70d8a830e362e3449a401b802e143c000892b160600441c3801b02b601242d7801913e60dcc28e869b0d421c6c4bd887d0215012600b80010a1e24ac00880071606006c0ad838702d225d402489890d42017424f812302b205fc1d6873b1306168c11c8a1307be337c1284239802e0004287892b00ba127c1c3800700222c0c00d815b009205640bf83ad13120c4c03b897502d21c6c098857114560eec4ad4159879a3594123842906660d8c09b828915720a1202ec0170002143c4958011009226244ba8b030036056c1c3816907a601740bf83130262196c644860513061edc5e58c77043a23ec68d893882630e1c350871b0d7a37fc54f405d87a601244c480010a1e24ac581801b02b60e1c508882b045225444c182fd0aea056403d83f48093) (ReplayFast.packedGroup 6 0xcd619a848e872f1f44210435f872e1122170c06f18b10b161d48e1285771aac48d42b78bd635fa15ac58d17850ab60328dca850301bc6c042678bda2a8a0d6c581189906262f78dbe82fb01ac6c841278d4236ea090c64b0905041e1048106822332dc14040f588e21732075c5991539033e2d68cf2816b165c1f340b3817634f2054c6b51ac1023630184fe80c3167c664405192f21a2c00c404981821c5a00ec22907b22c1a009c7eb0cad0026003800501ea0124009808b00120234003850d08722c0c289801d0142134438d84c7025a138c5b282d5171a260c4c4898b0b0618441048d42803b004c0b2800900920234003850d08722c0c289815b09a21c6c20d8b651316260c1d2835e80270024024808d000e143421c8b030a2605a4050893509a21c6c09683a309c60dc416a89890026056c054820300e2161413340138a1a10e402480090e360dc4289800709a22c0c27182d51312023449a83a3014204b4263816901d6106c6708b63119e262c34d860b0e521f6c33b8a7f1212145c291861f152e0ab438689390786252a004c00909d6012404680070a1a10e45818513099a05a4050815b025a004c49a808b08b200741708235047a262c4a583db058a254417f8dd51a1e07840f88983127e180c0aa8188802700240ad857f011a02841d18afd08b10026004808d0a1a10e458180a1025a05a402889350092021c07584c3001a004c11e845912960cbc15d89830af6184405a88cd1312228c4d983ce80130234003850d08722c0c0508051126a012404380eb0986144c03080090166260c5ad842904560aec08782ef065e0ad406784591312252c2be81cd150a0ab44c687b708ad02ce0308009011a143421c8b03014204b40b48051126a012404380eb09d619642bd861108b202d44c483f9043a24e405987b70fba262c3598538816b18440968439091a1f7c4a580b31a1624e2059c201080e31cc65c4061811a143421c8b03014204b40b48051126a012404380eb098601844c18b5b085208ac08780a3101a228c22c8ac51311018609684c3087215ec22c8d5d016602d449c8d0b1295014603c808d0746048402480870a1a10e458180eb02d2028422c817d13062d6c0288013047a252c1978c43022a24e40f0861f080e06b2028c079010e143421c8b0301d6130c046805100c22622028c079098610e42be869f1ab613e40284061867a0fe408881e101462082028c0a31a1224e2024c127070e0124030823b011a143421c8b0302b624d405080a900e61c6c263812d0e662d9441880511305018604683a10476048403b808d02b605a405080a90406209a024c12708720184024805d930624d432d871a80930e1c03b8061024e02341d0823b000e143421c8b030a2605a4050898309a21c6c5ad84e319c20224533869b0bfe262c35d872900922fd4606814b1b82305c0f08939056e252a024c4c70a1a2c0c075808d00920172030c127070e02341d0806106bf0234003850d08722c0c289893502d2028404284d10e36131c096861109c63384467869b0c0a262c3948d4080c3049c1c3808d074201dc04682070242001c28684391606144c0b480a109a21c6c263861100c22674670898b0d622622093c08d070e08ec0b480a1025a049c0ad801d08b1049e046838701420d7c09683a100f608ec261850d08722c0c0758cb7024e24d40428399130608ac15d810f05de028c61f83f0873302840968169074201ec11d84c3087215ec3088459068e26cc47183cf1295049e2868439160602341c3816901420d7c65b80eb025a0e8403d823b098611641a383fd024e238c4c1844d12710d7e09683a1047610e422c89890d4e0d7a0bec4c3040e15ec2fc817c86bf01ec261857d0626288c1f884f30d1e149c617408d81ea02340bf839f06be003c0058063000e143421c8b030a2605a44ba84d10e36138c1cc82d502b601c449a8b8d176e2d944c589830e52184446089031312256c0e683931aa90e7e03c807506be143421c8b03126a12b421c8079126a2edc4ba816900ea003c004800b00c6001c2868b03130e24c44c4895b107a0fb420681cd130615642ad8611073e262c39483930e6227021cfc6110afa144c3cb898f0f8e1b740bc8d070d8226343fc8b470f010d7e1c3807300ee01ec03180070a1a10e4581851306be24d4268871b1262138c67088cf048f181435d408d811a03d621c801112ad023612380070a1a2c0c289817f011a03d426885890e3503d60468439098605a44ba812d01ea02a42bf8459143635744518235073e262c39488c10c1e187430f898d12721ff42ee439f86761acc5f340f5887225d4096816909860cec003850d1606144c22c89310bd203ac65b883d192e0fe40888983126a078411180a30af61844716899d019e228c4d2804d073e2302046c0070a1a10e45818513088e05a44ba84c7025a0d7c0548459070e1c6c11d8cd709c603d449a8b65011a260c358861114ae262a07ac43912ea131c09680a90476203442e883b02d2143458183a7029605c41fa81e103d604fc4c1893f187e03d4325877107c6256a1afc513000e1344286843916061c6c49884e319c2022419f88cf0d620d7c64b860a888f10e4223816912ea04b422c8cdd070d111e28684391606111c49a84ad992e056a223c43912ea04b40b484c30a1a)) (q (ReplayFast.packedGroup 6 0xe9c49a80850452007409e804912960c241f7813108b10af600380050a1e005c081838704760d1412480d90b5e2c0c15e882b010a260c00e813d0092252c184808300ab1fe431485dc803b08a41ec8007000a02142878b030dfa00740c0860500aa116457382ef02610af600380050a1e005c081838704760d1406c85af16061bf409d8935057a24e4060849105ee020c4c1880516b618945958b1706eb1b542ff84b6810716bc2ba845901060c7e36f8b1285ef088c06082ef0612282c4a5852d0a550af60038005002e040c1c3823b068a036409685af057a260c5ad822f167a252c20880b1061230fc13f83f110ba16fc58a42bd800e0014287801702060e1c1a280d90b5e2c0c09681690aea18540c481fb107e20ec4218c231366278c332854b0c7a32f449f871b01ce085c2cf8089021e2cf40518b491295040e1a2800701b216bc2878b03025a00140b483d70576260c16b813b126a319415e81030f6e0e4449c861503f6270c46d8b2702da04fc5eb895a85af001404383d70672109c1148ae70f3a015418f8291150e092c3ab813d085e35a215ec00707ae0aec06c85af0a1e2c0c002813b0526040c49c42bb800a021c19c8b5b045e2cf43ce8cda852716bc49a8169130631943db80ca8207021c19c80c104462af4573852d01ce28a2065c615031207ec31a4017868a001c06c85af0a1e2c0c0b4898b0e52005c0bf87db074a040c1c380cb02b615e418b8d5108b1040e1d287db0d562e0414940cb868a001c06c85af1316005c0bf87db019600140b48087020612cc128c94b08421162081cb5b0fb60d1400380d9025a16bc002813b126a040c49c8ab901820dd4177891507f624fc0f6848e82070e941a2800701b21ca40b48dc110862b6c6198458802f032c1a2800701b216bc4c587290a1e2c0c0b486fd002e056c2bc81030d760e1c11d83a90d560c5413f886310ca2e844f48adb04a21d5438d87b70b360aec116860100a614cc34042bb868a001c06c85af126a0aec492893882070d1400380d90b5e005c0ad80cb13161ca42878b03025a00140b48103044e0aec1ea8bb705661c6c26286a90a86228c61188e91212252c217832d097a1edc3f98c090e962574396895e8577089c3128345000e03642d7850f160615e40968169027624d429583ab12960c3c6ab81eb127e068422c8db5131d06863f981a082070d1400380d90b5e262c2878b03000a1bf409e8939020624d4116808b07aa0acc0c086b900b62c12081c0a50af20d1400380d90e5216bc0028169075607dc492883f1086278456d810301b624fc2e48459056b1a74255401781960d1400380d90b5e262c394800502d21bf45ad822f167a252c11e80170c4a2ae406082ef06720e1c1d486ab04fe21744328a2515b60b143aa83fb0f6e0dd458b87830276180436a84b6802f0d1400380d90b5e0014065822f16b62cf44a5823d1316143c581813d127202c415a89350cb6131c38d83870ae2131435483a90612005a15ac345000e03642d78005019608bc5ad8b3d129610444c5872907560ad41c3823b0d560c2416b87a705890ad60038345000a08bc5ad8b3d01b204b42d781690672021c5a7894b127e08f420881e310c10a264a882f71295032e1a2800701b216bc4c5850f1606260c3ec84c3126a032c0bf83a5002a24e415a8313070e0c5c0ad821d05110ad61a2800701b2143c581872905750a2606082ef193e04de22c807d0e3500561a2800701b21ca409681690216101c00a813681970d1400380d90b5e130c49a898b13061f642878b030aea05a4144815b01960e1c1dd845881970d1400380d90b5e143c581898b056a24e410f800507aa2edc065839312b5032e1a2800701b216bc4c587d90a1e2c0c2ba872901960aee214845881970d1400380d90b5e262c2878b0305de0c3c22c869d0b5e262c0b486fd0dbe256c4a58a77176a10bc06586c110120af215ac7d9068a001c06c85af02d20ad405288db079e1164527893f0d3a3024419895a85130d1400380d90b5e130c49a89831316143c5818005010a08a426882890c0e1c6c21384c50d522774611890905760e1a144c0c1068a001c06c87290a1e2c0c2cf8289157a1332268c345000e03642d784c3126a08a44c1898b0e5204b4002813d12721344303871b160e1314354838b150113461a2800701b216bc26189350452262c4c187290a1e2c0c00286fd0b3e131c35d8873099b0bbc22c8387075210a2263c22906720f5471a44c3868a001c06c85af0a1e2c0c4c18575131604b40b283ab0276182c2618939099a056c263817f089a1162266c7d9040a389422c44c78b5e001c4c580050dfa03042488223098e1c6c2cf80890f222af435d44c78b5e13143548c951319130e59a89ad031112ce2d1822b01860cbc50544af810e2afa256c0870b4603042e54013802619e2082c315002a08ec13f886310ca2abc53581050e0e154c58144a58bf21292247c3b115c9123634f8ace89071a8c64844578ae229ea226c3b10a8911260328d8c849f093c4e444478f9a291a21cc3a917e910a62ba8d5288430e9460b408186220202072c6eb01c9106e1d88ac2881b0c1468943fd823e22ba1fcc7c116410fd60338a3687db15e46bb43e78afe14821f1c06f10d90f3e0f988f887870e74503439f83e6283a1ccc58d14b9) (ReplayFast.packedGroup 6 0x335c24f8071000e03642d7804d1606023c19d800d1306201c39185350d9e0b541258d26801b1ad466b8659040a15dc3058a2d10ae1edc172400b800224ac0028345000e03642d78989071a182c0c3400588b2002423d8005068a001c000850f1256004c06c8b030b5e002c1c3807300ee1a8403d815b093e1c6c32d8605130611044ad838f04aa00340bf8313177e31da006c3d904520fba005c013000a002c0ad807100ea127c5c6871a80170d1400380d90b5e143c581816900260014007806300161c6c03c85710d3e1354277849f18460b5c46e817f001a09c43db87df028a260a006c5af0a1e2c0c000892b05de0c04024895116b614c40748bad1306043449f87df0c7a08fa005c345000e03642d7850f160605a40098001125600140318b8d0d6e167c49a801d02fe0e8c1ef804900162cbc02c80570a0e141414885ff0eb6260c094857514aa2632005c00500c60004287892b068a001c06c85af0b3e004c00e817f00922e3449a83df07461adc581816900160034125894b108210144a8805d13060f942ff8083078a1e4444c895b04322a3c072893e80bb0e8c2ba87df06d90126180830d05a500762cf86b707ae2c1419c8057051a2cbc1254013800224ac009804d01e60eac1c983a90b5e127c00bc95b176e0e1a009c50f000a004c00b804d02fe0e1c4f9831300e601dc03d8b030b5e1ca4214805d02b5005e00980010a1e24ac00380050dfa0d14581804d070e1aec039807700f603640ad849f0e3616bc39482290cb621cc4c182ef0851004e002800b001a004c026817f02d227cc3ed85af0e521084619894b1206289465a835b1272102400b401380260004287892b000e0014031834516061b7c02680d90b5e1ca400e815b00e201d449a82b30e35007606c85af02d212bc15d8b5b067208bc06183bd18822d3c52f895b056a034449f828912a2242412d845b1799004e28780050016003c009804d02fe05a44f9869d0fb62c0c2d78729084229fc4c1810b1296184c49c8017976a2632009c50f000e0014005800f068a2c0c36f804d02d21a7406c85af0e52260c2ba87d91502355464a8a7f127224244c6860f152e10cc5318702800b0d14004800701b216bc4b78345000e03642d781690a1e2c0c00b801d02fe01241c3823b06260e84060871b000a24d430280a51272021c4c1865b0442056c5aa85790f6e004a043c3a1062608ec2878087160502961d0823b068a001c06c85af014e260c32d815b0af202940fe8332814f0c4c043c5750fbe004e18f8458800b0e84189823b068a001c06c85af0a1e2c0c096800502d2021c49c80a71306166c009815b040605d441f8a89187e0c62060c571098a1ab43804013844a0304312850f011217fc48a801316a9029e39d8458810f0e846e0883f151233b422c4049803a05fc00b8345000e03642d78049171a1c6c043815b01ee1162043c345000e036426285af0a1e2c0c2b8800507b6022c043821d014e260c30186250959029e0608345000e03642d7850f160600143ef80a703ea24fc073810d05de19ac22c40a7868a001c06c84590fbe13142d7850f160615c43358db1061a057c4c64087868a03642d78005027a24e404389830c06360a043c7df040218545028458809300740bf8345000e03642d7850f160604b40b48935074601240ad8579062e080c4828e1502ea252c49c8b27176a225c510898c80930d1400380d90b5e05a4002812d003a05fc49a83a30092260c09d80170a1e1bf40438b5b014e24e4312822501822ae4256891503720cbc1ba40a7868a001c06c85af02d20014096801d02fe0e8c0248983002e143c58184071b8207e441f8b271846225c041871b10361162041c3e50d6e17fc1e287910ebe256c10c87b715aa24fa024c5af0a1e2c0c2ba87df040e35d40658175127220fc4218c2313c62e0c2d88c550b72152c31e815b09e224fc04380c10e36167c48a401d802e0d1400380d90b5e143c581800502d200740ad80490716020c1c38315074e0e3c49a895b1056309c419846f130624fc017839f0f8e264a041c049068a001c06c85af0a1e2c0c00e815b0af2005c096800502d2013c49a882b171a260c38d84c502621fe402a881f127210c40ff8d591295013e1c58345000e036409685af0722256c2e4826517ae24fc09f804f03d605b4582883f0d361adc611871b098a150a024c345000e03642d7801d02b6005c2878b030dfa01241c3823b062a029c41583d91306020c3fc8a42814f0c5411d8345000e03642d7850f160615e40968169027624d470a893900aa020c4c18625044e14ac4a580a7187e26341f886c502090a4e0fb8c7e80930d1400380d90b5e143c581801d02b615e400b80491272040c4158b8d13061c6c02a813188b2046e1a2800701b2131409685af02d20adc570898c82070d1400380d90b5e143c581804912720f5c09681690276040c40282cb0c4a089c3b0871b0a561a6c262894b11d2228c2a141038b5e24d41eb81691306319410287b70ff21fb40ba884313c6270c5f48613132901261a2800701b204b42d78169014a01244158b8d13061c6c0ff84c506ae20bc45184d8809302941eb85af02d224d414981f7100a0b2c0ba87610e3620fc34d84c512aa046a00ec017068a001c06c85af0a1e2c0c00286fd020609241c382bd0716))))) (q (q (q (ReplayFast.packedGroup 6 0x17d4484883f14b605c200bc5f10e52369a00ac091043a05da009c219022500464d38dd0801f0504200816a801b035c034810880131b8c32340078e4209d438e40018022000400380d90b5e255a000c009000211ea005c5990e89001620282f313b10006000850f1256001c00283450016003c581801302d225d44c4812d002e09241c3823b001a0e3c1d0838b12b605fc643886b1006093464487610e361a6c262807b0a86228c4f4880d10c6028c13c833512960c1c058815b121a24e2006c017070e08ec0078975025a00144c481690026002c22c800d130627c4545808d131a1c6c49c872b0c42131403d88c1068d003622c801502fe143c00b83870476003c4ba812d000a26240098b030016012400e815b00e60c44686840d001a218c4a5898d155e2ed46988938803b25d40b4850f000e2c0c2d2801d099e1c6c262802e803b25d40b486050d6200743af8791097e1edc10e810b1271012600a817f0a1e005c1c3823b001e25d40968005131205a40098b03001616fc395898d0d961fd4094877f0c5214b449c802f13fe056a017c4590a1e2c0c000892b010a06d400e871b00f61a9c2b78700803b181403f4017801e25d40968005131205a4009850f1606002c5c686b307b6213438d8761130613143f487f50ade263c4c686130e5626dc5f94015801e25d4002898902d2004c2878b0300160f644018c810ec21c6c34d86b3098a0e1c11d807b0a8627a44318c2104f5004e007800b1316004c1d483930002005c4954013801e262c0098387003a05fc00a8983005e056c22c89750e5205a468686a517ba2e02017c005001e26244ba8729025a05a42878b0300160004495865b0456248438d894b098a1abc03d88870806150a00ac01d02fe0014007898912ea05a42878b030016000449587dd002a012449c815b043a2484128401d84760014007898912ea1ca409681690a1e001c581800b003a260c6308913099e1c6c26286af00f6150c45189e9144a2304406886306b6183c051827f054e14fc367894a803b08ec00789750e52143c581800b000224ac00e815b08b201cc0b483c312b60efc017401d800a003c4c4812d0016000449580850b4a08a419f890d14922d14483893901ce252c0518615082224fc16281e917fe220a009c00f1316004c0bf813708b200044958005001e262435a800b0116001c00e815b0092260c300850700be27c45db895b12ea1ca409681690e622f744c6874f08421024481894b144a0cc4603835a8093143c581857704121164007850f1606005449c87dd12ea1ca40b484211866252c4858bb514a22fac4c6401d800a003c4c4850f1606002c000892b14960e3449c8983002b1f7400a4013801e0004287892b00162edc4ad8005131225d44c5872902d2001c581834507aa004c38d84c5003a260c15d815b00ea11643988c8e803b003c4ba80070a1e00044958345001600144c480130e3613141ea833b011604b44c5816916061964303856f084e29b40ad805b02aa01d451c828b127e1a6c12580db0c7a07cc64a8c6b12722ed408d899080270f5419d808b0a1e335c35a8a691672092c3678a72801f001c1a28436801b08243eb840909c9002e22c80010a1e24ac0038005068a0364581849f0b5e04b40b48989001a1c6c03c84c509aa002c1c3823b074e1a9c27a8159184627a4051883f10c6052c13f81e105de03fc488815a80170d1400380d90002143c495800d0e36131424f8079000a16bc4c48169025a2c0c005800f02fe0e8c252898313e2231c4c6894b0e56102411e886101ba02fc0f0893911de056a007c3d7100630b4632400d800a0d1400380d90b5e26242878169025a127c581800b19ae2a2c3588983001a056c2bb8205001e0e1c1d38d3f123e05fc41f8843100627844f18c5d12a2067c194898f0e462fcc365898c801f127c2878345000e03642d7800b000a26245458983001a056c1028b030aee01c43588cd702d204b4007817f074634540ba894b10861b3c19889e30e462fdc3f4898e801f143c0038b03000224ac1a280d90b5e002c00289891516260c24f800d02b615dc0388169009e040a006c5af000a2624545898319ae00044958345000e0224006838700ee08ec007817f024606d4692400f8d6232fa006c0890d62143c19e818710fa1c8c38e875b0fd20a4413186fa8017143c00383450016003406c871b1606127c1c3804d00f234842f9823b074e1ca44f48c511a3d0036005850f000e0d1400680d90e362c0c09d849f009a16bc096807900fa131469085f302b61ca41d5817f1146203c47488c103c207dc4a5860f0a5624e2006c00b0002143c4958007000a0d1406c871b1606127c02685af00fa17cc39483ab131205fc68f880f067a169439881e112b630941de8bd68017143c0038005068a002c00680d91606127c1c3804d0b5e04b40b4815b00ee0e9c35289891bda10e40bf8ae3124a07840f58205127224fc4c18625038e06844f8871112c6263c4c686330ed21cb43738232801b002c000892b000e00141a280890b3e036424f8387009a16bc096816900ee262421c82b115c605fc0f0890d067e24e457381e301ce24fa005c50f000e00141a2800b01b22c0c24f804d0b5e04b40b4815b0e520eac4c48071001a05fc2268203130605d45ee8cf8801b1ad4000850f1256) (q (ReplayFast.packedGroup 6 0xb4e2be84c101b633f44518bab11820d3c3bc42ab8002078404d819b12620aac0dfc935025e18040df42ab800200640b4872503d60eac0d081c70eea263c3b489628347000409a8c388337000419c811282f3000436187cd03c2143400c845902d21c9430e8973183a144c0cd863102f225ac5ba82ab131e1cb436e874b1212242c4818a9717561c0c3bc8515034a17120bcc57d0982036c0bc88a303462302165c0010a1a25cc39f82cb02b617a419c811312720b4c0fd81e9126a04dc07988690b261ae2169c0010a1a0064165815b0bd225cc19c811312721f3c0b487250c3a0b3c485890314a219b40d6857b0a2a26244b580c30d6a1cd44ab42cf80021f3c286801908b205a439289731bfa1d2c4c787310d1a256c2378cad0fe22624361858111ee06b2165c0010f9e143400c845902d21c944b985830106339c46e88db152e293c6198dfd0e960e2c4c7873112b611bc1c08cad04c21fc44a8898906062f7a041c001003211640b48c1d03c208140ff81f3126a24e4097819d0476071c041895712b6258c09f825f18121cc41c983430595000e001800085972bdc1bb42c589ae17cc33042bd80ca304204ec053025202745734173870a05cc1c142bb89aa1a9c5b741d18f6e1dfa0b9c43f049a05cc0e841b9827a06e215bc7e90d621c8215ac7c119fe1cb433889090b690a6e2c08aed153232e20eac7c5053506e6029821503aa03bc0dc40178e62005a159c6e91b66306a158c3ad04f9027e26d80691a39000600085af013d024603583b31ae5001e048800682e304941c88170855f04bc18d42a98b0a0ab44dc88d4854f2a9438641bf87aa33620c9c1df0b2a3462091c1930245046e0df811a829f053c09142919792048a09bc1370245042e0df810a851b31f40914105837e0412009c01302450a2e1ee812284ff0abc09141a18342048a07ac0f5024509ee6ee8122824304840914275981e048a139cb9d024509c60df88a684cb31c409142639852048a12dcbad024509565d3812284a32d4c091424b925a048a0cac1bf032906660df819884932224091423f9926048a11eccc7024508ee4198122846730dc09142318946048a0e3c1c70245088e63a8122844306fc118421b88e2048a106c20d024505760df815c8433086c0914217837e122a10ac4870245084e236812283bb07740914211837e194a107c1bf0ca9077e325812283ab193c09141d3837e28a207dc1bf01f503e607c81228373077c09141b583aa048a0d9c217024504760fc84070239055e23a8122827b055c0914093812604f20c9c59706dd03be0778122830f02bc17a82e2822f025419f85ab0172088c08b418390aa048a0bbc06501aa05da0c0c6151b2505de10185d1180905d63fb862704420d720b1c6270795057e08f82a882b3089462b4155816e2f8a0a9c2190245046e0c1811b031503b6091832b01da004a0a8c06705f603543a3414f8c9603e4107847d032504f61978b7a8277085409141378b320cfc5c3413181aa0bfc084412182ae0482079cb8702450286048821d1555014e108812280a3208c09140498c9a048a01ac213024500660298977183a0064050896512ea11640b480f3006a11fc028804902621384343843f1302048c01f863708da06cc31c8958825b1e2c3c782cc80030004493409f800224a2029c12d12d2014c09689690b1e30744f98979006a0124091821b08e2253c09880d101aa056c04f8a3b06e6250a098c051006a27cc60e8049024611b44ac80f308fe26044ba815308e2253c22e888b151e2234001826d08ce25844bc80190d0a1a6c21f84e105b20b34167806304e60a644a18b0b1291012623f898112f200643438685006a10fc4ba84e100a227cc0b48151029e19144ac81b30bb6118c23588791246214c3d08961129e037c02483eb03a5014e288859b00a625f4001845900321a6c35283591285014e288859b099217fc00c869b00a504b63cc8ab512fa27cc1eb880500321a6c3b0412981da048e49f85af1279046e1e3816282330cb425e41058006144407d8104822702e4574410d862e0ec410185f517c233da085c0910006087458c8014820b168c08740138b5a004a081c6ed0fe211bc1b1838907020efc0ae40f78b0603da07fc58304120c5c38688fb14a22abc07bc5250bad03a61298aea81cf180c51940e5900e0b2206ec09b0b5e05a4116865b0c020f540c5815b023204bc49c861f015a1e9206dc57d007903662bf803c819708b45ba8601122619fc35d855f0a01030e0958d3681832dd45d18601096102fe095835a81632dd435b8358814f11d4237893f12b6094c1cd899e80fb0c4c3ef8067041213ec2a7807c814b24e405b894a812f15ec2b78bd0800f353419f82290a221ce42ae8569000d00ae04a8cd70d6a215c19e85090056158c6c4408f88261de2045cc2b0062090416a8561000d022621d833104821b3460a40878e4a1ee43aa401f8056007c282408587661222041c3d5012e060203fc5ef029501f62bb85b1138e304203dc57900d2135c2f040798d3a1b7c6f0407784ae0eb40358d7280eb15d40fa863d1bce235c2d84073828233d2038c4df0b65017e2b78e2e80bb1fac3d540578bd607a402b405b8b5a200438f4059889e0b3202bc56f167d013e04882290ab9012606f8461059d00be1d883fc803b) (ReplayFast.packedGroup 6 0xf5c63289830ec21adc4b5869b02d2307402a8939103e10c44a5808b02b60ce405e822916ee14b4297877e802f0f5c35980cc8013000c0008009183a00644a2816908b207644ab8729002e143c4b980830082262405489f10d960b6c4b5898313a2252c351856f127200b404587c302b6263c1a685e90ede067c5c54041800200640ec89570e52005c2878973010611640b48c1d0dbe1a740208983106a188c498877f0af21b0436882111296263c18780d90e0d0106000801908b21a7437e81d912ae1ca400b850f12e6020c0b48c1d0fb201044c780790f1230cc4ad838b08de329466540798002307400c816908b207644ab8729002e143c4b98041131e15d43ec86df09be24244808a9700f2379c695895b034a2964498830f1295010634e84df0e5a37f431d80408107000422c8c1d09be05a43ff87fd0fce260c4c4898f0c761a743968dfd008301044844017800200640ec89570e5211640b4896f0a22005c3db87ff0ffa1f9c4c18989131e184434e85811bfa0844485851f0d8e2944409894b035a24d4041804f02b5005e00080190a2225bc0ec89570e5205a406180170ada145c28d8515013e056c2f4811301e606fc49c8195129604ac20888b1109606c40d781e1031e0a5c4b1829f083e0fda04fc0030a2225bc2bf85830b0a25ac4c180e51311005e000800301860064288896f03b2255c394845902d2307404f8989059225ac35184c1007a22846118909002e263c39687511bfa0e2c1d58983126a08b425e84331272187c6ce41d980020f240bcc42d18d9005e001800100321164164896b0d46307426d819f195a11bc0ab895112b6096400b806d02f1027e00080c30032144422c81690dfa027c0ec893103b610c40dd878112ae1b043948211131e089e2398cac84231a7439687c10dba2aa20edc0010032116434e86fd0a2225bc0b4894b0dae1b1c187877f0f0210b421989570c5a1ca43d8898f0e5a1f0415341d9800217a405a81130c5a06fc0dac6d70efd027e00084590d3a1bf4061851112de254437081b502b617a40898939037e252c36b82890d8e02dc04f41bf800210c42ae822f103d06d600084590dc2307412e869d0a2225bc0b480d5060606d421887810d821c1c4788a8d059a10fc65684b5131e0e2c1fc41b58606116437086fd12de252c36b80af0d8e027e04f8780818725bc22c82ef06760ce4196832113121b5c498894b12a21a742c28781015e1b1c370809f87f6107c383896311e60a64501408b8ade135c06b806918d100264c680010006002434d8019128a1c940b484590d461a744b589890136335c054833b12de144439a861d01ca0b244ab87b7013e022c49a409f8e7e05941d581250c1630cc2ab890b097e1712004c09f000230744b789450a1e05a422c897309be00243db87cd0f9e1ee44c48983131e02a441a81a1033e25ac498895100d215cc37584f702ce228431982590185002600080190a1e1c940048989015225ac0168b89012e056c41a8982805b0004001833b183a006422c897309be05a4016898f033e1fc44a886eb04ba0764398895b08de0ef425d87af070606d40ae822d042100b626f86e70e5a1d2c0ec890900762ff2004c001183a006422c850f12e6137c0b48009130615d4016898f17e61cb431d804111b900b60008c1d003205a4287897308b2137c36f80091306184c2ba886f005a056c0d2c001017a0ce400c85e90a1e25cc22c86df0dfa307426f81b304aa055c1328de519c61be4068896b0a5e1ed423c8633051220740ed402d800215d400c861308b21b7c60e84df02d2020c22389c30716237446b8a9700f2379c695895b02ae0c0c1c0826112a10026000850f12e6006422c86df02d21c9460e8835126215e4004898f03421fcc0d280d912721c0c6958625044e031c36086c505de074c4a5802d152500262bc80d70dbe137c396874b1212240434c8079001209344ad83bd04260e020d2c001003218842878973106a24c42bc8c1d01ae116436f84df03421fcc0f280d90e0634ac36086c505de0c0c4a58951048203243cd829d08e60afc4ab89630f5e0fec095818f0c6606ac4d9882481b315e406b86df09be23ec478855500f218cc061cd9912b5027e00085130a1a00644b9894502d20b2c4c1809f01ba036449c86310186262436986c3034a263c3f98b970c9232b436d855b0cfa1284253846f045e31b44ad893112ae161453b41a580021b0c00c845902d21c9430e872d0dba1d2c4848903152e2eac38187790b0a0fec20b815b132e252a061c003000214344b982cb1306037400c845902d21c9430e80e517de25ac4c784c10e5a1d2c48589030b8a030c08f817992ae067449a40dd8f9a1ee460040d98002143400c81a312ae0b2c4c1822708b205a4392861d12e6307406c89890d8605e44b5809b033624c42c280dd0b8206fc03283ab1a010376000801901ba204c49a41798d861c9430e82d281b3000c00082270a1a006422c816912e630740728bef110225ac4c7893109821cb443f80d8813f000c000850d0596260c00c845902d21c9430e8973183a05e44c480e517de25ac4c784db09821cb43dc874b1212242c4818c230b8a2eac277809f0a32056c3bc80cf034a24e20bcc0010a1a0b2c4c1801902d21c9430e8973183a1f3436181791272068c4ab82ab12d6))) (q (ReplayFast.packedGroup 6 0x2dfa016c0010032144400b8009187e001c4b78c1d08b2095c0b4806b028201e44b580410116254405a893103d60ab46b9883f10861a4c4f08a8915b611546c2875305de2624016898a811700040048c3f0a2225bc60e845904ae05a457c898917de2a2c4c7804d0e5a2bc417782f105f6252c0ad80bb045e327a020c00907160ecc163898a802f000460e80df01a60102003c00112de006422c8169183a0024003898b0116262400b882b011e2a2c49a893112d601ac0a080d300f1005e000808b1312005c00c800713161edc288896f0012307422c825702d2260c04d893500d605040f7809f16ce1ac466b838b07822c3c0b5899f12b6254441c868904b1027e000845902d230744b5860911a60f8a04dc0010032184422c8169183a00241ec8c8112d619ec2bd84c107c6069c4518235178a255c1a983511181022e00080170f6e144422c8169183a002437e86a10136260c3e387d3131e263465680a7011611a449a8781103e0664097821f018a1b5a04dc001002e0064003898b12de11640b48c1d001220ac49a806b0282023c49880d3055201e41c582c712d5023e0008c1d0032001c4c5882b126a0504004806b0f6e14444b7845902d202d44a880df00f225ac2ff834080f3095c26d85e70cf5005e0008007131614444b7800905de005c0168989062a0bf4020c15b016a2542016c001183a0064415893502820024035845904ae05a4545896b09b619ec4508aa11176056c068822f0e71005e3db85110012260c0168989002e24c418382fb1296254416d819f131a1ef44c7402d8f6e00243e382fd131e089c4a840178006260c177800713161edc2888599002e263c10787bd131a01044a880f10de22c3c2b586b109cd005e0008019000e262c3db851112de11640b48c1d00121bb4656819f056e11bc4a8896b12b6136c037867b04b22282003c0010f6e144401e898d005a056c003804112a202d44c187d90f8626240cf898e800f00040048511007a2634041802d02b6001c22c86a50f6e25bc60e825702d20f8c4b58b63002e260c3ec87c3133e26244c78935067e1bb41148a3b0ace1eaa00bc0090a2200f44c6808308b21a944b7822f002e189c03c8938810700041c583a902f2255a03cc001183a006422c825702d20f8c4b5865b126a01ac529890e8083002417e82f100f100b60008511007a263400387b712de307400480d3005a01044c18627127202b402a8315060e01e64c482db129501560008c1d0012019c00c84590d4a1cfc288896f04ae05a41378101106226944da867b04fa25ac1d980cb126901060008c1d0012019c288803d131a001c3db896f0b061f643e18989131e0b6c3768cad12961eac21f846f060e18cc50e814d12b500f606e87cf130500b6000845900121a9460e82570f061dfc1fd842d086610c436089571272252c1d48237015a0c1c42240078f6e1444003893103e607944c1893901ba21444c640078002006422c80090d4a1cfc3db851112de05a460e826f005a00f405a80dd16b625444c686271272078c49a80cb009e25ac35f894b0cf6001c17889a5131223d4370857d147900f6000802d0a22260c31681ef0fb224d44c4833f014100b600081e1002e260c0f781e9126a24e409780b903a5005e00087b70a2203745ad898d0cfa1dfc2b38cab1475003e1d985f500d6003a004c0010012262c4a283d7002e262401687b70fda1fe4402898f131a260c01e896b01361adc5c68935008215b42c0837b12dd0106000809b0032184c22c86dd008225bc28886c300aa237446c8a9717561c241778735052a255c120872b011e252a02ac1690cda35ec10289390336056a020c0010032184c22c8169183a143c1bd897316c6137c5ea80d7126100f60008019005a20144c187f9131a1fb44c787b7002e262422c8169183a136c34f858700aa26942c5803d09ee056c260806300822f4202ac0010b0e006422c869f0dba05a446d88f517e6300c381402d8002006400b898902d20f5c60e87630ec21a6c35b896b005a180c49a8055131a01e44b7857d0982036c361861d1846269440c8d9b12ae068c0dd80a480f3000460e806d0032116426d81690a1e20d44b989310dbe15c42c581671146308c4d28633136620fc47a808312960904064832d0376255c09280790d8211e415f829d07f610bc4b189390c4207dc48781ab02da0e440c7813f0446256a03cc7070e060c0c3dd807881071b146224055800230741eb87610d6e25ac3b1802d0c0624d4036845909b61a6c00b898902d2020c28788350c4601544b989310efe24e42b880d703ee1b4450c80ab1295020e0008019131205a460e896f0afa130406d89a5010610cc2188939129602dc0db40838f061e0433981190dad00b600083d700321d8435b896b0d36005c4c48169183a260c6328587033a329c4ab802d12e6143c4b784cb0982036c4518c23134a2eac46e88f5010626340458781103e2f9436b408b886610c431681b4810718443e986c310ce1cac336877905de2fc2016c00100320f5c6328ca7002e26243b086b712d6260c2c38c1d08b2136c34d81690dbe00b44c687d30c26010449880d700d2059c5ea8dc90c6601e64c7882912a101060008c1d003205a400b898908b21b7c30987d310de14344b7833904ca0a340688bd5131d00b6000850d12de) (q (ReplayFast.packedGroup 6 0x146c4b585ff1226013449a83b300aa09f401f8d4a80ff00042888007003e262409b89310f6e002c4c1821903be002413782ef05f6254410d8251046212ec1bf8bc6809f000400f89890016260c003896f08b205a460e8009009e24d4415823b122601344ad896b073a0f8a027c001183a00242888007003e262409b893100ce1edc0058983187e08644b7845904ae05a4594838b074e01044ab896b0c32136c143894a803f00043db8019000e002c4c181a1131e002461f851112de11640b48c1d0dfa1b743e087bb13162634415893500d6005c4988585062a007c216843312ae24e409283a7015a0a4a00fc5850f021e0c36086270e0e24e447d80ad03ee176200bc0010006068410c81df016a2d6c07786f71941002e00080070a22013c0ad81371312007c000896f00321444003804f02b604dc4c485810366005c308845902d23074004800b0cda254446e81831846164c33d896a809f000400b800712de002460e845904ae019c027843f02ae086c4c789510dd20bec06a8aa70599013e000896f0b0630740048067002e0064308851108b2095c0b4804f12a20bec06a8455105a20dc54689e30cda19943db812d195a263a027c003000225bc2c18c1d0012019c00b80190c22001c288816904de03e4016804f04d608ec49a809113120ca40cf82e9131e027c33688db164e01fc4ab8ba5076a31b204fc6590f6e1f0c4c583c10ec62d9c304409180023074033801908b21a8418a87730f6e1f1c13a898e809f00040048017005a144400380f9183a019c32c896f08b205a414882ed05de0ca465481c7131224e431686a1115611940e8898c805b00044b78583183a019c00c86110a2211640b486f10de626244c786a1062a1f1c714401780060004003851112de002460e845904ae09bc00b8951043603e401689890d421604027823b12b609ac048893100ce07fc18a8939038e0bb436d86f3131e1f1c556838b071e026e4ab8095885631b2048c00101f2086c0c183271765013e0008511000e005c4a880f90436078449a81fb040a24e40ad81c703060c9c2ac855b05d603d417488fd17da0a82016c0010006001c00b895104360784288800904de0ca46d78231126209ac102823b1269005e00080070a2225bc22c8169183a002400b8989026e24c4033820505f624d411d895b005a38cc4c58803013500b6003851112de1edc11e809b131e1f0c0264017800e144400b801f8f6e1f1c4c781571959005e000800905fa116435081e1000e25bc60e812711ea26d4005893100ce08140ff8df912e224d449c838b046a08ec097836512b61df44ab400b800225bc00c861102d216040048459024e23ec52886630c6630744f4867b12d623c454688f5136a2b4437082fd0d420b04003851104ae02545b180ef0aba043c4a5829f014600a401380b90f5224e42e08d7b126a08ec4ad800b059a00dc629877d07160d944ab400b887e114c0ee8963031a2c341f9400780020064288896f0012307422c825702d2001c00b89830c2200b44b5801b001600dc0358067126a056c114804f16c6252c14b895105e2007c0f48939022e262409385810dc223ec4788a51151a0714331401f8002006460e80090036002c033815b00d624d4114851102d211644b78007002e260c016896b16c60a5c4a880630c22007c5918989024e16044f2401f8002002400c8511183a006c005806702b601ac49a804f129608a40b4845912de001c00b8983005a25ac5b1829712a20bc401b82570ace15a4048887b10b2027c4c787b5003e10fc5a68988813f18fc15c409180020064308845902d2002453589e3024e199c4c4863f131e007e3f887aa8037000460e8141013e24d2005c001014a002460e801902d211644b78007002e260c016896b0c22144400580d101be034c4a8815b012a2d8c1938d89052e044c0518229127224d408f816d1076210c4d989e303520724333400b8002002460e801902d211644b78007002e260c016896b04ae002c35286a10d12262c4c486ef16ce20fc1c583d9091224d2005c001014a002460e801902d211644b78007002e260c016896b0c22144400d856d0b02160c4c4815b0016013400f8693014e242c52886670c6618fc4c787f11989007e0008003003214440048c1d02d211644b78007002e260c016896b014a006c2b685811312160c0ad800b009a184412b826f0dde024446e8909126a199c05382290c7e1cc46d7898f12b609a4081400b80020cfc358800b0ac215a400f8d88803700040048c1d003205a422c802d12d6184412b866d11ba236c54b86ef164e293c3478693014e262c00d8935091201fc0b6838b12ae047c636842b1271006e30283d91912006c3fc898906d62632053c16900120b3c3a98083131902960008009183a00640b4845912de001c00b8983005a25ac28881e103e607bc0f4815b126a24e46668b63052e045c09780b912a226240e98af90c560e2c041818b0c0a262a016c61100de1a9c2bd84c1161228140e181c100f1005e0008007003214444b7845902d230740048017005a24d4047896b013e01bc03c409f8002000c60e800904de04fc0a6895b077e0e0c6338384811f0004415804d001230fc288896f183a116412b826f0b1e026432d80cb1226180449887f313121aec284898f062a161436e84d30e5a) (ReplayFast.packedGroup 6 0x6c60e80e1007a262c22c84df09d2002412b8169007e22ec46b88a100be25ac04c860509623224030856d12621edc3c9403f8002001c60e800900ce01bc0ad896b0b3e09c201ec0010032005c4c180070a1e25cc0b48c1d001200f41c583b3073a0ea4041893512b6255c4c6823b18da1f3c30980e1003618f420c842b12c624e40f4818f1356270a01ec00108b20024352801713063074003850f12e6137c12b803d126a00fc49880d700ce15dc22f898f0082006c11d895b0e62013c4c4819f12a20bec1aa404f8aee1a9436f87d91b0d01060008c1d0012019c003850f12e6035c22c84df04ae05443a38951062a067c4c4403f800200f449a801908b20024352801713063074003850f12e6137c12b81691a9a262436f85750fb219c4398895b047609c44378de70b3e16e445084ef12d500f600180010032116400486a50e7e005c4c18c1d000e143c4b984df09d2095c0b4816500d6182c01e815b00c225ac04b805f007e0da4611898f05de20fc4848085031206cc0ab89390082370c4c640418fce12e201ec00100123074035801908b21a9400b8983000e143c4b984df04ae035c10285771b52117c1278989131e067c4a840178006000422c8c1d000e143c4b984df0012095c61f801712d6030449a806b008200f4026801f131e06840708073009e0bbc0f081eb1bca056a01ec0030002005c4b58019000e143c06089350082002460e806b08b225cc26f84e9100a17fc16383e900c20f0449c893112b607dc06b8de2803f000400c84590a1e25cc3738c1d09be05a415a8dc7131224044f880871319005e0008009003230fc22c8c1d000e143c4b984df04ae05a40378017003e00f449a804715660bbc02782190342263c373803f1172262c39b880512b6084c658404f8002006422c8c1d000e143c4b984df0012095c070801b1ae500f60008017183a00240378019187e1164003850f12e6137c12b81691056013401f898f0342038400d874711760bbc4508acd057624c200fc001002e3074004806f003230fc22c80070a1e25cc26f825702d200f449a882b009a007c0d0898f007f1b9c6e3872d114227dc53a401f80023074004806f03c200f449a803f1272005c61f8459000e143c4b984df04ae038400d81e5003e1d1a01fc001003220ac026800708b205a40048625018e285409781bd12ae074c4a58729047608dc1e1895a807b00040f08017183a0024037801908b2001c287897309be095c0b4803d1272189450a8957024a00fc070801b191900fe0008017183a00240378459000e143c4b984df04ae05a413781a1131e1b9c027815b16b6060c4a880e3191a051c4ad8213007d013e0008017001230fc22c8c1d000e143c4b984df04ae05a40b38b890c660da43888315131100fe000800308b2307426f816904d225441c480e31b7900f60008003002e3074004806f00321164003850f12e6137c12b816904de078c0fb811f02b62d6c0c1826912a2038c646813f028e256c1098388802f000460e800900de13ac003826f0716005c0f0803d126a013c1d983a70736056c4c5895712b620143b08a150d7a24e419f81e3042612ea01ec0010716002461f8459183a001c287897309be095c415804d073a0ea44ad8957047604cc50a80e100360d9449c82d9046a07944318279003f056c1778acc802f00041c58c1d001201bc22c80070a1e25cc26f825702d2005c49a882b009a0e741d4895b12ae08ec50a8c6d01c2006c49c84191176012c4b188a110a6063c0e58280802f00041c58c1d001201bc00c8c3f000e143c4b9845904ae05a41d3839b12ae256c50a8939023e002c09f81410445002e162816d0a9235e2003c001003211640b48c1d001225bc28880070016260c0ef8219002e24c4033803d007e24d400f895104a204fc02a896b0cf615fc6118449107e24e40a5816b12ae0e2c04a40558002001c00589830432006428881df003e2544128813f0436005c498803d126a00fc60e800900ce30fc22c82570b1e01040b5883f15120b0c6c2827d1296262402a880705ba0f8200fc001002e24c401e8935007e307400480670032002c4c18c3f12de11640b482fb01aa115441889a5136a19ec6fc804112d5005e000801f000e002c4c181a1131e002461f851103be25bc60e845904ae04dc05a8b5b01de26244a886f70dba049c2b588f509a622dc396898b100a005a01fc0010006007c00480190016260c61f8007043214440ef8c1d08b2095c033803d126a07dc0278939007e25ac04589510436094409f816100aa09f4544801d13160f041634055800e002c4c1821900120bbc18a830713122db44a5403f800200f449a804f183a002403380070016260c10c80190a22077c4b7845902d20f8c17d80fd12a201e409f8250807b000460e800900ce007c0058983000e25bc22c8169105608ec047804d12b625ac1ce857f0ba9007e000800b1306001c288896f08b205a460e8009003e262409b893100fe00fc01e896b07c6013c49a882b047601341ce895a809f00041c5800903ee0e9c04d8938807b000401f8511000e007c4c481371262002c4c1821903be313c2ca85ff1226013449a803d03ee26345b48938807f000403f8c1d001200642888007003e262409b893100ce002c4c1821903be313c3db8c3f12de116412b804f0afe)))) (q (q (ReplayFast.packedGroup 6 0x1b422c84db000205a40bf838b078a0f444ad895704be051c0928171191a20fc41c80d118462bd40ac81510cbe056c04b8687067a03744c1835f02a5032600380010d66006423d850d0b5e25cc03f817f171a2a2c2c88935130603243db87cb0ec2263c1c583c5047a1bb415b895b02860cf4192815b02ba2542064c00708f600642d780011516260c308817f171a24d4103816900fe032406d85150b822e0c46d8b27020e0e2c51a84fc820f001c00c85c10b7e11ec2d780011516260c5c6893502fe31943fa898d11d60fec204809f12ad0326003847b003214342d780011516260c308817f171a24d410389730b220dc435981690d82146429389db170625444f1889d020e0e2c1d18c6512ae1fa40208361131e03241fd844f05de1262083c00711b62c9c00c847b0a1a16bc0008a8b130605fc5c68935040e0dc4359816912e601fc20e83fd02b624e419e80911129036e003847b003214342d780011516260c308817f171a24d410389730b221acc0b4807f020e04dc1c583c507a2256c4ab8147024a036c0b7898d164e1fd45ac8897179e263c1a586cd080a252a09bc007000200642d7847b171a24d45458983020e18441b886b302d205fc63282950fea01044c680db12ad041e003847b003218440bf820700fe16bc19e8331064a056c4a589510b0601940c340db824a041a000c007003211ec28681690b5e25cc0bf89890002260c06d896b171a0dc42ff83e50d6e24d42ab83d10ebe12fc4ab87b70fee04944c6861d0d86041e204891681b7001c00c847b0a1a16bc4c48001130611640b4897300fe05fc26d84c10afa1a7c27789a5106223d406d894b020e368c4a8813302b60c5c6eb80690902123436d81df00ba263a099c0190b5e11ec286897316b604ca083c007003211ec28684590d3e15f40b484c100fe136c27789a5106216bc000898312e605fc3db87c9028a263c49a864900da01742ad85690de6032c4a8815b040604c206dc00708b216bc4c4869f0afa05a4260807f09b613bc4d288f502fe1b1c0a681550f6e1f5449c898d0c4e1792000c007003211ec22c816900fe05fc2d785810fbe041c24f8b8d039a132c4b584c101b604dc4d2820111ea24e40a680011295041e003801902fe1f7c23d85810c2211640b4807f0b5e041c5c1896b11ba2a5c0a6894b02be04fc0ad415f80f21adc1b8801908f614342d7897316c6032c19780f10191057617f817682b315fc0a841578c3e057a0a8c06d1c5904fe032813e829b1b1c6b8413f8b020c5c6cf8398820f01b46d240ff862e08243ef81ad0bda1a7446e80ff05be27842938037020d04de2be86110bd61f7c3df41358b2e02ca099c0f1019504be048810e825b17a40f081ed00a1048e2f4833d022d000615780008237048c000411984f60002001c0030235045e12580008227073c000409381260002085c1590001028605080008033006400040fb800603ea082cbc5000100ae01580008163000c05840c180060302044c0890001005600a80008207042c0004101820a000207ecde5000103e600181e681eb373400040f39b120002074cdaf0001033e0678000816702cc00040e580062b4a054c0a900010096012800080c3018400040e3958e000206ec73900010086010800081b30b9c00040cd8a020002065c477000103260018b7c818f1db400040c583ae0002061c00319a902f61bd800081770d3400040b9882a000205ac003114902b60018358815722a400040a7800612c2052ca3b0001027e6368000813706740004099959a0002013c027000102560638000812302e4000408f817a0002045c00302b9021e00184e6810b000c2744083800609a203fc003125500a601480008047008c00040798482000202ac2450001013e09a8000809704cc000404184860002019c033000100fe05d8000806300c4000403d8992000201ac00304d9006e41f88dd1bd1005e077810e8013000401180310a05001e00080070b5e0062003c03d1316001c00d8017126a0f6401f400780060004027896b009601044ad803d1316116460e80070a1e25cc26f84e90012015400b893507b200d404c860516ce1d940308a6f13121a6c498895700ce0c5407440178002012c00c804112b600f44c580171306116460e80070a1e25cc26f800904ae05a4035839b1bc632340fd81251272255c1e6809480ab0004027896b0082256c01e898b183a04fc0a3893507b200d43028184809f00040258019007a262c00b898308b23074003850f12e6137c004825700de025c02f88a1117630d400d898f0fda055c3d6804f1729012e0018001001209bc020826b007a262c00b80070a1e25cc60e80d101c6035c070895102b6086c0d983270e72169c57382eb0d7a333437a8609168501060018001007a262c00b80070a1e25cc60e800904de0f04020823b04260e04134804b01a2035c0ad81b3064e1ce42d38284809700040208213009e002460e8019047624d4035803d13160f04111813f002e260c22c80070a1e25cc26f82571176012c450805f12d62d9c4c486df0aea22b2027c03d1316005c4c180070a1e25cc319863b131e1fb43d740418002000c01e898b0782005c4c18459183a001c287897309be0024070801b0c7a00fc49a815d00d607bc0b9403f8006000400c80171306001c28789730c7a) (q (ReplayFast.packedGroup 6 0x1600380010b46023c00c85e908b2143c03f85af12e6137c0bf81e103f207b4063871512720bbc4c4800512d615c434f806d1b7200ae3db87c904fe263a002c0070002143c03f801908b216bc0bf808f025a254412e81f9127218942d181e101661c540f6897309be05a401e80b101ca14fc4c5869b0daa0ec40ea898f0fca09fa000c007003216bc23d850d02fe25cc0158983007224d400081e1040607e40f6815b127203bc5ad85e9025d0006003801902fe11ec28685af0002262c01c8935076200ac4c1845912e6009c00289890d3a05a403f848312d60dc42c780930a2e14542c2881302b6255c02080af07f236544c783fd0c9224e40858091044a013c191810f06ce02e42b480ef08460edc10b87b4815f001c00c847b0a1a16bc015898312e600044c5817f004e001406489888127001c00c85af08f614344b9802b130600044c58039126a05fc22c802700fe120c4b5858f000a26240b4809302b602bc064c301061a2544099894a815f0ec428684590d3a16bc4b9802702d201fc1fc8acb1a52263c1fe898d0c921f940b1893881270ec434e831700ca04345658d968073001c00c847b0a1a16bc01589830002262c22c897302fe009c00289890d3a05a403f809b12ae1ca41d28c331212278454b8da312a202240a68039129604cc0ad83171b4102262c2857d02b6196c4b54039800e078400c847b0a1a05a42d789730002262c0bf80270136255c1d284590e5230cc4848a97184600ac4c1800513121a7403f814d129604d40ad8317183207c41fc8bdf12d6077c4c7898d0b1e18043f2867e8057001c00c847b0a1a16bc000898b08b225cc0bf8027000a262434e807f0c22160407f815b0bd200ac24f809b12ae1ca41d282671a0624240f081f504022a5c0778939029a1bfc4a5402b8b0200e2013cc0d1a2d001600380190b5e001435a896b0002262c22c807f02fe009c4ab809b126a120c10181f903da056c1248938804f001c00c847b0b5e001435a896b09821a6c000898b08b205a403f817f0e520e946198cfd1216145c04b857f0b8a260c0ad812b019e24e2002c007003211ec28685af0002262c22c816912e601fc0bf8027130630345f7898f000a0bbc19e8331064a056c4a589510126097406a849f1836026c43a8957149e1ca41d28c32800b001c00c85af08f614344b9802713062fbc4c78001131605fc606845902d200140ad80890056252c1858093093e026c4ab8729074a10146198a4f112e127424a81fd03e2113c222893912a2053c4b14093800e00640bf830b08b216bc000898b0e5a01fc1d88203123a127424d83fb080a112c4ab895b00820edc1b04089800e00642d780011316116403f817f194e0dc449a896b0406120a015c00700f211ec2868019000a056c22c85af0002262c4b9802713062fbc4c7872d02fe30342ca816900fe0a3c14a824d071600ac4ed82610d821b344ad898d08961c9430e8c33120624045d58af5072e0de44ab8147006b026c24f402b800e0a541c5801908b216bc000898b0e5a01fc0bf895101f20bfc22789350406024a002c007003216bc23d850d12e600044c5817f004e260c606859508b201fc2f4800500f2032c09a813301f215a40f089350e42120c33a802b12d50016003801908f614342d780271306033c49c85e912e62fbc4c78001131605fc6068595129600141c5803512a21bc44ed87210ff61b6201ac40b08b205a403f825d05e6113c24a889911362a3c5d08c1b07fa034406f849f02760452002c00708f6006428685af004e260c0678939016e17a44b98001131605fc6068595052a044c11a80290082044407a80eb112a255c0f0893512a21b041d18004804f001c00c85af0002262c0bf80c90112056c2f480351296009c4a882f301b2263c057838b074a0a54020895681b300d400c85af08f614344b9808902b6166406486ed16b21b6467440af800e00642d7847b0a1a25442f48001131605fc3ee845912e601fc396844f015e127c04d80f90142255c11a89390e5204ac51340af8fba081c049c91d0935009e003801908f614342d78035129625cc044815b0b3217a40648001131605fc3ee86110de203a44ed80eb01e21c840f086d9014600a4013809101b21dec3f182951272256c1b3898f0716102c2258e0f12ad00d600380190b5e11ec28689730112056c2cc85e90192196400080790196024c14785670ad203c439082a3006a202c1be87b48113001c064801908f614342d78001131605fc3ee845902d225cc03f858319a6237446d8c23149e30644b583710b22022417f830b12a2252c4ed80790d9a036a044c007003216bc23d81690b0600044c5845900fe05fc66988dd184630644b5837111b6293c4f0820901921f745c285d7127202bc4a580790112036e14a898d071634e2064c007003211ec2d78001131601fc0bf82ef067a0cc40ad894b0412160c66980af19390006003801908f605a403f817f0b5e000435980c912d6036c24f884d130614e430887b701ba0cf4192815b032e254206ec007003205fc2d7847b0a1a036c24f809b12ae000435980c9109a14e43fa898d08121cac3db89830c220f6c653896b02d225cc03f8295005201e44a586d90d9222543bc815b1232082418583e681b7032400086b302ca0524003847b00fe00642d780c912d6) (ReplayFast.packedGroup 6 0xd40158983005e0bbc17c895101e203b4079814112d605ac4d0867a805f16bc5f7898f187e116412b850f08f605a41f1827d12d621945458adb11ca0132015c3ad02d2143c23d8035196e11642d7802b05de0cac19b83e312a2252c4b58a130072043c01b820d12720ff405b802e806f116412b8169075a05044cf80df006d00e622c825702d20eb401c402b875a05a4287847b006a116412b85af0056254417c83e312d603cc01cc0d101de05044cf80378d1201da01ac5af014600fc048894b12720ff4017ca6102ad00ae003850f08f6184432c8cb702d216bc1d6806b02ca0b0437880f101d2007407980a3007e02444a5893904420c141fe840b03210076287847b0c2211640b485af010e25ac2b584c10d4e15ec11c400d801a0074004c7c90fbe1edc18985af075a01ac581850f02d2116423d8983131e28341f18649195a218c544896b0f5610fc5d0889916ea17fc2b0849302960084004843c803b2c0c00683130b5e0eb4035850f003a05a422c847b131e283457c86a112a22e4437989830c92017200ec3ad00d6143c008c31308b211ec50686a10dba1d22006c00d0b5e262a006c3130b5e0eb403586ab0fb617d40068a7904ae094c022816b10862c9c56d88970ea62d7c3ca873d0d0623fa006c313075a1f6c38288f5152e26d400e8045056100160c08407195d000600380010a1e01fc00c85af02fe05a422c8973000a056c008804d001a260c2bb82090056262418b85cf0fbe25ac5c6893500ca0af441b8d7513c60e2c1d18dd112ae24e402780b88057001c00c85af000211642878973000a056c00689830aee05fc104807f01ae137c0b48e19131e004402680a90d661fa429c400d800e000400c845900220134002815b0a1e16bc4b9816902fe01fc058896b0ae601a40158935040600344188b27134a35f454d89890b822324616400d800e000400c800502b616bc287817f005624d4101807f00220134058896b00d225cc2b983ed001a262418588c7129500ae00380190b5e000422c8011009a02c44b5800502b6143c4b9817f00fe2134073814513121a6c3db86df062e01ea008c0070002006422c800502b6143c2d7897302d205fc03f8011131202a44b5857318321a8c6118909005e260c4f8898d11ce0ec41d2802a805f001c000801902d2143c2d7897308b200140ad8011131202a44b5857300fe306461189090d4601a40bf82671b1600ae01a89568023001c000801908b200140ad850f00fe16bc4b984df02d205fc36f8579084a1a743ed8317093e375c385809b12d623d44ab80c1149e099c4c14005800e000400c84590a1e01fc2d7897309be05fc0478005130600444c587dd0056262436f8d6f00ea127c04d825b12ae254439483a5060210a2015c007000200642d780051306143c0bf801113161f74047845912e601fc054871512d607842b786a30906127c04d821d12ae24e439483a51bb100460038001003216bc0028983011e17a422c850f00fe25cc26f816902fe00dc4b5856f002214e40158989017600bc38a402b800e004400c85af000211642f4803712d6001401c802b05de260c047850f00fe25cc26f817f0dbe0c04186807512a2252c04e8051025201e45a8820d019604e40624011800e00642d7800108b217a401b896b000a00e401582ef1306143c4b9856f011e01fc26f816902fe1a6c35989890dbe0c0403a8951013a014449a820d19f6004449c4039800e00642d7898302fe1edc3ef85390d66262201bc0010b3e1adc05e402b800e000400c85af000a260c04784590a1e01fc4b984df02d205fc275856f00561acc05d87150a7200be06881e10fd238644c7402b800e000400c85af000a260c28789730ade023c22c807f09be05fc4c486df0d3e36e403a8aef0e1600ec01b849f11f623c461a825b0aaa2a344c789510df218cc40a82cc800b000404780190bd21164287807f0b5e25cc26f85a3000a127c04d865b045603d44ab896b0e2a043c17783231312254407d86df007215c412e802b009a21dc0a2813d0f6e1fac4ad8b7f0e6e263a015c0070002006422c850f0b5e25cc0bf8bdd074a115a002c0070002006422c850f0b5e25cc0b4817f00fe0594002802b1272047c02480e10282022c036898b17ba0ec4241802f12d6210c054803d01ca2b6c4c4869b0cee01044738729061a024a020c007003216bc000850f02fe00140158939023e01fc4b9804901c205040b2808b00da262c1d88bdd02d2010408e840b081e024e4ab894b04162632036c0010032116428785af12e601fc058896b00da0b14126825f054a256a024c007003200042d7802b1272047c00285a3011e17a422c850f00fe25cc26f817f022e054c028812305de0cbc08789511312252c068825d081600e4020804d016225ac2b8806d058a36e40a387b70f92256c4c78215046501060038001003205a42d7817f00fe2f741d88c47005d00e6000801908b216bc01c402b8002168c04780190bd2116428785af019e042c112898905de0c8c080810f12a21be4068802b00731a6c34f80ad12d500ae003802b0002143c03f801908b209742d789730dbe137c0bf8039131e0acc60d872d10f6013453580b118161b9201cc00100321164287807f0b5e25cc26f816904fe01243f5828b0b86262a015c007000200642d7802b02fd))) (q (q (ReplayFast.packedGroup 6 0xc008807f13e616bc22c84df08f605fc0b48c3f002a24d41d6800b12d6166c01e800f13121b7c189817d10c621945d08a6b07fa24e431280950a7e1b044cc87070f6e1f242a4898f00e609fa007c007001201fc008847b13e616bc22c800b12d6166c0bf8015126a0eb40358c3f04ae2a2c4f8804d131a2f7400f87250836263c49c87ef04fe07b4007400b8012001c03f8011000605fc4f985af08b2005449a83ad00d630fc26f825708f605a45a580711262262404785a3002e20040058939004a252c182827d06d2011c42d85470a9207b454680ed04fe254402c898e8017001c0048003002201fc23d89f30b5e11640bf8015126a2d2c498808f075a01c44c4806b187e095c0b481f9023e011c00582ef05f20504009812912a1005e03f80030022002400389f30b5e116423d817f002a24d41d68071131227c44c684eb00d630fc26f8257009a18345ee801f0cba106c4c781e112721fbc1a440158012000c003800d00fe004422c89f30b5e30fc26f847b02fe03044b5806f002a01341d78bdd18b6382c170893105de026200ac07f001a00240038003002227cc2d7845908f603044b58015131227c44c685a100de05fc3018801011a26f449c83d3078e255c4ad872b025602042068931129602ac5994015800e000c03f801113e616bc0bf845902d201c4189857107420ebc0d38957131608d4082401180020e1a006c54100050026286800380020e1c0038b030a1e002400c85af02fe01fc24f896f02d2116412b801d0006260c61f800d1262196c4b5806f07c619ec1d789e91316218c008400d800e11640b4850f0b5e25bc03f817f00ce003402683af005e26240448690801b001c03f80670b5e30fc22c825702d2143c4b7817f0c060044431886513d20034535867b03c207f40f8896b032624e40ef8b75131205d433f8089131a1edc3b5401184f209f411a83a1020a255a006c0070c0601fc033845902d2143c2d7896f02fe27a4557867b08aa25ac06a80d316ea2a2c4a881df024204ec4c4895b04e619fc1ca898f0f6e0042001c007003a2c0c00c81690a1e16bc0bf896f0012127c03f8611004e262c0158a51155e000c0ad80670412160c09880f70cca25443db87cb0c6600b43d5898e8007001c2d784590a1e25bc03f816902fe00ac4f4867b12d62e8c5688611001a252c00180a300520244082893912ae08042058a2e8007001c2c986051746143c2d7896f0c2211640b4817f006a005c0018015127202dc20581b10256255c1e981050eca08d435888711311000e2c986050a1e25bc2b180f1004203340018950801b164c302850f12de00fc0068951002e00e42b18021019a000e001869b0d6208744c48037127100e601f8593002a03cc49c833713121a8401bc7df0dc20a6a00bc053002d00d60f081f5002d00ae22c81690a1e25bc431889b11f600ac1f1803512d600dc4c48a0d0fbe16040938067029a2544498894b001b00fc00640378c0a1ac45b082630ebe1d944c7815b0f6e0f1c104849b0896256a00ec007160600640bf8009093e16bc189830505f226244a58951003a0c440ad401d999a007201ac1f511f600ac44d845902d20f8c228896b131e18145b089890d4222ac449898d12b61f8421a402b88b205a41c583a112ae041411a805512960c14015896b0c0a32243b287b70d6226242c0814c805715ec0d34027800e2c0c00c845902d2143c2d7817f12de002424f807f075e009c352802b126200d444d88fb121623941338b8f11ce363c4c789570e6226344c4895b0fc606e41dc8cad03ea37ac04f4035800e2c0c00c850f02fe002424f85af00fe25bc22c802b126233340b489e914a219ec4b58593006a227401b805301de043c0528015007e0bbc49c894b0816224201bc007006a227400c85af1606143c0bf807f12de11640158931004e0ebc30881690012127c0fa81ad0cce2624319863f131e1bb43d587b50fc610fc4c6849b092e103c17780a1127100d600380190b5e2c0c287817f00fe25bc22c802b12621a9401383af0c2205a4004849f14d62b6c4728b8f11ce363c4c78731131a2624376895b0fc606e43d581f519a100ae35283af07ea1214669401d807e03aa006c0f1063a03ca004c07f000e05fc00389f3075a2c0c28785af00120784101820703f207b40b4845908f6056c4c189390b2e03bc08d809105de043c1f18a1312d50026000800d0d8216bc1d6806b1606143c0b4847b003a260c00489890b2a00bc177831105f2056c4a880350de203c438e805b01e61afa004c5af1606003400e89830a1e11ec28c845902d21b041d6806b06261b0c5068691131a2a244c587f70f0222640048b1a803b143c23d85230a3211640b485af003a26243508442803b143c23d85230a4e14640b485af075a01ac015815b196e00d401b82ef05f2254437880f101e6007201bc3ad02d2143c23d85190a4e148c015815b006a32dc32c845904ae1b042d7806b07c6299401c896b1316284c07980eb021e0cdc4a8894b006e1b24106898d0c5a1fd43bf402b8a1e11ec0b485af075a01ac18882831c0a0b444c787b7047900362d783ad00d62c0c287800d02d211ec4c4802b02b60c4401789830b06184401d8c83170618cc3db87cb198a263a01dc8dd11b627845938e11021100ae287847b08b205a42d783ad00d6) (ReplayFast.packedGroup 4 0x8fa002c00700fe004400789f30b5e002c4c1817f02d215b465b8cd702b6010c4b540018012001c03f80110006003c4f985af0016260c22c84df04ae11ec0bf8169000225ac04b805f06d2308c1778311060a0be446e89311296254466689bf0232015c49c40018012001c00680110006003c4f985af0016260c23d817f007a2e8c05e80a70d6201340098931011e0004177830501fa252c0f0817b043a2ec40198939110a08d402a89570e52101c05f400180fe001c004800d0006004423d89f30b5e11640078ba3017a1ac402680131262023c005898302fe1f7401e84df04ae05a400285470ce21cb4398898f12b600040fa8103032a2ec449c889d1122126c1fd83ff087e2e4a002c07f000e0024008847b13e616bc22c80131262023c005898302fe1f7412b8169002a09dc11a80e3006624e40258201000a255a00ac01100fe001c00189f30b5e116400989310016260c0bf87dd001e137c12b816910c6216c4328a511b8e2b6c334898f171e00042544013800e01fc008800313e616bc005898302fe374c22c40018012000423d8119042a04f40418388801f002400680070006004403f800113e616bc005898308b2095c042847b02fe262403886df0aea0c4c3ef807d12d62ab44988b6300c601ac03080bd048e127a005c009000e)) (q (ReplayFast.packedGroup 3 0x16003801113e616bc0bf8001075e262c22c83ad093e0e2c34d86a70eca18144b5400180120034003801100fe000c4f985af0016260c22c84df010a11ec0bf816900021a6c35386a50d421a144b5898b1312167406680bd0c0a018c509893502b6081c06b85770622287c3c68de31c3218cc31e87b712b6263c10a87ae800300240038003002201fc4f985af0016260c22c825708f605fc0b4800f000a000449a8207002625ac05a8a1302b615dc1888b288027001c008807f000627cc2d781690016260c0bf8459000a000449a806b138a262c103800f09be095c04b805f06d22fe45fb8c2305f2263c00d89510fd2) (ReplayFast.packedGroup 2 0x700fe00440b4845913e605fc2d7800b130600041d683a1075e127c4ab898b020a08d402a894b060a000c4b58097034d000e004800d000e000c03f8011000a27cc2d7817f00020ebc4c583ad093e0e844ab81050062008c0058983010a11ec30280c300c21ac40ad807d1311)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47811 : (runProg 6 (evenMask 217) (s47811,get4 s47811 0) p47811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1834 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3912 := (m.shareC 4 0 56 1 (by decide))
  have Z3914 := (m.shareC 4 1 56 1 (by decide))
  have Z3928 := (m.shareC 8 0 56 1 (by decide))
  have Z3930 := (m.shareC 8 1 56 1 (by decide))
  have Z3940 := (m.shareC 16 0 56 1 (by decide))
  have Z3942 := (m.shareC 16 1 56 1 (by decide))
  have Z3948 := (m.shareC 44 0 56 1 (by decide))
  have Z3950 := (m.shareC 44 1 56 1 (by decide))
  have Z3952 := (m.shareC 52 0 56 1 (by decide))
  have Z3954 := (m.shareC 52 1 56 1 (by decide))
  have Z4197 := (m.outerC [1, 41, 49] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4450 := (m.outerC [2, 41, 49] (by decide))
  have Z4457 := (m.outerC [2, 42, 49] (by decide))
  have Z4681 := (m.outerC [7, 41, 49] (by decide))
  have Z4688 := (m.outerC [7, 42, 49] (by decide))
  have Z4891 := (m.outerC [11, 41, 49] (by decide))
  have Z4898 := (m.outerC [11, 42, 49] (by decide))
  have Z5081 := (m.outerC [13, 41, 49] (by decide))
  have Z5088 := (m.outerC [13, 42, 49] (by decide))
  have Z5089 := (m.outerC [13, 42, 50] (by decide))
  have Z5252 := (m.outerC [14, 41, 49] (by decide))
  have Z5259 := (m.outerC [14, 42, 49] (by decide))
  have Z5260 := (m.outerC [14, 42, 50] (by decide))
  have Z5405 := (m.outerC [19, 41, 49] (by decide))
  have Z5412 := (m.outerC [19, 42, 49] (by decide))
  have Z5449 := (m.outerC [21, 22, 49] (by decide))
  have Z5541 := (m.outerC [21, 41, 49] (by decide))
  have Z5548 := (m.outerC [21, 42, 49] (by decide))
  have Z5549 := (m.outerC [21, 42, 50] (by decide))
  have Z5661 := (m.outerC [22, 41, 49] (by decide))
  have Z5668 := (m.outerC [22, 42, 49] (by decide))
  have Z5669 := (m.outerC [22, 42, 50] (by decide))
  have Z5766 := (m.outerC [25, 41, 49] (by decide))
  have Z5773 := (m.outerC [25, 42, 49] (by decide))
  have Z5857 := (m.outerC [26, 41, 49] (by decide))
  have Z5864 := (m.outerC [26, 42, 49] (by decide))
  have Z5865 := (m.outerC [26, 42, 50] (by decide))
  have Z5869 := (m.outerC [26, 42, 62] (by decide))
  have Z5935 := (m.outerC [28, 41, 49] (by decide))
  have Z5942 := (m.outerC [28, 42, 49] (by decide))
  have Z6001 := (m.outerC [31, 41, 49] (by decide))
  have Z6008 := (m.outerC [31, 42, 49] (by decide))
  have Z6056 := (m.outerC [35, 41, 49] (by decide))
  have Z6063 := (m.outerC [35, 42, 49] (by decide))
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6108 := (m.outerC [37, 42, 49] (by decide))
  have Z6137 := (m.outerC [38, 41, 49] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6172 := (m.outerC [41, 42, 49] (by decide))
  have Z6178 := (m.outerC [41, 47, 49] (by decide))
  have Z6184 := (m.outerC [41, 49, 50] (by decide))
  have Z6185 := (m.outerC [41, 49, 55] (by decide))
  have Z6186 := (m.outerC [41, 49, 59] (by decide))
  have Z6187 := (m.outerC [41, 49, 61] (by decide))
  have Z6188 := (m.outerC [41, 49, 62] (by decide))
  have Z6199 := (m.outerC [42, 47, 49] (by decide))
  have Z6200 := (m.outerC [42, 47, 50] (by decide))
  have Z6205 := (m.outerC [42, 49, 50] (by decide))
  have Z6206 := (m.outerC [42, 49, 55] (by decide))
  have Z6207 := (m.outerC [42, 49, 59] (by decide))
  have Z6208 := (m.outerC [42, 49, 61] (by decide))
  have Z6209 := (m.outerC [42, 49, 62] (by decide))
  have Z6212 := (m.outerC [42, 50, 61] (by decide))
  have Z6213 := (m.outerC [42, 50, 62] (by decide))
  have Z6219 := (m.outerC [42, 61, 62] (by decide))
  intro h50 h121
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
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
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u57 := (R u121 Z2893 121)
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
  have u17 := (R u121 Z3940 121)
  have u81 := (R u121 Z3942 121)
  have u45 := (R u121 Z3948 121)
  have u109 := (R u121 Z3950 121)
  have u53 := (R u121 Z3952 121)
  have u117 := (R u121 Z3954 121)
  have good : Claims4 f s47811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3307,(R u1 Z3 1),(R u1 Z3 1)⟩,Z793,Z1523,Z2267⟩,⟨⟨Z160,Z3566,Z160,Z160⟩,Z1016,Z1614,Z2487⟩,⟨⟨Z374,Z3858,Z374,Z374⟩,Z1210,Z1884,Z2858⟩,⟨⟨Z612,(R (R (R Z6188 u50 50) u106 106) u114 114),Z612,Z612⟩,(R (R Z1408 u89 89) u123 123),Z2044,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3340,(R u65 Z63 65),(R u65 Z63 65)⟩,Z816,Z1550,Z2348⟩,⟨⟨Z191,Z3652,Z191,Z191⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1654,Z2635⟩,⟨⟨Z473,Z3884,Z473,Z473⟩,Z1232,(R u37 Z1931 37),Z2891⟩,⟨Z680,Z1424,Z2070,Z3237⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,(R u1 Z100 1),(R u1 Z100 1)⟩,Z921,Z1573,Z2399⟩,⟨⟨Z288,Z3708,Z288,Z288⟩,Z1148,Z1742,Z2734⟩,⟨⟨Z517,(R (R Z5260 u107 107) u115 115),Z517,Z517⟩,Z1249,Z1977,Z3065⟩,⟨Z731,Z1446,(R u41 Z2126 41),Z3269⟩⟩,⟨⟨⟨Z139,Z3512,Z139,Z139⟩,Z967,Z1592,Z2445⟩,⟨⟨Z318,Z3763,Z318,Z318⟩,Z1193,Z1804,Z2794⟩,⟨⟨(R (R Z562 u73 73) u107 107),(R (R (R Z5935 u50 50) u106 106) u114 114),(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R (R Z1355 u89 89) u122 122),(R u101 Z2015 101),(R (R Z3100 u122 122) u123 123)⟩,⟨Z777,Z1465,Z2229,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3311,(R u1 Z36 1),(R u1 Z36 1)⟩,Z797,Z1532,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z174,Z3575,Z174,Z174⟩,Z1033,Z1618,(R u49 Z2578 49)⟩,⟨⟨Z378,Z3862,Z378,Z378⟩,Z1214,Z1888,Z2864⟩,⟨⟨Z616,(R (R (R Z6206 u50 50) u107 107) u114 114),Z616,Z616⟩,(R (R Z1412 u89 89) u123 123),Z2048,Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3347,(R u65 Z67 65),(R u65 Z67 65)⟩,Z820,Z1556,Z2375⟩,⟨⟨Z260,Z3658,Z260,Z260⟩,Z1116,Z1660,Z2645⟩,⟨⟨Z477,(R (R (R Z4204 u50 50) u107 107) u114 114),Z477,Z477⟩,Z1236,Z1950,Z2962⟩,⟨Z693,Z1428,Z2074,Z3257⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z933 u81 81) u114 114),Z1578,Z2416⟩,⟨⟨Z292,Z3715,Z292,Z292⟩,Z1170,Z1770,Z2754⟩,⟨⟨Z521,(R (R (R Z5541 u50 50) u106 106) u114 114),Z521,Z521⟩,Z1313,(R u37 Z1981 37),Z3072⟩,⟨Z739,Z1450,(R u41 Z2172 41),Z3273⟩⟩,⟨⟨⟨Z148,Z3527,Z148,Z148⟩,(R (R Z985 u81 81) u115 115),Z1602,Z2459⟩,⟨⟨Z332,Z3787,Z332,Z332⟩,Z1198,(R (R (R Z1836 u97 97) u107 107) u115 115),Z2805⟩,⟨⟨Z574,(R (R (R Z6056 u50 50) u106 106) u114 114),Z574,Z574⟩,Z1360,(R u101 Z2019 101),Z3109⟩,⟨Z781,Z1485,Z2233,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3332,(R u1 Z40 1),(R u1 Z40 1)⟩,Z808,Z1536,Z2340⟩,⟨⟨Z178,Z3596,Z178,Z178⟩,Z1039,Z1643,(R u49 Z2588 49)⟩,⟨⟨Z402,Z3873,Z402,Z402⟩,Z1218,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),Z2875⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R Z6212 u107 107) u115 115),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1416,Z2062,Z3223⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3394,(R u65 Z71 65),(R u65 Z71 65)⟩,Z826,Z1560,(R (R Z2380 u106 106) u109 109)⟩,⟨⟨Z264,Z3675,Z264,Z264⟩,Z1130,Z1669,Z2671⟩,⟨⟨Z497,(R (R (R Z4688 u50 50) u107 107) u114 114),Z497,Z497⟩,Z1240,(R u101 Z1954 101),Z3008⟩,⟨Z697,Z1432,(R u41 Z2118 41),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,(R u65 Z117 65),(R u65 Z117 65)⟩,Z943,Z1582,(R (R Z2429 u107 107) u109 109)⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,Z1175,(R (R (R Z1782 u97 97) u106 106) u114 114),Z2780⟩,⟨⟨Z531,(R (R (R Z5668 u50 50) u107 107) u114 114),Z531,Z531⟩,Z1321,(R u37 Z1992 37),Z3076⟩,⟨Z749,Z1454,(R u41 Z2182 41),Z3277⟩⟩,⟨⟨⟨Z152,Z3534,Z152,Z152⟩,Z994,Z1606,Z2471⟩,⟨⟨Z336,Z3826,Z336,Z336⟩,Z1202,Z1859,Z2823⟩,⟨⟨Z589,(R (R (R Z6137 u50 50) u106 106) u114 114),Z589,Z589⟩,Z1381,Z2036,Z3166⟩,⟨Z785,Z1506,Z2237,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3336,(R u1 Z44 1),(R u1 Z44 1)⟩,Z812,Z1546,Z2344⟩,⟨⟨Z182,Z3617,Z182,Z182⟩,Z1044,Z1649,Z2600⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,Z1228,(R u37 Z1927 37),Z2887⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1420,Z2066,Z3232⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3432,(R u1 Z90 1),(R u1 Z90 1)⟩,Z895,Z1564,Z2389⟩,⟨⟨Z284,Z3683,Z284,Z284⟩,Z1142,Z1675,(R (R Z2675 u114 114) u115 115)⟩,⟨⟨(R (R Z508 u73 73) u106 106),(R (R (R Z5088 u50 50) u107 107) u114 114),(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,Z1244,(R u101 Z1958 101),Z3018⟩,⟨Z719,Z1442,(R u41 Z2122 41),Z3265⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R u65 Z127 65),(R u65 Z127 65)⟩,Z953,Z1588,Z2435⟩,⟨⟨Z308,Z3759,Z308,Z308⟩,Z1186,Z1792,(R (R Z2785 u114 114) u117 117)⟩,⟨⟨Z546,(R (R (R Z5857 u50 50) u106 106) u114 114),Z546,Z546⟩,Z1329,(R u101 Z2005 101),Z3096⟩,⟨Z769,Z1458,(R u41 Z2186 41),Z3281⟩⟩,⟨⟨⟨Z156,Z3542,Z156,Z156⟩,Z1012,Z1610,Z2483⟩,⟨⟨Z346,Z3830,Z346,Z346⟩,Z1206,Z1863,(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z603,(R (R (R (R Z6184 u50 50) u106 106) u114 114) u115 115),Z603,Z603⟩,Z1385,Z2040,Z3184⟩,⟨Z789,(R (R Z1518 u89 89) u125 125),Z2241,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3308,(R u65 Z19 65),(R u65 Z19 65)⟩,Z794,Z1526,Z2268⟩,⟨⟨Z161,Z3569,Z161,Z161⟩,Z1018,Z1615,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53) u57 57)⟩,⟨⟨Z375,Z3859,Z375,Z375⟩,Z1211,Z1885,Z2861⟩,⟨⟨Z613,(R (R (R Z6199 u50 50) u107 107) u114 114),Z613,Z613⟩,(R (R Z1409 u89 89) u123 123),Z2045,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R u65 Z64 65),(R u65 Z64 65)⟩,Z817,Z1551,Z2369⟩,⟨⟨Z247,Z3653,Z247,Z247⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1655,Z2636⟩,⟨⟨Z474,Z3885,Z474,Z474⟩,Z1233,(R u37 Z1932 37),Z2892⟩,⟨Z682,Z1425,Z2071,Z3245⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,(R u1 Z101 1),(R u1 Z101 1)⟩,Z923,Z1575,Z2400⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,Z1154,Z1744,Z2748⟩,⟨⟨Z518,(R (R (R Z5405 u50 50) u106 106) u114 114),Z518,Z518⟩,Z1255,(R u37 Z1978 37),Z3069⟩,⟨Z733,Z1447,(R u41 Z2127 41),Z3270⟩⟩,⟨⟨⟨Z141,Z3514,Z141,Z141⟩,Z968,Z1599,Z2456⟩,⟨⟨Z319,Z3764,Z319,Z319⟩,Z1194,Z1817,Z2795⟩,⟨⟨(R (R Z564 u73 73) u107 107),(R (R (R Z5942 u50 50) u107 107) u114 114),(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R (R Z1356 u89 89) u122 122),(R u101 Z2016 101),(R (R Z3101 u122 122) u123 123)⟩,⟨Z778,Z1473,Z2230,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3313,(R u1 Z37 1),(R u1 Z37 1)⟩,Z804,Z1533,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z175,Z3577,Z175,Z175⟩,Z1036,Z1619,(R u49 Z2579 49)⟩,⟨⟨Z379,Z3863,Z379,Z379⟩,Z1215,Z1889,Z2865⟩,⟨⟨Z617,(R (R (R Z6207 u50 50) u107 107) u114 114),Z617,Z617⟩,Z1413,Z2049,Z3219⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3349,(R u65 Z68 65),(R u65 Z68 65)⟩,Z821,Z1557,(R (R Z2376 u106 106) u109 109)⟩,⟨⟨Z261,Z3660,Z261,Z261⟩,Z1119,Z1661,Z2646⟩,⟨⟨Z478,(R (R (R Z4450 u50 50) u106 106) u114 114),Z478,Z478⟩,Z1237,(R u101 Z1951 101),Z2965⟩,⟨Z694,Z1429,Z2075,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z113,Z3454,Z113,Z113⟩,(R (R Z934 u81 81) u114 114),Z1579,Z2417⟩,⟨⟨Z293,Z3716,Z293,Z293⟩,Z1172,(R (R (R Z1778 u97 97) u106 106) u114 114),Z2774⟩,⟨⟨Z522,(R (R (R Z5548 u50 50) u107 107) u114 114),Z522,Z522⟩,Z1315,(R u37 Z1988 37),Z3073⟩,⟨Z746,Z1451,(R u41 Z2173 41),Z3274⟩⟩,⟨⟨⟨Z149,Z3528,Z149,Z149⟩,(R (R Z986 u81 81) u115 115),Z1603,Z2460⟩,⟨⟨Z333,Z3789,Z333,Z333⟩,Z1199,Z1837,Z2806⟩,⟨⟨Z586,(R (R (R Z6063 u50 50) u107 107) u114 114),Z586,Z586⟩,Z1366,Z2028,Z3158⟩,⟨Z782,Z1486,Z2234,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3333,(R u1 Z41 1),(R u1 Z41 1)⟩,Z809,Z1537,Z2341⟩,⟨⟨Z179,Z3614,Z179,Z179⟩,Z1040,Z1646,(R u49 Z2589 49)⟩,⟨⟨Z403,Z3874,Z403,Z403⟩,Z1219,Z1924,Z2879⟩,⟨⟨Z647,(R (R Z6213 u107 107) u115 115),Z647,Z647⟩,Z1417,Z2063,Z3224⟩⟩,⟨⟨⟨Z87,Z3395,Z87,Z87⟩,Z827,Z1561,Z2382⟩,⟨⟨Z265,Z3677,Z265,Z265⟩,Z1132,Z1672,Z2672⟩,⟨⟨Z499,(R (R (R Z4891 u50 50) u106 106) u114 114),Z499,Z499⟩,Z1241,(R u101 Z1955 101),Z3009⟩,⟨Z703,Z1433,(R u41 Z2119 41),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R u65 Z118 65),(R u65 Z118 65)⟩,Z944,Z1583,(R (R Z2430 u107 107) u109 109)⟩,⟨⟨Z305,Z3724,Z305,Z305⟩,Z1181,Z1784,(R (R Z2781 u114 114) u117 117)⟩,⟨⟨Z532,(R (R Z5669 u107 107) u115 115),Z532,Z532⟩,Z1322,(R u37 Z1993 37),Z3077⟩,⟨Z750,Z1455,(R u41 Z2183 41),Z3278⟩⟩,⟨⟨⟨Z153,Z3536,Z153,Z153⟩,Z1008,Z1607,Z2474⟩,⟨⟨Z343,Z3827,Z343,Z343⟩,Z1203,Z1860,Z2833⟩,⟨⟨Z590,(R (R (R Z6144 u50 50) u107 107) u114 114),Z590,Z590⟩,Z1382,Z2037,Z3178⟩,⟨Z786,(R (R Z1514 u89 89) u125 125),Z2238,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,Z813,Z1547,Z2345⟩,⟨⟨Z183,Z3618,Z183,Z183⟩,(R (R (R Z1068 u5 5) u17 17) u53 53),Z1650,Z2628⟩,⟨⟨Z470,Z3880,Z470,Z470⟩,Z1229,(R u37 Z1928 37),Z2888⟩,⟨Z671,Z1421,Z2067,Z3233⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R u1 Z91 1),(R u1 Z91 1)⟩,Z897,Z1565,Z2390⟩,⟨⟨Z285,Z3684,Z285,Z285⟩,Z1144,Z1676,(R (R Z2676 u114 114) u115 115)⟩,⟨⟨(R (R Z509 u73 73) u106 106),(R (R Z5089 u107 107) u115 115),(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1245,(R u101 Z1959 101),Z3019⟩,⟨Z721,Z1443,(R u41 Z2123 41),Z3266⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3508,(R u65 Z128 65),(R u65 Z128 65)⟩,Z954,Z1589,Z2438⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,Z1187,Z1794,Z2787⟩,⟨⟨Z555,(R (R (R Z5864 u50 50) u107 107) u114 114),Z555,Z555⟩,Z1333,(R u101 Z2006 101),Z3097⟩,⟨Z771,Z1459,Z2195,Z3282⟩⟩,⟨⟨⟨Z157,Z3543,Z157,Z157⟩,Z1013,Z1611,Z2484⟩,⟨⟨(R Z352 u69 69),Z3831,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1207,Z1873,(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z604,(R (R (R Z6185 u50 50) u106 106) u114 114),Z604,Z604⟩,Z1386,Z2041,Z3199⟩,⟨Z790,Z1519,Z2242,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3309,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z795,Z1530,Z2269⟩,⟨⟨Z172,Z3570,Z172,Z172⟩,Z1020,Z1616,(R u49 Z2576 49)⟩,⟨⟨Z376,Z3860,Z376,Z376⟩,Z1212,Z1886,Z2862⟩,⟨⟨Z614,(R (R Z6200 u107 107) u115 115),Z614,Z614⟩,(R (R Z1410 u89 89) u123 123),Z2046,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3343,(R u65 Z65 65),(R u65 Z65 65)⟩,Z818,Z1554,Z2370⟩,⟨⟨Z258,Z3654,Z258,Z258⟩,Z1095,Z1656,Z2637⟩,⟨⟨Z475,Z3886,Z475,Z475⟩,Z1234,(R u37 Z1933 37),Z2958⟩,⟨Z683,Z1426,Z2072,Z3246⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3447,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,Z1576,Z2401⟩,⟨⟨Z290,Z3712,Z290,Z290⟩,Z1158,Z1746,Z2749⟩,⟨⟨Z519,(R (R (R Z5412 u50 50) u107 107) u114 114),Z519,Z519⟩,Z1307,(R u37 Z1979 37),Z3070⟩,⟨Z734,Z1448,Z2143,Z3271⟩⟩,⟨⟨⟨Z146,Z3515,Z146,Z146⟩,Z970,Z1600,Z2457⟩,⟨⟨Z320,Z3767,Z320,Z320⟩,Z1195,(R (R (R Z1831 u97 97) u107 107) u115 115),Z2797⟩,⟨⟨Z565,(R (R (R Z6001 u50 50) u106 106) u114 114),Z565,Z565⟩,(R (R Z1357 u89 89) u122 122),(R u101 Z2017 101),(R (R Z3102 u122 122) u123 123)⟩,⟨Z779,Z1474,Z2231,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3330,(R u1 Z38 1),(R u1 Z38 1)⟩,Z805,Z1534,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z176,Z3578,Z176,Z176⟩,Z1037,Z1625,(R u49 Z2586 49)⟩,⟨⟨Z400,Z3864,Z400,Z400⟩,Z1216,(R u37 Z1892 37),Z2866⟩,⟨⟨Z618,(R (R (R Z6208 u50 50) u107 107) u114 114),Z618,Z618⟩,Z1414,Z2050,Z3220⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,(R u65 Z69 65),(R u65 Z69 65)⟩,Z822,Z1558,(R (R Z2377 u106 106) u109 109)⟩,⟨⟨Z262,Z3672,Z262,Z262⟩,Z1121,Z1664,Z2647⟩,⟨⟨Z479,(R (R (R Z4457 u50 50) u107 107) u114 114),Z479,Z479⟩,Z1238,(R u101 Z1952 101),Z3004⟩,⟨Z695,Z1430,Z2076,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,Z1580,Z2418⟩,⟨⟨(R Z294 u69 69),Z3719,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1173,(R (R Z1780 u97 97) u114 114),Z2775⟩,⟨⟨Z529,(R (R Z5549 u107 107) u115 115),Z529,Z529⟩,Z1317,(R u37 Z1990 37),Z3074⟩,⟨Z747,Z1452,(R u41 Z2174 41),Z3275⟩⟩,⟨⟨⟨Z150,Z3530,Z150,Z150⟩,(R (R Z988 u81 81) u115 115),Z1604,Z2461⟩,⟨⟨Z334,Z3791,Z334,Z334⟩,Z1200,Z1856,Z2821⟩,⟨⟨Z587,(R (R (R Z6101 u50 50) u106 106) u114 114),Z587,Z587⟩,Z1368,Z2030,Z3163⟩,⟨Z783,Z1490,Z2235,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3334,(R u1 Z42 1),(R u1 Z42 1)⟩,Z810,Z1538,Z2342⟩,⟨⟨Z180,Z3615,Z180,Z180⟩,Z1041,Z1647,(R u49 Z2590 49)⟩,⟨⟨Z404,Z3875,Z404,Z404⟩,Z1220,(R u37 Z1925 37),Z2884⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R Z6219 u107 107),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1418,Z2064,Z3229⟩⟩,⟨⟨⟨Z88,Z3397,Z88,Z88⟩,Z883,Z1562,Z2387⟩,⟨⟨Z266,Z3680,Z266,Z266⟩,Z1137,Z1673,Z2673⟩,⟨⟨Z502,(R (R (R Z4898 u50 50) u107 107) u114 114),Z502,Z502⟩,Z1242,(R u101 Z1956 101),Z3016⟩,⟨Z715,Z1440,(R u41 Z2120 41),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R u65 Z125 65),(R u65 Z125 65)⟩,Z945,Z1585,(R (R Z2431 u107 107) u109 109)⟩,⟨⟨Z306,Z3756,Z306,Z306⟩,Z1183,Z1790,(R (R Z2782 u114 114) u117 117)⟩,⟨⟨Z543,(R (R (R Z5766 u50 50) u106 106) u114 114),Z543,Z543⟩,Z1324,Z2002,Z3078⟩,⟨Z757,Z1456,(R u41 Z2184 41),Z3279⟩⟩,⟨⟨⟨Z154,Z3539,Z154,Z154⟩,Z1010,Z1608,Z2480⟩,⟨⟨Z344,Z3828,Z344,Z344⟩,Z1204,Z1861,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨Z591,(R (R (R (R Z6172 u50 50) u106 106) u107 107) u114 114),Z591,Z591⟩,Z1383,Z2038,Z3179⟩,⟨Z787,(R (R Z1515 u89 89) u125 125),Z2239,Z3301⟩⟩⟩,⟨⟨⟨⟨Z61,Z3338,Z61,Z61⟩,Z814,Z1548,Z2346⟩,⟨⟨Z184,Z3619,Z184,Z184⟩,Z1070,Z1651,Z2633⟩,⟨⟨Z471,Z3881,Z471,Z471⟩,Z1230,(R u37 Z1929 37),Z2889⟩,⟨Z676,Z1422,Z2068,Z3234⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R u1 Z92 1),(R u1 Z92 1)⟩,Z900,Z1571,Z2391⟩,⟨⟨Z286,Z3686,Z286,Z286⟩,Z1145,Z1677,(R (R Z2677 u114 114) u115 115)⟩,⟨⟨(R (R Z510 u73 73) u106 106),(R (R (R Z5252 u50 50) u106 106) u114 114),(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1246,(R u101 Z1960 101),(R Z3025 u57 57)⟩,⟨Z723,Z1444,(R u41 Z2124 41),Z3267⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,(R u65 Z129 65),(R u65 Z129 65)⟩,Z955,Z1590,Z2440⟩,⟨⟨Z310,Z3761,Z310,Z310⟩,Z1189,Z1801,Z2792⟩,⟨⟨(R (R Z560 u73 73) u107 107),(R (R Z5865 u107 107) u115 115),(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,Z1347,(R u101 Z2007 101),Z3098⟩,⟨Z774,Z1461,Z2223,Z3283⟩⟩,⟨⟨⟨Z158,Z3563,Z158,Z158⟩,Z1014,Z1612,Z2485⟩,⟨⟨Z361,Z3832,Z361,Z361⟩,Z1208,Z1879,Z2840⟩,⟨⟨Z608,(R (R (R Z6186 u50 50) u106 106) u114 114),Z608,Z608⟩,Z1391,Z2042,Z3204⟩,⟨Z791,Z1520,Z2243,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3310,Z35,Z35⟩,Z796,Z1531,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z173,Z3572,Z173,Z173⟩,Z1022,Z1617,(R u49 Z2577 49)⟩,⟨⟨Z377,Z3861,Z377,Z377⟩,Z1213,Z1887,Z2863⟩,⟨⟨Z615,(R (R (R (R Z6205 u50 50) u107 107) u114 114) u115 115),Z615,Z615⟩,(R Z1411 u123 123),Z2047,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3345,(R u65 Z66 65),(R u65 Z66 65)⟩,Z819,Z1555,Z2371⟩,⟨⟨Z259,Z3656,Z259,Z259⟩,Z1109,Z1657,Z2638⟩,⟨⟨Z476,(R (R (R Z4197 u50 50) u106 106) u114 114),Z476,Z476⟩,Z1235,(R u37 Z1934 37),Z2959⟩,⟨Z692,Z1427,Z2073,Z3247⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z932 u81 81) u114 114),Z1577,Z2402⟩,⟨⟨Z291,Z3713,Z291,Z291⟩,Z1168,Z1749,Z2750⟩,⟨⟨Z520,(R (R Z5449 u50 50) u114 114),Z520,Z520⟩,Z1312,(R u37 Z1980 37),Z3071⟩,⟨Z735,Z1449,(R u41 Z2171 41),Z3272⟩⟩,⟨⟨⟨Z147,Z3524,Z147,Z147⟩,Z979,Z1601,Z2458⟩,⟨⟨Z331,Z3784,Z331,Z331⟩,Z1197,(R (R (R Z1834 u97 97) u107 107) u115 115),Z2804⟩,⟨⟨Z571,(R (R (R Z6008 u50 50) u107 107) u114 114),Z571,Z571⟩,(R (R Z1358 u89 89) u122 122),(R u101 Z2018 101),(R Z3104 u122 122)⟩,⟨Z780,Z1480,Z2232,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3331,(R u1 Z39 1),(R u1 Z39 1)⟩,Z807,Z1535,Z2329⟩,⟨⟨Z177,Z3579,Z177,Z177⟩,Z1038,Z1642,(R u49 Z2587 49)⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,Z1217,(R u101 Z1908 101),Z2873⟩,⟨⟨Z621,(R (R (R Z6209 u50 50) u107 107) u114 114),Z621,Z621⟩,Z1415,Z2061,Z3221⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,(R u65 Z70 65),(R u65 Z70 65)⟩,Z823,Z1559,(R (R Z2378 u106 106) u109 109)⟩,⟨⟨Z263,Z3674,Z263,Z263⟩,Z1129,Z1667,Z2648⟩,⟨⟨Z496,(R (R (R Z4681 u50 50) u106 106) u114 114),Z496,Z496⟩,Z1239,(R u101 Z1953 101),Z3007⟩,⟨Z696,Z1431,(R u41 Z2085 41),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R u65 Z116 65),(R u65 Z116 65)⟩,Z942,Z1581,Z2428⟩,⟨⟨(R Z298 u69 69),Z3721,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1174,(R (R (R Z1781 u97 97) u106 106) u114 114),Z2776⟩,⟨⟨Z530,(R (R (R Z5661 u50 50) u106 106) u114 114),Z530,Z530⟩,Z1319,(R u37 Z1991 37),Z3075⟩,⟨Z748,Z1453,(R u41 Z2181 41),Z3276⟩⟩,⟨⟨⟨Z151,Z3531,Z151,Z151⟩,Z989,Z1605,Z2468⟩,⟨⟨Z335,Z3792,Z335,Z335⟩,Z1201,Z1858,Z2822⟩,⟨⟨Z588,(R (R (R Z6108 u50 50) u107 107) u114 114),Z588,Z588⟩,Z1377,Z2035,Z3165⟩,⟨Z784,Z1500,Z2236,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3335,(R u1 Z43 1),(R u1 Z43 1)⟩,Z811,Z1539,Z2343⟩,⟨⟨Z181,Z3616,Z181,Z181⟩,Z1042,Z1648,(R u49 Z2591 49)⟩,⟨⟨Z405,Z3876,Z405,Z405⟩,Z1221,(R u37 Z1926 37),Z2886⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1419,Z2065,Z3231⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R u1 Z89 1),(R u1 Z89 1)⟩,Z894,Z1563,Z2388⟩,⟨⟨Z267,Z3682,Z267,Z267⟩,Z1141,Z1674,Z2674⟩,⟨⟨(R (R Z507 u73 73) u106 106),(R (R (R Z5081 u50 50) u106 106) u114 114),(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,Z1243,(R u101 Z1957 101),Z3017⟩,⟨Z718,Z1441,(R u41 Z2121 41),Z3264⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R u65 Z126 65),(R u65 Z126 65)⟩,Z946,Z1586,(R (R Z2434 u107 107) u109 109)⟩,⟨⟨Z307,Z3758,Z307,Z307⟩,Z1184,Z1791,(R (R Z2783 u114 114) u117 117)⟩,⟨⟨Z544,(R (R (R Z5773 u50 50) u107 107) u114 114),Z544,Z544⟩,Z1325,(R u101 Z2004 101),Z3095⟩,⟨Z768,Z1457,(R u41 Z2185 41),Z3280⟩⟩,⟨⟨⟨Z155,Z3540,Z155,Z155⟩,Z1011,Z1609,Z2482⟩,⟨⟨Z345,Z3829,Z345,Z345⟩,Z1205,Z1862,(R (R Z2835 u115 115) u117 117)⟩,⟨⟨Z597,(R (R (R Z6178 u50 50) u106 106) u114 114),Z597,Z597⟩,Z1384,Z2039,Z3181⟩,⟨Z788,(R (R Z1517 u89 89) u125 125),Z2240,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,Z815,Z1549,Z2347⟩,⟨⟨Z186,Z3620,Z186,Z186⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1653,Z2634⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,Z1231,(R u37 Z1930 37),Z2890⟩,⟨Z678,Z1423,Z2069,Z3236⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3436,(R u1 Z99 1),(R u1 Z99 1)⟩,Z920,Z1572,Z2392⟩,⟨⟨Z287,Z3688,Z287,Z287⟩,Z1147,Z1731,(R (R Z2678 u114 114) u115 115)⟩,⟨⟨Z512,(R (R (R Z5259 u50 50) u107 107) u114 114),Z512,Z512⟩,Z1247,Z1976,Z3052⟩,⟨Z724,Z1445,(R u41 Z2125 41),Z3268⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R u65 Z130 65),(R u65 Z130 65)⟩,Z956,Z1591,Z2444⟩,⟨⟨Z317,Z3762,Z317,Z317⟩,Z1190,Z1803,Z2793⟩,⟨⟨(R (R Z561 u73 73) u107 107),(R Z5869 u107 107),(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1350,(R u101 Z2014 101),(R (R Z3099 u122 122) u123 123)⟩,⟨Z775,Z1464,Z2228,Z3284⟩⟩,⟨⟨⟨Z159,Z3564,Z159,Z159⟩,Z1015,Z1613,Z2486⟩,⟨⟨Z367,Z3852,Z367,Z367⟩,Z1209,Z1880,Z2856⟩,⟨⟨Z610,(R (R (R Z6187 u50 50) u106 106) u114 114),Z610,Z610⟩,Z1394,Z2043,(R (R Z3205 u122 122) u125 125)⟩,⟨Z792,Z1522,Z2266,Z3306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47811 ok47811)
