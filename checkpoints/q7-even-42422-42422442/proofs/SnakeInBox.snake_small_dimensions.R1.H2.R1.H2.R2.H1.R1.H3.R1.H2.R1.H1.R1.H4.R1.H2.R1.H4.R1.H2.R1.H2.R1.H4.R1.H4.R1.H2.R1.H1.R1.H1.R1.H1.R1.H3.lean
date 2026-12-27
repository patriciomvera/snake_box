import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 106115691405495) (lf 136905372803301)) (node (node (lf 84122371432583) (lf 8859009028) (lf 84122371432583) (lf 84122371432583)) (lf 90673421238059478307602444) (lf 99135754491495030974873608) (lf 9445818464107210014896)) (node (lf 114910844690577) (lf 102816619602099) (lf 7852499029) (lf 70927023792239)) (node (lf 103364831715468) (lf 106115288703145) (lf 7852597349) (lf 3522821))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 1581121) (lf 68727060930605)) (node (node (lf 15944059559941) (lf 11543347244) (lf 15944059559941) (lf 15944059559941)) (lf 105015105904783) (lf 5436448781) (lf 139104933028069)) (node (lf 46732801187861) (lf 101716973625493) (lf 66526426767385) (lf 70927023841393)) (node (lf 18144022470673) (lf 1548349) (lf 16443547813) (lf 3408153))) (node (node (node (lf 2617434119) (lf 3539301) (lf 2617434119) (lf 2617434119)) (lf 100617059360903) (lf 106115557171361) (lf 69826572574823)) (node (node (lf 94567664820356) (lf 639052) (lf 94567664820356) (lf 94567664820356)) (lf 26941055115281) (lf 7449731087) (lf 140204310323383)) (node (lf 100615582834823) (lf 9076653869361651826838) (lf 68725718556701) (lf 70926621089857)) (node (lf 53328528744465) (lf 68723570745373) (lf 16577798375) (lf 3424553))) (node (node (node (lf 13745036271623) (lf 3408249) (lf 13745036271623) (lf 13745036271623)) (lf 6789194545579406164104) (lf 125907571875973) (lf 139654084812974)) (node (node (lf 96217938927759) (lf 16643981390) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783057) (lf 53331750363153) (lf 9445854497302006923448)) (node (lf 119309428007061) (lf 66524279119913) (lf 106390194929471083827036192) (lf 141304224686305)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 57731273269289) (lf 3424565)))) (node (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (lf 95119098552453) (lf 106115691372719) (lf 136904835899561)) (node (node (lf 110511187370119) (lf 9664315408) (lf 110511187370119) (lf 110511187370119)) (lf 8707709976289488486564) (lf 119311039013061) (lf 9445818463007429755056)) (node (lf 7674638256168252850316) (lf 1482805) (lf 7852433429) (lf 70927023595583)) (node (lf 52231030431767) (lf 136901614280873) (lf 7315693605) (lf 3424519))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 96716463925156082222497824) (lf 59930162339885)) (node (node (lf 42333143965709) (lf 12080218164) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 6241755149) (lf 138555110105316)) (node (lf 99516071190661) (lf 134702322458773) (lf 136903761928345) (lf 70927023808609)) (node (lf 35736342749209) (lf 68723570860085) (lf 7449944167) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3506535) (lf 9597689991) (lf 9597689991)) (lf 1035927981531652230) (lf 7121298999747529801888) (lf 69826572574767)) (node (node (lf 17043571204103) (lf 15033172044) (lf 17043571204103) (lf 17043571204103)) (lf 62125695672337) (lf 62127843434569) (lf 113643749955258445950943320)) (node (lf 100065759912070) (lf 31339772813337) (lf 53332689936415) (lf 141304359002353)) (node (lf 88521357631633) (lf 139101174472891) (lf 16040911047) (lf 3375405))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034123400) (lf 1630279) (lf 111225898279995991999184976)) (node (node (lf 95668115996815) (lf 126459138850916) (lf 95668115996815) (lf 95668115996815)) (lf 97318390276241) (lf 123709085524113) (lf 70926889558125)) (node (lf 7969822186296669536392) (lf 66524816023577) (lf 141302345441441) (lf 141303956250817)) (node (lf 123705863905425) (lf 35738356211759) (lf 66527500738633) (lf 3359031)))) (node (node (node (node (lf 1409392645) (lf 3539277) (lf 1409392645) (lf 1409392645)) (lf 125905424130181) (lf 140200686117039) (lf 136904835670185)) (node (node (lf 110510650499205) (lf 10469605404) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 8560226109437932765320) (lf 68727597867061)) (node (lf 15944596496389) (lf 93091568007182266614972436) (lf 66526963769429) (lf 140204310388927)) (node (lf 855771900802154638) (lf 136902151184537) (lf 15906709733) (lf 3326221))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003266567) (lf 96718788228421268019740704) (lf 132507057823917)) (node (node (lf 42334217674757) (lf 12214452278) (lf 42334217674757) (lf 42334217674757)) (lf 62125695688749) (lf 6376005711) (lf 2023543)) (node (lf 98966516703364) (lf 9002857884217955877012) (lf 136354006106264) (lf 70927023611969)) (node (lf 53330676293663) (lf 35738221977629) (lf 7986864231) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (lf 31339370061833) (lf 1613893) (lf 61029808201775)) (node (node (lf 43432789811215) (lf 16643981388) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 62127843434513) (lf 113643749955258445145505848)) (node (lf 84626873552489231146975240) (lf 66524816023607) (lf 70925010313297) (lf 141304358969569)) (node (lf 106113677910169) (lf 139101174472885) (lf 15503777959) (lf 3506477))) (node (node (node (lf 40133315338245) (lf 3441021) (lf 40133315338245) (lf 40133315338245)) (lf 102816082665643) (lf 56630151012359) (lf 111225898279995991730552880)) (node (lf 82208726765350394861289480) (lf 132503030833297) (lf 123159329702032) (lf 114852675792889672658419804)) (node (lf 33537319477261) (lf 101717107974297) (lf 140752589619360) (lf 3391749)) (node (lf 1351717) (lf 69823350956079) (lf 66528037642281) (lf 3408193)))) (node (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 140200551833759) (lf 68727060930661)) (node (node (lf 92919001391241) (lf 864783492666884136) (lf 92919001391241) (lf 92919001391241)) (lf 91277957943850287122137102) (lf 647245) (lf 68727329300565)) (node (lf 46730922074117) (lf 99517816152213) (lf 66526426865689) (lf 1153061708850118846)) (node (lf 855771900802154638) (lf 855787295844221098) (lf 16443613413) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 106115691389089) (lf 131957302001836)) (node (node (lf 95117487743109) (lf 12885540928) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622097) (lf 7449731143) (lf 69826975162423)) (node (lf 30238247673863) (lf 93696104730989123407757334) (lf 68725987057741) (lf 70926889525345)) (node (lf 35736342732817) (lf 68723839311901) (lf 7986798631) (lf 3440927))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 89464347790445215167578120) (lf 55530236715013) (lf 140203907735727)) (node (node (lf 43433863536647) (lf 15033172046) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849709) (lf 62128917192781) (lf 9445854497302812360920)) (node (lf 84628054252200188107210760) (lf 35737953542185) (lf 106390194929471084095537232) (lf 141304358772929)) (node (lf 123708011454623) (lf 103915996946589) (lf 62129454243913) (lf 3457327))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 59926672416781) (lf 15436669062) (lf 141303419347153)) (node (lf 82209907429036952849072136) (lf 132504104607889) (lf 5973385285) (lf 140754468896956)) (node (lf 85837127663781805736230924) (lf 136902151184567) (lf 1892581) (lf 3457285)) (node (lf 29139809902597) (lf 69823216705567) (lf 132506789404841) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 106115691405487) (lf 132506789388489)) (node (node (lf 92918464454791) (lf 8993210374) (lf 92918464454791) (lf 92918464454791)) (lf 103915728511141) (lf 99135754527523827993837576) (lf 8892402629997261095088)) (node (lf 6493974569610265067656) (lf 12215287987) (lf 6241820693) (lf 70927023792223)) (node (lf 103364630315148) (lf 106115288703129) (lf 7047258181) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 35738222010417) (lf 62129722466349)) (node (node (lf 24740152582149) (lf 11543363628) (lf 24740152582149) (lf 24740152582149)) (lf 7010555477762724118670) (lf 7315497029) (lf 139104933028021)) (node (lf 46732801122309) (lf 134702591025301) (lf 136904298930377) (lf 70927023841377)) (node (lf 35736342749213) (lf 35738222026797) (lf 15369543845) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 141300197728441) (lf 62129856897103)) (node (node (lf 94568470151309) (lf 688204) (lf 94568470151309) (lf 94568470151309)) (lf 62125695672361) (lf 100949364644900102929432590) (lf 136356019617974)) (node (lf 100615985488007) (lf 1515577) (lf 68725718491165) (lf 70926620958785)) (node (lf 53330676293657) (lf 106115557187765) (lf 15638257863) (lf 3457321))) (node (node (node (lf 22541129293831) (lf 3424633) (lf 22541129293831) (lf 22541129293831)) (lf 8560118009301034123428) (lf 15302459589) (lf 139654017630382)) (node (node (lf 96217938911367) (lf 16912449614) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607919) (lf 62127843385361) (lf 9445854496202495295672)) (node (lf 119309428072601) (lf 66524279119897) (lf 106390194929469984315408416) (lf 141304224686273)) (node (lf 123705863938193) (lf 1564735) (lf 66528037642341) (lf 3473717)))) (node (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 106115691372703) (lf 128108474212521)) (node (node (lf 110512261111943) (lf 864774696439644184) (lf 110512261111943) (lf 110512261111943)) (lf 8707655931444491223180) (lf 119311039013001) (lf 2007157)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 102762974726248130400518164) (lf 115457138711704186634747998)) (node (lf 86441664234464075638292494) (lf 136901614280857) (lf 7852564517) (lf 3457287))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 96718788228421268288241712) (lf 68726792233005)) (node (node (lf 42334217707533) (lf 12080234548) (lf 42334217707533) (lf 42334217707533)) (lf 26941189365801) (lf 7315496973) (lf 138555110105268)) (node (lf 99516339626117) (lf 6936804533563976614036) (lf 136354476007624) (lf 70927023808577)) (node (lf 53328528793625) (lf 33539064438813) (lf 7986815079) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (lf 31339370061863) (lf 9445602264933595545776) (lf 62129856700463)) (node (node (lf 25839664226311) (lf 15301640268) (lf 25839664226311) (lf 25839664226311)) (lf 35737416572945) (lf 44535523123217) (lf 113643749955258445950943288)) (node (lf 100066162565254) (lf 66524279136309) (lf 69825498701855) (lf 141304359002337)) (node (lf 106113677910173) (lf 103916399665309) (lf 16040911015) (lf 3391789))) (node (node (node (lf 40134925950983) (lf 3539321) (lf 40134925950983) (lf 40134925950983)) (lf 8560118009301034107016) (lf 56630151028807) (lf 111225898279995991999184944)) (node (node (lf 95668115988614) (lf 138553766936676) (lf 95668115988614) (lf 95668115988614)) (lf 132503030833321) (lf 132505178546321) (lf 70926889492573)) (node (lf 7969822190145161576584) (lf 66524279021593) (lf 141302345375905) (lf 141303956119745)) (node (lf 123708011454617) (lf 35738356211743) (lf 66527500738601) (lf 3424567)))) (node (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (lf 99517413499013) (lf 140200686117023) (lf 9150666052579047833768)) (node (node (lf 92919001325701) (lf 10469621788) (lf 92919001325701) (lf 92919001325701)) (lf 91276186993368266130636814) (lf 8560262138234951729288) (lf 66528306045013)) (node (lf 29139004497941) (lf 93091568025198314593222676) (lf 53332287332377) (lf 140754603131118)) (node (lf 87971601760398) (lf 136901614182553) (lf 16443580645) (lf 3375377))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (lf 56628540137479) (lf 96718788228420168508112928) (lf 139104396091565)) (node (node (lf 42334217805837) (lf 12482871354) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622121) (lf 7449747535) (lf 69827109511271)) (node (lf 1237015) (lf 9002857885867424645268) (lf 53332555767885) (lf 70926889590897)) (node (lf 18143888220177) (lf 68723839311925) (lf 7449927751) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (lf 57728186064937) (lf 46734412161093) (lf 69826438094895)) (node (node (lf 43433863553039) (lf 16912449612) (lf 43433863553039) (lf 43433863553039)) (lf 97318524526761) (lf 53331750395977) (lf 113643749955257345633878072)) (node (lf 84628054144109948558278664) (lf 31339772715033) (lf 53332555735073) (lf 141304358969537)) (node (lf 123705863954585) (lf 106115557073053) (lf 9076870068535266164902) (lf 3522861))) (node (node (node (lf 22541666164741) (lf 3473789) (lf 22541666164741) (lf 22541666164741)) (lf 11678351531) (lf 127007083520135) (lf 111225898279994892218925104)) (node (lf 82209907356971112272592904) (lf 106114751733905) (lf 131955422724240) (lf 114852675792886373586534460)) (node (lf 51131384569869) (lf 136901614297269) (lf 140752589553824) (lf 3416479)) (node (lf 29140078370853) (lf 69823350956063) (lf 62129453998121) (lf 3440961)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539279) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026919682362613892) (lf 140200551768223) (lf 62129722662989)) (node (node (lf 110512261177481) (lf 11274911784) (lf 110512261177481) (lf 110512261177481)) (lf 105015240155279) (lf 5436448837) (lf 68727329300533)) (node (lf 46732801155093) (lf 134702322573477) (lf 66526963769417) (lf 140204243271870)) (node (lf 104464276177038) (lf 104466222637234) (lf 15906676933) (lf 3490065))) (node (node (node (lf 1543626759) (lf 3424613) (lf 1543626759) (lf 1543626759)) (lf 100616656707719) (lf 141300197744825) (lf 138554573168812)) (node (node (lf 95118293082253) (lf 13422395464) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 5302181903) (lf 140204444672231)) (node (lf 30238650327047) (lf 135802102669463) (lf 53332555702301) (lf 70926889525313)) (node (lf 53328528777233) (lf 33538661785629) (lf 6912794663) (lf 3490079))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (lf 89464347826474012186542088) (lf 55531042086981) (lf 140203773452463)) (node (node (lf 43433863667727) (lf 15301640270) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783081) (lf 53331750395921) (lf 9445854497302812360888)) (node (lf 84628054252200188107194376) (lf 35737953542169) (lf 106389051217826615441096736) (lf 141304224751857)) (node (lf 88521223381137) (lf 139100905971885) (lf 62129454243881) (lf 3506479))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 59927477723149) (lf 1646665) (lf 132507057660081)) (node (lf 82209907429036952849055752) (lf 8855301943827497320592) (lf 7852466261) (lf 140754468831420)) (node (lf 103914386137229) (lf 101717107875993) (lf 1884388) (lf 3482023)) (node (lf 55528894308389) (lf 34638307647519) (lf 136904835915977) (lf 3547567))))) (node (node (node (node (node (lf 1097860) (lf 3490121) (lf 1097860) (lf 1097860)) (lf 55528894275589) (lf 106115691405471) (lf 132506789388457)) (node (node (lf 110510650499207) (lf 8993226758) (lf 110510650499207) (lf 110510650499207)) (lf 97318390243469) (lf 99135754527527676485877768) (lf 9445818464107209818288)) (node (lf 7674566190327676371080) (lf 12483723443) (lf 7852433477) (lf 70927023792191)) (node (lf 846764701413179532) (lf 136902151184565) (lf 7047258149) (lf 3358983))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 35738222010401) (lf 68726792429645)) (node (node (lf 42332338626565) (lf 11677564974) (lf 42332338626565) (lf 42332338626565)) (lf 8781442908838841073806) (lf 5167947789) (lf 136905641205941)) (node (lf 86321931657349) (lf 103915996881045) (lf 123709622395033) (lf 70927023841345)) (node (lf 53328528793629) (lf 33539064504365) (lf 9003074085041038983332) (lf 3473689))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 141300197695649) (lf 62129856897071)) (node (node (lf 94568470126724) (lf 125351037141068) (lf 94568470126724) (lf 94568470126724)) (lf 35737416605713) (lf 1712209) (lf 139654554501302)) (node (lf 86871620378758) (lf 35737953558581) (lf 12839492374438441746460) (lf 70926084087873)) (node (lf 53330676293649) (lf 106115557187757) (lf 15638257831) (lf 3506473))) (node (node (node (lf 40133315338247) (lf 3449251) (lf 40133315338247) (lf 40133315338247)) (lf 8560081976655523119240) (lf 13423386756) (lf 1974385)) (node (node (lf 86871083442310) (lf 17046683726) (lf 86871083442310) (lf 86871083442310)) (lf 132503030849681) (lf 62128917192721) (lf 69827377979451)) (node (lf 6789122479188201341064) (lf 35737953443865) (lf 141302345441489) (lf 141304224555201)) (node (lf 123708011454621) (lf 35738356244527) (lf 62129454227529) (lf 3506485)))) (node (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 140200686117047) (lf 136905372803241)) (node (node (lf 84122371432581) (lf 10201169944) (lf 84122371432581) (lf 84122371432581)) (lf 8707709974640019669132) (lf 8560262142083443769540) (lf 68727597867109)) (node (lf 7674638256168252833928) (lf 93089501971846011145191444) (lf 1777753) (lf 115457138711701987074490430)) (node (lf 86441664369572614550798350) (lf 106115288604825) (lf 6778560549) (lf 3490055))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (lf 30239724199943) (lf 96718788228421268288241696) (lf 13429788193594314162220)) (node (node (lf 24740957888517) (lf 864791189114060854) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 100344827939109294114897932) (lf 136355885383860)) (node (lf 85772108734596) (lf 9002857885867424759972) (lf 123159866572952) (lf 70927023743073)) (node (lf 35736342749201) (lf 68723570860061) (lf 7047274567) (lf 3440925))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (lf 31339370061861) (lf 9445602264933327044768) (lf 69826438291535)) (node (node (lf 43431850270727) (lf 15435874380) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446953) (lf 62128917192783) (lf 113643749955258445950812216)) (node (lf 1253401) (lf 35737953558569) (lf 69825364353055) (lf 141304359002305)) (node (lf 123705863954589) (lf 106115557138605) (lf 16577781959) (lf 3440941))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (lf 1400875) (lf 43435608825863) (lf 111225344864161882050265136)) (node (lf 1187857) (lf 106114751766673) (lf 132506252353681) (lf 70926889492541)) (node (lf 7969822190145161560200) (lf 106115288719541) (lf 140752589619408) (lf 141303419248833)) (node (lf 123708011454609) (lf 69823350956087) (lf 57731139051561) (lf 3350935)))) (node (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (lf 125906229502117) (lf 105015642808479) (lf 9150666052578913616040)) (node (node (lf 110511187370117) (lf 10603823134) (lf 110511187370117) (lf 110511187370117)) (lf 91277957880799342247591950) (lf 8560262142083443769480) (lf 66528306044981)) (node (lf 46731190542357) (lf 134702591025331) (lf 66526426865737) (lf 140754603131070)) (node (lf 104464343359638) (lf 9150449853405433594008) (lf 15638241477) (lf 3408145))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 106115691421881) (lf 139104127590573)) (node (node (lf 9887797121271134814221) (lf 12482887738) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 26941189333009) (lf 5436465167) (lf 69827109511223)) (node (lf 17044108140551) (lf 34638307680279) (lf 68725987057749) (lf 70926889590881)) (node (lf 35736342732825) (lf 35738221912093) (lf 7449927719) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (lf 89462576903014139050622984) (lf 55531042054213) (lf 140203907735783)) (node (node (lf 25840603750407) (lf 17046683724) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783085) (lf 62127843418185) (lf 136905641107641)) (node (lf 84628054252200188107210772) (lf 66524279136297) (lf 70925010313249) (lf 141304358904033)) (node (lf 106113677910161) (lf 139101174472877) (lf 1908841) (lf 3359023))) (node (node (node (lf 40133852209157) (lf 3506557) (lf 40133852209157) (lf 40133852209157)) (lf 12483657899) (lf 15436677319) (lf 141303419363505)) (node (lf 82209907429028706310520840) (lf 132504104607913) (lf 131956429430928) (lf 139104664527037)) (node (lf 85837127537679366701088780) (lf 106115288719529) (lf 1153045214162190496) (lf 3424517)) (node (lf 24741763391493) (lf 34638576148527) (lf 136905372803303) (lf 3473729)))) (node (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 9371810785588751483038) (lf 62129722662957)) (node (node (lf 110512261243017) (lf 11274928168) (lf 110512261243017) (lf 110512261243017)) (lf 131403519221903) (lf 6241787981) (lf 68727329169461)) (node (lf 29139004465157) (lf 134702322573461) (lf 53332287234073) (lf 2105473)) (node (lf 1318945) (lf 104466222637226) (lf 15906676901) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3457381) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 106115691323553) (lf 138554371768492)) (node (node (lf 95118293049477) (lf 13422411848) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688721) (lf 7449862223) (lf 140204444672183)) (node (lf 87421443301511) (lf 9076653869361651925158) (lf 68725718556749) (lf 70926889394241)) (node (lf 53330676293661) (lf 68723570810925) (lf 108203214782563847118569510) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 89464347826477860678582280) (lf 46734412128261) (lf 139654084813030)) (node (node (lf 87420906365063) (lf 15435874382) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 62127843418129) (lf 9445854497302812229816)) (node (lf 119309428007063) (lf 66524816023605) (lf 106390194929471084095537184) (lf 141304224751841)) (node (lf 106113677893785) (lf 139100905971869) (lf 66527500755017) (lf 3375413))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (lf 90673421238059478307651620) (lf 99135754527527676485877828) (lf 141303419117745)) (node (lf 114910844559503) (lf 1466419) (lf 5973385237) (lf 139104597409980)) (node (lf 87971467526284) (lf 136901614297257) (lf 1876069) (lf 3490053)) (node (lf 55528088969221) (lf 69823216672815) (lf 136904835915945) (lf 3375433))))) (node (node (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 140200686117051) (lf 136904835899593)) (node (node (lf 92919001325703) (lf 9664299024) (lf 92919001325703) (lf 92919001325703)) (lf 6936768500368374268044) (lf 99135754527527676485861384) (lf 9445818464106941382832)) (node (lf 7674638247921714299016) (lf 12483739827) (lf 5704818709) (lf 70927023726687)) (node (lf 1302559) (lf 101716973658265) (lf 7852630117) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3277149) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 70922862469153) (lf 68726792429613)) (node (node (lf 24740957921293) (lf 11677581358) (lf 24740957921293) (lf 24740957921293)) (lf 8781505959783715618958) (lf 7315628109) (lf 139104664461493)) (node (lf 99516339658901) (lf 134702859460773) (lf 136904298930329) (lf 70927023808625)) (node (lf 18144022437905) (lf 33539064504349) (lf 1892455) (lf 3490073))) (node (node (node (lf 79187223900077411688054791) (lf 3457383) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 127005875298439) (lf 141300197630113) (lf 69826572574799)) (node (node (lf 1171471) (lf 126450682986572) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 53331750412361) (lf 2039929)) (node (lf 100066162573463) (lf 31339772813353) (lf 69825498701903) (lf 141304359002361)) (node (lf 88521357631641) (lf 106115557187741) (lf 16577847527) (lf 3522857))) (node (node (node (lf 22541666164743) (lf 3473785) (lf 22541666164743) (lf 22541666164743)) (lf 8560118005452542083208) (lf 15302434948) (lf 70926084186161)) (node (node (lf 95667176464518) (lf 1117018059967332430) (lf 95667176464518) (lf 95667176464518)) (lf 106114751766697) (lf 132506252353737) (lf 2072701)) (node (lf 7969714099905612644488) (lf 66524816023593) (lf 123709622460577) (lf 141303956250849)) (node (lf 106113677861009) (lf 69823350956091) (lf 62129454227497) (lf 3522869)))) (node (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 106115691307167) (lf 132506789159081)) (node (node (lf 92918464454789) (lf 10201186328) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 7969930299079227113608) (lf 68727597867093)) (node (lf 1220629) (lf 93091568025198314593337364) (lf 53332287332425) (lf 141304358887615)) (node (lf 86441664369572614550765582) (lf 136902151184553) (lf 107598678076773038304034852) (lf 3522823))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 96718788228421268288176160) (lf 139104396091621)) (node (node (lf 42333143932933) (lf 12214435894) (lf 42333143932933) (lf 42333143932933)) (lf 26941189365777) (lf 5436465223) (lf 138554908639412)) (node (lf 98966248267908) (lf 9002839869819446395028) (lf 136354476007576) (lf 70927023743041)) (node (lf 53328528793617) (lf 35738221977645) (lf 7047274535) (lf 3473693))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (lf 31338833158153) (lf 9445602263833815416992) (lf 69826438291503)) (node (node (lf 25840603766799) (lf 16107044940) (lf 25840603766799) (lf 25840603766799)) (lf 62125695639569) (lf 53331750412305) (lf 113643491687329514818043960)) (node (lf 31338296188951) (lf 35737953558553) (lf 1843297) (lf 141304358969585)) (node (lf 88521357598865) (lf 106115557138589) (lf 16577781927) (lf 3457325))) (node (node (node (lf 22541129293829) (lf 3416479) (lf 22541129293829) (lf 22541129293829)) (lf 32438747504683) (lf 56629748359175) (lf 111225898279995991998988336)) (node (lf 26940249612301) (lf 132504104607917) (lf 131956429430984) (lf 68727329366077)) (node (lf 32437673631771) (lf 101717107974313) (lf 123709555343520) (lf 9482770506747171700960)) (node (lf 8265006124671624773784) (lf 35738356146207) (lf 66528037642313) (lf 3375425)))) (node (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 140200551833775) (lf 1941613)) (node (node (lf 110512261111941) (lf 10603839518) (lf 110512261111941) (lf 110512261111941)) (lf 91277957943850287122169870) (lf 8560262142083443753096) (lf 66528305913909)) (node (lf 29138736029701) (lf 103915996995749) (lf 48933972287513) (lf 140754603065534)) (node (lf 104464343359630) (lf 105015911276715) (lf 15638241445) (lf 3440913))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 106115691421873) (lf 138554573168868)) (node (node (lf 86321394720901) (lf 12885524544) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688745) (lf 6375989319) (lf 66528440279095)) (node (lf 30238650343447) (lf 93696104730989123407855654) (lf 53332555767837) (lf 70926889590849)) (node (lf 53328528777241) (lf 68723839311917) (lf 7986798663) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (lf 89464347826477860678582308) (lf 46734143692805) (lf 132507192058031)) (node (node (lf 43432789794823) (lf 688206) (lf 43432789794823) (lf 43432789794823)) (lf 97318524526737) (lf 44535388905489) (lf 141303956054201)) (node (lf 84628054252196339615170568) (lf 66524279136281) (lf 70925010214945) (lf 141304358904001)) (node (lf 123705863954577) (lf 139101174472861) (lf 66528037642343) (lf 3440943))) (node (node (node (lf 40134925950981) (lf 3539325) (lf 40134925950981) (lf 40134925950981)) (lf 12483674283) (lf 13423403142) (lf 132507191877809)) (node (lf 82209907429036952849072140) (lf 132503030800529) (lf 6241853525) (lf 140754468897004)) (node (lf 85837127663781805736280084) (lf 106115288719513) (lf 843877) (lf 3449251)) (node (lf 55528357437477) (lf 69823216705583) (lf 132506789404873) (lf 3506497)))) (node (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 9371806279240076607646) (lf 68727060930637)) (node (node (lf 1155085) (lf 783720898263105580) (lf 1155085) (lf 1155085)) (lf 131403384971431) (lf 7315529805) (lf 64328208916533)) (node (lf 46731190509573) (lf 103916265447589) (lf 66526963769369) (lf 70927023841401)) (node (lf 18144022470681) (lf 103366643826858) (lf 16443547845) (lf 3375385))) (node (node (node (lf 4764852231) (lf 3506533) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 141300197744817) (lf 1957999)) (node (node (lf 85771571798148) (lf 1026930672914776136) (lf 85771571798148) (lf 85771571798148)) (lf 35737416605737) (lf 6375989263) (lf 136905775440055)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 51132995575837) (lf 70926621089889)) (node (lf 35736342700049) (lf 68723570810909) (lf 16040927463) (lf 3408169))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 89464347826477860678565896) (lf 55531042021381) (lf 131957436235950)) (node (node (lf 96216999387271) (lf 16107044942) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 62128917192777) (lf 9187586568371679461560)) (node (lf 119307817394325) (lf 31339638497305) (lf 106390194929471084095471648) (lf 141304224751809)) (node (lf 123705863938201) (lf 139100905906333) (lf 66527500754985) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 8858992644) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307651596) (lf 99135164195684672269221896) (lf 9445818464107210014928)) (node (lf 114910844559501) (lf 32439284441139) (lf 6241820741) (lf 1153060609204256956)) (node (lf 103364831715476) (lf 136901614297241) (lf 7315726437) (lf 3514795)) (node (lf 29140078338053) (lf 69823216672799) (lf 128108608430249) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p41539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97a555c04715561ff2550c72f07e62a842184aeb8ce21e6e51b80f88eff215442d87770efe1f043cd825f002625e252eca5d05312ba6258870c926b24d43d1486d8de621b42194ae787be1bf249cc095011200123efc9e30fbd21b649c886c95cb12b4571c79515c321bc4044adf9226217a557caaf0de52b7606f82d7020d2ade339858f156e214a4d3c9a70f811eae3b987ab02f12786524817890d721ac4f0843295b7120456cc9a90ce12b5e05d810295ab05e44dc842c95a71f6414c4acf85a22b3a568c6b706a21b2a567c5d70c86134454c86ca959b177c35b82290d962b2e4b6825c959321643e14ac784ba003412b4ac586fe2b0e0a0816a8f0f1e1c42185bc9583133432189b2957f127c3384abd84520d341f589909577186434d8ab984be163c3df8ab790de20e255ac0f7001203e2559c4290fe21fcc3b987770fbe1f04189858104bd2ac63cd825f0efe1f120b3c13d038e059a557ca6310d92ab6437886c8f0b1e14023499193220ce2519c23307d60ce4519818e936716f433889b310851e363c6825c955721ec3c24aa984ba2a9e2de87bd10f6210a3c6c7c5008e1dfc3c64aa5841209aa551c92101f52a863868a9f92261fba54ec93704bd2a6e1c4820704d528060eb810a8f6328043d84a9990ce215c3384a97828229b254ac40106092a4e341868915231d5c3314a8f85b608dc1344a8d949e1b4a4dbc393136d2a2e38e868895131a943714a878b721b42542c93704ad2a0e17b826895031ddc3d14a7f8ec61a2253ec289072f0e5c1834a7b846e098253cc4910b46119a53bc68b0d9129d61c9816894e70bac1324a71937210ca537c73f147d17162e2826094db10241a04a6b8ee61864534c8390b1d299e3af8a658d421b8a4acc20904c918563bb89588c2718542bc861294c721bc4294a618172084c0184a5f90be1fa643d87e88c0717dc3014a5d940a1ef23e4c7d510f61f2252dc96301ed294616f8a508f771dfc3dd4a598eaa198a52bc773103a142a52ac23b04cd294e16e8a51846e0992527c78310d5293623c84909497288c0aa4a498efe1ec2523c2dd046a09924c9c9930859291636989e70ac5290e5138672948308d41304a3f826e1adc0aa86d1147b1e9c41a8868947717fc305857a94730bcc0864a378f3620d442d4a3584ce173c3704a338f7221943f549cb8f36272c2174a318efe1e6a517c129145b0ccc19783c3060d28ae42e867094531b4c513c9bb10a92896502879294471ed43cf4a218bfa18242bd4a1f8e861b4a50ec60904d5286e3388a1990ae1fd250bc60b092128562b18673142720c442bc85910ad28461be823d0bfa099a507c5fb0c0e15ea506c5110e7e158c505c5010da52826180832e940f037c120805c8fb31dec3ec4a0590f61f52501c1e706ee0592500c9cb086127f60f389fc93ff1d0c1f7843093fb0ddc0b549fb825200c24fcc7330d1e1b4a4fbc1e702c927d629b89f38da6142c4f8c86113df21bc40e49ed817200c24f5c54b0ac127a62b186d113cf26ec41749e58de61b4c43689e390de21824f0c7830ff1277e351833293bb0e0c0b649db8f061eca4ecc67310bb1e0c42e49d790f6217a4e9c9d3091d16562478595092927561e6833293a712542ca846693a313ec36846038c0615ea4e7c5110e7e273634b86d293971dfc3fb49c9922a1e824e3c6b70da127161ea844e9387142436949c18ac626fe3fb89bd906a20ca4ddc86510c526563ec89950861264621889910fd126e649c87aa936f07a40b549b58faa26ce43d88509363096c4d7c15711f323e43e149ad890e26ae33989a99002269e4328854934b0f7435186fe934717e4302857a934317d4300857a933f0bd4134499d871a05aa4cdc5ff1333119c24849978f32265642c87f48f6b21ec3da497f808e03c44bf878493271ed44c8c87b0fdd263e35d85fb0dc126360de83b1085a262e18987f1131321bc3ef49878c121a9436f49858c22124c36f859f08cd260e11d8340930303e4261879310f6204a4bfc87b0f2525f649080f292f703cc490848492f303c425a80fa810b0214048800492ef158449780f892eb0834047803092e70d9c037825e92e30434024810892df097c49b843292db1f0c4b5c85910cd25a616688f492cf0b144b2c0fb0502258e3ca87cb90de1f2a4b0c0a312bf03ec4aec01b0f2a256e437877092b3218c3684957847a09a24aac4991185254e11e826692a308e4132494f89321a4c461494d8ec21bda4a5c3d10ec61be24a4c7c5128f20d440249458f0620da4a1c91b01f1250642c8798927f1eac437882c927b0a043c187d291e70ab4479842f12771f2c49cc86f0fe10446088815a926f1f0449ac8650fe524ce0458490926303e42b1892f8f322164418492d8efe20cc495c55d0962158a494c1bd06ce10ca488c2f71221249e12b803704bd249607c89210901248e07c89219002247e4328796923b096448dc797123321943e049178f2a245643787aa922721ec43c47cf8ef61f3a488c5f9041a023c13285cb0d05243e3d18865105d24360e780ea9217071403e89098ac2241e2438905905e240e432880092031a242df868491ff084c1ed828e91fb121c0ab88fb900623e642c87a491ef0b1c47ac673096619aa479c3a304fb09bc13e48f1857623be325867091db0ba410480b9051d) (ReplayFast.packedGroup 6 0x189421286f287471264470857711ba0d0c20e83a301221e641e588f386ca0d3444788b110f314a43eac6bf0dc11e6617b82690b961a1a20ec49911c215dc46e845b068615b42b9852703c6223c4498365069e0d6c08a83cb116208f418c43a3893222f42318003110a15dc46e845b0686236428784d3064e1a1c34485cb0b8e1b8436d852d011a2e841e58359115604a43518a610c790c9e15482f705e20b941e588a3114e17b403581f70446121c4a4825886370bdc34340e99736232c000857b01d2242422f8343052e0d941b4834f06b604641e5823f0632234445488af16da1afc46a86db0d46234c39283a3040e0c6c193833f067a01640a185d30cae09cc1cf841c87471afc11f826704c6012c04182eb05be1f544c188871142229418083e3037e080c1db862711e622ca18cc49911c222ac4588b6d0d7e239437086db0a1a1a2c35188e30c4a14f4392850b103e219443886f3076e228c1758317840e098a14bc88f09322232074c57b000e0d0c14b835106ce242c1e58087047e1dc4133826905520bac16f821d1372221c46088af114222940a080d3062e1ac42e686c100ba2354074872b0ca60fc45cc889103720ed421787f50fde216443d879910f22ba455a4317828207c40438983067e0f8c180831b06320c5c45981650df20e8c0ce88d30e6e189c47949b983e208fc04384991162228c45381410c5226e44c1833f07c60c0418d8319062e22d40b286f907460674471873711e526e624c8889014a050445385cd0d82017447280e90e560fc45cc88930372047c29f83b51371242e0008908852f000414b89099106126444247d58d7e08f419f42978af60a5c18ec8d10932238214bc45f06862db414b877107960d641a6831d048e22c424c88ae863b02043ea849911aa22a445786bf02821b8436d833f0a1a14a4293831d117623240b285ed00ee1cc42a384c7033a24223eac081118222ac47288b10d7e050437086db067e143429485270d460c7445e88d911c6059439884d3033a076c5b780af11251dc611f8ba0852f2db422f83430ee20f2c11f82968ee30d0c1ac834d0ee22304455888911ca22c405286bf0dc21b6c28685290a4e1a8c45e88d911c6135c0e2873116dd1dc624c888711aa22bc35f86e10a1a14a429388bb119217b426587310a8e242a1e5c89b0932227214bcb6d000e119c043826904ce0aa416f82eb043a09cc06082970a520ca62398492852f07c422f832911aa229444388a1118222ec32983f101a6132c03880a301ea1e4c3ca887b10de1f543b88297003609bc087811f116622441e581828653117c24c88bd1112229c45180a509ae18a447283f106512db632a86bb0e250ca624c83290a1a149c46c8533038a1cc45b6432983e21b8c18d8329064e1a8c1cf816d11c622d40ce8725076e23ca5d2c3b70ef71bcc256877b10e52e8e48b817897430264541491d8b122472571c4d700ca12b457180f492630ae406581c500ca24c25cfc6a30db52e76437880909592e6e45b849911712d1e11e820d04cd26e60bc89b9085d297e2368b469197232c24c88da8fd7297c19c47d786720a643f588650fad2e660e38b68972f0ffc19c4b95925e03ea5c9c485001e11f25c8c2bb08612e3e3ac84110e29066609e840f01c606624ebc22f06ae210e2de86d113ae210a5c6c3d70df12e2e32c87129713196438d4b878e3a158a5c2c865105e158a5c1c1e116452e0612e894909092dfe3a186d0900b09743e28835100a126e241849b09092ca62068b2896fb193c3864a158c3e14e450a4b45968a130a5bdcad909092de61db842e96ef04fc0b24b758cc61a0a5b9c2bf076e10ca5b8c1f7057e0a025b7c5390c4a2db659e856296d70ba454d4b69824e05925aec2dd16b92d9e1d188f296cb02e40834b63934e097a5b0c64b11e22d7e2bf866e96bb0384081493b92760a0249bc3e904420acc12a893708512d6e12f88f902b52c5e509866e82270ec40898b1695df020c5774b598a76158a4dfc9bf08652d5e36885810d992d462f58b5096ab289c3344b53855219ca5a8c69506c21b4a5a7c087012600125a6caad10592d2e06580f89693104c38a4b47819a01942618485168b204c43d87fc94b70f5414749e383760eec0538a5b050120e604381dd05e6113c130805700a605940bd8102900f278c41c47838f06201a5a1c3130b1e1f8c41ec85910792d060ad80fb123f247c3d14b3f964e056a59ec831101b12b43bdc77b1019256e00d895b10592cee2438b398036256c3ff4b37927e05e259ac82d0ac52cce106826a96630fa42144a239446063a597c159165b00cc0c74b2b816e0432594c7590e292c9e47d8486964b0f4422747df8fbe0c4a591c0bb02192c5e1898b1702a92c8630e88f6963f07b458ec2f302152c6e1e9844e96330c4c58bc9890f412c560d183b108652c4e2418b1191f6056a3b9c7730ee2006a587c0510096042a586c96b0909200e42c8802960f17ac5834b0b82fa06041ec812e961325744bc48638f061ea23bbc77710c61b22583c6950d9d2c1606680f8960706fc0ac4b01947a055a3d3c8350f4d2bfe34686c895fb1cbc323867095f707ec12f4af9890a160c23f4109821200740854af78036256c3d04af5895a2b8657087fe95e71b244b5c96b10052bc6564825e95df023c0024aed9292)) (q (ReplayFast.packedGroup 6 0x28e4013826a970b2e1440049c78696271a2e2c5c504d5322e2e48bcf8d062f3c3434045808a0972644c227068e0972643c22706aa0972122c24500b9281e0a08a069527166c5494c858dc6320e36f87530d893206209819498ff033c07b4c7d8c3e19ca63dc40d18210616095818498f31da43434c778eda31d6276857298e71e9c42d4c71947613a4637c10b18a301540298c5096670e045994c6d82562f72635c143032531a616d8c67847209a2520c2db148131963b585230ae1318e3b585230dc21b8c35285cf0af531860d380c902b2317e48f80f298bb065c0c9840b0291316e1e28271050d3166209819698af139c2984c5581c6103c0cb47c198a603d43cb88650f82200412f8019090d314e00980151293097c4a4848698a329e41324c4f8a4a139c2b74ad785d22b5a4dac9b50531313649080f498971e5c06380f4989313a4292856e961702ec585478b90b21e2c02349939326063a623c2430ba5201e403858e988b14bc24a4c4381be294c083810b0416168c06281e30a5e125a620c4e90a5d30fe2768c3894f71d6c53d47798ef2006a61ec1e9178d30ee35386f6987307a4293856e975f073c5d74c37848e1afc1a04c35824e05fa619c10104d130c61ed86fc864b05f4192818096db1d3c5b64c2f824a30a2616c03301ed254e1b789529857000c2bc8461149930a605b817c984f02dc0c04c25890a25ac36849998af211cc4cc4c2384e20e724c2c5250ea22b141c986c502d601644c24c218ec21bea60fc7a310ca1e5c5ff4c1d87261b8c352859f0262124c02c8168865315ec233832898370f7437c4c1987420602431c371025205a241bc83710c6056a5dfc2eb177d305e2ce857a982b1e940ad4c13821e00c2608c6bd0e29303e09a8158981b149c2b64c0b819203e25fdcbfb01e5302620a8340980f0f640c14c058eae1964601c4110e2d300612e803d17ff03e425080f097fb1a8c37c4bfb894a11fa3e1c831106e21643fd87c30f520974020815897f303e45fbc03b02b12fce4d1868892472a343d448778ff621da419c0430076248c242470b90662fcc3854bf58ed21a225f9c83510f92fc63df825e97df004c12f4bc983d62f2218bc2e7062d2fb631986fa97d70e443b489a10dc12f8e5f18b7e97d3268c17a826297cf1db42b94be58d4a16925f1c9e70ab92f862da825c97bf1e5c432880108fd2f761e7817e97b710640ca4bd989c2156a5ebc5eb15712f56045809700092f4e35086f68fc321943f04bd1949221d249fc93f0abd2f3e3b1863c979b0f5437d4bcb881e03840cb4bc98ed62f1e2938570978b0f4c0c04bc3813e05f25e0c40b027e06525dfc9a311e609a410582090af608fc0024bbd8812100413b4bbb81be0a9a5dcc37f0fa92ede3b38523176b139c2b64bb395ca03ea5d8c76713421a2252dc63514b52ebe09e8bad81ba064a5d5c745038a2ea633984ab01f52e9e2b9856f0ed614c25a3c76b0ad90c061e1830107352436083890d02192ba63a786590d012a8e1c48aef04d529ee350862f0ded298634486310b362934248800300aa03140834a258d761c524edcab5144a0a62498c2d314f523ce4d182eb04d521e611582c104b919fe0d38ab4884b20dc4ed8176883b121c01c847c864f2a8c242431988fa14143644297899e071407b40e991960d0c5cd80e9052e0da41a8835d06ce15ec1e58319093222c44478499047a0c9c44043a392d6121a193c09304ce0834455431990fe223445788a901262d1a14bc57706860c6443f88cd11a2000c4418b6d1182235419388bb08aa0e8c1e58297115e0d3c1a2888d1152024c106826704d6172c2e782f705d61b8436d85270d4613c431e867e852f000c44188c1064e22ec236847706861afc11e86e10ba6143431f8657114a036420e829706b601a4454820d04ce098c04782a9110e132c0df892308fd1076001888308da024c5d0852704d2221c46482a9099601942a381c513010e8e23684550aee23341a1836506b20d342f6806b111a22a445786bf0dc21b6c28685270d46120c46488d31002151c29a8731098e21944178558864f0d0c19383cb06ca0d344468879115d0c9e1a18097064e22bc35f8a110dc2083429488a906b60a5a193c09706860d3c1a2888d074622a218cc5770686126446e888111c20c9c18c841d0796025c21288b1069e0d1444788ab074714a41d14425812e0d0c35f8a110dc2083429488ab06b6223a20ec34311e50c6624c88890aee23744708b6d11ca000c442845b068622f426b831907960d941a6888f11621afc370850d0a4e2364299873108390c6624c8889117a135c2bb88dd11c22db44728003110a298418c88d90a661cc42878931114e0b7c32b86868633000c23b8499117a2214470857711ba116c1a1856d084a149c458888f0d7e08f41ad86db0ba622ac18c8657041a1a8c28188a704c6238c15c80cb05d6189457180ab114529860018477068613c421288b10d7e08f42e98677146b09a44dcc02104c510961a1834f068a223c455852701260e8e1068a34864f12642bb88dd11c22db44728003110a116c1a183a3098a13b427588d9117a14cc398850f064e10741e5808f04d209ac11e820d11620d14455441d8aee126446e834306b20d342f6806b115622c424386bf10021b6c432868b0d4620bc43888e30ac6) (q (ReplayFast.packedGroup 6 0x20ce01a8832942b136450a4acf8e822b3a404c5191011316e0418c8e9893023c646487980c621e24ccc00313311e662fc8798926f0d3449b4b6185762d824ffc1b113fd24a63a1892892e70b2c4b9499b8af2266a3b8c5f90ee126de04c89b6952f0ddc54b4c2f85ce3272503c081140d2f2e0f68c7694830dd45204bc185aa316a5c1c1e918910c5e1c0831695ef07445e04a5385da2e0a0ccc1d1033127c60418a52930f0e244c3493d8ea631ea47ec1db185d10060ea8bca86031004180481d800615e4230847909251e8e1d1881d0f462bdc4408001110a15ec11f8999133e09a417984f490131a5c1b188fd13e21b4a3d1c81d0746235c57b88d90f460bd44cf826b166608240158027005e230446d88ab114614cc22d86290d3e15ec0be85d11126124c09080b30a1a2bd23d1c8d7103a2364001888515ee0e8c49e8c991182236c47088df111214cc22d861b0af631a445380e701960af464a888f18ba144c03081c1112e03e409a87950f2e21bc43288090f4612b40a9809f0152043c0be8892992b14a464a816c993324f446b88c111b6237c444853308b61a4c30d873f0bc615ec63488a7057a2adc33981f110b609ac41a82e7101e228c05584ac927b235c179826b166607c4104802b1182236c45188df115630a4299845b0c5215ec4498c6901660eec45384ad056224f44084b958562229a57bca3b074529e657b815a93df2e542b1481d8746182c53788d7103a00145478ca31102236446088a71146117429980b1117e0bd44cf826b043e08ec029805b00ae1674458819314f2225c27583fb11120abc0d780cf13b618fc32786810eae239245fca6f1146229c2bc865f11be188c32282b1095a202443788530cda19bc2eb871d0e5a1ce447088e511c61c5c35086f90dee10dc2ce826a903b0e8c3058211185609ac17982f509e9200651e815a8747200440e83a3117e27bc17a8c98917f235c40e83a3117a329c1c6838111b617a445f4ca790020bd440e83a319332a540024af58a1612b4653881e952b15ec4d188e7847e09a21d1c8010746239c4f7c38f11c1239e30282f504d61684388852d11c21da437143a391ae207445e8ca30bba0e8c1c68381117f1454440888f11b22304455845700ea14cc24388fd13de1ffa1d1c8010c0a0bd4135820f15c2235c40e88bd1946177428a80050e2208ec4588881111e22ac35b835708ae01d434b83a30d9d207640088bf11ce207247ec6970236142a40ec8d7117a23642878003110a0bd44d1857b1666223c46088db0a5a22ac03484530a661a7c08d850b103a21bc3ff84870bd223841c787690dc2173c13448e78e22200245fc8d70006221440082f50af20844302826b16661c441a18375071e22ac44788d9117a230446e88b111c2046c289806908a6177409c88fc9003235c54a880111be13bc4738ca909de239c179810d013e22f446c88bf117a143c440888f1182236c22b80750a66186c57a48e791ce22f446c8ca30bb23262651c57911b9326664c838f0a1e220444788c11112238422b80750a66070439f8b85090d32662bc8ca294df0b9c105826a91cf15e4179810b000a014c06e8ae1112e220444788d9117a23741a18375071e06ac08c85130bb222c453788e0917f175445f85e519320e3c4734ca1994219a2570c2610b2e09a2400c8df11ae000c44284ef152a32ac45e88d915c22002656c20905152006287888f1182236c444806908a614cc30d85e5090e2004432880b095a329604f80ab0152228c5e2889295c313bc287888f1182236c03484530a6617942438ae1194932ae00188d70af2223c46c88bd11822374442852d0a2e01a422985330bb2121c4008865101620bc65288890382158c38e873f0e7223844718a21071e2992652c2f3021a027c05c84ad193f188c451479b8f3619ca51fc357147d2a5664f8a9511ae32942bc8ca991be220446c88bd1112230446d84570a1e01c405285330c36179457a4a63895a19cc531880895eb2bd42434ca790ca202a652c8df071a2a5464f88d7194715ec44088d9117a222446088dd08ae143c03880a50a661764243880110ca202c25686170c3e188c47188a307aa0b9c10586fd0b2609aa650c85b128e121a64fc38d152a327c64cc4ef1931327e1c682f3152a2204000888509de2884587852b02d532761038c9b879a0a3a54acc9b193a237c1c688d7193e2224135826904120844451857b059208e454a4c9f85520b6c1738a94917f17bc2f188be993b0e342778c8c95c71d4c3894a958006221446c88bd1112230445388a30156114c29980cb0c462b8a1a0c341067f2a5419f4c9b91be326c2ea8003071a235c44288d9117a22244608a210a1e019422985330a562384243816d0e7e20040928865112620bc0dd856299370bcc1c684ef14420434295802502d9305e17a89a3133e1db413586870d12172c60b4c99991e001264bc4930b46099a64ac003005600b413384930ba211e2649c1af0ac11c461c682f5134609ac4cf8bbf192600145478057047e05ac2bd852b0b4216743b48681089a1b6c388866299270e3417a89a304d6267c015821102da15ec29585cf0b961da4340844f0db61bd431e483d907a163a648c17b018920e6179838d089e20e4130805300ae040c0b280c5079a04c2647c2f3163a014c1344c8d85e6) (ReplayFast.packedGroup 6 0x28843cc8113117a022c29183288f33043c08c811f111e224c04383930a4e077c0b6411391ae00142bd846711021dc4427889d047e288446088db109a223c28b807512be17942c288df0ece306c04184ed17961e642b98b9b01d20df41c4819d03ae078c45888ab112e224c09b811298371d9c46b888f1102236c22f88c1111202943bc8bab0f4a14f429f88e311263364676812f0d46306a676c17f02fa0f7c0604cd9833a0794074815a92bf117c24387ff0f06295c29e853f0952238c4498cdd00361d74451820507be2ff4455484d88be021c1c9852704ce09a40f882a9109a179446f876705ee15c4444819d014a01c44af484d8552117c55988a3016218a466e858f00e221343e988890a7e0a0461c81e911260e8407f818095670ba4175888911be029403888498c3632da3b8c00511b221243b8484f91ae236c0fe845f0af6230442788bd176e17ec239852311be0ca4670861b0bce017c0448889111e029408c8cb6909f23042f68ab30232140c27e811f111e213c44985270c4a077c471875d0ae12ace03b85ed03fa117c4608ab3111e145c24387ff1076129c52b4ab380ee17b40fe845f1182149c5e48b9b156622ac1c58cd9014a02bc444889303d20204093816c99b3337465b88a30c2e189447186a318612ace293835919b2237c2fa8767187e2db45dc857111122394458819d03be0b2c1f6889307622aca675c13502a533a635986d099cf02c40fa877299cb0e843794ce38dee1bec1ed86ac99c313a4042848e854b012402682a499bf0b0412c4cdd840618a465b4cdb87be1bea66cc61b059a2ae266bc1a701f1335627386030919334e32a871299a306740c04ccf87be060a666c2f713461d843444ccb87421bea664c45f10ca1e3c00b881a998f163c3e98280998b0c4c661c3a10df9330605d8cbf87b20a3a65ec7410da532ee24385ad08fd32e6307809b092d32de3be881e996b180c2758490996702ac3148b9c9963104c0cd4cab876e1bca424c8d70af6143428885130a1e238444788bd0bf60224194477191ae236446085331102236c3b8884901160214044889d1112223c08c8c949093235c46085331102236c22f857b1092223c08c8a57102e32bc3d0889d147608fc64788891956237c30d880d001202bc058889311462c2c174819d195209a2424c8d7118214cc44088db08be15ec424889d03fa32bc087811f0022048c44988ab17ba2e6c65888df0bce186c4254cb191b607f42bd860319560ca4444852911c230962f58c2497bb07745ee4caf83fa235c22f88c1102e32544448cab11be179c30d883c9957180c2758998992b01bc05288589093235c2bd8473118214cc44088db08be28ec4cd823f065214a44708849021e047c00b80110246224c455838704ce09a410382a9114618a43c784ad10361f442f1828111be0e8427580c10305212646085331092325446f484988be23042998a5710c2205c2758889014a20342bf862911462efc1a1838d143e2e6a3b8c8d711b22304299888111b622f4424889d0ee2017c57780871112223c052811910b11dc646b88bd11b22304299888111b6117c3b8888f023201d452b88590f421ffc05280af0162121c4448893114617941748b0b11be2a540ce8ca98686056a424c53308be01dc2f68487109e1ffc48186170c4a295c41788e3021e047c091889311560f7437d817f0e3a21223b8c8d7117a236446085331102236c22f857b047e1dc4087811f0022048c44988ab070e32a45108267040e228c314884f173a17943ca8ca711bd32a646b88bd11b22304299888111b6238429585e902da213c0ed862919522efc4514771847e235c45e88c10a66117c52b87950ee223845108393194e237c2f2861b10c9329e13482a911820bdc4cf8889173601c405281c501f51dc646b845f118214cc52b88610ffe22f42f4848710ca01c430d888911be21143b88b9b0686287a64ec1c5059603ea612c367184932663ba878e90b3117c42c4c958c36178c4324c8f8a660704052887a991b046452b8bab0f2a1e8407d8c7b849a056a5adc365059a070c5ad4c77859a097a612c97312da287a5d5c779102d29a6540815a90f704640368a57102e1e543d0877901f6056c0f8886f85520d0c135486588be205c40680131079216640b87790b122032427c457109a121c3ff8a57002e20ea426c009001a212e256881e909306742b148478eb61b8a422c1e7074521061688baa907f1d8c2274835845209723f6c46f0d6e30923c8c7ed0f212096427884c8ff71fec412458f8ff6163a40cc7fb1031203e3fd880e8f131fec3c4450b906a142a261c835098512b641a84ac8efb20d43be45bd90b216f2409c85910251de642c877890432194410481b90ca206a40ac86510291e0643287808eeb21943ba483b90de29a2405c87b10151e1643d87848b7b211c2de4825909616f2411c8490b79208642285bc8b1f21042c7481f907e163a40dc83b0b1d142e411850a9033209428548179042142a40ac81f0a15130e40c84c29027205c2614811902a130a407c81b0985202e40984c2895b203c256478f901612b23c4c8110959011e3c780468f031e24023401b8f02006a3bec77d00351dd63ba801a98e3000c638432980060ca2559c3591565275e35b89d6946704ec5194c61826a31823e1c0670f85)))) (q (q (ReplayFast.packedGroup 6 0x1174000888514f6238c6478b9b0e7a158c418882f12821de454080fb193a07c40ad82a9113a0d0c6a54c8f94f6238c08c851300da070426d80a50a6611746a9872311ca24f44588c8f113a32341a986e902b62a043c74c8f8a26136c22e8001110a0bd4045838f191e09ac34e820f1155354e08c851300da0704000888510ca158c34e8831105e22ac4a0877915020e1407d81f102b60aa41268d4b1139354629987ff12062e7452b882f0c2e1a2c2b1871d0dd2353e37b88e293b327643e34af18f4a004c5784d4d890e26a43364d4b84d601341314d498a6a1a3c52b4d018d1e0ee46804d4783ce0e0c592c763164935162ee8a570ffe218424185b70d91350e47c825c96cf1a2434187490cc50f961f28b669a8302040f3810a9a7f033c15a80f89993332440b4d3d8ef21ebc0bc4d3b948a34e629a868f10c934de11282589a6b083c135489986d20dac44c4bf58c022fd2699c8370ac134c609d83389a5f188c3364d2d80ce0dac4e14d2b86ca0b343e14d29806a0552693c11b02b5349610786a70c5e1692691c0ab0c462eca420c94110ae2102690c3930dbd30b661680fa9a3f082c4794b858a1e2e140328d189a37158c4178a811376346c2d589c29a3b082c52d49c39386056a68dc15b0a121b3268cc453197529162888a449a2f0b3412e4d158106288452ac20f14a9344e2b189051975344610589f09a1f0d4c41a4d0d8a961572522c4ff0a0a2912685c2f917e934261058a509a0b1774418882f100626ec23e85b70da133963a185110a0614242b189e7143d33761078be491b7248465d41138a1621a4367401788ce044c26288d70af6236c44088c1000a117c24e849f094234144448d0b11b2005c46f84d5117a11cc0428b8319c226644cd888f0a46175444e811911c207f40398693196d005e2bd8d0911ae236c22f88c10af6343444781e9010230e42b78573109e2384286871d11c61a4c2f480170a163374006881e99bb117c5d58cdd03fa0814451889d11560e1c5df401788be043c08f8017112620f40bf887319c9343623d88d717962e6c46d845f029a145c08c80751a1a2384298869306d215bc52b819d0f42056a686c1191796236c22f85f50ece15cc074819d03c6056c44987a51a06162c3bc4d0b89b2134c46f8d09917a341e239808519693416250849d08be131426d84d709ba236445e88df08e633543018bb70a1a1494248893311c2223c02f889d0d2604640fe8baa9a07045467b8c349a03206467fc7b302f12fc63b98bf099fb1874101881e8aeb07b43b5857484af1f1c12b4b6983b62da267dc6d319f325b412f4cf794ae1e8267ac619157133ce28c8c3499e31ac43674bd197a21bca677c6170552240266dc07302b5336603a8369167d33264018486995f21840fb883a994f097c2c48672992b0f5c1e786ae8747021c1d14c7581060e8a61ac11502b5306e15a8ab4970f06fc05182c516812cd649780f290cb295c59a484d86ce287a424c619156d0a36138828c8f331dcc3ca80f48ee31cdc369411391ae119c46d8881118215ec002845f02261a2c27d85010a121a4c2c385810d3e1a642c588e11156238c3b888d90f32223c42488bd0bf611cc426889d047e0e24045826704d2081c15488a3016212b464c87d100da0a0444483a1196a216631c86fc909b223c460888100e6326405280af0162222444988a3010a2c2c65a81e111be2d6c5cd4849911e220403a84870ffe240c3b9882f014a02bc05888891126228c58583dd033a2e1c37c47998af61e6445e85fb08e6022429484928f330e2c46d845f0af623043cc889d144208fc043826704d2081c15488a301622e7425687950fa2329c140863919851e6603b84870ffe339c3b988a3013e029405783db1112224c0ed81808ee323043ae86f70df20f741ed88930c7202bc5db878f117a1dd40388075111230fc447411391ae220446d845f11821dc408988e10f32043c08c8503023e0044091888f112622ac0ef8bdd156605fc5cd88e30742189439b877a8f33235c002857b08ce236c4408771022623843cc889d047e117c4608849117a17fc045847309262664286852509d2139c2b38565111e222446f80a500da186c2f18859196e14f429f81f1040a238c4498267115633b4191895e9093235c47088db08be230423d85150bd22124447853100ea121c3ff880314ae1e94433853d0a7e238c449884d10ca15c42b681e309e5219638e87650da60da45cd484d93461d8466c85709093235c46d88e10bd2145422f88c1109201c4006888903d2213441e886510ce14f429f88e31126213c55988ab0d5a257c38e87650da60d745cd4ab3824e0f740bf495f8dee1be41ef8638909f1d8463a484d80e2222400686170c4a18a430d88e31146237c55989a30ec213b4344484988be121c3ff878314ae14f429f84a911c6224c00d8cdd03be081445188ab07be30d23ccc8d7118217ac3cc88bd08e6212408c850309fa00444478cc90a4a186c66a88de909311cc2f581fd11ae117c4608849111e1464039884f1112021465784a91099213e0fe845f014a3254426c4a7196d21260fe85251706335444488df014a01bc42447998bd607f422f851500ee121c3ff883b0c2e129c31286290c36295c47188a311be047c3b08cdb1125044e3b888d7000a2204233884f113a) (q (ReplayFast.packedGroup 6 0x184c44e8d351146188c0fa8c989a6b235c4ec88df1102223c08c801711b2144c460845d019e22246468add033a06dc5858892991b1c7439c88e318eb18d45e64add8a66158c43288310d16203430b861f1aa9184e46f85330c16323417988e10bae1cfc40488ab070234d21ddc8d713b2237c00b8881194623644478513118214cc22e88bd1976240c417861307762e6a309c8d71102230422e8017194623644478513117a32ec4ec84ef08ca033c4448613151702bc058889311460784585461391ae14cc22e851302321ffc52b868b000222146a88b9d0ee6067430b8d5703e231d430985a493b3223c4408001110a005c067888913b2017c03a800900e622f444e860309d60bdc6288a8b020e31bc45c49d99102235c4478119002e15e446c8513118211740008885019e22244ec80850c0613ac6a7809f016229844518b9b0c620bc456e81c30d121a0c5b3871d0cc6238c69c874f11c1353e4ec888111ae223c08c88c108ba005c06788891946353c5cd8a8b05520bdc17282f1113a229c4518365044a07d467387bf04a92a2e46b888f110223640e180cf111213ac30181190a262304299845d1aba22741b28cdb0f4a1ea440689450c2e2a2c2b14d5d91ae223c00b888111b2070c3018001019e222404281190a262304299845d110a310c471873d0f46219469c88a30d3a238454d88aa988713ac2bc8a7b0c5e310c5b347a38e7a1e8a6a7c8d7002e220400080cf111227642758603010a223c08c88d90a262304299845d110a0be45308c6f113a353c0fa88a30c6202ec3448d0b11261c7447081b71aa621926a7c45d19322eac6ab8d5311c131be17c84eb173203140f08c6e973315e4318820b0d121a0c5288a9094c30be42758579020e25c402a81e10b2a29843b4852e93b3220446b888f0232005c65188d90a262304299845d019e222445e846519761ffc4818a57105e1a2c4ec80af0162224c4518631161606740f0856317361c7439e8d4e93b314cc22e851302321ffc52b868b1aa22e743b981c30c2e07c445c85a51aa61804470487b93b2097a1ddc1c30e8a158a067c8d901da21ec46b80171946220400088c1110a117429980a509b6357404480cf173607141dd850d09f613f428888e10c0e2e6446f84f505a2125424b805b0b46167c2cd8ba500de22746b4c39304cd2e9607d8bb31a461e5430f88a3122a2cf44714b9989b6029453d88e30e7a2e64037889d1a12228c3158ba497331cf400088850f32071426d80a50af203ec5d987950f3a18ac48a8773128a228c2af8d09113a07e4455838b0d4a1b7c371874f11ca1b142a58141112e2e644498d67877205e2684c393177d0eee0e284db014a14cc22e83bb11be35643a2800b1747158c4328831105a1a2c40689150c2e187c31188e311462cf637e83a107be2cf21ddc1c50002221404484db014a14cc22e86030f320eec005806f113a299c47087430ac6219469c882d0d161a5c4718915115618bc37e83a107ba2cf60bc889294cf29ec1c988e3177e1cf445187a38ac618ac59e43bb838a0eec4f7874311c11e6615c82cb058a229c44e8d0911450eee0e28a7b11c61cf44f782a905720b2c453889d046e0e4c57040cf90f6220400088d7110a005c6518d5d0112230426d80a50a6611746ad8a670f3201bc44e838d0c1629bc54787a3117e228c453819d03a207746b082af112e224c10780cf11562ad41dd8ba294cf235c00b8881194621ec6ae88c1014a14cc22e8001110a143428888e10722181c6b286e30ed213d45334d658c0e0e44044859f0d4a358e24980591abf05ac0b481dd02611e6646b888110f6356c00b8ca31aba230426d80a50a66117400088851abe237c27a8a6711c21cfc45f889d059e27bc0ce81af0376225c449813d03262f7406388ab03f21e6245fc089071a182c45f4a6791be136c1c885290c0e32346ab8a67113a2e7447185db059e214c39c86729abf235c440887b1ab6230422e8001110a005c3018d5f11c2354c40a8bab0f1e07c430b8d61113a07e40fa88ab11460bbc1e6828f017e2f760938bdc9ac30e3417a8d4a9abf180c000888501120e4429487690dc61a2c2d0859f0d4a2eac24988ab00b607e45f4889c9abb230426d80a50a66117445e84f10a1e01c465d87ff12062e743cb882f0c2e35745cd81c51ab2327407d856311be2274154871d17e53576052853308ba136c3ff8b9d1aae23846ad8d5114ae35240ce81bb0d2e238c4498ab31155356e087811f0246224c5ee88aa9aaf185c6ab88df0c3e238c350875f0ded355e30b8a7b17ea238c1778b878c56228a43dc8d7002e328c44088c111b22224447845d0a66029426d81c100da144c08c8d511a3222f45c388df1ab222e443d88e10e7e175c43285631a722024345883111c622ac40683d10c2e1bf243dc533014a136c0e0806d0a26237c6ac88b908ba04646a88d19117a000444286071aae1a2c43d4d598e8a0b444f74d5791be136c646889d059e2ecc69186170c3e228c6aac8e3191f0f5437e4c8d8c0e022c1c788bf951e22fa5c3c1190a2601b40e088c109b60294299845d0c06323c470887b0d161a5c3478d531156238c5cd862f0dfa0da41ed8b87114521ee0368001110a323444e808b10f5354e34586970d1e22ac4a588e2991f0464289806d0382230426d80a50a66) (ReplayFast.packedGroup 6 0x69452980af15b9294e46b801711020004067888903de079c44280810af22364286851111c20e443038d65158a32124adc0bb178924fe1c6860b14dd1e8e46f84d9000222140588623117e32640fa889c8e1f235c46088df09b20004442808108ba22f427788450a1e32ec44e87ff19ce228c1768c8d14a61c3c377cadd034a224a1d1c8d7110200044428017019e22240f78baf112e020465188d9118214cc22e83a3173606c44ad86ef0012003400587a3098a127c26988bd0c062a4c44e893f114618c41788b2317a21a2249fc95b057e24fc27d851111c229ec47183b7174524fe15f895b175e225c49f88e314f62384542862f114e0b945334a858bbe0d9c1128a8513fd299e5d78897010215e43448b6717c6037c44981db021524fe0d883b713b20a04345869d0d1e1f4445588e1137a0e2c294855d0dc6152c3a788e48f472204377800b0012235c00b8ca311b20e8c5cd895b00022214067888903de2ebc44b81b101022304299845d0f46228c31882f114ce180c2758a930d122c8c44e889317c614444708a7b0e9e238c47283b90a9624fc0bc4a67802e235c3d188a30c622204377800b11b20e8c5cd895b00022214067888903de2ebc44b81b1118214cc22e88bd08ca143c03b8865113a1a2c4d1820b0b491e8e44086ef0016003400488d707462e6c0008885002e033c44481ef175e225c46c88c10a6611745338a93113a0afc3d1851111c229ec47183b70c560a043c487d28f47256c0d885330ac61e8c43289bd11c61a2c3fb8a7b0c5e1bdc3a486fd11c223941d0836707e610b2533c8810dde002c00488d7002e23641d18b9b12b6000444280cf111207bc5d7889703620204460853308ba22f4232850f00ee1e8c432889d11c61a2c4d18a670c5e1694470820f18a31a5c45546ef91ae005c4408ca311b20e8c5cd895b00022214067888903de2ebc44b81b101022304299845d0dde131424f84a109a622f43018a93113a1f34451863105e21a246288b2317a3224c5f184fb0a22238453d88e307722f440bc4be392b606c463788e314f61d2447088e506ce177c359854b17c531be0d883b91a0205e447087b30e9e251468688e49647076c59147cd83ea0afc63787750f9a0a041d083b7075e238c455862f0d4e1bf2637c10f023e048c28488931156076c559817f11c60e845d1c2810de621dc3e946ef91ae005c4408ca311b20e8c5cd895b00022214067888903de2ebc44b81b101022304299845d152222f430184eb152622745d188a30c620bc43448c510e1e1bbc2868511092a238402a8a7b0e9e041c47188e50176152c449855f07722cda377c53308ba158c4328831105e20b448a86ee8e1f0004442809f015e25c40ed88928ddf1a2c406877503e207e44558cc1112605e41d086ef0e1d314608f8123112622ac10a8cc0974714cc22e80b103ea2e8c27e8511193223843158612974707d4058895b0a6611742b187a3106220bc4718779137629ec28488e10bbe2132549c4eb0c06020417b8c51020e042c0ed80c5177e082c0b1826500b61252548c50f1a25256e3a1873d0e232384309ca7b11c50e8e4408001110a005c067888903de020446088d903ce184c45e871109a6227403b83a28c270be42bc860309d6042c02a80df152632d21ddca910d050e8e46b801711020004067888903de079c6ad8ca311b22304299845d110a22f423283a30a1e32ec44e87ff14ae339c3458d5311462384318860114f6169447182150d3a22aa0f7c8d7002e220446c88c10a6611740008885019e2224447851302320eec262849f09b2134c46f88bd010a180c3098b9b12b601cc44e82f7188607bc47188a30e7a0edc4ec869d0d1e22ac4708a61841e2a8a4ecc81510e21bca4adc8d7111e220446c86131736070c08c8513118211744ec88a312b622741b28ce70f42336a4adc8d713b2228c3098b9b002e15e444088d911820eec26c88df09a622f43018001019e222404284a1098a223c299845d110a0bdc6218c5111c6041c08580c50392225c4ad859d0b36099402d8cb492b70edc39e82f70386046428986890d06256c3a7865911c2229c1b48d49055a0fbc3f8842892b7000444288e50cc6152c4f8855d03e2256a4ecc8d7111e005c44088d90c262e6c0e188c10776136446f84d3117a180c00080cf1112021425084c50232144c299845d110a18c417881ef113a0d9466d87a50f421de448a8a5703e207e434588ab1982224c0bc83a107721c3e37e88e283df0bc431886830d1215e4628820b020e042c52882650176198c02b81ef0e1e066a309c8d7002e220446c88c10776136446f84d3117a180c00080cf1112021425084c5111e0464289853308ba221417c8a6118de22740398613114603140fa81e11756042c6a9805511c232d42cd8bf48c270be4289863114a62fd444988e1036e354c1b58d028777220446b888f0232005c65188d90a262304299845d00022214067888913b2237c1dd805f00ea002403988bd113a184c5cd81c30e8a2e8a1ddc8d713b2237c440888f0232005c46c8513118214cc0008885019e22241dd8b9b03861d142b1882f1502056c1a1835b069e0d941b488ab11622274545cd1511c10eee4608881019e222454588d7002e220400080cf11120eec04289d911be223c08c8ca311b22304299845d110a))) (q (ReplayFast.packedGroup 6 0x2304052845d09ae145446d8d190ffe240c3b9879703f22f8a631cc1700de2304052845d0af2237408c8c63117a31ec5db8c6b11c2228c1b58d5c98f715e446e845d014a01bc63188bd11be137463d819d034e35b46328897114e197c470836b157e1c7439388e508261c5a63dc11900de03ec3ca87970ee62a040fc8c8d1156238429186070ed62212635c76d05de18c46174c6389ae178428b88db03de06740d38903128e225c3cb87c501ea343c0638c6b1161305e03788c1014a11742bc88dd05520b3c16088df11461db43188c2f117a135c60b888f1792356c4708d530a2a34643ff877314ae07e429f88ab17ba224a60bc2b5114e35b460b4c2f8c06139c3444c17823201bc052845d09ae145c0f78ba78ffe200c3b987a518f52e6646b88c111022224052845d000a005c2bc88dd019e2e6402f807100da22f444785250c1624fc60b838d179207ac2b78571151e228c46f88e1098a1c743b288a7056232625ccc8d71182220444480a508ba001400b857911ba033c6178b99114603045d3888f179207ac4708c63117a1494627856f0ae2237c262871d0eca326631185d714c614f44714c639ab62304052845d09ae145446d8d190ffe240c3b9879703fe2f8e07a88ab018e2f7444981a1112e04f40c94ba791ae2e6445188c11112029422e857911ba04645d388bd17aa182c60b88df09ba188c64c81f103fe35ac45582db0702229c13386450476318c45888e106ae1adc28c85d70cda216c42a84ad13762f8a64cc0a508ba1df43b98c990fa21e5429f828101f6224c1d08cd09ad707c40ff8d4b070222aa60bc60b17aa15e43b682f5176e139c6b78c170d0e15cc1ba866308721b0c38a4ba791ae2224460845d09ae2e9c0f782f505b6240c46f88a710aa188c2ec86450cd92e6646b8889118215e446e82e704162e64447838d179207ac0438d4b1a3e24c4470893f0baa237c27988a7117a137432285730a2a346438e8ad89733082c17388d71112230422e857911ba04645d388bd17aa182c1328a6f046e08ec1a1838f0702229c45888e111561adc28c86971732237c26e85d70c8a1b3c0898867094e215c3364b998c160b9c5cc4ba7829a029422e847b09ae35ac28b88db09e606745d34c2f91ae222400288c1002e15e446e8881019e0aa461788a305920abc46f88a7134608dc6b788bd1ad6223c1c68d71810e09a26b7c9a30eda2f542738a510b3a2a226b5c119014a117423d84d70a2e07bc3ff88030ee61e940f88d6a985f222400280cf002e082c6b788bd185e223c1c6808711e624c446f82bd114d35be10582a917aa182c1328237114e0af446f8b9989ce2e62617c8d71102046400b820b05522224460845d000a15e446e80cf08f6135c28b81ef10061e946b588df09e60af44538237185e056c6b6c19d034e315444b4c2f829a005c10580cf0686098c2c88a2111c214c41b1856f1156079405f8c2e9ad705343b689a31a960d0c1c7815b0a6206742b84d578ece1b8a673c4d508ba02c431181f51aca339c64c87ff1aad359626a850309fa1e3c4818ba2957f176c112864504ba269c335cabf0cd535760fa85df17e1355e27b8ba29aab215c3354d5193a22b426a7c61f0e66298a69ac3d7030131be1dc8c6e91b7236c07d4d158a823402689ca3101e134362438cc192d61b4a651c3730dbd323628c836b02b532161058d4a967b046428b8cdb0f4a2b2440184570a2e178459e825c8dbb1b842c986dc98df15040bc4c5f8c822b6a5f1c5010d9d2f46229846f0bc2120a5d1c4d51a31250e12e803b1285282e1d0886a82eb045467987a10f5224545278a0b02e92cf62dd848295bb141c2414a93950226ec4e14a8985ea2fca529c061034e032462f8152922f03243c24885870a2a22377c175122e03ca1d1c087133907be28b8cba819f005c46b88810002328c46c80cf11122304442845d0a6607bc5d788970746237c26c86ef17361d140d887a3114622fc5498009001a2e8c529889d059a176c53186170c3e238c59e84fb0a22238435086f70dfa1d1c1ef83db11ca224c45583f315b92cf62b18865105a1a2c48a8b3c9747002446088df09b2000444280810a66117445e84ef0a1e01dc2b18865113a20c4416868b05d2203448a8b230c2e187c44988e316cf330c0bc4a9388ba14cc26c87450f46228c45f81b10002221454888bd14a6227416685db1526027c2558013015e19cc449885503b6060448c83d904be0d644554a93859a06c43a284d90a66117454984fb0a22238453186170c3e238c35086f70dfa1d1c1ed83df11ca22ac44983f303f22b761ac898c95271364299845d0ac6219450a88310d16238c3bc863503f2299e37e83db1155294e305820b05d2352c1c9838711c222ac288869710c922fe087811f0246224c45581db108b0f640bf47a381620b1c3118b9d10a61c3e33985a90cdd1bbe46b80171102328c46c88c10746237c26c8001110a033c44481ef175e225c299845d1ab6079c3878009001a1e8c52988bf113a176c42288a3191a256c377484589b214cc31182c3101a2e743c4881710a61f4c345867305021c7439c83a10df2238a3d1c001110a020445e884500ee2272387c8d7002e220400080cf111207bc0f38d5b1946236446083a311be13644428baf112e14cc22e870f0f46228c646895b1126) (q (ReplayFast.packedGroup 6 0x176416382bb19b2228c45388e1041618244f8499d855213b44d1884517622fcc47087611a2a238a422c59d0c62294445182ad114d1e6646b88bd111e145c44081190552029457780b11736001446080170af22374067883911be0b1c5d188a31006082c58587a50f32224c0da815a907313b42b785730ece14c2058c0a51102033c0588ba70162017c05280cf03da0014440801705e631c445e8075111e0e34570805300ae2c7c081899d02ca159441c844f04163242058ca1d11ae033c0528bcb11be07b444088c108ba005c2bc88dd108a22742ed80b1117a13a45c18c650ade15cc44788e10a1a1c743b2811906d6238c29e8c318d1e27ca058cbcb11be15e446e85db118207b4058845d09aa339c451895b1126047c29f8b67111e2f244708d4f11c61d9463a4b6799ce228c26a845d0a2e07bc3ff8773173a295c0fc86170c3e1a2c4558c3111c5211605282f3108928760528881019e28745b38ba7913a01cc03b888f17332e0c45e4b67943a017c15480cf014a2f2c46f81ed000a220400b8c71117a01d4447838d15c2014c02b8237163e26744538565056220e410588a2943b0aa446b80cf014a2f2c46f81ed000a220400b8579108a227415b88a701be287427480850215287646081ed1796237c16188a312b6224c29f82b7114e100444b88dd0bb602c422e88bd08ea135450e888f1792281c47088b10a2a1adc1aa8d190ffe200c5ce88670cce1b4250ec11f0a2e07bc0cf8ba6908b220446080a5019e07b4058800515de31c442240b1815e02c4449895b1145211646b80a515de005c2bc88dd019e2f2c46f88bd0bb2230426a81ed1102117400288451792356c1c688e115c2145402980571a322c7c4ce87ff0aca1dcc0f88838908b235c45e88c108ba15e446e888f0232145c0f787ff10061dcc43381f10f321ec447085310ae21c743ac86d10d6623923d8c38f14391e661a1826b15c2288411d88e106ae22c2052c8d71102230422e8005002e15e446e80cf111202945cc8b9b0f32318c447884500be0034005807100de22f444e85250c161ec446f84dd130a23843a085d717c2077c449853f14c6353c30b88e3033a15e446e85d70e82312c5d2856b10b6125c524859f16cd312e37b86fb0d161a9c1d088ab02f20d7460ec7ad0fc20c4a5f0c5d70e8215c45d2885513762b0c45886b706a23542561c37b15852e9633886730c82187c5c3c8e50e96238a4c2c60b0a4a15e41c98c1d0b46168424b86e30ad62612422c8d7002e033c440800511122e645cd8c63111e23043cc857911ba2e1c44e8ba5117a02242928845033a06b46278571112e237c38e813d032605ac0718343157e229a422c5251182029442284c509ba15bc2b688df03be1d84625889311c61fdc08f8a4918dd211646080a508ba15e446e80fb0f2a1e5c3ce8941123221743fa8c4b11be176c422877303f222ac64c88e10e820d9c5f08670993314942bc88dd0c0e1a941c586e30e3a1d44338864111c9312e2928bb709ce313c470856d03be0d9c38e8761112610cc1dc88e2974b235c5c3889d002e033c440800511122e645cd8c63111e23043cc80a508ba15e446e847b09ae17842328ba5033a06b444b813d032a064c1f180c701c603d445387930f2e08945028903053216cc2404ba589ae029422e857911ba236c07d84fd09ee14543ca8b9d11c21dcc30b81f103f222ac3528ba50b4a180446f4b8791ae005c0678881000a22245cc8b9b18c6223c4608799014a11742bc88dd010e2e1c45e85250f62237c26e8c4b033a06b40dc8571112e224c38e8985027a059c470816b0326049c2eb837b018e22ac45880f50d2e1e5c4dd8ad09897235c44488c1002e033c4408005014a2e645cd879918c6223c22e8b87117a1ec446f84dd010e15e446e80fb0f2a1e5c3ce89bb10ba21143b981f1183a23843a085d70ce219cc2d886450c2e129c31188a7174a228c34586cb068624c260ec60b0a4a021c1c9826700ae016c0b5859503be15ac60e484589ba11740878503023e048c69188931156228c0ef88448f63182c292808709ce313c24b84950ada06740e981df0b46016c38e87610eaa225c449826711c6239408f834318de0fcc3d84b87911223042bc88dd08f6135c5c388df09e632640ce81ad0ade225c286813d1a32064c4818c4a9933135c46d80fb0a1a13dc28a87950ada2e74470875d0c3e238a5c3c8c109ae021c2bc88dd170e06740d68897027a064c06380f50f2e240c65d850d0a2a15c463dc76711c12e1e46084d70af2237446d80fb09ee14543ca8b9d11c229ec6848b8711c5318e4608799014a11742bc88dd023201b40df8c63117a31ec46f84dd01f61e543cb8773150207c46a9815b06ca22745ea860b1931354e26e80fb0f2a13dc28c8b9d11c2185c30f8ba50d42238a64cc343069e099c11d88b098f715e446e88c1037e318c45e8bb711c20da428c815b0f4a1e844a080fb093a295c345868f11c62536317894c98c7135c28b88da8f3311742bc88dd05520b2c16882c5113a237c45189a304161e646a5805f17aa021c1a188bd111e135c60bc517023206fc5f1cb1103dd2e6646b88c111022224052845d000a005c2bc88dd019e2e6444e8c1718c6223c5e481eb11c2177c5f188bd0a4a313c2b7857111be13143b288e30a7a353a5f1cd5b00de) (ReplayFast.packedGroup 6 0x158a6c0c10703c20312500c0dd140135fe39e836503862dca5f2c60117c935f617c8217017218c46ae4d7b8386158a515ca2b0f8d35e610c86a70b4935de132826b06fa09225f2c21917c935d60f38d73811a04325bbc37b16ed35be1218a6c9adb1c7422549eb8e5a27aa4c1c37b130535ae25084a90ac535961ba823b15c13576147828b078a09da6adc4c90c9619b26abc4a1094a121a6aac9a111090a861f182a1085a0e841434d538c6624026a8c3b90865351606f82dd020d34de16e8950830b0f740c24d138cb61c6a680c4af0905339e10480bd0061327e179820d0b893266094897499230dd44ab45c38ba2170c1324c6398d208e44dc4c538a221cfc2b14abf856e2afa625c3d707aa0312621c94710453006509855897c3219c3684bad9592215c6534ba78f6a1ff25d2c5e705862e8e0fb8926970f0de40a44b7586f2102c0a18c3696cf23ec0a94b6385e60e3c51088e7800a2bbc4734b1d8eb215c2585c57b0c0a0bd43b6844d081e104c205866304921a042ce8be8832304fc0c84ab18bb634da4eac21513a92a2e51086bb0dc12a0e2f6848694e32b940794a6780b6099a51fc0630f3a1f1c6004a29946230b250ec25d0b0a0952504ca0904b5286e0f585709413162c36749b7871a021c052499d8e6a2dba4b1c7cb050125360378c53064d0a8e12082a286db0e0410389d48663344c3e2430786660cc41b6830684ff258c13f490793462a0a45fcaef163922761d08432910326846ab484596c619c241acab101f5013e24b804f09191f3648285588f471afc36f445d8cae229a0baca1b0865044e1db8627198d033e08b836302b502c6133826905ce0872057c9070ab5029617a8a94802f033c44080a5015e2e9c46b8881015e002c004805f01622e6c05288c108ba001400b857911ba033c08984e91706182c447899d02ea06740f181d71126225c29f8a8b11be2dd453888e10e8214642eb8809147e22ac4588799841e08ec1b7826682eb2e0c447899d09d2230422e857911ba31c4585856f0ae60aa417482dd11be1434291871d1146229c47086450bae19ac0ba885b10aa127428589bb0f99044e005800900be230422e857911ba22f423a8075111e2ebc0f486c5112e2c2c47088df0e82177428a84d502262f843cc834306ba0d4445588b1028208ec5b48ae111260ba429f87a311451e663a0845d0af223740ba88a30f32224c0d1853f1a2a27cc53188e30d161a5c30b8a668f330ba456b80bb00a605f40b08ae082eb1d0422e86230f4619cc2808a28822715e446e82c705762dd445188a70b2e037c503893115ae22c41a1838711261adc455853f0d2e044a057c8d701622e6c05288811182117400280170af223740678175113a1e642748b83111e04641b28835033a078c449853f015e211446f82cd0bb629c45f888e103ea07e428c8d01114622ac68188e307b61a2c31a86fc908b230429f8bb711c214646808d0311c61a2c4a648359706223c1b284e90ade15cc28685230e3a211447087a90bbe293c36987cd8da21a3c3598b868f33235c460845d0af2237445e8799033a07a40f1888f1126046428b83650a7e02bc61a8d03167a2d9c3d0868b057e237c48a88a318de05e43188cc311c51e6646b857911ba22f42f0847511821e643e688df09aa0b3445f88e10e820d9c28a8abf1746229c4a38a070f8a20d445848bf859a02044608c3d0a4e1c745d28ac510aa22c448c834d10691f36460845d0af223742768c3f109e15bc2b988e111c6143438e853d0d1e351400888bf114618ac3e6479991ae223c08c8365143905d646b80b11736029444088c108ba001400b857911ba033c577879909d22e0c305888f023226744db819d03c6075c449812d112e14fc0578a8b11be2dd453888e10e8214642eb8d03147e05d4404868b116205bc45588b5041e0dbc5044a718a4615b438e875d11c631bc1dc8a7096eb0b1c15d88a31a22229a545c8d711822204057853f019e02945c1888f0232005c3058aef01622e6c22e800505ee2edc62188e111c6146468049b79706223c4ce84e9118215e446e8c71161615bc2b982a905d20b7446f850d0a461c7445188a7108a238431186450f4a175c6aa479991ae029457780b117362204460845d000a005c2bc88dd019e22f43cc8a8b03d22c2c46f84d50bb22dd436288e10e8214545d187ff1206200c42a88670ce219cc2d886450956188c36888a70ee6228c1a181f112611b160f48579187a149c4db860907261d44561805704ce1b142d086de96eb11740088d65117e327a585c57909da268c17b857302161d5402980df04ca198c2ce86829517235c45e88c10af2237444781190a2e267450e819d03c6056c44987a50f4214fc0578803122a2e8c637817911be238c1d0862f1841287646b88bd111e145c4608839108a237c3d28803174526761a1835b069e22ac4588369151521160ad8157035204cc5d688968f33235c45e80a515de02c45cd88811182117400280170af22374067879903d2211446f85d9058e0aec45188a7041622fc06f893115ae0d0c1c9838711262384455853f0e82145434b89f2908b0aa42bc84ed134615cc08588450eaa037c5ba479991ae22f40528aef01622e6c44088c108ba001400b857911ba033c44781190a2e1e640ce81e3112602bc4ce88df09aa))))) (q (q (q (ReplayFast.packedGroup 6 0x79470b4b65811e2d924c1c141130533761c08dca880b10146de46098c1233726a3c0991b112c760ec8b1c9587021c5614d1d85ce347265cc2f91a8d256e0f0895a927f027449f4a9789d632e2120c241152d038e0a180e293cb17a431389e49a1b17a422a86931a193aa630f853917393a2611b8e889d4f08041d78cc692d71454369896b08393a960348e0a9d4711ac1148b8096ab2d546d74ea18d5e1b6a74fc3fd0671311e35f8c469d3b0d941598a1c934f179c0fb8dff134e0962130caef04c11ee63dc86d299ef33dc0ad4e9b95de241a74cc5eb0d261b3a4dcc23d13713a5e2888b7e9527158c549882e97ef0184418882f12822a045fb80f29d2b02dc01847f1885e1fd43f88941155a30b424e86f28d9b1ca435a86cc9b0714446c14e9385520bd407b81c511713a46292856c9d1f17e434185c90b96124401782649d1b1d0c0e289bf1b07136c6c14e8b84723a2616982649d0f126400b40cf8a42033a00ac07109a2190c2ec846b0ce22b6c42d8015146225e26e7c5e509012c9e6e786e088b3021c68440cf88b217a459380ce9d0b0bd41c68ae09cc7398c3d24e838b3a1bda729c08704760dec1344bd78112394a34ac69517ad39f673e87a49d030d7c0ad4e7f8eda07ac2b94c0d8ece30324e5c2b918fe0fbc4e54e7d959225ca73dc01501e534ce28e8d329cf31de43f183129cef130c4114e758eae334a739c9890f2939c617a86869cdf2b2440985b504b539b61ac82550b5e097a422c1f906b201bc2ed88449103149c4404e4f81460b144bc477d8efa393a735c2f70d0539a60ea80eb020d399e4338803090512365078523091939962d685bb8b76096a731c803197524ee49d84328ad315a42974e6194420e4c135477d8efa1f9219bc7e9066d397e04f82a9020d397639881b10861396e32182cd0e8a19c2122c0df048939664c48e4e9c0f16ac703433f82821afc123833e9ca714a4507832886ff0dfc0a08081158a394c0b44e5783d2213a72ac579047e239c13382e90439394e0ed81309ca30bfc19b4e4f876204741894e4d9a02121a699c075098e34ca725c73102b6243c6d34e4988d617642648b929c8f279c2b04b3f8a3a179422c8b3e953f2a7c2164e4587661cf42164dbf92aa235a1e2c4051b7d0e661e2827108060e62721c3b30e7610ca720c467092527de04089f69c7f20c44a08c2c9c37386c2144e3d819638ee15c82988d1318c434443a587da1cc44c8430d874a07cc1864e39871a0b9c2244e378e52151c3864e3585b62b82719c6310b4938c617c8d409c5f0ad4716c07d04b9035606a822d0f0938ae20781949c5325ac3674e27859a2bf25fcc5db17f12fee4a0880317f538963c2879e99af032466b4b918e822e42022c0a912f500e601c80449c47378c4154cd58a4a33523fdc7fb008d388651d8e1f8136124270ec0611605386e3fa8ac9143933e65a881fb19f138661678d0e9c2f1d942b84b35966a156a70ac3e9045e0a62565cacb0da1384e2f484869c23133c15a80d300f1383e11285e104b938364a08857175123be15b88ee9a8b020c6a24e0b88de1212674c72719d1382611182b704b9381e2dc825a9c0b1d646014beb8a522faa701c1ed0ae538060e58c6c9a2f132c03e848480f701ec290848496cb0ba45b24bf98456345a3c0c7a714622fe20c5c7810315344e2bd846119a9038e20a80e30335105e36084171a2537fe2f3861d0cd937f62b885730a4a13ca5afcb5f0ce137ee1bb844c98b31db460140518826316402881949bf3138c03284849bef1d041a886d09beb28ec04582669abb08241738d5c9be7191c39386709be31cbc3238b5f15f937be05c808d020537b6299845b173937ae2bc85c10c7a1a026f4c36919792cbe2ae882f10562a043da8b2e9bcf085c6d94de58e7e142428186d313ce314a6f1c64d0a8e202a3dcc5ab0d991e063c087b89bc3056427e815092ff04d4030897e9bbf133c2a4880e965b00d45964ddd87e2193c14c4ddb837e054427e8b029bb31e1c42f86ce9baf1d146958d7a942b1ce450a4023891a008c24a4dd58a0a1b4a6e9c3cd05de113a6e8c9e70d9114ee29d80a913dd30de1e6821306650cfe19f8c369b9f1b7c3af86ae854b07040ad404980920a926e6c4d7015603ea6e5c2e7040e17124acc2e712b1372610482e7071a024c2e249b986ea26e46484c6385b6318a6e3c2e70412098a6e2c99f00422fa26e1c3751add37060d980a701ed36fe0e581949b7b072c0cb4dbb838e2dda6dcc63305d60a3a50cca19086536de34b835d143d36d60498ce69b67118404a80308dff0f4437f4a658eba29926d8c2c908a614cc691497781a215244bb4daf8d2e0d2c3694dad8a92158263fc1af18fd01e60e0807901f129fe3178a7e84a71b2412986cc9b170b7c6c54c8585d632126c1c1c50e86360a6d5c7311b4d36a629a8d969b4f151c2b04da58c12082c1c782e71a95368e1d0809f051d36861c78d4a9b3f034407c4d9d837235425ecc4bf17b1366e29f84530f1d36666b580fa9b2f151c39185589b2b151c39485609b2718c41474d9182de062a6c7c5370376314a6c2c19f1b09296e10b80b914b536362808a1e9b1708dc5704d89839e2d726c3c9bd1af50a9615282a7080609d2342c6850b221a1a37fc6a70dfd31e617c8c789b0b1e9c0aa4d838a66) (ReplayFast.packedGroup 6 0x1a47c9cce51e9d34162bc88d71736230446c88dd111e22f4299851f08a6134c6828d7a9f23182c04b881c9e5b1a5c0fc8ece954f13447964935886224d46f046b99a1e08a435c8aa69f1f2b6c27c8b7a9dd701cc1b382cb037e336c77587a4813b184404e4f8d8c22026c1334f8b8a9a0344405409d813a099a7c4c2030146187465b4f8783da0bb42274f85879a081c1954ed1836a3b427c1c4c91a193e062f583670d2614646f4896d18ed3c6e0df8f1a9eff08e41314f7d8c321ccc47a4f5b83d23d6a7bdc61912d13de61ac825e9eef219c3644f758b7228aa7b9c11f12b93dc62f689489edf18741018ab69deb3b5c0698ef49edb216c4de8a311ed7158425f8ab496f30b145bc4f69841217127acc211169e3d6279dc6051e753d9e29b8816984b07f46124a2d841a28b27b2c657188d3d8e42b88f49ec307fc7afc0a30ee53d760f38f5b811a05b27acc605165d21362ef851106ce133c0e28bef1062219c495850110993d5e08c807508ae33da7aac76905f2113a7a9c2f31ea30784227483f85f220fa7a7c51f02b62a4c3d4850115193d361e7812b06653d2e1798f369e7301fc79c4f49813e060a7a3c2f319213d163b489a10db53d0e51d8c629e830bcc04785c49b8b268c6e24f3f82b6140c4954f3d897a158279dc2f71e6d2d6e08c80730bce07f45ad4f1b80da0b4478d815a9e73131c2424f3784223aca664c0770a2a33224b0c2030592258279ac517167232ea799c50b0f893cc61aa8d0c9d1b26f45188e8d0abd3cbe03682c901462d02796c2bd01a603e2795c13302a528ae515825c97c7144c08c845700ea131c5f14f298bb20b3476e401585a20052793ca5710593b0e1d78ec29e4b1a6429a88649e373c6c3d24e638386131c7314f23921e24aa63bc07303fa31da790ccc11a013c7e0d980a114f13c5e26882bd0c96034c07c8a3716bd2c7e04d84e9163d026604c8f169e3713444a088571e362ad278ec2391e313c6e2608b5e9e33026c78bc2dd04d13c5616089ee9e271af43a786da9e231cfc28886d284f7262441d877304f60c4a513ca270f713c3e2ef851500fa132c2358f0693eb1cfc28889f49e1b07e434b8efe84f307d40398cdb14f21e94564827910793c2e28c85350e6a2a4a784c5e7059e2fc2767c5df0f4a1ea45648a4f1c0e1b3a714c4570bba38a47674f07961a1b3a782c9e712553c0e2f887a50f522b2441e8a4f04be199c3694f018c2e207a13cc27904bd3bfe35b85df1dfe25b43674eff8452177c12d4efd8a22219277dc5eb10993be60ef81809cfb07f40df8ef30bd639f24aec0a112ba3b8a77bc1bf0232133c2898bef0f4a336a77aca37156931ce2ed81190386144c6ff8c7319b53aa62f18ed4866b0ba4754430f8f4a1f8c3fa815102b610a419a84fb061d2fbe03782cb12822b2477a8c9d0b5e2fba77ac06f059625045648c9d00260952779c1190a32336a6c6c5110e8625145278d8d12553bc628784c715053b7e3a28ede9ddf026c2748a4c9a7713342888de51a75396672c87be9ddb01bc16584330fea3bae4a08ac912f2004c4b94ee98bca121a773c31310321f9a731ce6302b53b9622b8ece9dc702840dc8978822306d40884ee18c86145c264846b00fe2dea76ac5190e820b1c30e86931daa23d276fc4cd02e93b763218457099211ac03b8ada9687117c091869f16853b6e3218517099201d42358b7a9db307d442a885312321f2c12f800905013b5e32185d70ce13b565138de89a7b39743e284f9128e12024e0c73d0a6a270421940ad815a34f2769ca5d04a93b460568a789a0317a46808e129d9f11ac2ee84829d9b10cc49a81549d970b140d684289d9321a4763c537037a24b2762c5010f713b0e09181ff0d2e1f7c3dc4cd98386046422b84c70bba336270fc6170501183e3078e1e9d83009c2d24e6d83f239b275fc3dd03052b5e0ed8ad69d7b189434d883a98bf1cbc62f4e138a2a11547094ebb86c6046c5a04d0b9342342a576c07f06be11540fd85ed15da3ada693c3431a4d3ae664a844e9d6f01fc54149dd8252277275ac11b16332c640ad4eb3811e09aa758c1210d3e143c22a88649d5f29144f94ead947a1ee2435c86b0f713aae17b8ea9811e0432751c7510d7a0df43704b5b8a262d6a413c38b0665209641288269d1f1cdc6ce4997932e03c2746c4bf01f12cc61568b30965f0e3417a826a84fb0abc13e4b0b83b22c2a4c2c08b13090a8609a8b2e85370a6c15049e58d1a279272ec5e11d452cfe03a8b3e908b0b444224dd78386375a684cb4f1a1134b628c8d2c99b3148466c4ca78bce329a4e1c51913851fb62ee87ec8f8301c43e04cf986c233e272dc5111d191a560fd869497f7135c5fd49cb835a272a706c4dd1c1937962888de48f0301843c0497f834e25fa29dc1bb0a7536c626c8db092ef133c4bb4bad8bce2eb26acc1c51ab134e639a8d389a470b246914b3d80fe2cf2686c5151a19269e16189a69c2f025c74740cf80ea033a1bfc00306fd37fe2668e5a94a704d4529484189ca2102542c2b315092f460358bd098c301846304a5f8996297a566c355159937ae26c8ea89bbf0fcc72e40d58276035266bc06119ad2c1e1b08b069b970b0c6ff4dbd8b8e37aa674c5d719d101360688dde809301340244c9f8702327a558c2b7156135262888d489b13)) (q (ReplayFast.packedGroup 6 0x135428a8ba907961764229841d120621544018867093223f40f488930cd60aa416382bb1146229c05c8def1a8e225c0d1829b06860d44130823511610a6e2ec8515083a200c43387f512d633a4368829b0d1e239435888e30e961c52335c5150bb2135424c86730cd6185c30f86230b62238c45186c911da0f6c6284ba988de176411582cd14ef0d9c5c046d9893222e446f857911ba235c00189091e7a222453b871d0e761d043a2872f11c6238446c88e50d42148c7cd86070db21b8c7c8888f0d7a0d0c1e5806111622fe409c87c50f4e376a53bc49911be235c79e888909ba118445c857911ba000c23c890914ee01e427a8f9b127212444708a3b1f7e0f2a53bc4991172235c79e888905a213742bc88dd0006242453b88e10a463e6c7c8888f07960d940df80610bb62ea253bc4991172235c79e888905a21374230857911ba000c4848fbf079608447c8860b0a1a14944478f99037e1e0442d886914ed3efe2eb82d10456018c1b38bf914561f1c2d88a4f1f5213ec5654f3d893222e479e87410e8a238446c895589d2255279ec461093222e42bc88dd00063efc03c88d91f3623f426c853311c2224c28881bd0ac620c4417885713763f041e582111f22182c53b82a9058e3cdc45181611e7929de2eb870f0cd6185c2d88a770b493f062eb82cd06ce19ac2d88e969f7f024423084990af223740018479121213a46708b8312aa1244710850d111e23842ea83cb06ca08ac03382cd17f22b2c3e385b110ba19aa7dec72111a53eee09c88ae8f9b1f347054fb991520d1c4574fb78a3a2e027dac3af11413ece10b83d3017a364a607c1ab181d3ec63c088689f5f02ac4f74d579282200c6ab849a900b08ac23788049aaf355c01f80f49f5b1a4437940398902246401c4a5b85da296a7d5c9a90901286650c86729f530d9c3654fa7877221b25d4cbf9147e1f1442e8a3117511bc630f86f09f4b000c5db80791f3724e47cd4fa388c233527d0c09108c232d27cfc4ed0eaa1a127cdc5290c0e207279fc75118793cf604689ec9c6706e47194b8180d62e02789c211169e1ec2193c065064d31f626c873918f93ace1088e6093db085c4f643318662097274ac34317d1011606480448c9f193c4214e6382aa27240bc4d2f858e34ba719c0a918593896160853a9aff1d4c6014d6b859e38326a1c38f042228841798eb29a0b08443d848418bc2382a193c1c509a61d142ec884105a220c46b58326982726845fbc2171c6513862708cba97b717647054b7b836e2d62526c9a11e25265e4cb8432930f0b2c6a18b028c77033416880f88c1323e461a448f9c4a378203cc0790686123c2bc890916f6126445b88c9111a230c46688d106b60d3c1b28513038611c43e188a9115e0f2c304852d1176261c03484c70d7a23542a38da70c9a20c4417880310262a040f7803b0a0e054a304ca210432126446487c31186144c2bc88cd08c23e6c04b8a4d0c1209ac30b82a90cf6233c27a870f05d2040407f885b0c7626f40c28d7b0a6e22425bdc48f00f20d0c2bc89091182238446b88b911b22374447853306b6184c1b28513038622ac1e58d7f144208642bc88dd08c2341404b8a4d0c12158c135861710620aa433d88570e1e237a03cc48f0af211e403c890894d33cf45bd40798af2304c24c88b71192223446188cd11a2144c0e187c300f222ec0348a690a0613fc7314a69898e144c4958a91105e141c53447c38e8a1cf44678a7b11a501e624c88c91f36070c461851317ee0f2c03387c3110e033416580790f2e1e7454089451e7d1f0e23081c30a2615e424c88cd012232d446785db059a1f0c5ed4bf7893223247cd860708c2070c46185130422025c6158e95110e13d45fb8a7b12563e7629a88d29d2b3e7c23081c30a26126427588cf17b620bc5408c3502b622440878e9497b7070c28984991256369c2b08f9d0a6e23542a481330272224444a88af03922f6a7cfc4610386144c24c803500c2221c27588cf1f3a20bc5408155021e045401880b711213e760e185130af21264466892b1b4e14d4281853711aa234c0aa88910d421d1c37b86f90f4a0f7c30b885711420b1c3874f9b893213142678955110d304e2bc88c111c2235c45c88d911ba223c29981c30c26304c6bfc8bd08a6134c0348a909827184c0e188d70a2614cc2bc88dd0c0e304c1e580671a0a158c418882f128a2b2454087f917f2056461a815b11be04e4449810f023629ec45888ab11c60dcc10c86a506660f646bf88a29a0b131426d89551111304e23085130422025c61584c51826158a309c7450e7a184c46f4c13905e2a045fb8889182634a40ad4c13821e045401880b711252fde4178a8100c22fdc0ad809f1825255630380851855123e484848f0002222e00b849910fd123e2bc847912121b1c2978f951a0a3e441e5848f093225541b583671115255624c857912aa2e6c464888d119a147c03381c30bbe36343d48d2d02b624b643485031259123e363852f1f2a34147c883cb08c215e446b8f991736230446c88dd111e14cc28f85df00ce070c54984c509b6123c04288889a0b34147cc849917360da44464f9997360da44474f959f2a12645cd8f978e8623227cacb9b0e862362682cd0509323e545cd88c9038622327cac4990af225545cd88c9111a233445d84c70bba) (q (ReplayFast.packedGroup 6 0x23842eb833a8b6b018424c819d03ca076444988970a7e045405480c914e213e452945b38ae63194279433b911e22242bc88dd0f021c74399872711c6239414e889706760b2463a88a2867719b451b8cd6853b000c0ec8c5d0826039c0ca87170e2a052419d829d0899165e0f58dfc8a77126446f829b0c4615e446e878109461c7446b8003121207b42b9857109d2143445e84530bb2107440189030f4a215433682a90a76223c2988069148e0f2c16182b71146229c4ad84011126225c08a8135033e054a29dc4990af2237438e81ed0ae613a445e85d9000624242b8850d08a6107448186230a4e23f447088930e66366c47180b30b69128e14d849911be15e446e88d7000611e448485b311b2136429984a311c214ec44785130b2e222427a80610382158c41888031a3222f423086070922025c1e585db1ad5165e24c857911ba28b444784d90db2165c15489c71062215c33485d90bb622f41e580911a0928b631f86410c8a23946bf88a6938f136424c856316f606ac449889712b610045ca88a28b2f126444784d900062424387885b10a226f4502856316f606740d58893112e02dc4ad840118ba060445188a7018e0f1c1188645052a09bc45a453b8932128c47088d711be0a6c2d988d90a6613642bc88dd000624247cd88bd09de114c2ec850f083a1ffc4018903106221542b1819d0a7622240dd8893024a05fc0be83d7013e37ac471453b8db22e74339809f055235d2251c49911be235c14d85b311b213642bc88dd0006242436385d70a22128c447852f0b2e22f47c883cb17a614ec44445978a661264229806910122a44455819d036e31b4449453b8a22175c29984d90932019c1b58a93157e06ac4538401112d128e24c88d711be0a6c2d988d90a2215e446e85d70a6613640018909138e222427a84a3117a114c23780651bf22a4440181bb035e219c449889717ba2bdc4558daf1161128e24c89c7111216cc46c85110af223742eb853309b2000c23c890908c224e42488a3b0b2e0f2c03182cf0a76224c5ee81dd024a22ac018817f06c2027c1eb84a31a9e238a4e3c4990b662364288857911ba175c29984d911fa1b6444989c70cd218fc2d886410c8a2394453841108021c5c44b874d034a238c629868f1ba1271e42d8855137a26ec2b181a5112e2bdc45886b7138e1b2436888ab0d160d0c1aa8129145a0f2a2d9c4990af2237400189090b6622f422984d50bb21e04311866910b6251c20e85170a2a25fe4478bc911c1188e24c86170c3e188c47188a30eca2f323c0c63f0c8219144728e05114d1b6624c861f0c46238c2daca5b114516ce24c857911ba000c23c890908c216d444786d911c21dac291860718ca2d1c7c8888519c220740f281d9098a0f2c455888900be224c44b822b0bb60b3c1af80a9019225fc2d98a2a8db312642da888f08c215e446e80031212146436c888909ba01845e983cb0422025c7c8860b1856159c62f878105520af45998265114e22ac11a811b0d2e22c43dc81391601317e10884991112223c28c800306860d8c537826b1156228c16d8c6d0156039c4498c5d022a294c44b47818006242424c857911ba146426e8bd3079608442eb84a30f0219cc30b84a70c3e169440488e30d4e22aa3c0c5190006242442d885514621e044dd8cd703661ee444b88930d2e380445544a389461414513870e97a701842eb822b06d60b3c551cacb0b6228aa36cc4990af223742eb85b5111e11840018479121202442748e2103da0f2c2b9822b00ce0dac3ac8abf11ca229c35982e11596043416180b9114516d62bc88dd000624247cd81eb0a4a24e45c188e10ade27747c885711112175c26288ab07961d6416783610456018c472864114550a6e24c88df0af2237446b8003121222e436c88bd08a613542ec829b0e3a1cec3a087450e5e238c47088d911ca1a8437b863511460c9c447806903de1ff448187e910aa34bc31f85b10b6a191438b8713114e0f8c20d86bd112e22c409a834f06710c9e2938c3d09e615b214dc4990af2237400189090db222f423788df0bb2135446b845311720a6c03c88d90a66143c193841d1112200c47e8831112623b60de85628537126414d88e10af2237400189090db222f423788df09aa235c22988b911da223c28b806903de200c48189470f4a21543e28ba907962f4c1548a4705a22222523ca210422000c2bc808f1aee3cdc5518a47068622ac458811b17f304e40ab4bd3893215e446e85d909aa317c38788e50c2e187c3a88bd311c52ea61b28bf891db000c4848499117a11bc46f85d909aa114c29388ed111213cc16880650ada317c3a888e491db176426a84530006242424c88fd187a3cfc449875d11ca14fc47186410c3e0ee4334885b10a6251c556841d09f61bca14dc49911be15e446e86d9117a176426a88d708a622e400189090a2a10744018831053601e446c85331b06158c44481bd0cd723f4449429b8932237c2bc88dd0db222f42ec80031212135446b84530a2a107440188670f4a1b1c45c829b111e3e6429880691bd2270c674868f033a2394471874b0ae10a6e0018909093215e446e88df11721b6445e84d511ae14545d483cb04221764229841d120621543cb846f0536222416880650ce6317c255861f11ca30b4471874b033a37f214dc0031212) (ReplayFast.packedGroup 6 0x18bc3b186fb07ae0f544498e2511450cc6022829b093215e446e88d7000624243b68bcb11120cc44478061084622f424dc4530a2e07bc4018903093615c42988a7b11c614f429d88ab070a374c63688a3112602ac3158d9a8a771a7408d8816893712640f281d90b6a224c44b84ab022a294a211c499179622243b680030af211e448484e7176e344c3098c6b0ae6238428683cb114607641b580ab18c2225a198c76d093215e446e800308f224247ac81eb1f462f241e58571117a238403585e10a1a114c23784811006219c19888e30d1e25ac36483550d621acc45888e50677103438a43318af223742f0862f0dee1a2c353896b06c222aa022c29b093215e446e88d70006242445c833b11120cc4211853b008a223c03081bf093622f4229851703de1ffc3fe88031206245450288670f2e181c4708a7b11c61c9436c88e511261e0466b8897039a1c4407c478193420aa415c82c5114e228c311c63115d1181e2bc88dd0bba188a24dc8b90af22374001847912123e94689861311c214341e588990c0d011638e84990af22374001847912123e8c45e845300ca01142f085dd079623841088b4f1a12398453d8bc711460aa4471819d015618ac29e8bb2808b019424c857911ba11bc229871d09021ffc3fe8803122a2814433849b0c4623840228bc68c471c742bc88dd0e6e1cac47188e50c5e1bdc34586a711560d7436786b10b6216e438987150cb20f8c71e88a68937126428684fd0a2a15c4470819d03be29ec44988e3015231ba198c499117215e446e800308f2242426284a109b6135c46c88bd08c2180c7d28cd51a26184c24888e1111e14341e5889900be06fc11585df130e0b2c01d83308847126419d888911720a6c2bc88dd11ae000c484842300f2236429981c509362e1445e449b893222e40e285330af2237400189090c063e9449c881d11c214346c18831105e25044dd86230bbe0f2c10887811a3e09ac24d88a3055200cc7d7478186860e1c62887b88c47360c41789bb1062250449c8603103a14340e284990c4636dc4558219025236cc04f8c9d01f60f2c154838704d5188e24c857911ba000c484803300c60f2c108849b06860dec5bf86b71161126e24c8d1f04d6228c0558e928847126419d888911720a6c2bc88dd11ae000c484849b111e018431188e1134229ec7d288e3117a114c23781ef0ffe1ff448189150f2e1b6444984230b5e1ddc44b81cd0932223c3bb8897037e01843888bff0f0a0ae40998139114e065420a88b08eef018409a891688471264447845300062424030857911ba07bc3ff89150db2224c481879710061e94556851708de108c44b81cd0af22374001890908de223c0df80610e2224944bd82a90596027c1e5817d0422043c00f8ca904d51c4606380cb0326065c45384150291108e28b853d037e018409a80c919ae2c0c0a9897b0846142425586f28db314f40df81150152359a311c4990676222445c88d70536126c44781bf00062424030857911ba11e47cc85190c0e0f2c30988bd08a607bc2ee880312d61e94284815a8c27268c23084e7012e1242303c1bf00c208ac2ef89870596250a24dc4990af22374001847912123e8c45e845300ca126c4708a7b0ece2f1c471819d03a6077c44b8893019202a407987950f2e24544818c6f09fa32ea24dc003121212642bc84791f4622f403288dd08de114c2ee851508fa200c433849b0c0e01160ce81d303be225c02288928c0f1264001857908f23e8c45e88dd121211bc2ee847d12061e5c40187f500ca15c43038893024a05fc0be83a1013e02f445182c511b603d40d680c7112e064c0cb813f07c622c41a8842a8c0f000c4848065093215e446e846f037202a446d897b05520b2c06380c90796225c10889a3169e09ac0ae819289371d543b088e511c61acc34786c88677126445c829b0af2237446b800308f224247d088bd08a60cec38e853b09da126c2b9856d094206740f481e303ae1434298888f1126225c53d8069022a04d44718153139231ba29dc8b91f2a236430988e0893713b42b9856d033a07a40f181d70a1a223c449889700d207bc08a813516cd0cee24c857911ba000c484847905363e8445e846f1172235c19d84c509a6127c250849d11b214ec44788390a2e01a40ce81e303ae224c44b8115026a054c3d287a11006245424d8c6f0bba1c4229dcc3f11fa07a44708893109e15cc2ee851511c61d5434783b911ca1bcc359877710e10cee24c88d7000615e423c829b1f4222f422988b911ba242419d807911b223f404685330a1e224c0de8563152220c403588030796107410882f70bba128e73088e0867722f423788d70676223c41c851700d207bc0ce81e303ae200c44988970f4a0454675433b89da30340f488e1109e15cc2ee851511c61d5423e868f11ca200c3598f768537126446b88df0536128c38e853b11b20cec26284dd0ae607b4444453b8e3a000c48484990e7e1cb439c853311c22394471893d0d4222c437b86f90b2218d41d083d107ae228c45588930166181c4478f9b0a7622f44448065037636c2303c1210a2604e41a481b71cc514ee24c857911ba000c48483911f361b8c7a588bd0a1a0f2c2ec806b05860d1c402433b89461c7414d849911be15e446e88d700062424311853b1112165c44785b50b66)))) (q (q (ReplayFast.packedGroup 6 0x15b253bc22b118211c40f48b83187a15cc2b888bb11a2131428685e114ed2dee02288c1000624242bc88cd08e211e44618b7b05520b3415f88cf114213b47d08631017222ec5d885e100d623441b38b7f111a20e40ce8a2e96ff07a46b94b7b800624242bc8045119a08ac460847111862dec446806706ca2b2c46889551176178444c8ee1033a20e44674acb86ca177c28c8add16060974565819d11761f1c35984e9149e23542b987710e96234a5bdc22b118211c45c188bb0bc201ac58188d1187230fc26288cf16b3190c7c74b0386ce28dc12e4a9386d22a4a30ac5b90c292c062ef89c293830edc4e04add8d12097244cc06704ba1f143d3889915b912962a084a4932f0ed4053899688df06fc034846f0bc20d9456e87c50db12b7628b87a7128e2b740ad4abf836e14dc6294aa39bca3d3a517c51915461e943d48803145d2a8e28c815b1386141c7334a938e86070c7c94a718a321e943d48803149e120c2828de894a704d40d38de0948f177c55146458c8a0af47c74a378a2a1f143e38947145f293c6ea8482945b0194705892102bd285e01d804317f508661c28218930f089471743078d4e0c1a23fc2b31c1d114e28b845300ca135c23f87a5130e37824e4c1c11419271e1ee89de930f00ec0218bdf17fd250e39a86d28ee31a3c3b8491f816e078c7554917836a30d210cc2190d4a3d3247cc1b7186923763fe84829133010c6f0481d8b221bf2402c06704ba23e460747818a32346a388c461012e285a36cc22b05960972344c7c50f8e1e9c52789c28c83175c3208a9919d112963478fa688ff01944a084a508fd19e62998a5688ff25044018bff007e11fa315c73d152112962528c2c8c131d0c2888ce51d5d181e28a869706c21b3c2dc8e2c854f0b54153449b881237ea14dc3e31a61057e0d68c0a81ab06f45ac40458932000c2bc890908f2235c46e829b008a0354262849b117a11843018fa10922008c0af888900be025c286888f09b60f2c46c876d0ae61234635819d03ca2384451889306d6177c30488788937126426b842389a60cae4448bcb11b1057e23086031272124206ac0450536126446b80030af211e4484815f01aa223c19588d90a26108c3018fa11112070424d8a7b11c61c8c472893d1162052409c862b0c0e0d0c1a983cb04220bd433c460780c2378448f86068c57126404f80ab0152228c449821705de0f4c6c9460780c231840798897018e32c224dc4990656236406a888f000615e423c829b121201140af84231f4222240e080610c06118446b85130e3a238429787351f22238c1e5862f0df635e41b583d707aa22ac44988a3023602a41608b408847126444788d711b2144c299871d0af2237445e852d08a601a40f787ff100618ac47187350a7623846aa88aa8657126406a888f02be1c74022829b0af2237446b800312122f2c2118889117a018424d40d582be1c74022829b093215e446e88d7000624247ac83cb0656236429980d51112018c30388bd09e2114c2878bd10bc21ffc4a387c50c56238c39a872311c223944d08391127a22c434488ab0d5708643528a2e8d13018c2bc88dd068e322443c82a90d12228a315c62f0dee1bec34586a707ae295c45581211125181e38e84990af2237423086031f36238439a85df11c618bc37d8d7907ae0f54455889311460d8405481bb058207cc41a40d58932235c46c8533008a0a6c7ac83cb0e3a15e446e800308f2242417c8fa111fa02340f388bd1126114c237850f17a201ac3fe88030c0e29ec1c888e3089a1c8c472893d08261044458889701aa229a303c8d711b222f428788e10a56277445586970663048440b432b9eb20f2c24c857911ba000c23c8909179607ac7d18bc9111215c445e88e100ca14342298d190bc21ffc40189470f8a0cac471862f0dee1bec35383d51156228c1b088788657126429e868f102e0cac4558bdd0706224c6e980a9114618ac5ce432b821e04841b0889310f205fc1e988a282bf011424c857911ba235c001890906622364299815f111e144c19588bd08a601a468c8a91100606740e081b71112224c05b8c6d030222ac1eb853b11c50cae24c833111b2235c0af888f0a2614cc022829b000615e423c890908c2180c7d0888900c207042b1882f150226ec19586070796084417a838f0cf3025c13546078a66144c0e08563105e2a0424c85b511561a9460988a301563c522dac11b1d010cae447857911ba235c001890911c214bc7c883cb0bbe34b20afc49911ae0cc446c8533008a0a6c2bc88dd000624247ac83cb02be22f4229850f00d6178468c8a910ffe251c0ce87c5065622240dd81af1126225c5ee812515ee22ac0bf88b1068e0f4c43c88a286573d641e580031212126447e8893034a225c2008af7114e35f445888a301660aac5ce8c890c5622ac65c88e282bf011414d8f590796126446b833111b214cc2bc88dd000611e448484610c063e8449c8f9b103a222461588e10a1a018c2da88e30d1e181c36c88a3042e18c41778bf70cf21aac0b1815f079a112c144832b072f2ef41cb46d9893202ac16089ef159a06bc4588af7112d19e65fb86ab0706374a303c8d711c2238c3478f59079615e446e85df0eae19e447286b30d9221a44de85590ac6152c0ce81bb112e224c70081250d563b040be45b58932) (q (ReplayFast.packedGroup 6 0x25dc07c88950f2e2bdc48c8c87115d09460dd81af112222545ee8af7115222bc34b8acc82ef01140a788c9118614442bc88cd0bbe1b1c24d88c1000611e4484808d03ce094426181771f4222ec29584c71082277440188a910ce0d844e64177855201140a788c9118623f444885370936079c4608003121215e44668471119e190c26682c3056e2284452821714b602e46f7840111a635d45e080c7112a13bc4598549034a379c0b783ad101e043c3d98176898701140a788c9118623f444885370936079c04685110af223342ef86c70006242411588c108e211e426188cf1f4222ec29584c717022774303c3611151130e32184cd098619c425f8c0084a3011447e88910af223342ef849b029e23240018909045623042388479118601ac01988bb1f42233c261825105860adc45088a514b610044698895034a34ea261c4cd0c862b0433886b710b622bc2618af70a92225224dc045029e23244608579119a230c0018909116e01e424d88d10f863e6c45d84c700d6143c4208803120620c43cb848d112223f444380cd0596071407c449b8006053c03c8045116e23244608579119a230c4848f950bbe14441b3846f091a224447e888700c6071436c8d8d0f8d12360de8537125511be1b385110af223342ef8831105e215c4dd8dff1d2e1dc43dc88cf0d66234c34588d50c5e1d2437b414f8af2011446688c300062424237848d09361b7446888330af2233438e8607111a230448d888700c608ac238814f05520b3c15a82c1119e229445089a1176e18c445d8ae90996145c7058a5f11aa1ff43818786829f181c446888700c62304066822b08e2053c4608887019a233c2d984d1033a076407c88950eee1e4a36ec045000624244618579119a11bc246849b0e3a181c446888700c623042ef836b0a321b7415482cf0582233c4508fb318d6224445d81b30996382c47d8c348dbb22341b585df1182246c4438063019a08ac2388aa90f1a1acc09a88d5053a2252303c8c11236221c031822b08e207ac5e48597189e2f9c2b888d11176131428685df1c16181c3fe82b50f0e229435886b31716235224dc0450af22334460846f123612344438003121208ac23888c30936223444c88d10dba20ce2ed85e1119e2edc45d46dd8af2233446084710456246c44c88d10ed6018c06686dd05520b3c15a82c1119e229445089a1176e18c445d8ae90996145c7058a5f11aa1ff42a68785112a04cc0ec8e2a8dbb018c46080cd0af2233411584710dba233c0a7cbb71176132c28b8e0b17021ff43c2814f10651b762bc88cd09a228ac5ac89b3068622ec35885230db922662ef8898923718fc32186510c9a233c4528c5911a9126e0018909008a12344438063118203342378579119a08ac2388479118607ac5e488d10bbe246c467876d1f462f9c2b888bb098a143470587fd0f0a04cc30382a9056a229471588950276126c457460780c6177c70589470f8a200c43388c1019a11c411587fd0f0a20cc3038c87115222bc5ee8af71122068444a491b979223442ef88871182199432182cf09a2165c4d987590d662352246c46f000624242bc8045119a08ac460847111862f2c0f688cf0c86176c246871d0ae615c426284e90a1a22ec0358e0b0ffe1ff44818947122a1e1c42a87c512aa23445e4888d145a0b0c15b88a112362292516c71d0af223342ed88c10c8609743368d0f06be185c45788a9127a1a9446a86f71f792556358871d0e4e1adc46a833b115d12362bc8045119a11bc5e588cf0bb6230432181ed000624241158471118612344468067113223443b589550ae615c445d84c50a1a3b8442082c3056e1ffc45088a5122a246e10b8a5b01722f044ad840111a622cc44888950a820eb40b78115033e05da44cc36b0a32210c2cac6b10d661adc46a8b29115d12365e588cf0bb62304321822b08e22f245c188d1117601ac28a84c916b2210415b87fd114a1e1c35886b3171e2352237c0451182000c2bc8479119a230c48488b71132221c0318595145a22340df846f1176118456e88d11f4a123446784c51752246c31d4add808a000c48488c30af2233423788bb08c206fc1b280630bbe1d0439b85190db2233c46987c50c0618bc6bc87a70b6a22a2516c5950e3a011445b8899110e0b2c001890900c623040668579119a11c44618add11a23e6c5e388bb033a074c26585e114592b762ca80031212011445b8899110e018c4608579119a11c423c88c30bbe1d041b386d9119e1f147d189471176145468b4595808a22dc44c88870596000c48480630af2233411588c108f2230c2ca888d06ca06fc23788bb08c229dc4688fa5091a233c26286430bb628aa53bc5df15b916560228899110e0b2c001890900c623040668579119a11c4461859511a23e6c29388bb099617845ac88cf0ece15c40ce81d3145b249444a84f9145916560228899110e0b2c001890900c615e4466822b118211c423c88c30bbe0d9c581825d11761f1c2928fa3127221742ca88cf098a3b5a44cc0030af211e40228b7b0e3a226415482cd057e233c45084ed1f4218c405c856d17622dfc298489996f61c7400189090af20114466822b118211c44618a77111a0d945c288d112aa22ec2f0851711322e040ce84c50ae52e1638e80030af211e402286c70e82233c2768fa10a62) (ReplayFast.packedGroup 6 0x21543d389bb03e622ec3888f9109ea062c291888d11a206fc0308369138507ce0328f8e8317053c1e585251f2100ce02288b7029e0f2c10888c1000624242bc88cd08e211e4461808f0066233c4d18fa11e760bdc45d834304ca087c0c5888d00f201a428b84ed123e20e444881d7122e22543d280d7026a1e2a0c5c14f0796268c047821105ee099410f8f3b06860114001857908f23e8445d88c11212233423888c311fa0e4c1bd83871122234445788a90a2a1adc6d7884310d218fc32689bd11aa12347cf88c88067053c1e5808f008a22dc10888c1000624242bc88cd08e2230c01988c900f223f444881bd0a6e086446881f3046208cc45288af05ba062a10cc045118213342bc88cd0c86053c1e588c31d663e6c15488bb0ce2143c763885a83e713343218c531062215c2de8ed711e21adc15488a5031622ba019c14f0796023c02288c1000624242bc88cd08e2230c019888d02ee22ec03484c90a2e2d6475282a905760b1c40188a511421e9405c81f3042e23445108a9b1e6e349c454421786d228ba0f9c19d03522d7444a4177829e0f2c001857908c2182c7774033829e0f2c0478211008a230400189090af2233423888c303d22e0c45d84c900662d6415482bb1cc22294468818b02ee08cc4574033808a23045c188bb099207a40a783cb011e15e44668003121200cc01b817711a23cfc75988d505520b7457e88a510a228146ee41778af2011446688c10c86053c1e582110006242423888c30a2a05dc15482bb114a062c45783510d6e210a0c5c37b046a09820bbc0451186145446084c911fa22442bc88cd0c86053c1e5808f0006242423886711366216c42a86b7128e29244dd88af083a114428384ff0a0a1b4c1ae88a9025232644f68b77013e228444a83b5034605e20a7c0451182000c4848579119a11c423c88c30456053c464849b02ee23440c581f30bb6178446788bb14f63e6c7d088d3111a221c39180670382033446a893d04ba22ba0f9c18b008a05dc468849b029e232400189090af2233411588c108e2230c10b8887019a133c03181f3119e29ec469872311aa24f44578219111a070412ec13906a6123a10cc045093605dc468818b029e232410b88870006242446080cd099e07cc4678a7b11a61c8c46a893d115e018c38e8579119a11c44618f9b072222ec27886ab0a1e345c4548947068e1f1472e89870552229432c868483e71c74167873911a61a8437c86f707aa0f5c1e886171142224445481f313c5085e0c5871d008a05dc468849b029e232446080030af211e446688c31212085c4678a7b13423e8446988bb0e46131c035850f1c162354401893d0f4a22bc10c888d0a5a04e41a9888502ae046c4544219927a0be453d81e7072223f47aa844d0d5610442038d7d07c1085e0c5871d008a05dc468849b029e23244608579119a230c32184cd0e721cb446988d50d42296c37c893d0dee22841e483d707a222bc30b82c31166224445482ff0cda04841a388550fc20c320c5c04502ee234424d814f1192000c4848579119a08ac46084711186062c44380cd099e018c10b85db0bc2233c45d8a7b1f36234c446853504b9085e0018909008a062c4438063029e232446084cf019a05dc468849b0af223341158471118608644678a7b0ed2234c29a821711763e6c446825d8a260704495883110561e2c6f1813904a3235449e88ae842f018c267822b08e2143c10b8d168433000c48480450316221c031814f11922304267817711a215e4466847111860b3c5ac821911763e6c446418b800615e423c8045119a062c2ed85e104a2233a0c5c045029e2324461825d111a144c001890900ce05dc468849b0af2233411588c108e211e40c588cf14f61da47d088d3117614d42638f39042f1f343fe84bd0a8e15243c388d5112a1ac45a4418b80062424022825d111a019c24d814f119215e4466822b118211c410c82c3056e228445282170172256c2008bc11122225445981b70a92035c09a816f0315086602288c1029e23242668579119a190c461851300062424033817711a2126c11586711456216c1af8353137a22a44578219127a224446a81b71b4d0976022817711a2126c0a788c9000624242bc88cd0456230423888c303ce3e6c47e88bb1122131c2f0806b0a1e14dc70587cd0ffa12fc2a385490f0a235444a8133190105de24d8045029e232400189090af2233411584791186177c0bb871d0e7e1cd446788d30c5e1bdc37d868b0d4e0e841ea83d7115222844488361024207cc18987e3159221e412d888700d609467d088ba82ef15e402288cd0bbe053c46488c11186000c4848177111a019c1b58251110e133c0e087810a063d3a128c045000624244618579119a23040a788c9093605dc4468251117611e412e8fa1119d09461b580670a22177c23884c7108228bc401819d036e219c128889084bb01144618579119a000c484822b029e232424d8177111a019c12e836b0bbe230426682c31142296c4ad88d3112206dc785425d86d614442ef8a7704ba06740db87c71122293c128cc6d0f721a5c4544177808a053c46488c30a22126c4608003121215e4466847102ee221c06684cf04a20aa416782b50582233c45288a11f6622440dd8537125620ac6f18c0511a9094603188c1099e033428885df04a2))) (q (ReplayFast.packedGroup 6 0x281443386cf0d6216c42dc87130e2a19641f18e3b114901e602280330e6e234c3a088cf1cae2e12019c14f0796084402288c1000624242bc88cd08e2230c0198079111a062c4d182f503e622ec10b88d11a860e3c3b4888717d2132c10f822b112a2c2c11ac52d09e21b8c2cc8bf48457145c0348135034e1ddc3cf87fd02a6141c0f74217808a01e444688c303e622ec28b8033029e0f2c0c582f5134608444608003121215e446684710bba085c44384cb00f6200c4a3883110ce08ac46484f1038229fc7ce8562845715e4466891b0b2a208c368821f1d29085e0228079111a230c0f988bb0a2e000c4848069031600cc0a783cb118215e44668f3b17960d0c1ba88c9115e131c3f641f38066053c1e5818b05ea01e410880030af211e404b86131f221ec4297418b8066053c1e580030af211e402288cd119e062c2ec85d7043222ec46887111a8613d20c5c579008a233446088cf0c8601e44468033029e0f2c001890908e2230c0c58887019a0184268822b117613cc28b81f30c8a37e416488a50ffa228410b88d114420e3c6e3821f046a3eec3c242179182000c48484711176223446185171bf2200c43388310c86297c26886c70a62085c4648abf139215244488363112a380445442178ada165410b422b808a2304467818b110e13442bc88cd0c8600cc0a783cb0422000c484847108f2182c38880971f2213d4286852311a21654115884310de26ca115c21f0462099416d88a4831701144678079111a00cc0a783cb118215e446688c3000624246a1808f11a214640c588bb0a62132475288031062219c11588c909de2afc44880b703c228e2115c1ed0b2a15c410bc6c90eca1a3c469418b829e0f2c7c881770a5d01e6019814f0796084402288c1000624242bc88cd08e2230c5a7838d1eb2233c321821700f222ec264818b110e07cc15482bd1e262b8445288d1043e290406186b7115d062e02288c10066053c1e58f59119e01e445d84c9042e15e44668643071a2d3c1088003121211c446182f31a86079c13088d1043e030c35b8595115e13bc5208af701d622fa061c5150b7a1e1c43387fd063101e60a783cb1eb20e34001857908f2182c388818b1e9613d2019c14f0796084402288c1000624242bc88cd08e211e446188b7006617542d585af0186223403c8219119e184c45d80690bba23443b3822b110e03340df84cb04ba03e407982a9058a0ae404f88a1114a18c4340828b053e098c1a1837d1f76123a12ec0451182000c2bc8479018601e40a783cb006608644678613117622dc2ea88cd0b561774468822b110e132c44681bf14f6234c4618517121201a43ca8797155a2a0448181ef08a2141c27f850502b60d6c45486a517ca304c30b8cab114108ae3b380030af211e40a783cb0c26084402288c1119a242404784ed10723cec17b8687033a075c1a1837d1aee196444a88af11aa035c2a68a328433053c1e58579008a23342ec85d7117623440c4c5231f21030e2bc8045119a00cc2d785a9116e053c1e588c1000624242388b4f042e233c10c8887019a030c45d84cb00ca17744688eb305520b7c11588a501ce1e4c502880b0f0a0a6409983e30312066c44a40c38006242402288c10066086444380cd042e233c0a783cb169e15e446685af0b5216ac2ea88b7042211c423c88c308c21c443098fa51f22131446488d10a1a0714061830d04ba09c41358265026600d41bd8163130225dc1248547112a235420d8194861b011445b80330432085c46780030af211e40a783cb0c2623247d288d101863e442868461110e2d3c2ea82111182233446182a9058a09ac450816117ee339c34588911d921ee2138c8d10af20974135826506f622bc12486c3074a264446a83e3171109762628579119a0bac33d867d114216944e0868b11a61ee450586fa8433011410b88cf029e0f2c001857908f223347d08f3b11760e4c2ee88d0842f15e402288cd0bb2175c45d8f9b11a100ce02288b7029e0f2c10888c1000624242bc88cd08e211e44618033110e033410c88cf134609744468079037e018430988bb0996145c10b8ea512f623444018903013e1d9c3fa879701f20aa416282b9114222943188d9315d20a2c34083a111aa09c414f88b304c60f9c1a1842c84bb053c1e58045116e00cc10c88cf1346000c48488c1110e03341088579119a230c5a7830d1192133c1f088bb00ca143c12e8e0b11a2240c7598797055208aa1f0c0450066221c45b8219119e0c3446481c51182133c0a783cb169e268c0018909019a084446184611f4a3e44468850d01860f8415482c504d622840b08bf719ce1a2c44885370c11030e2308045110e2304267814f07962d3c4d1821106860d441ae88f304d622bc45488a105be04a469288a51b66234c04f80c3076e272c6dd889487c3071426789a31b1a2914672879d0ff234e414b843311a6027c1d08d251b723ed4454430d829e0f2c5a789a30006242402288c1019a08442bc88cd08e211e446186131176132c032825d11a23acc29383930ece0aa416f82670dc208ac452821f0d621e5c328882084bb019428a8e0b12061e5c11582a904d60d0c1bd87ed115d08ae07c80f5033a06e404f8891024a05f210cc045110e053c1e588c1000624242bc88cd08e211e446186650c860b44268867110b6) (q (ReplayFast.packedGroup 6 0x7e40918033002e1264000890904ba221c0f3808111a20cec5e588c90a220be424d8579119a3bfc457814113fa14ac30184eb1c6229fc086805511a6027c65a853508a22eaa19dc49917962324288834306d60d541b0888d115e22a45d7808103ce05041808bdd197222540b288b31122234c087816f0a6e069439a83ad084a24aa12ec033002e1264468849b0af22334037825d11921db42ca833b1e1e22ec2738c6b0ada3a442b988a10a1a22340ce81f51d9e3bca24dc68b0d2e1a3c454894b11a50cee3b6806f0bbe12641a1836b06aa0d8444688af115207ac57b8bdd17ce313c6e988951122131445d88a101a2068422b846b0582249212ec06f0066005c24c85790002242446688d10bbe1444267878d04ba223408c81c119b63d3c7858f2d0e3a234c454862f0dfd097624c825d01a2034c44a81991149097624c88cd11a21e343ef84cf0a2201bc19d88af0d861adc114825d096e126c4488bdd0f99126e050853716690f9e0e88199027a065445283e307cd097626785df0932097446a87570e2618fc32c8aa9056a229219dc4990f1a1f7c267806f0bbe2bdc44a85490dde22a40fc869706762b242dd8e6e8677144441888670936158436788d50e3a1ac419d46ef95ee22541808bdd11661bbc44847df8a2201bc0d781bb112a224457b8bdd115e1f3678688a88f1b133c037849906d60d541b0888d115e22a457b830117ba2254459889101a206bc377c16f023e028429b86ee8f171eec07880f709622cb23bbc697075e21aa388c1c51b1901f6265846b0bc201f4114834d1a7a38b2381c5110a6e06f459b848c8dbb034c70a46d980e2115c60b46b38fbe1b3a355c3430d0b1814642467b8f261e543cb8a05131226ec14c83130f720f8c1d08d6c87770bd4302857907762a22327c0df05ca042a322c06f059639b2315c5350c55188e29b85490c27069405745f38a9a202a2d8c34704b516a60698c1a8b4b048c0fc86970625126e433883109361ca42808558861f250418745998d66193a28ec62f1999141e3a189ee8a0b1acc39489e889c30bac6a5428b8e86070c28c815b05161ea42588945149e3b142ae44c380321414767447988f2236c3ff824d0ee5126e35987290d9111e622b84e088e3144439a8c3088c31d0c42643e7856a276a1f0c4cf014214dc5ec897a874b251c3e289030f2e01bc0698225056a096419ec01301e90c662ef8eea861b146408c807516223b92020c0411bb50c160e187450a3a01a423684cd0be634ac1668a68853f1cfc77e429d84562142145c28b0a021e02145c51306d21e043dc8503100109c62678b0484d7177c3a181c31b1a1ea40ad892d160109762a3864d0d6639da124c361139d08d628181528467388c6cb42318a26152409a81ab02a6140c2ad422b8a92035c40542198e7e2a8a10bc5dd1bb21e1c28288dc84230c1419e41f38a4217bc2648b0d1bd1062628c8917147a1dc20bbc1b319e5053e2eb8a270ce101e639d807880f7245c0da8d2880f306d46a8403b807603c2022c1b9132d00ce0a783cb042200cc38e807900f628846a1838f02ee01147ac82f50f62025c11a4045808a01e40a783cb00f6350c44388c102ee2324267838f144200cc38e8003121215e4466847108f2230c46784f50c861ce4396871111a6235445d86a1127a143c03285d90db622bc5ed86b10466310a0bbc04500f2053c1e5807b1a86221c1c782111182000c4848579119a11c44618bc9111a05dc45d818909962fa4585821f045622520c4c04500f201ec5e4888d118605dc45d8517000624240a783cb1a86221c03080330e3a23042bc88cd08e2233c2d98219033a07640f28895112204d408a815311f637e20bbc18900f701e4019871d029e0f2c2bc8045119a230c001890911a201ec46485110e7e1cd446788d313463d6417a862f14fe223429786f70df613147c886a707ae22ec45488910bba01a4752836311f623e203dc04511a201e4019871d029e0f2c4608003121215e4466847108f2230c48d859502ee3d645e58613111a221c45d85310a32018426585dd00f615c43fe8803033a07943c387a51122010408a815282ef01142bc88cd00f223442ca88c1123600cc38e814f07960844001890908e2233c10c87330e4e234c46a818b02ee221c2cb80cd111a0a740308895026a1fec10f82310466229445782db06ea098a0bbc07900661c740a783cb03da05dc7a58571071a14c20c5c5910b261bda03cc0330e3a053c1e580451182000c4848579119a11c446188b700f223443e18a211192062c45d81f314f6234c39288d5042e221c06684cb00ca09244468517037e097407c87930f2e240c75285af0f0a08ac09c8895115e1064608425d85520b1415c88a10c462292124ca210422000c2bc8b4f1d660e4c29382df04ce3a8c1244217944208440018579011e0bdc7cf86591aed07ce022818b117600cc45b807911a21f0c464871d118215e446688c30006242446786430e76086446986a10dee185c31a88a1058e0c9c264888d0cda01a428b885b128e382a0c5c045006622dc03c88d10f8623240c4c14f03120f2a03cc045116e00cc38e814f07962304001857908f2233446189091f2a1d0439b872b119e234c46a86130c5e1bdc45d868b0d4e177428a88a906ba01e444380cd0996019470587fd1006) (ReplayFast.packedGroup 6 0x223428982f50106359445786050af22334468852f0936095435b817b042f22ec2758a97092a168c02d826482f701d471440f19796020c17a86050066079c6b0838d1742316c105820f00a6015c27581031abe27dc062852b02f63d52026c001121202bc1e582f50c0a00cc00b84990af22334443804d1192085c446811900da03c46d2838f176e22846a588bb014607c422b84cb1e6903c60198017093200044848887042e22340368119009a23243b680af07960bd43028579119a234428c8255046606740f281d902b60c3444888950f4a22ec05080d1128231ac6178bd501e222842ce82af14a22292119c76d17ce315c2b84217800224240198017093215e4466804d1192246c3b68887015e0f2c17a8605179207ac0438d611ca623442b88c4f1d0a083c45785950a1a22ec10f88a9069611ac0388216809b00cc00b84990002242444380af07960bd4302854f0466223408c81c10a2601b40268a7b0ed236941c788d31142352c0f8820f0b42167445486e317e61a741de852d09162c646b28349115d01360368513038204640198017099e000448480af07960bd430284990af22334468849b04aa2f8c0ad88bb0f522f544a28a4f1aca36543dc88af0d86235438e86b70e261c54367863f082616b4026889484ab0d0c1b18d4b041e22a2119c033002e12640008909110e133c2a780af07960bd43028579119a021c6b0838d1ca62a3c74281f10416083c2ce88af114a087c0298057114222a41dd80d30ca20abc6af80a3024613c4286852911a2126c1a5867b156a31fc0ce810b83262252057c033002e12642bc80011212233412e83a5110e0be45e588c9046602bc44681190a2609545f188bb09d6021468586310b3632d402a8d8102150956039819d036e06ac448889512b6100406e88a1114a064c0fa8225055604cc4d78254815f08cc019801709320004484825d14f6234c1d288871796232429a8601175e0e440f388951eaa15241d08275015e22a409181f90d3a0c4c3f289bd0546142c2ad845108ae131445d8529009d0a8e0f3808105f214342878d5f117613ac58740af84ea00cc00b8499000224241d28887179623245d788950a92079c12e839114f6234c29a82f90ed218042bc88cd17ba22146e980c50a1a14a44b888bb098a115c03b85e1015d09d612e8033002e12640008909074a221c1c881e71eaa0e843b482f9089a2ebc44a82331796232453d88d30af223340d2889117ba0f1c45488b3024607e434e83130fc61f943ee8ac9137a1fa448982750d62381c5f58077117509d624c8baf112a06944488bdd11520f8c2a482a3115e24f4204827511aa22942ab8b7c854708a47284275893224f41bf88d50a1a36a2119c001121200cc00b8499074a221c5e582f904ba1da43008579046622341af8353115222bc442893d060214b42758d0b18f218c4331827501be102415142338066005c24c80011212097453d88d3074a221c5e588c90a6a1da43008579119a2ebc44a854904662f7444288910a1a14a40d288bb08ae01dc2f083c5898e02ba119c76906860be40f3844d09322ebc44a8bcb119214d446688a9068e22bc49e837f08122354331850d0a52229463c88bb01b613142358232874b09740198017093215e40008909119a0f144648bc9176e246c44688bb0232115c23585e10996145c23e87fd10060e943d288a507c222bc1a98cdb033a069c62a889487c3126449e80e311aa3e2c44a43c580de00cc00b849904ba29ec46984cf08f20f1444681190382144c0ad87a50f5225044a28e111b52229446a86591afd0f1623c8033002e1264000890904ba29ec4698535099e01bc3b486010af223341c8813d078a22a409181f90d3a0f84457822907ce225406885490986143428786e31176167c49c8d628987156c418882f128239ec40a43e78932066445280d30ca20f9a1f0c4cf093224f457b88d5112a19342a3872301a2157c4188ac91cca204a1e2c033002e000448484990af2233423c813d00de09743b4860117ba2214448850d0a5222ec23585e11a2e24141f0413d80de12640d781bb112a22440cc8af7027a2f741e288a5115e22a445980d30ca2089415a83f503f23b4a23cc033002e133c24c825d14f6234c2bc88cd068611e4446835f0382144c1a988a9115e1a9449e83011e8a235445986b10c9a151c3918da70dca1c2a23cc3430066005c24c825d14f6234c29a84cf00de1da42bc88cd08e211e44548347115e24f457b88d5112a19342a3872301a2157c418882b1282204c4898ab501e616dc38682a9058202841f188a111220f4c22544798066005c24c8471099e01bc12e87690c0215e44668bdd110a22442868529023e028445d845708f111c60d781bb112a224457b8bdd1f710eb61a388a884bb00cc00b84990af2000448488cd11a2126c12e888705f22f2c464851106760eb4446811900e611c45f18ef311761e84261860309d6352453f88d288e301cc0ce81b70356224444a895b01ba22840c981f502663b3c0ab43ad8066005c00089090932234412e888706762f2c4648511093615e44668baf112a0eb44548bdd197222444698537034a1cd478287b8875b00cc00b800112121264468825d110e0cec5e588c905f215e446685df02460eb400780771176180c2758a7f11a6109629a8470875b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0ad40af94f6234c30282f714c222a41d98083175e30fc22c83931ca6398444a88c91142362c45781f1036222941a2898b1661015600089090066005c24c807d110e013c1e5808305ee181402688b70af2233446880af00aa223408c851901e22324276851d1402234c44a87370d1e06a43dc830d10d222ec3d38c7102b6078c00780091a2a2242078c001121200cc00b849911a20154446807d110e013c1e5808305ee181402688b70af223342a78cd90a5e085a02ac033002e12640008909009a22dc03e8887009e0f2c0418605015e0bdc2bc88cd1ca622bc02a88c909da2e0c0f488bb0ae6193c23585150bba1c743aa88a511aa08bc2cc4055800224240198017093201f4443804f07960bdc302810b11521a5c02688b7010602bc2bc88cd0e8614443dc8ec310d222844de820b091a0994448805315ad013e0198017093201f4443804d116e15e446680f111a2013c446811906ca01cc02a88c909da1d9c5db856d0ae622ec286819d08ae11ac2f08b1280ab00cc00b8499009e2234039804d116e0d9408c80f111a229ec46987c30386144c29a88371255013e01980170932000448480f111a229ec469860100fa221c02688b70af223345d78081187e225446487c30362152429a8143117614a4275804f092a015412e859f00b209ac495855f09f613f4259827511520dfc0fc83b3115e0c4c1f587e10fe6391213ac38b16d21b8c36f88910e9e1ac41dc88d507e62a7c386426b905a251448a87f916e6228417881071646027c448811f18dd097600089090066005c24c8579119a013445b80f111a229ec469807d110e30fc4648baf112a06c40a188bb010218042758529092a01542a487c306860d641a688a9115e1a940a08a4d16d22354448864d07e6047c1dc86df0d621c3443e891314921fbc6378e5f085d050e22b8077098e18aa078c033002e1264000890900fa221c02688b70af223342ef836701e22234039851904d623240a18ef30f523cb452788a90ee2234c31787611875050e276888d033a06a442788390ae6225446980850e3a0374500868f03260aa45668143115d03c600089090066005c24c804d116e0d9c2bc88cd0bbe01f4443808101e223242768b8303d222ec2b9864f08d601dc38e88a5146e11fa078c001121200cc00b849900fa221c5d788950102013445b8579119a1d0c288846f03621524495848d0ac214d444884c511a6076c559864f115222940fc8a8480fb00044848033002e126402688b70af2233403e888d00da06fc07883cb04ba234413a88c9176e22ec22b84cb0db207bc1a189030d0a1e5c72788a084eb00cc00b84990002242412e88d114f6234c2bc88cd009a22dc03e888d01e20f2c0df806d02321f0c26785350a2635ec418882f12822a04727815b0d56228212ec001121200cc00b84990af2233402688b700fa223407883cb0c0a06fc03681190a320da4145830d02b6232445d87a517aa139c4a08e4f1142082c31882eb1d121a0c52c8c2e81e306fc08c849906ca0b2c77b8b3d119222ec5db88d10a320c6203ec001121200cc00b8499009a22dc2bc88cd00fa234430080f10796021c22c83931b16228445280a3058a034c12e88c90ece2edc6068527178e1b8c45d84c5033a1a9422b807111b603dc45484fd1ec21e5212ec033002e12642bc80011212233407883cb00fa23441c980871b16229432880d3009a22dc22c88a1058a028c53d88d30f86133c0e28535052e1e4c3ce8941140a25143fa8e150abe2de4457854707c6260c35e88d481e300cc00b849900fa234402688b70af2233403782cb01e223243b38bb7181a2f1c45d84c5033a074c22b846b0bc2249410ac0d1112903c60788033002e126402688b7059601bc03e88d114f6234c2bc88cd0f86133c0e2853517de3a343fa87c51b3a10cc5b9864511220e8445088a9024e0854352882681e300cc00b849900fa234453d88d3009a22dc1a18359069a22a445786a5149a23540788881119103c601980170932013445b8725059601bc26781c50a6a151c2af8831128216a47278ee301f622944508891013e18c416c8215197d01f600089090066005c24c804d116e15e4466807d0796181404380af01e2097446484e7189e3a440ce81d303be1c743b08755112a224446988d5023e02842a083b907e62b5212ec033002e12640008909009a22dc2bc88cd00fa0f2c3028087015e133c0e287430a22097415482df05d6229445080d30eee270455a88a911a6250431786a70fea227437e425d8a2200044848033002e126402688b70e8607142678579119a01f41e58605010e02bc72988af021622a476188a104163a2413288a5043e034c32882b907d2276a085c20f070e352a078c033002e12640008909009a22dc2bc88cd00fa0f2c3028087015e119445d84570a2a01c42ee8ee50ffe200c433877111a6349445481230d2e3d8436788a10d6e0bac72988ae815f0d0c1a8835d115e2954454407d893211842ef8367119201f445d84e7189e3a440ce81df0e3a1d8477688910772234a03ec3670bbe0b2c24c846b0a2a132c03e894d0f8222bc0ce81ad018e0504085404d8002242405783cb0c0a0bd40268083179603c412e8769071e1ec474d85a30b42016c3718cb50a590976019801709320004484804d1796232405783cb01e2) (ReplayFast.packedGroup 6 0x221c02883cb0066005c0e0853504d6085c69d88a511760d0c5ea827480b316844438051079600cc00b804d119e0e345a78275114a0af4069805911a236945e488a10182232403e88d30d421d7c37b86f90c2e0f441eb88a9112207fc4f1407d8146188439c870f10b6214c51887cb01ee03d40ce81bb001a224460c828080b3168402883cb071a2d3c13a88a5110e013402c807d11921d942cb407d809a168446785d7110e0af401980170a221cfc228826b117606740dd893f1122030469a4059809a168446785d700a20f2c1c68b4f04ea229415e85790cbe00cc00b88d30d1e1ccc76b826b10b621540ce89bd137601f446485950d92143428a83a31176015c02c8a3b192d01f6469868f0a2206bc6d486c9112a235435884130e35014602685a1119e00cc00b86430bb601f4057888d00a2234c350875f0dee1be430b863507420f4445088a905860d7c76c866c80a31684057888d00e6046403e8051009a233c2ed8033002e190c06188c90ed607b42b88c650a1a22ec22b8e49100603c476d8d4d0dd21bac40b40f18f4a223402688cf00660b0c15b88a1114a256c2008891025a22542a0819f102e14ec61a868b11520d0c4ea40c3911a013446785db0066005c32185130e7214d4061867110b621544de89191b2e343c12840c3911a144c0198017009a233c16182b7114222944ad8401112204b444a81b70a92157c4178a81186a16d41a188a90d4a2752057c07d00a201342d088cf0bb600cc00b86430722079c5e48baf0102232444a8549015e030c46986a10ebe062c37186f90a1a14a41eb88bb1122115c03b85370c25030e5e488c90bb61ce429a847f0ce222ec42d88550a5226f448c8ac50abe22bc0d2822911222b1c5ee83ac815f02045e481e70722013446780330af20aa416182b7114222944ad80df1a8213bc507852902da2b1409886a51906221203ec051009a16844678033002e190c468807d111a0dac03985190186234c05780f10e3a1cfc46481ed0ae215cc2748530815f013446782c3056e2284452863507aa100437d88950eca02bc46440c38a320dac2ed868f0e6627e40a7886905860adc3d388a1114a3bcc4ad84011122067c44a407d80a201342d088cf0bb600cc00b86430af2079c5d7889500fa234c061871d0e7e25544648b830ae211d445d850d08d639243fe8787045208944578a071149030e0f3804d0b42233c2ed8033002e190c09e88c90eca16545c18571117614342358edd1c92030c401824b17c104f602688cf0bb600cc00b86430a22152405788a1058619c442d8855137a26ec2ac82490a6e22a45ee8890815f144402688cf0bb618d41ea895b0dfa1bec44886a70e9a069429b88a911aa0d84282407d8bb61a3c399807d119216545c188bb0a2a2bcc724407d8e661a3c2ed85110a6a15242ac8831105e215c4dd8ed711de094c45286b10d6e09044574051809a168446785db0066005c3218887059e01f4469805111a21a843af86f70c2e19b409e80af11190146443806f119e0b3c2ed8199111a04641b5851905b22354186819d034e014444a4199919e221c16780af1dae1c7439f8597119102be03782cf10b621545188919015e22940cc889501a22ad407a819d0342027c1bbc0a311222f14450407d8b42221c037804d119e0b3c2ed8033002e190c1bb88d100fa223408c813d0cda19c437686eb0e3a1c8439c88d5119224f42d988af033a079470c88910f8a02844f0413d80de0b3c2ed864310b621544288a31123202bc70c88a5115e0f8407184bb0cfe225203ec5db0c862f24464873900fa11c409e437780de0b3c2ed868f0e663b5c5668edd10b6215445788bb1462246405788a501c622540688ab5033a069c0d7888d119214940a08377127205aa2d0c0331d0d16660e085631c1a20c2245c7390a6a0704245459383f22a7458a45918a2614d43108b171af5147610582e91a95085e22b821689bf071403e40c58416031224dc53d0c3e298a245c06d13dd11fe2ed845709be2b6403b850f197511e6510838f0dc616846a540f18c86175c07842ab83ca0aaa1e3c7410cd2216c42a89bd13760f1a237c1c319b50eee4de8a31077511961b28c7288c30b341b386430bae1d042688acf00de3dd2228c6431c92132456c43e788d62b6a1e3c369038628321ddc1c51ed50cf616685d70e822a642eb874106ce2a1c19e43a58bae1adc6fb437f84163a22145c11900da1394145433d8e820d9c5234319855e03d2186c04f15e20b3c1b58b4085b31c9c32042ab80660aac1c0812f19d90aae3b2803307ae113c17380c103010a8e2f78b92851714443c0815b0a023ab213ac2371c6909ae15e8ef484bb1a5c1b18cf6842f01c45484143871a00cc0628131041629bc1e68e390b26164453e832c81e33b5c515861510a902be16780d3067a2ac203ec2cf00de133403e867109ee3a3442d407d899a0b3c7b6867080ab0bb464d404f82320dac66d404d8066005c24c887f0066005c24c80011212013445b807d110e013c1e5860505ee015453d8a6111a622a4091869d015e22341ad80f1119213b43b38bb70ada15cc45d850d033a078c7ab8541112103c600089090066005c24c804f079601f4443860505ee015453088a9009a22dc0918a7b11a61a74057888d06b61f0c0e185130a6a24ac4178a81102a)) (q (ReplayFast.packedGroup 6 0x16b440980db114a08dc04c405d8bb2143c228401980260f2c00a85a100a222dc02688cf0066005c32185790bae1d0400c888d0a320da405788c900ba3b5c76d82d9029e215445d88d50d2e1a3c4dd8a3b1152234c368820f0e961ac44f8865f0e2501762d08051116e006444683690a32046402688cf0bae005400983cb010600cc00b857905760164452860b046e037c23a88bb00ba11ac03a813314e2055a057c5a100a222dc00c888d06d2146402688cf0e82175c00983cb002a00cc00b864303860f1c66c8d3b0c2e22ec4698a3b00b2053c76f868b1985016602688cf05760b1c4528d111141006602685a1119e014445b87410bae005401980170af200644648b8308ea22ec28a84511c920aec40188a510ce281c1d288ae8033168400a8baf112a01344678051116e1d042eb8013079600cc00b8511036215242b08831105e200c42b89bb1c923b5c6db88bb055222a451d810a802700542d08051116e01344678033002e190c2ed82cd0032234402c888d023201cc1b284651192004c38e873b11a61a8437b86f90c2e18d41d0866d1db22282009c01911a20b342ed86431e5219c445d885b10aa13a42918a49123215bc2b6825f033a078c3ae8013112231bc46940598b4201344678033002e014445b801911a200545d7889500b21c743e18c3d1191016616685db0c863ca433888bb10b62e0c4de88c900af06c42a480538abe13dc2b04019859a176c3a083671dae215448c89bb158e16e44e88fa8802b168402888b70066005c44380530796015c4688a2100b2223403681bf01e2234c350801511921d7437b86f90c2e18d41d088a10146393c4b38797003207fc48188a903de0e2445d852314c900562d0888700ae234407888d30d42014445b8059111a06fc03680530796288402688cf05a200cc00b86430f86144c00a83bb1176216c5ea866f015e185c3ce86f7128a1d1c6d388d481e3168402888b7110e016444681bf00da014c1e5805711a2288402688cf05a200cc00b86430e76005445d8bd501e2232429180af0f261e74502885d0ce219bc2d786211142082c74488a501a61b746ee80fb915e3a8c46a40af8066005c02688cf154e393c05740f1809a233c39d81bf05a200cc00b85130a6a16446bd88a11062082c7448941154e229202cc5a1110e015c46880530796014445b804d0066016438e87c31192261419340598b42221c02b88d100a60f2c02888b7009a233c1688033002e190c02c88c9130a22ec22b85d900e20f9a02cc393169e28842d088870066005c02688cf0a9e071427a8015117614a424b89d30b46299a02bc0530796168402888b7009a233c1688033002e175c3a08ed710aa26ec02b84fb0d2e0e9422888a9115e22ec107836f047637d202bc2d10e823b5c42d8057119221544dd8a310bae2b444578059111a01f628c8de880b30164561819d03a6085455a40598a1a149422888ba80af14441dd40538b42014445b804d119e0b4401980170c86176c02988d300ae2344350805911921d7437c86f70742185c31a866d1142214c0fa80a312c501660198017009a233c3e184de80af01bc321833d09f61182029c06f009a168446785db00a222dc1688033002e190c39d8f29108a19c445d88a910b628c4771889100a6234450786a500ae22341b281bf0efd015e49c81270a520e2c0b4816702da1b7c0998141112a06743588abd115d014e347846080a3168402883cb00b2020c179807d11a6014c3d886a10ebe3a0a029c053111a020c1798d65115e01344678033002e190c46885d70d6e0d5c02b88c90eca07b463885310ae1015e4468519009a233c019873f0da2219c4348857137a19a455f8617112207841eb817f0dfa1a9c097405381060bcc6b28033071a079c5d7827515c2014c02b810313ee312c0a18f5308922f744ad874d083e0c0c139839e80fb168402883cb00b2020c1798d65115e0134467807d11a228841c78da50f62298413a8ae1114207c445488a500a61884091869d077a0ac4078888d06920c4c3f187cf10ae0a04387809f0e3a1ce4083810308f2159c46440f185e6020c1c78ae100ae014c0f386c51a8205ac29484ee80fb168402883cb00b2020c1798d65115e01344678033002e190c2eb86b70d1e1ccc03e888d06ae14644fc817b10ce21a445d8857137a28ec33486211142082c4ad82651122014c55f8b1f119101f602688cf0e66020c1798d65115e0e340f38ae100a6015c08183a313ee050c2868bdd12b622a4450862116a9016602883cb009a1684467888700b22234036807d11a2369445080a30592030c46986a10ebe1bdc37c861707420f441eb88a9112207fc0d989648187233c44382c9014601b408c80c311921dac2d9819d03ca03ec44887950a820f043d540c38a26122a03ec5a1110e0164446806d023201441e5804d119e00cc28c807d11a6030c46482ab112202fc09681b30142347445082c91e5e3aec1ab88a9115e0c0410783d1060d030e2d0807d11a60164446888700a20f2c0198017009a233c39f81c104d60a2c452836305b622a412a83d10d4e207203ec5a100b2223428c804d119e175c4438051079600cc00b86430d1e1ccc03e88c90b2a1b24433880310ae392433486711176188415e8a3b17aa02be450837f114901f602685a1119e1ccc2eb8059111a) (q (ReplayFast.packedGroup 6 0x3a1c02788d116da23543b4807300a2232c0fe80170232117c267851303820344457835314f2336c05187a9114225141e680dd17fa234a068c00701c6005c7438b6d11aa151c267838516ea1afc44a8f4501a21a2c3518f9d0985013e0398051119607f40038e870232117c349836b0bd6146411788cf1e123e24781809f014222840278891079a3342117c51906d61b1c0398051119607f400380171d0e04640a6845f045e2324119819d03ca29e4197c0a1112108be28c8051119617ac1b5869300e607f408c845f099e08bc0e0817b084a0b047a7889111a6228438e83cf17d9006e003800500a2232c22f800707963a1c00b81fd110e2234037801b116e0b2c7b98891024e0cbc0ce81df038e232444a84cf0a92034407c87970f3a240c4a28ef100a622ec3a18bd711a10cbe0be817f07b2030200dc0e3000e3a1c443806f00a2232c0fe801708ce117c5ee8891023e02843bc877300361ffc19e88d10d2617ac19782170b1e233c464861903d637f43b288d2867b2f5c5e488bb1de22322197c693029e085c45d88c908e63352196c5491c8d0c66527894f1df50c360d589ea860f0dac08c83070aa6155c4f9430786d601cc08c804f19ee1ea42a88a8c85b33524416892a85571a4c2438d0d12921ffc333883a84eb07f422f81190a2e0a243ff88030ee61e9404f894919b60aa413a428b991a097c21386d28513145c5414275833a25c2135c6931e210986509805284ab0b0c7b74253800e0bcc2ff88e684a31d7c4d2424b840e0ba413042498e7a3c92120c5171dd1050e1038a72825b080c7af40bf879a0b9c1038381028607940968f8506da1aa43b2844b072e02fc1434143879a0b9c10383810892113c3b286a902860e5c31b82888477121c4a38cfc8093195c024423782320d94289846e81df046403781fd08be132c0b5851703ea200c4a487a501de336a117c36b0a3e0042114c5330e7e27ca112c8170ee21514412862c842f14447b341118c3a0b1c22f84cd0e8a19cc0888f6e842b01d459c8e4c8317028c08c806d037e1dd40c5420f8e861c0a105c5e903eb132c0388b3a8287081c0a1832e83df14dc793848c833318741588d5a83171e5c727417b836e14dc67b401180de097c3e287a7099e070441a801119b505ae28b8483095e2a0a0b3c01b0eea1e0c3cb8481097603d20a7c5151a01050e19683d9025904f61c4860d021504de1e78f508223216c2808d868217081c27040f181a60c62071c0510af503763918da6818b031424340db83ca2f9a062c8030f4a0442057c3cd1f0d01760408b0f02c9016e4ca829880b3004c01985791d0e231a028cdbf002700cc00985a110fd013626880cd00c60b3c5754019876621b200ac4dd0a66144c2cc4013806615e40098e871199004e00089090b42013401988cf002e004c26284cd0992134425784b50962232445d8887010a2e0c4468015116e00641e58a3b00a22344291856f0ada125c4e9819d03c6075c38e87510eba168c02d8891112a23544698f8d07e60ee41a1837d132604dc45740518b4200cc00b804d119e004c26488bb00320f2c51d84c5095e12c426688c909a2221c00a88b71706223404284b50c86175c3a0851906d2014463882e905ba22844528ec313ae22a43cc88ae80a3016402688cf0066005c321819d03c6075c44a8051114a351406289f080a31d042eb83ef17221fd43f987d913762a1c14c40198b42004c2628033002e12bc258804d119e133446484c9117613444438015116e2e0c44680850c86176c166807306ca00644688a0f0a4615bc2b68497033a078c0eb871d0ea2167c448889511aa164c35c8aa1115222bc3588ca280330d9403982cd0bb61d0428c8acb0b7208a411286d1115e229443480e30f4e22540d4804e802b2e0c4468085009a233c01980170c8615e40f68c650ade15cc468850d0e3a1d943ac85d70b2a234c46a865d0d1e1b24433885f0b7a244c10f870d07c60054452822513ae0f2c45782f31ac900561708bba802700cc00b804d0b42233c2bc8051116e005400983cb010600644688a2100b2017438e87c30e761cbc46488d311aa1a8437b86170b3a166c4f888a50cbe1c4c38b86b10d7a0f8c457822f015e176445d84e90a46125a057c6430cda21544288821140a12ec14c405d8b42014445b801500260f2c00c88d114420164041804d119e00cc00b864300ba232405785ab0bb222ec2748523092e274c2b7856d0b46016c0ce81d70ea23e3444a88d50686153455040af8b4201744648051116e005400983cb00322344057888d14420164041804d119e00cc00b86430ce23b6c42b88bb0fea13a4291849713a615bc2b685a300b6078c3ae8f8d1122234c1a1807880bb168402888b7002a004c1e5801911a202bc4468a2100b201344678033002e190c0e1851300ba22ec06d866f0ce2185c2d580dd11a61a8437e86f707421d1c46a85471b5620ac4a289130ff21c3421983f10686229411b8f1881bb144c0e18a2100b2020c0198017009a233c29a8591125622844a282e9153614743fc88a90686390a06dc033002e216c42b89bd0fea15846d5892b091a152446a85351122225446980dd0392065c350874707c61be41d0842e815f288402c8083009a233c01980170c862ebc3628393112a23242a487c30362014c41888570ce2) (ReplayFast.packedGroup 6 0xe2411f88cb08be2d3c5eb826704d222ec0f882070552179445080a302ce142427e823a8093038c002804f0bfa0e2400d80511216221c0038017047e232c22f813d1142030410180a3015e223408c818b025a2e6c3ca899f05ea022c02488bb114a132c07840af81c6014400d890b000a04f445080a31196080c5b688d50712001c00b845f169e26dc5eb8a95116e22ec15482df09963dcc452889101a6049c0be80f5030606740ef879d07ba2c24464894511a6140c27e8d96809f006c07180511216221c0038017000a08fc465845f11a21a4c02788b7015e233c26885e305a21d047b788a1017e223408c83690a323c6a05fc2070e82178c5a78387126237d445288bb11e226a40a740af8036038c028890b009e22dc4688887000e005c002823f1196117c4d180af111a04640df83690a32056c3d287a1100604b468088a111762f540a140af800a038c4d1801b00a2242c02788b711a2221c0038017047e232c22f8b4f070e2a545df82670552228406081f101463dcc448812702fa06740ef8b091192140c27e84cf0a0d013e02880e31196006c48588d10d26221c0038017000a08fc22f83810022233c26885e3009e223408c8f891142081c66e8317017e37d402585c1119222ec0e0873f167e3c5c1ab88a51b8622ba027c0e300a2006c00288cb08be2d3c5ee8cdd1122228408f8f88802300141c0800701c6014400d890b002e08fc465845f134626dc4cf8be90216223404581f11142046428c88bb0146082a002c05101c6232c22f80070022013c002801b12160f2c45b801700e60d9405788d101ba233c5ad85e718ee23243e2894702d622ec04285fb09d2266206ec0e300a2006c48583cb009e001445b836500e6001c00b84670232053400888cb08be341c45d85170bda05ac40187a5046e336c464819d107102be07180510036242c1e5804f000a22dc1b28073119607f4003801708ce0464008845f0d2617ac28c8f81119e341c45d816b1006251c3d288670f8a0a2a00dc0071d0d0016027801100a2038c465845f000e00141e584671d0e005c039801b11a20e1406e88cf0bce03bc46481ed18ca1dac45d80af0a2e1324450863904761a2c34c86f711a503be02880e311960f2c0038e8708be0044027800508ce005c039801b11a2037446785e7070a07f408c814d0a26133407788bb010a17ec239822f048e22bc1a98cdb0f4a2b2412d8221114a10040a38244848f233c1238b75127a1afc44a88d50ba627ac330882f14da2a04795422f80a2038c46583cb000e3a1c22f8011009e0014233801700e6006c46880dd119e179c0fe8119033a06dc0d58891112a0f3c4ad8b7503022284457809f05860d4c5f840ef800e038c00b8e8700a2232c22f8011009e00141e5846700e6006c46880dd119e1334289854f0bce11ec75b84ef100609d44188353115e2dd449e8895061a235206ec38505f21da45b68bcb026e235446488910a8e144c0db85371a0e22ec2f683c48037013c07183cb00e6014446581fd000e005c74380050232004422f869306d617ac28c801b119e3c0c6468157033a04cc06e88c901de22ec042847309d209142b988a50eca0adc67a88d281df17ac11740dd8bd61a4c22f84cd0e7e27d412a80ad9122256c450401b8a320dac34982f91796232400d817b11a622441e8894b0ec607840bf8323026d013e00880511196117c0008007009e24241e58b9b1d0e005c0fe888d175e225406e88cf0bce0b3405688d117ae22ec03b84c901de232461e871d0eba234c34c884881df13243a281b10a9203ba056c0511196001c0008e8701ba233c2f38909175e22540fe801708be0d9c05688c9170622ec03b8515045f132415540dd800e038c0008e8712122ebc44a801700a2232c22f80dd11a22f5c5b68c3f117623544648077098e153439881b101df3bc4482805281bb001c0008e8712122ebc44a801700a2232c22f86930bd60d9c05688c903d213b462785730ade22ec38e850d00ee3c82056c6930e86144477d81b10a9221a44de855d091a14d444888d303b62aca027c01100a2232c22f8001000e24241e58e87002e22345d78bdd112a224402788cf0bce02b44688bd7179222ec46480770992143c31140ad80a2232c2f3811f0706117c34980ad11922e0c45d80770a2a1324664823b0a8222844698765015d02b629b81a5099a0a7a027c00700023a1c5ee8891023e24245d7889503ce0e0c02888cb03fa005c22f8cb91796234c4648541034a006c4688bd71eaa22ec1d083cd00ee02b4450401b8bd60cec2124011800e001400d811900a2232c22f800707963a1c00b81fd00e6221c00888b7059606fc1b2818b1ee62c244508891013e0f640c0804f119e13445ad85e718ee23243e281cd1462367c44a404f800e038c74380511196005c1b280d1117639f44688b6d176e235402788c881a317b4077404f837e133c2898237121e36aa008c0071d0e221c0398051119607f400b811908be013c46880d1119e0b3c00888c90ed616cc0ce81e5065e2c22008c05101c6232c0038e8701a2233c2f382cf009e234403981fd002e144c0e0801106a622bc5ba893d112a2354396897681a3001c743804f11a20e1402888cb03fa005c08c845f0ed203444648bb71176145c2f681f501460284450889103ca374a068c0e3000e)))) (q (q (ReplayFast.packedGroup 6 0x223428b8241042a08ec3ff8947013e228441d81030c2e234c19a88b706b603146678890866b0f543af86fa865f17942648205061236fc34f845f0246014400d86ad11a20a7c28a87ff128e08ec4c4883b0206228430b88d30dfa0e841ea831306ba22da0b0c309000e36fc117869f08be048c028857b00022424332801b011617fc23981f913361434262816117ae148c44688c909ea02bc1a1838f0daa1b5c0bd88b711221d140e1895f1e4a234a0b0c0070002242402881f90a1a022c239899b0bfe0c246df822f040a1a7c22f8123002e199400d88d10bc60cbc0448525116e232427a874106ba287c0f780af10ce22440b0816317861de2197c309000e36fc00d88d10a1a081434f845f024604bc446852f06c613a42b38207110e234c78f8ced11210a9e2f284c90a1e1d14726890310aa2d7a12fc7411a19047608e895c83f317fc239808b1c8106ce39f8a991e21040e30c869b103d037e2fe823f072635c2027c309003607e40288dbf0af6048c11785e708be1a7c06f804f11a21ab41b080c304be06cc30b87bf11a62624662404f8206001c6df869f08be179c091801700a2000448481f900362f5c45d84c9054e22dc1ac804f17e206cc55c89491122027c469861d0a1e228446483df1df10a9e184839117920cfc46488af0a1e0d1c7b841038612001c6df869f08be179c091805103f2006c097888d06be097c5f881b315721efc04f88d30c2e262418983a103061bec37e88910d5a0ec43af8b9a81bf0c240038dbf0d3e117c2f38123002e0144000890903f2006c15482cf056e0b0c1668887114a22845cd80df12b62244153888d0102079c081809f0ee632dc3ff86170c320cf446986ad191d0a9e1848dbf0d3e117c2f3812300a207e400d835f040605ec46988c90eca0f540f68f870df215c436a86ac85431024153425583560a820b5c5e704a901fe03f816a84bb146412e43298e6e1292120c45504810a2603f828883130da40c44045858a011203dc11500f50c96268863a8647115477843218a2e3d5a18fc20516850c5e1b48e7c861b17ac67c42ab8a2e2bb2151c4e51ab103a626e8d228027004c07441278e6e049a135c5e304d506662f28198853f11540a7428b86c2169213ac4e51b1d096e0308a5284af144c47c42538bc63df2128c4ed123d092e2ff8f1c848f02e419a424589d6183a11bc08f193d016602c88e8845f004c46542078bc6081a105c51716220902103c619100e27e2027ce59009d05ee289817a840718641df8b4283fb1afc6b741b38bce2aea0c5c61b0bce163c12b41678a2614cc0e18cf6828f28846b44143833a027c53c41418ec62e3209ec2f50c1a3682096c60d0726098a093c3b31f5903be2bd823f010e268c1c9845901dd047e1c98119944202ba088c6911285042e0a0834081bb07e41e5408981120372078c6bf068103be10e826681bb28ec1c6857b047e02c2061c3610d2902761c9809c817f184424a40af81063952027c1f9059a3de2024c75b0c79004617886330d0500261b987a2800b038c02880071196117c002801b121608fc00b801115de01240058009001a02bc467804f16c60e242fe8b6b116e239c13388a10c720b1c16e88a5018622ec5eb89990652223427480ff0202143405f40c38c3a17940cc885510a6206c3e5868b0d320a0466188d2809f012400280510036242c071801115de23440278099911a01d445d85ff13323104194404f80a2038c465801b121602bc46785e30d2601240068011000e005c002823f08be0e1c12588a10c3a20ec429804f00a2038c465845f00920034349801b121602bc46785e30022001411f83870496228430e883b10a633f44a38007002e145426482a3033212e4452866901321c7439385c10b7e030638988d4815f0124008800700a2038c00d890b08ce001411f8e9b1a0e0e1c45d80751119012600280510036242c071801115de001c00b823f1196117c02488d116c60e242fe8b6b116e3a6c47382671142233c15482dd03e2229405788bb17ae2664194888d09d203fc080850d023202fe464832502221d14448858103dd02be325861d0bca13240cc8d4d10aa13ec40d4049800a014400d890b01c600445778007002e08fc465845f0d26012446785e3015e0d0c1c08387116e22343a085191daa1b4c4508867040e0ba44018265029e28ec45d40af80a2038c465801b1216012446785e30d2600440038017000a08fc22f824b1142080c30e8cfd1076251c429814f009f22ec12988b70e8223da024c00500a2006c48580e300222bbc003801708ce08fc465845f13460bdc74d8d07028609941a18381070e22ec45081f1063e0c8445b888d0a2a17a408c82151da2027c0c188908023001c07180510036242c00b8005047e232c443804900be01b4038888d11760e1c5eb84730bfe266419488d104d2131428685250552232427a80110cee19f445b85d301d21d0c35883bb10d22d5a024c01b01c601444858887000e005c002823f1196117c02783890bfa012446784d1015e223408c80bf116e06fc4b088a1040e37d46a588bb05a6090445289030f2e2a9a05fc01b01c601444858887009e012446780af111a0464003801709a200142fe823f1196117c18b88a10c72258406181b311a6094444840af800e038c028801b1216005c26880050bfa) (q (ReplayFast.packedGroup 6 0x60058001023a01b4184890b0036001c0288dbf01de2f5c091822f01ba0f2c46488bb08be1a7c3b38c3f17922f1c03b81031736077c08588908017000408e806d0612242c00d800700a236fc00b80ef17ae048c117821b01ba0f2c45d845f0d3e131c03b850f0bda0c8c4a487ff0552262441d827b0ee60c4c30b8da31141000608e80e300ea002c036801b1b7e048c1178b9b11a22324102845f0d3e00041e585eb00e2040c03782cb12e6042c5f887bf1122027c4c481df03020e8414540719216006c04081e9170613b4327856f117615cc452850d00ee1c74159830c80030c24003890b1b7e08bc34f845f040a006c4648123002e15e403680010bf208fc00688af0106040c04388bb0a2a17a4265807103ea121c08580a30ffe200c41d88670449021e2bc852503f1020e0f48b8309da213c2b788bb0ae6234c28685e90eaa0ecc46a86b50d65002e03a80e3023a15e4036890b00360c240038dbf0d5a005c091822f17362344102845f0d3e14443a180830206071461280871136234c2fc823f001a22bc06288d50e921bdc30b863300162282041c69f0a221d0c0f7889101022ebc0ed88950362152404388d3017622841d783130fca1f9c4de8d8d00a617542f484c5133222ea03ac0e30af20474036890b136e03741e580750036001c00b8dbf024608bc46888c908be17ac0f5876d1796313c2b88103117614340fa809f01420dda03ac0e30af20474036890b136e0f2c184801b1b7e1ab4091822f11a2117c2f5842511a61d8c37c86f70742185c18f400b83fe002a039c513054901b6184811d01be026400d8007002e36fc097822f040a117c34f806d113601cc03a88c9176e22ec28b80d10bda040c7268839100606743d285b480eb045c00d851302f6224403a819d02fe05f41d0809f1cf101d608b8b19026229e2036c309000e36fc117869f08be081400d8099023a038c5b688d5025e15e4233801701be045c4d0808b173601b44648bb71176145c03a808302c2040a041c309000e36fc00d8099023a268407180df002e15e42338b6d11aa04bc0458b9b00da23245db88bb121608fc117869f01060bdc276883904ca2ec40ce81e3043a18cc1908891019f1504469406d822e242c00d85130386151c3988d33117611cc1228933020613140368e4a8117242c11f822f08be081408b85790612006c003838f027a022c08c80a5043a22ec081805f0a2e3c7c44883d302fe050c0c140b58bf239c204cc11d1216006c00380df00a236fc233857b045e234422f869f0132226c2f580cf17360c5c081811f119202d40ce8d071071047e0398519060e2a4a067c3091b7e006c04c889b00e6234411785eb0d3e117c02886ad022e047c464842502f6234c0a0889081330c240038dbf0036234428c822f0d3e117c10280510af604bc08b80cf1192047c5cd8099020601b40b0c1bf1e3e2c6453c889102630e847a44099803636fc028857b045e033c46485f911a2146434f845f040a045c48582f7010602642768a011332225445d883903520c840f18b1914f205cc448411f9b7e006c4688519045e117c102811704662f2c0f28103112201b478f40cf800e36fc00d88d10a321a7c22f801700a2045c485854f0a5e07e445d85e900ea131c72680cf1a1a1ffc2aa8a56823b006c00088ce818b1444062410b81421df2062c1c5099e1b344f38d94816b17ac039845f040a146434b81230036097458c8a7904f20ecc1d880b50a8a1e4441440af875e0ab449d40878a6a0b62007cc1d02f10036043837b1ca6099c175821c80170ebc16280a31275000600580010036040c03888bb011215f400680010016040c03680df17ae242a005c00d018a0004005800f015e01dc1e540af9216006c02c857917ae22ea02cc57b0afa0162007c00b0612242c0068007023e038a005c00101be01cc1e580010612037c03a890b00360034005800f00be19940038a2100a236fc00b857b045e02bc45d869f071e07e44cc8b9b0a1a148c36a86d7098a23240e18745049207bc469895f11210036485801b001a000402f8665000e040c036807100de037c044857d079615ec45d8a3b03f2266429284f48207006c443400d8002003404483cb00ee179c039801b0016003c00380df1b7e1a7c00b88d111762e0c1b088c90e7e13344fa842502d6224446988a103b602ee05d83df0301037e00d888c811308bc6df404f899a0adc32581b2801b242c00d800100160034007805f061201446df86ad0af608bc34f88d10bc602645d78895011222ec28a804f17360d743a082070da6234c4338861107a262430b8cc4809f178c485823f0612001c6df80510002003402f866500360bcc0f3838d015e17142e0821d0216256c457813111220d2c027816d040613bc2b289c511a502260038dbf045e005c028890b003628ec0fc808917062664057850d1736232426283430e8209ac0d8832c81330144485801b00be0262062c5a701c502c62f3873b1ef5022e04586110161017629b8257036e3c8a027c1e705e60e3402e40018612006c0038001009e0f2c48480511b7e005c2bd822f08be08fc102816111760cbc51080c5010e0e4c06f811f028e02c41548887043a0a1414188b7023a0b4c44888a51df2192c15388c8818b0cbc2f284c9040a0c240038dbf0d3e117c091801b025e) (ReplayFast.packedGroup 6 0x4fc34586a3075a238c0af853d0de622241dc866a84d7006c00b88d7007e238412780031212237c16688c10c36179c3398855123211e445886bf10ae1fd44298aad10b626f401c88bd0bf6116c2be8927065a2e8c50e8e0903e2162c45588a3043e229c1b9841711ca09ac46c85230dc21d7447186370a7a126c37886f3013e1b941d0828d116909ae2998ddf02c20eb4447813f1811093e00b88d7007e238401c88bd11be0b342f388c10c36116c001890900c6019c444888f170623f446c889309b206f4339885b137a14ec27d8ab703e207ec12788ab143204a41c583a10772277c471403f802e235c01c88bd11be0b342f388c10c36116c00189090d260d9c3a0825f0ce600fc42a806300ce26ec444888f04d62e0c46c425f91ae127426c84dd11b222245c1888f0a3227cc08781151126078c614403f802e235c460845b11be0b3430d80c311561d041b38693007222f42f38003121219cc5d6885510ba219c48c827b04d601f423c850d11b2223c4588b83012a04a41b8888902da067451f4039802e235c46f88c10006242426a806b007223841b3825e8073005c001890900d6235c46088df09aa0b342f3861b08b6006c01f84610ce6216c42a89470071118623d88df0e3a1d1439788d911ca0c9c35d8713111e18fc28b8d4c807f11ec46f8365111e00fc38e8745064e236201fc01711ae0d644558365111e04a41a18003121201ac46088df09aa11ec16685e70c36116c29c89ad11b214341938f5b0eba222427988e30ade067439d84e308c219cc01f8faa8a87046c0ce820a8a7714dc476453988aa179428789ab083914be1da8a188a4304e426f451f8d3e0d2428ec11b19ed141e22d84d308e901262be89a1009114162f587a50f522b245278a088a0313743398e0d10b620c45188d9889cb072c1d644e18a7e02a45ce44df837e307c6ed44c38f42055a25dc4d71c2512960ef8bc689231d942b6448b8c5207dc055884a890b04ac242448781522b947194485841a0e244e3448383c62caa23fc2eb195911e6113834d143911d62878a8288e7223c4448893025230a2238c6931df511be3c287bd143911ae34687330c322abc12944678bfe26e2232c1d707591186168873b0f350c7e049831e88bf0b7c4a842418be2019c120445980ca2d2a22bc2e91549114617a89b883a7074c1d6442781960ae407c4425839e0eb21f3c8690f4e219c0328a1702b10f865108d210b9e051a1e7c4d700ca355a1e2c63f09820f142e943c796ba0eb20bdc17b134626e21e2c21f008d0f0e0e883ac806700cc46b849911890896047822485431c1c38482988487090c15043bb844638ba070c0e107590ece0f583a3871a0e8a1d6c8950932225a1d2c2df18cd0e8e049816d005617121cbc20911e50dde290806906d20ddc14f437f93f61aba1b6c4d906d90c1e30e830685af0b441b481bf0a323ec403e4105820a043416b80ea84f30ec40fd869f04f10df622a85ed0a2e01fc1bbc8fb00f50dbe2368af886db1a4c2f5873f1e22186c15b8a4286832d146e7433f85a22d7a19ec1af1b4d064620581d103210006000888a80f30d942f3861b0e760ee42a1807910da1fd42c5813086770ee4216432f8152189434683b90fe10cb62f381fb10f506ce2f581fb036625b4583432180d22be218fc39302d90c6e1dc86f2862f31f429c8aae86133af44304307840220ea177c53f02420ec477341278a7a049a16cc2d10e82290c13d42a786ba09ea152c4d508390a5e26b841c8517191c02642858bca132420e428380d60a7a13dc693197909e6090831284bb1d04166808a8493375c5d68503182909162f58caf1df505ae0b5866884830dac704423f845a07ba11dc54b00a508961048e8a84430bbc58d421d827201841ab815884370d541108a1c842b00a400e8490840b04940ee816c84070dac60741ff899e014c497827083f31d140e284cf0a92014c418882b12821ed4596832483eb11b424084f9090907be09c85170f0a1ff457c41db824a05b20d9c2270b6106c61e1839c82f700cc2bd4173806a2c620b5c4bd0ab105862898d7a82871d443894141806e0a6209ec54d0215012634180490d0d04c65648926825f0724595412380ce022a08fc115036e14dc7918154823b17a422a841c82331d0c246890f022f0da403d410b83520fcc0c7410392fa384a078c46d01b203be2638547168a037e28784c715f1037609a89231bc103461688df0818b1cb434985110bc61ad436440a5897a014a04dc09b0bfe3d1a051c72d0c922d7a041c13b01050286066806501f1026632980d91015022e2f386d319f6219c2c48f62810f26d45af408380d6089c5558dce8103191c2f94077899225aa03ac46d08aa17a449240718256060a00dc57d0af50016351894a8003006c00088a9000a230a037c7430bd60d9c4b7406d8bf20c6a025c72711a90036497829680170e2451086da800f1a64535400180020d0c184890b000e0474028857b001a002c02580df01de0f2c1ac806d067e2e6a036c00100a20474485800d00160c24003804b01be03bc1e58347003622ba025c00106b62e6c028857b121600041af83cb047e0d2408e800d00160d0c184801b014a012c07888ae801b15ec000890b0612006c003836306ba0d841a580df079617e411f89b7001a22b2005c01b11a1))) (q (ReplayFast.packedGroup 6 0x1c743aa81bf013a239201dc01711ae00e42f488bd003617ac1e580970afe175434988c108b6006429987430a22360c26d81c510ca20c44168cb3021e203427088a3013e224c10488f31d16060c1a188a707420ae472d4039802e235c34986c70036230400c8003121215f401d80390c2e18942558629093e238c4518ce30ec223646c181c51c7d00ee46b88c10006242415482cb058a0ae41e588a3114e268c104865704723a2c1318093012e0d0c44788bd08ee14640df83e719e2174a01cc01711ae1a4c00d88c100321084001890900721c743a1872b11b2239432a87130d6217043608013116200ec367886710d20f3c3d388bd09ce3a442b9888f033a087201dc50d0a2a15b427388bc8073005c46b86931182116c00c8003121200e426284a109ae136c45e88d900f222ac01d856d0ade03a43b08755033a238c47281131146084c04e403b8a1a1494447836900c206fc36988690f4e3874518803a81d307c400c801b0bee005c46b86931182000c484857d0ada008c2b787610eaa17240ce88e311ca0274451863d03ee0edc34183cb0fe20b7c1f888a6813b006400d85f7002e235c4608003121200fc4498329065e0d9c1f883cb114e025c74540798032006c00b88d7118200e426b88bd0bee136c46c849d09421314349845b1d4e202404e88a3111e20f404a852503e207ec01183cb05d6170a01cc01711ae1a4c00d88c108b600640018909049e224c03c88ab06ba25ac45e85f7013a20f40f8803903f6080443a88710796228c4de89bb05d6025c6c186d30b86236428684e7004502761ae883110ce21cc6c186d3024e236428688e30ec22ed203cc01711ae000c48488c108b6093c4498693025600fc45180ab013a05fc03c819d1452207a04ec3a107ba238c29e877a80f3006400d801711ae00fc45181f70796268c0f888c1015604ac349845b000624240c1817f003a06744a98c2d11621e543cb8351196626ec27b86d2807f04ac05e8c0680731b1c46b88c1003215f445586ad0402049c45188e30c662b9a00cc01711ae000c48488c111be116c30d801911c21a4c3a085e30072222426e82d105ae093c55b8673111e224c42d8125137a360c46c81df02fa05fc04f80bd0936228c471820107ba22aa01cc01711ae237c00c88e10bc61d0434980390796230430d845b0006242400d808f00fa01e401f85ff117a135420e896b12060d0c42a8b530b8901e600b88d711be006447085e30d2600e41e588c10c36116c0f8820d107a22ac43382a6807f005c46b801911c201f401c83cb011e237c2f187410d26230430d845b0006242400d803f00f208f44588351013a1b4a03ec5190a2214544478b9911b101c61d083b5075e224c45580b700e101e600d801711ae237c01c83cb011e00fc00c88e10bc61d0434988c10c36116c001890904ce09941a182e9114601e4447851900fa0276433880310ae0a94339825f117901e600b88d711be006447085e30d2600e41e588c10c36116c1c388fd1156224c0598ea6807f0aa415d82650472229a00cc01700720f2c46f801b1442006416882c7057622244518225114d006601f801b002e00e41e58a2100f2025c07488890032223c29480c9020200b401584930ba20272080c39300060c7c0b481cf0202255c0a54019802e235c46088df0032236426c8533007e00e41e5861b08b6144c0e18161106220b442b880d155a19cc04f858110ca043c08a811b112622ac0c1848507421bcc47140e9802e235c46088df0032236426c853300720f2c01f80790036288430d845b0006242407681c5049e13d444980c9111e144c030826b054603a4455809f11460f64038426b8d3e0d6c28e40c9812e14a405f84970ba200bc04e4019802e00e41e5803f00f2235c46088df0c36116c00189090a460064471875d0ada15c426284e91112093c44981df0192223a127c53f090d0326001890900c2235c24281cd11560eb41ad81350192137a00cc01700720f2c01f8079012e006c51088d71182237c30d845b0a7a1a64127888f04f6222426e81bf11ae14f40018909090e09ac449802b0256284445588b10692006213dc523012e13a405f84970ade1744017819d03c63e3444983431f4d09ae03081bf090e03a45d988931146027c0c183a107b221b41ad88aa849f148c00189091706222426e8487112604940ef831e80f3005c46b88c111be186c22d80031212006c2be88bd08c613542f285390ce6236442d8947054a143428b84f709f6223c5318ab701260c9c04f81f10eba0dfc1f0403f8036005c01c83cb1442235c46088df0c36116c00189090e3a1d1439788d911ca1aec38985c90cb6229c15d803f117a0c9c2f2888f00d21354230403f91ae000c48480970a46263c05f8ea306860e4c27488b1111e222409c80610196137a01cc0171182237c30d80031212006c2f382cd007222f401f88e100f2093c38e87450e5e236447285230d761c4c4c7856d0ae218fc1a184e9033a19b4444885d147d01e600b803f11c200e445e88df059a23040018909098a136426e88d91112148c5c1856d0ade223c3ae819d03c6238c03c8892849f093c00b88d7007222f400d803f11c217ec46f82cd0bce230430d8003121219cc42d885510a628c448c8aad08f222c435f826b06860d941ac888f1156025429488630dbe) (q (ReplayFast.packedGroup 6 0x2424406878f1062240c2b1811d0e62059a112cb6d11c901e60e181bd00f1084e00b8019001e222401c88a3017604b4471816111b2084c07488ab044a002c0ce81c3037a11ca112c01711ae006c0078889042603a44558509021e006401c88a3017604b4471816111b200ec460845b0afa238412283cb1346023c10689750b8a170c23183871889002e00b801b001e222401c88a300e200640018909134201243ad86a30b8e195c36d800b114e0e2c1b983cb111e22c40fb8067126d084e00b88d70036230400c800f111200e445180bb025a238c0b088d90a6601c422d8421000624240e7889311fa223c0e1812711c226845b680490eb6084c00988e50cae128439888a70ac60ab44df41278d260da452b812719ed084e00b88d70036006400788890072228c05d812d11c6058446c81cf112623f444781c3118214cc038803b08b610844d08b6d00921d6c00988e50cae1cc445382ad086624ec3fb858b0a15073e00b88d7003623042998019001e222401c80bb114601c401d845b016606f40bc87af0f5a1f3c40a858b0d260a0447082ad08ba01220b0c8d700e223042108003121213b4427876116fe06740f181d7111e224c1d6853f0166045409a8e6306d2004c4d088e0825b006400b88d7001e222401c80bb0036228c038803b1182116c2be86e70a7a1a6431e80d511b213b45bf8901111e044c38e8893022a276206ac57d0036005c46b80390dce18f434c88c10a7a003c44488a300e200ec22d80190e7a276437980e910e621d445587cf137a035426284a112222dc41e540d58ac614ec6bd819d08e502ee00d801711ae143403e821d11c223644d0850f117a13ac01185c9009100e601d801711ae003c444801b1182006417880b9017600e4455803f112614fc09688d902c2238c34c83b90e7a1bcc43a8a49137a035428684fd00fa144c63788e1111e12845b6838b011a04a402988e502da152c21240d5802e235c00c800f11120bc405c8039115605844718699003600fc44983b9118214fc01d812d11b21cf43798871137621d44de82130176116c001857d13b2043c08a888f011a03542ae8031098a118c6b9890d0bee073c74583ad0796152c238816791ca2db447041618c6623fa096c01711ae230401c88ab007e224c29f8213001e222405c801905e2116c001890909da08745bf888f022a04b403d87a114ae1a4c34c88e111c618cc5d8412d86860d941e5808f11e500e600b88d7001e222405c801905e2230422d800312121a7c01c80e9025a224c29f816711b213b45bf888f02c20876276850d00fa31ec2b64167802e235c00d88c10032116c00788890d3e00e4074812d112614fc05c82f1000624240b3888f043a01f428788e1117a26845b684eb11ca35cc0648731039e0f2c1d681fb07e6263210ec01711ae003c44480031212230422d869f01d214fc0b3888f011a0bbc52b81f10b0a07ec43083cb143e128a0b3c51302c3295c3d0807a825b02ec17888d71182000c48488fd111e044c46c85330a26059c52b8127806a1e840aa411383c620e42738091090502ee05c82f1033a02ec44988fd02fa223c00f81c3021a13b446c40bb833a02e417881b5037a223c46c84ed1ae500ee00b800f1112230400c86170c4a18a447188a305e202e447f803b033a02ec4278893037a236201dc01711ae230431488a30c4a238c25384ab0b0e162430b800f1112116c00c857d115600e4074803b07421bec37e875b0d5903a646b811b024201e6335888e80770c4c3f28a490a1605e403e889311c20f7c3ad86fa80730d0c1ac835b0796223c0498396801f235c4608019084200e447089a10076185c2c485870c4a12ac31484a711c6228c3ad80130dee1bec35183a107be22ac44981b90242003a01dc01711ae230422d8003121200ec46c853309b6071403c88a3058a02ac659809d8f2a30b203cc01711ae01e44478019003600e44708b6d11ca00ec46c8731038a230426d853308b60274455869f01d2224c05e8125030605f41d083df038e238c1d686f3169a08ea074c0a9076204843c48cfe813b23040018909007e084c449848705520b2c1e580931cc101e600b88d70032006c01c88e116da239401d88d90e62071446084db0a66116c001890900c2144c6bd826b105a22ac2708cb3112600fc451403b8036006400b88d7007223844d088c108b610840018909176e1d9c45e801300ca00ec03c82a905960b1415c83cb1146229c104865704721a0409682630c66223c1c488e30a2e22ac29e826a80f300ec26b824f1126114c252888e807706740df8bc7111d00e600d801711ae006434980390baa15fc2c285eb0bd20f2c45e803b11b201e404e819d037e313c447409d91ae228c27380970006242404e802f041a125c455850d0a4a0d741d7888f00c23ad204ec097013a117c45340af85be099204ec8d711460b1427380971182000c4848291019609cc04e82670ba208f401188b10a4a0d4444780610a41027606580ab058a139c1a1809d0e3a1cac74888e5111e195438980610d82137c09c88b0813b0d0c05783e5127622ac45a83a1076e0e7c47183150ec21be203cc019002e00e42f488bd00762364273801b0bd60f2c04b857f0baa1b1c210820905d623cc74585c304ca385c45380230b9608f431982b90a4a1a1c471888f072a) (ReplayFast.packedGroup 6 0x229c15e88c109ba2424065800b11720854447809501760eb40d781a111b2224c292812502da15c4221817e8177005c00588b9000624240c8819711620f8c209822d11ca1924043871d0e5a1c9c46c8bc711c100e600b88d7114e230422d800b1172000c00d857d02ce222407380390afe161405d8205194a074410a888f189e236429981bb035e12b444983ad0fa20494202817d02fe22d405e83a104fa228a10ac003029a069c109cc5d0759074600b88d71182002c45c80bb194a081401c857f00062424065845b03a2223c62e8061075a04d40794205898a136c5f388d881e703cc3ca8797173a2a0427b823483a302ec01c857f002e000c48480cb11ae230422d800b1172006c62788d90a66136c0e788a31b920f2c03182b50bd62ecc47080a90ed20e441108892839f02ac1578cb30f2a03da05dc0390afe160400b80031212032c46b88c108b6002c45c819d02d2224c05480bb098a13843ca80f301ee017c0318061055e0f2c44788a304120e344794169833a235c4608003121207940ee81cb11b2223c1d6853309b60184289813502d2228c01f88ab023601e20b4c0ab055e2eca0b3c00301220be427581611cd204320b0c4eb05f217dc05c8c8b042900e600b88d7118200e4449853f003617dc22d800b1172000c48480a902ce05a45f388d909b606ec0b083cb05ea025c70b8b33039e185c455880d0d3e0cc20b4c167002e235c4608039112602a429f801b0bee116c00588b90006242426284e711b206ec0b083cb05ea025c59988ab0d3e04840b481cf102e206440687b30c2e18940bc8ccb11c5073e46b850d0a260e8c4474167802e000c48480cb11ae230401c8893015214fc00d85f708b6002c45c819d0176131427388d902c20f2c17a8097166622ac34f8167024205a638e876910ca14444704167802e235c00588b9003617dc04b82f5166622ac22888b1033a230422d8003121204b40b3888f00c2147a0b3c01b0bee005c46b88c108b6002c45c809503a2049c47086931b922cbc45181f10c52212a0b0c0cb00c6088c15a80f3123a2eca093c0950bee000c1c8852917d62ee4093412d8bee235c001850d0a26144444788e1012a0e445dc8beb03a2049e0a585cd02d2036e01684928177006c2fb801711ae230422d800b117202ec46c80db11c21da4093812d0a1a144c011888f0b9a2faa096c53f0152067426d812d02c2205c1d6811503a2223a06dc01711ae230426d819d015214fc22d800b1172000c484801b0d26144406d888f03a20eb40b0871d0ec62dbc471416189b6067409688310ab6152c47286550e2e10f4343412d9282203467780f681b7018408a80f31282085a05dc19d002e235c460853f08b6002c45c800312121db45db81eb03b215b4470888f075a14343498061022a04d403cca570f42054a01cc017001622e403c88890072236427380da80f3024417c84eb016e07840864039802e235c4608533003617dc22d800b1172136c03c88e10ed2035409380bb00720f2c17a8097071e37142e285cb03e23c04340412791ae002c45c869f0d3222ac00288e281ab235c2868513111e02541c882048177006c2fb801711ae230422d800b117200e428583cb05ea025c1c78b331b8a22ac2e7811b17d6223a03cc01711ae230426d8533003617dc22d800b11721a4c288803907960bd404b8451166622c4455834b00de21a4430850b1966046c038c8a31b92223a037c6cd0da61b3c472871d00771ac46694039802e000c48480cb11ae230422d806304460ad401c87c504b207dc0fd88a3007e22aa01cca310a1603d407c810f013e06740be401987023d0a007c69f060d002e00c801711ae006c460845b001e222401d8039114601c400582a905ee0f2c0fb80bb11b214cc03c806f111e23f444980b305021f443e78a49095a1fd40bc84d3125213f407488bd11c2035445585f70a520e2c47186a3108d01be00b801b001e222405d88d900f2000c484801900160b9445382f70796088c01c88a303ee0aa4038836500ce01bc70d88e107e2089205dc0170006242446b800f1112006400582e5114e230417b83cb044600e445181f7055201c401d845b043a02ec447836500ce3a743e287bf0f4e1f2c03d8281112612a40f18c29109e043c47186990a1502ee00b88d70032003c444821d09da230400582f7079600e4451807111fa07a461f8b831126213c2b988e1117a14fc471871d06ce2792005c017001e222409680b71126002c0de81b511b20584447400b802e235c460800f111204b405b88930a7e027c00c80390176228c038845b0842000c484800b11b20584447811502f2049c3d688e1150226843b3801300f5058600c801711ae003c44484ed0036230409680b7112614fc00e8027007202ec451807103d230fc5c1884f0ae6238445e88e30e3a27941a183670b8a0f2a005c01711ae003c444812d016e224c00e8027003200e405d88a30076006c460845b01aa238c0b081cf0a1203a408a88ab111e002c470824507960e1c2e24161825a027c00c800f111200e405d84c509d6059c45e412d8032005c46b800f111200e405d88a31182116c0018909025a238c0b088d90a66084c26284eb117a01e40b380b3112623f4447806904d622ac0958ebe82cf005c00d88d7001e222403c88c10a6600ec22d80190006))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc50783cb11c2018c167873f002901f646b80551112230401e88df09ba186c01c807908b6002c45c80a911c2178c39f807d05520b6c16a8ab7079607dc45140a9802e235c460803d11be186c02a88890072116c00588b90006242400d809d0796018c2f382cf002a1c7439688e50822289200ac53309ba298c00a80a9194a223c0ee889280fb005c46b88c10a660154444803d11be137430d803908b6002c45c80031212006c2f1873f0a2201f41e58063059e298c280809b833a329203ec8d7012e2ccc63488ab071a2024447403d802e235c02a8889007201e4460845b001622e40018909003617dc171865700fa22ac01e88e101562364299851101360f2c04b8c6906860e34447806103821472055c76d0147139c343409b802e000c484806311ae230422d851101461a0430b809b01860b0445140a38bd607ec46b88c108b6002c45c871d0ec62d4418488e28137235c28885eb03f60d8403c88c108b6185c319883d11c6219c088403d802e235c03e88ab003617dc02a8889007201e4460845b001622e400189090ed22edc46c8533013a0f2c031803d013e02ac0548ca51146224c0ce812d03ba0f4c0c1888f021e0d7c67b403d802e000c48488d700aa2224460801b001622e401c85f7013a0f2c0318bb711b214cc17186570ed21a0430b8687098a2db4472807d115601e422d8ded101a1e243ca87bf10e61f4c04d88a304020b045d980f50502067401e83a1089e0d0c50e409d812e0e3c634409b8c2e18cc47187230de60e841d488b50806308a03ec01b0072195c00b88d7001622e417185f700aa2224460845b0afa026c3b48b6d176e00141c286870d02239446c88e3098a18f4391803f1ba6224c0ce812d00f9026e00b88d71182006c00588b9007200641e5865705c617dc02a888900f2116c47085eb0136131427388d90a66027424588a2813b005c46b88e10a22230422d800b117215f401f8893015206ec4ce88e30ec618cc671409b802e235c460845b001622e42be8687179e1c743b68763007e2364471889309b606ec288807d81522dba02ac03900f2005c00588b9003615f404882e100aa237c2fb865709d605843438c79179e35d408687630ad202ec22286a9092e22ac0168c3680f3235c34f81d11155015600588b900f2087400b88d71182006c00588b9007201e405983cb0bce186c3328401075a0244076845b0afa14cc26c807d1156028c0e788e30c6e1ce404d8563142a2dbc41882c3013e20f445181f100a9026e04d88d680fb01f400b801b001622e401c807901660f2c074809c81670e3c125409d802e235c46085330c3600e422d800b1172000c48485e703f620f441d87e3102e1efc189831101aa2e9417e889311460e641d388b480fb006c03c85fb002e002c45c803908020eb4048857d0686092c1e5807d11560d1c1af88b1111e1afc2948b2680fb005c46b88c10a6603b422d800b1172028c0e788e300fa026e28981e103ce223a03ec7390bce136430d8563142a20c4126883c80f3005c46b88c10c36199400588b9007210041d682e101da116c00d88e10bc601f403c88d909b2026c07488ab046e0f2c0518de506860272051c19d034a06ac239409d91c20b841b58355111e22c40f384170812113422483d10edd026e39f84d90a66178c30d845b0452205c1a18857107a092c339824d079501e604888d703da2e0c274888f090615cc08688930e3a1d9405c853f022a238c45183c113b100e600b88d71182116c00588b90006006c01c88df0c3602744448079020a22ac34f80e901460f2c04d8a3b01660d0c1c6838f029223842f1807d0452236458f84e901d615cc21d819481670bcc04888d711823d041348c49005e00ac10485d1098a13a461488a30926236444980b30a1a14cc57a40a3802e235c08288ab0d3e027444488c10072237c30d88a708b6002c45c80031212179c11182b703f620ec0c5885306be0d841a3888f11c222c45c1893d11b2239426c80a2820b01e400b88d7013a222404888c10072237c30d88a708b6002c45c80031212006c11b8c6d0796224c2f382b70a7e074410288e100fa08844478b8313ba0e0c09488d902ca136439f836d156e298c1aa81f103ee027c4588031114604fc2448104844304547998240840b02440e788e3040a087646c84e90a4615d2102c8d709b21ce424d831703c205c450a41e191ae143428989dd111d073e35181ce83a3235c00588b90d161a4c34c88e1039e238a03cc01711ae0274444803911be229c460845b001622e40018909003606740f681e703c2075446c888f11260eb42998513022a04d405d88ab046e0f2c2f380670446054c03c87a50b162b2415b8258839f0f443af86f88177005c001890911ae002c45c81e7111e07541d6813503c2224c08a81ed11b2144c4608533033a116c00d869f00f2295c03387a10796055404d83491161027600b88d7118200e446f861b114e116c00588b90006242406584dd057a02ec0ce819111b214cc0e788a3013a224c0b4803f0d3e22aa04ec0a909c202720c8c19d03ca07ac449888f0a7e02a40308bb28177005c46b803911be229c15e88c109ba186c22d800b1172000c484857d194a02ec616879509c22e746f688930a7a236463688e30eca0f5c6c486f90a461ab205dc017000603b4073803911be) (ReplayFast.packedGroup 6 0x96a0caca5d1439064e08d81fb1361064609a8255031e140c525418b85ce3da20c3c1251b6905c62f582c106d62e8a0b4c22d07d2021a0b2c05502c9049e0c38126825f04bc1d641619c560eb20acce010759052e58e83ac828b10041d6413f95ee0eb209bc187083d04b620783ac822307241d6410d830e0512082c1d9075903ce20c83ac81d7102c1d640e983260eb2072c19b075903560cb83ac819706541d640c3838e0eb205dc18701d502ce0c380e48157106c1d640a9882a0eb204ec1d50759026e0c3814a81270afc5d1407d812e28ec132407987262a2a038c1cd075901be20983ac80ab04fc1d6403d811e115a01cc3f308c9006e1ac8afa80330bc46a94017833a075c0ac8135075900564d183a4801f018c1678a1c8017251c6e74005802e006c2be88d70016230445c845b00f2003c00a88df000a0f2c17a89a300321ffc01c8769071e37142e585cf0d0e1a047a286e10c2e143401e8889046e2f2c45588d901d219e201ec4c5118203b427084f11126079475c40398032200c43387ff002e235c00a88df003600141e589a3001622e422888b1001e22f403c88e10a2a17a401c8889007a224c02a88d903ca08cc0498125165e009c0be4055802e235c00788bd1182006c00588b900f2005446f80050796268c22888b10032200c43385150bd200e444484d70ffe116c299806f19660d5c0384039846e2f2c45588d9069601ba00cc01711ae005446f800f117a230422d800b1172000c484801911c214542f4811d052e108a00cc017002a237c00d80050796268c00588b905ea003c2be8769071e37142e585cf0d023d143708019111208dc5e58ea10a5a1bd40f3883e803300141e5801711ae002c45c838f002a237c3b4801b134637142e786e10a1a0bd42e586810c2e1a1c2628c63114e003c45e88c108b6000c48480ed00ca032c07384f115f22f242b38043111e329410a80f2800b005c46b801511be003c45e88c108b6002c45c8003121201ac00287ff0a0e23645e5888909ae12ec144897e800b002c45c88c10072001430b86250c52238c19a88a2800b005c46b800f117a2304002888909ae17b400c4005802e235c00a88df003600e45b688e5001622e43b48aad001e22f4001890900d601e4460845b17960be446c85330a1e134c23a8a57100603a441888ab000a0e1447181370c4a1c8c37988931bda05c42b14039802e235c00788bd0bda000c484806b002a237c460845b001622e4470851500720a5c283832a8073005c46b800f117a238428a8003121201ac00a88df00f2230422d800b1172200c3d28039111e0dac02a888917962364299820304ae205c1d68893021e07546144055802e235c00788bd11c2145403c85ed1006219c01c888f06d61b3c35886d30e3a251c3e287a5002a237c00588b90006242400d803d04b60eec44983ad114e103c0e586570e3208cc472872911b100e600b88d7001e22f42f6801511be01e4460845b001622e401c8889007a224c0ee812517ba05fc45583d703f63af4471403d91ae003c45e88c109ae005446f845b001622e42be853f09c232cc30b86251146238c3b18ce28073235c4708bcb03ce023447e88d90a56224c10b89dd01d222aa00ac01711ae15f40078463117a01e4460845b001622e4332861b0bca00541e58039111200f43ff8803107607c40fb81fb114622ac17680b912b60f34449828f0a7e18dc0e788e10a2a205c087811500620234447403d802e235c00788bd000624244608015079601ac26a845b001622e42838e13051225fc46c4039802e235c00788bd000624244608015079601ac2f2866508b6002c45c80ed09e600e43ff82970976141c28688e1168e236201cc01711ae230400a83cb001e22f42f284d50c36006603c845b107613840fb81fb00f9005600b88d7001e22f42f288c109aa186c03c845b001622e40018909003600544708a21071e318c453801911120af401c87950f2e13844818893052e05a427b8ca5173900e6065806508b2026c07a4019802e235c00d800b117200544708a21071e318c453800f117a179446084d50c3601e422d808f05e63d0413481f10412172c2e7881b11462b8c42a82b111ca19243364015802e235c00788bd0bca230426a861b00f2116c00588b90006242400d8515023a1ffc401883b0f4a07c400a8889046e3d044558343071a0dd4074888f116201a45fc4015802e235c00788bd0a2a230426a8003121204743ff861b08b6002c45c801b00ca13844498015114600fc6e483d3017a22ac447818106c6150a00ac01711ae230422d800f117a135430d87ff09c2224c001890900ca240c3cb85e500f220ec00588b9059208046e688ab033a31b2007c01711ae230422d800b1172000c484801b00720154444803d11be00541e5809714760b6c11c801918d202744dc895911560d0c1c688e11162228c44785e30272003c03085190236130a00ac01711ae005446c80551112230401e88df09ba186c01c845b001622e4001890900360b3c0c880a90e3a15c429188e10e4e239432d8c028153005c46b88c1001622e402a88890006242422d803d11be186c26e801511b20b3c0c88ca50bce01e455b8a6303ee07ec29f807d914622ac01f8892802b005c46b88c1007a237c30d80551112116c00588b90006242400d807d0baa)) (q (ReplayFast.packedGroup 6 0x23c1798c91146a22bc10f85cf0b961b8457180c511aa23241fe872d010d034e00082bd0562221c01e88a0818b00040018089000a12642bb805912120f2c00388d1071e288463188a51186007c5e48523046a223205ac0010112001424c800711a2073c3af857700b20f2c1c78a2118c6229400f8b6d05ea11446e283030b9e172c7a286810dea185c319844f08962284139839f116604dc1e1809d09ca22344438891055e034a00fc001011215dc00284990796016400384c511a2007c1c7875f00ea233c6e285cb016901d62628499099a13444648e03110d007e00084c50112001424c83cb000e2344510838f003a233c26684d11192221c0f68c48803b022400284990796001c468838f0ed208ea003c001006601440018007000a12641e588c3003a0aa417a82f305ce0b6c4678639110e228445280e70bc61874268864b0cda216c4de801f029e1bea00fc4990e3a1d943a6843f088e232446a80d50a220cf200ec0030002001424c88c3121215dc02c801d1142007c38e87650ec61d3446488cf11aa144426685e30c3a191c334885b10aa251c4dd811d018a22ec23388ae803f000c0288001003a007c00284991142230c484857700b21b1c0a786f9089e1bec356819d0c7208dc10689a31b8a221c2e28c630b96033402f8097114a1a1c45d82af098a01d20a7c0510002007c00284991142230c349857700b21b1c1d083d107ae0f2445486ad112222cc10086f7024218e44d184511b8a318c457821f0b9e172c452834b05fe1c4c1fa831311aa1f7435a8336803f0144001800509322284461869312121b1c1a1838106ea0e3445486ad115e052444682010236007c09c85190df20e8421a83d708820c4c06588911b0a1f9200fc0510ec6110c42c401d8006000402880050932230c484857700b21b1c1048dc907aa223428c801f003a02f405c85c519ba224444383430d5a018437c871d0eca0174464401f800201441ea8209000a12642bb80590d8e0a1c00f88bb012e17fc2e28e8b19ba26e413b86ad06061be421d839a803f000c0008051000a126410483d51b72233c2f1857700b2372444688c312121b1c23d845500d214c40a788031062007c1a1838100ee1ab438e86f8803f000410483d51b72233c0c58f41003e221c2798183112209d424888c8825711b4264819913520c82003c051000e23ac002849911a5001e0008033000e17542f485e30796000400284990aee016446788bb05ea230c095850d0a32144444683b3119104ae00180510002001424c857700b21144457822511aa1ad404b82f5166622a41a588c3044224245ab886910be26f43f4812b1c2e18f41048dc912b23a2c446821f114a04e474f412b893213142738da91191001e001805100021b1c10e80890aee0014346805912120f2c11081550cca18dc46186a90256232400384f709fe150444881e518da22a40b588bb0992047403b87ff06c60c1c4468dc9114105ae00081e50d1a025c0b5820706860d8c446852503b505ae000857700b217fc04b81f10402228474580bd1ab9001e00180010256232446189090aee016400388bb012e17fc0b5834307020dd41c688a9115e223409c85190006000408d8619000a242434689f910ce21a443088570f4e2ab40ab82530de6018415483bf110e2244274848282d700042bb8059000a062c63488a1114a0ac423583bd078222a444881e518d9001e0018619000a242434684c908aa145408e80770ffe0d0c556800714ae1bcc0f8810f06160e8419988a88257000c4618619000a24242888535099a04ac45d811d1006240c418885502d504ae000868d1186001430c85110a6a08a478883430aee016404b85ff031631a445088a502f60ac4454846b041a0e841e08333025622420bdc0010aee016404b868d1186001430c85110a6a08a47888343031622842ff8daf115e26e4154817a84531334433886910ae26f40b5417b877a11aa0aac0010aee016400282210d1a233c17a89a3118605ec457822511aa1ad40aa8c63047622943b6865307fa23242888e3715be2bfa0aac003115e1ad4461890906860e041c682290d9622a4446814910d2217c08d851902721e9c3f4815502ae067401b8b97019508ee0018051000215dc17a817b115e001446189a3121201646e28c630b96229405a8681098a18f46e4818b111a025c11ac1d5117508a61f188c30d8e0d0c21c838d0d9608cc446886910be232428c89bd122614d42a38e3709661562112c00113460bd432a87571cea1c5c2e78dbd080e10446e2820912b209dc21a801d050d088600086c70e3a1ccc39a871f119e232446a82f50caa1c5c73a85cf1b7a37146e48439046508760008499000a00ce11780328007000c000421782720d4c6f0421580c209c2102c369065215fc0c44131886621b43fa857f0b1204c203bc69308aa01da101c369032d079e23684550681078650e896d1d31077632986b507fa1f5a0ecc2230329075e09c822d07d2378424787a509722b4a020c1bf00c2033415c83f10ca610c43fa87f70fb21e9c020829883ab01a423680d9047d07463fc889c839b133c032846d0142248406f40d189a203420e5c51b143d07260d58dac838f0d6c1d78ecc83770d54027419b8afa15ec27689a30caa1d5434340d38756029c069826f04fe37020cbc1a71446) (q (ReplayFast.packedGroup 6 0xb8c34384c10972230c4848007179613ac46488bb08ee0c8c6238783115e089c09d80468087000c0288001000a12642bb8059003a233c5b688d50bea230c484804301ae02544438bcb1192013445d816709d6195c63c40958006001424c857700b200744678b6d11aa010c2a6890901ae230c003807f117617b4236845509962044481848080ff00040018005093215dc02c801d119e2db446a87690bea230c4848007024e2edc446810d119204d40e084cf00fe085c6f08231115e0d0c41886bf128235bc69f88a480ff000c00284cf0a26070424c89090aee01643d287a91282251469f82151b52229415482c111a6195c34086331141010e0018001000a12642bb8059003a233c5b688d50bea230c4848043111a0e445e483c3119201fc44380cd009a22ec5f580950a52173406d816c80ff000c0028499008622345e488c90aee016400e88cf16da23544618909028a023c45280f11175010e0018005093224240a68043018e0334109809d110d010e0018005093215dc02c801d119e2db446a814d003e23242a388c31212013445d807f011e221c04b84cf09ca010c448409780061da410980e705c6025a021c5130a6e04542ad8831105e204c540804302a5025e001812d02c22e1c226408f80a200040a2816680ff000c0288001000a126400e88cf029a007c464857700b206740e08213110e03840b3404d88da03ba00fc0030aee01642fa8bb71796041423b821301ce195c0b08c470291007600180050932230c48480070cca179c00e801f17921dac4468067009a2354323808f020a15c42b982130a4613cc06380e111762294236845500fe079c15b82230ffa3e3c50282a0811f000c0028499009a235432380071212007c5e4888d00ce1dac00e88c30aee016406b854d026a079c45d8a0f0a4602b45a388af09d20d4c1ff8197110d01360018007000a1264484801f17922234033876b0aee016449e86bb144a023c4578ae307c6104406b822706a618fc45282b70329007e0018005003a126446189090aee016400388c9003e013445d806b08da0c8c3fe809711aa1aec0478ae30c7e08aa04bc003000e001424c804d11762324461890900d60c8c4818855100620c42878455003a179c323872d1b52372c65088d31142185c19a408f80de2892026c003000a1264464801f000e179c33288c3121215dc02c8a0f011e2234289804d11aa24f451288af082201bc1138353114a0adc402404d8006001424c88c30a26007c00e80070bce24242bb80590c8e1cb404b88af06f21afc36d804d110e02d46d3883110ae372c33488a10c2e186419a88d2816b0144000819d036e224464a8c26809b1cb432381c10099025e001872d000a191c00384991212019c2f3822706a6025c51582cf110d02b61bc87d4812f000c39680050c8e001c24c890900ce230c289822706a6269c02e80ac811f00041c880950a521b842e68023092613d40168f5c803f0004002801d000e179c24c88c30e3a1d4c3af88d511a6191c2a386990c3219a442d8855137a36a4029850d09f2144c287819d1036223445d81fb012a2774454401d893201d4266876b1191001e00380b50039001e001800100a205540448005093215dc02c83cb000e23441c78a2118c62294467863901a6023c457893d137208f435f866105e6174c4438477012e284410688a9003e3a8409b814f0df5007e0008003011215dc02c80050932001c468808f115e1afc48483cb047a28841c78c63127a19842e9846913720bcc07388a5119e034c325801f0e3a1dac21f844716be232414e80d4811f00040018089000a12642bb89090796001c4688a21071e016463188a5119e034c32580d9003e08b40b58a3505e6039c047871d087e111c04383fb01a9023e000800300a2022400284990aee24241e5800711a228841c788cf02d628d4179888700b2318c452822d01a6192c0aa863901b2007c04786bb11aa0ff4043872111a6073c37d814f1151023e001800100a202242bb8005093224241e5800711a228841c788cf02d628d402c8c63114a08b4069864b02aa18e413980d9003e1b8406288c902f6023c0438ea107c60fd40d888b282f7001424c857700b21cb439c88d511a6289421b86fa82d700040018089000a1264484857700b20f2c00388d1071e288463188a5045a034c32580d9003e173c2e58ae311aa0ff4043871d0e5a1b8406288c882ab000c0008089000a12642bb805912120f2c00388d1071e288463188a51186007c6e482e7031622344dc8097046a22ba0a7c003000a192c24c890901b20e841eb83c907aa224445988a1014e09bc30e820105021f2414a41378006000402880b50112001424c800711a2073c3af857700b224241e5838f1442318c452821f045a371c51a88af0c721afc37d83c9086e0842047c0030002014404480050932023c443857712120f2c00388d114420e3c02c8c63114a02d446780d30c961d7c06c801f16be216c5188137043e00dc6e380f5114218e405386fb07ae224209bc0010006007c0448005093202d4467857712120f2c00388d114420e3c02c8c63114a034c3258b5f10a228143af80d9010e0a541f1826d144a23541fb88b307920e72047c0030002022400284990aee24241e5800711a228841c7805918c6229405a88cf01a6192c3af80d9003e) (ReplayFast.packedGroup 6 0xc000804b033a001424c801d11a2230c34980070bd6003c484804f110e018c0d381a1111a22440928bdd02fe05f445483a107ae0f4c04f81fb11a6228431382c1198e13e4186404f800600040028499001e012c03788c9003a234446186931212001c5e588cf009e22ec5c1809109d222341b58519033e048c44882a90905013e00180050932003c025806f1192230c00e88d11212035c2bb8059009e001a037c001035e06ac0d28887111a23f4448404b800600040028499003a23444618693000e17ac484800f01ae012c443806f119214442a48075009a223404688fd112214dc2ae882f105626ec3da86d316a20d5445488af02520c0450188b30266364203ac003000a126400e88d11186144400789090aee0164003871d0e7e1ca446788d5008e195445787130e2e089c1aa813b0d620f8c3f58e9880df000c00284990096221c461801d11a2242400780d70aee016400381ed1796233c037871d0e4e15cc03a88d509d2011c45d88af08da1154041406f8006001424c804b110e2f2c467801d11a2230c34980070bd6242400780d70aee0164026888d170622ec027c06b08da0a0c7c184c90ffa0d5404088af11aa1d64023404d86d6146403380dc8097000c00380050932007446885eb1212012c026804f11921db43ac88cf05162352027c0030096003c00280ed01661264484800700c6007446888c30d2617ac2bb80590a2201ba026c0030096001424c8007001e007446888c3003e223407680b31212018c34985eb0aee0164026804f119201be2a484cf192607fc41782cf05820ad44dd88cf11422294369865706aa090c457404f8006012c0028499000e003c00e88d11186007c446890900c617ac06b81eb0ae215cc29284c5117611b422a8d0d1e6224941a188af05520ad422684091149013600284991186007402688d08097001424c8007001e007446888c3003e223438e804b00760136286851114362322025c0030e3a001424c88c3003a2344484800f01ae15dc02c800706c20d5445488af17ba0c0444888b302de011c46a854d00960fe445d818d174e0a0a023c40d0d821c5201dc0030e3a001424c8909000e018c461801d11a2003c06b857700b200ec74c886710be200c3f4829f1176012c46a80470d82171c4578717044e0a6a025c0050932007402588d08077000c07680050932242400380630e3a00ec00e88d10bd6003c06b86b10086297c45d804711aa012e3938729119e23242738e7e808f001424c857700b21c4c32a865b119e013c45240438d621c7431f8701018100ee0028499003a23444618693000e17ac007857700b212dc25885490a9a232446a81eb0ae215cc29288bb09e600ec783401f8006001424c890900c61a4c2f580d70aee01641b58519026a096c3d287a91282200c527829f1d321b4c45d871d0086065c2588549003e2322021c71d0d620f8c382804c803f03e469f82a9059e229446786570bee028a007c003003a001424c8909000e23442f588c3003e003c446836b0a32010c46780470426031c02588a5056e088c02786b103c1012e00180050932007446880070bd6230c00f800f111a010c46780470a320dac349857700b205140b0888702920b3c20b804b0115013e00180050932230c3498909056e088c325808b032a1c7439383e3009b1c5446a4047800e0dac24c819d013a041444388c909a20862021c0050932007446888c3001e223428c800706d61a4c2f58043115e03ac02386cf0da61ac438e871511aa1ca446481050465011e0018001000a126400e88d1000e003c446836b003e230c484857700b2219c4348ac910061e9c14f88bb011e221c0bb81711122228427280bd1789010e0018001000a126400e88d11186003c4468519000e0dac00f85eb1212089c09c804703261414454815702b20454448400f803e001424c88c3003a23442bb8059000e04fc1e188af06aa003c4678047009e3a640268867110e200c0478042809f144428a88c9189e22ea026c0030002014400380050932007446883551212089c46181b303c222a415482c1070604a459288a10d5230da023c6b10d6a23543ab806f0e29003e0018007000a126400e88d1027e22bc1aa8909044e007c46186930bd6011c44384d1059e003c3e287c7128e2174527829f1be63c4445d88d5119214940a54047800e001424c801d11a204fc4578355003e230c34985eb028a229402782b7043623243e28b83128e010e14f88ba803f000c0028499003a23444618693000e17ac484857700b2019c031806b111a221c45d813f028a2e0c04788af114a23240dd88ce803b000c0008005093224242bb8059000e00744678769003e019c031806b111a221c45d8127011d007e00284990aee016400e88cf16da23543b480430ca622941718047025a007c1c883c30899007e0018005093200744678047003e23242bb805916da23540218653114a051444384b3097a230c4848007111a025c0e0851309ca224429b81150ab620bc540821702a6095c4578133068607f200fcbc9003d011e001800509320074467857700b217d4021863f0ed22db446a8653114a0b8c34384c1096612e44618909000e011c443807f117611dc2788c47179222bc446822703dd011e001800509320074467857700b217d4021863f0ed22db446a8653114a)))) (q (q (ReplayFast.packedGroup 6 0x140258b9b0e8604640e188910116036c08380d70a9201b4001819100ef23541f58035882e22ba018c00700d236fc016888d004a233c17b80e3045e00140258b9b15de2db446a8031117613ac5db88c90a261cc403680db1122017401a811e80db151c39881c30a26035c1f9819080d3001c016888d004a233c0718b9b15de0d0c1a78907047a22ba018c0071b7e009446780e316da2354016888d134608bc002804b173611ec236851700d200c446480c710721d9c448819d08ca004c61a80d7026a1e7c3da813c8063145c0e184c701be24146d5402d800e36fc01288cf05ee038c5cd822f15de02b4448802d11a230fc1c98b6d1cc2232400a88d5004e01d40368537037a028c39888a911761314758402d800e36fc0568891004a233c17b80e3173608bc349803103e2009c03a88a9076204841ae83130fce293c03688bb0bd200b40e580d3119101b6017802705ee2bbc2758a97014603040b18014806336fc01288cf05ee038c57785c5068600c402cc4eb005a22ea018c0071b7e02b44488025119e0bdc57780e30b8a0e1c454812117360ec44d182650b9634dc1178005014639ac036809f00b202541078761119100b6003822f0bd21154349804b173613142768f9712d500960038dbf01c608bc002804b17362bbc012802d09d222ec2f2809d1142020417485c5068600c44468e6111a21d0403b4031800e36fc04e88a101022bbc07182e90b8a0d0c012802d09d2011c02c8031021e08bc45d8455098a00140258b9b024601a4468820b1422049445781d5114902760038dbf004a00b426284e9117600cc04180e3045e00140258b9b15de02d44468517024604ac04e88d1114a288409683c6816b001c6df822f0c3a2e6c1638025005a13a445d85e508aa011c26280e3016a22a434f8201156e1c743a08c3d11a102d65778075070e02d407f85c4813b001c6df822f0c3a2e6c16385e5000a012c236845501c6145c0918069026a0c8446881131a9a1e0c510872f078a1aec46a4033845e0014025846d033a11940f481e3111a224428b8069026a0454019402d800e00946df80e3045e00140258b9b15de00b445d85ff1706223401e88a11d522344291856f017e125c2b6819d08ca078c2e8802f0e3a1d4406b813511223e3450888d5076a0d0c457854d07da264a01ecaef010202dc0628d3700061192016c007004a36fc117800500962e6c2f284c9005a22340f48c39018a15cc2b788d111421c74286811d13522c82016c0071b7e08bc00284c9009611b401280e317362bbc28b812300d20c84468880314421e9401688a503aa04ac45788a101022842016c0071b7e038c5cd8aef04720b7406e826911220d0c48b4025800e36fc117800500962e6c57788c90e8a1334075802d1176115428782851006240c41888550a762d8444888a5015a0b74446802501b500b600380eb1b7e08bc00288c9099a2e6c3a280e3009600f44468513038604bc45280d90c960aec5b0816910b622bc4de853b039236ac44888d5022203cc360809d0e3600b42e48e20807b001c6df80e30bfe03ac1178005119213345cd8745015a032444888d10a6e06f42f1869318a61824418834310ae00f41258b611642227a075c0071b7e08bc00288c9099a19940718b9b09de17fc07e888d015a224429b81bd01d622941258343070e0e4c45488d10d3e178c30440eb800e36fc5cd80ad112206f429b822f000a13343a280e300962bbc06c864b05762d840b4885b115e26f411e837b0a76314c133850d11a200ac07540fd800e36fc1178005099a2e6c3a280e30096144c0e1812f114a036432582bb16c205a442d88af137a08f429d81c91b56224446a811101e6027406a802b01fa01f2097c0071b7e038c2ff804b173608bc577824b1a6e0d0c0f88075010222a4450869f02360ebc1638173038d04b60138d36825301541f180ca824f01d4508412595de06740d483c6824701a4236894f03e5044e26485e511ea26a457c410d81422484080410593460412084c05501d2032c054804e820b0204745410180ca0dba078c7970f3a246442e8ca68003061c00040ef863e0002064c0c9000101f603e800081db11fc000403f807e0002075c101000100f601e800081cf121400040dd8906000205dc113000101460288ce28007000c05d40db825e0002069cb7f0001031e1288000818b091c00040c19d56000205ece17000102e600189088047008c00040b796ca000205acc99000102ce0c28000815b23f400040a38006243204ecc290001026e4318000812f0424000409580a218f2048c0bd0001023e0928000811b0234000408b816e0002041c00308ed009e013800080430084000408184120002015c02b000101fe094800080eb083400040318062000202cc0b90001013e00180e68097000c441404780a2118a016c02d000100be0178000805300a4000403b8006026a019cb6706410096266846d00d211542f2847d10061e944188230803b00040bf80250301003e00084f5012230ca003c0010066000c0038577000a016424c8909003a003c06b88d11186012c0ce806f1192013c38e8573098a00ec4438bcb09d2233c45d872708da115446a8047010622ba01dc04b033a001424c800f00de2324027871d0ae2143400e88d1000e069c0d0888d112200ec5ee8606809f) (q (ReplayFast.packedGroup 6 0x77c06188c907de152421487f50fee25043dd8b2d084d00060038dbf004a003444880e30006221c1178005009603345cd82390002228401881f1004e00ac03a817d030622a40ce83a10d3e00f445d80150bfe233c2688045008e234444683930192077c00740159b7e000c4438025001a22440188027005605f401e88bb045e01d4454869f03060e840ce802f03e2038c002804b019a268c00a8077111a018408d804716321314286849680ef001c6df80270056060c1d0817d033a000c443822f000a012c0668b9b07260dec0ef80c311a222bc46483eb02761d0c2a48992808f018408d80f91ce60c4a01ec19d045e001402584cb039a0284464879703be01c4540825b111900c66df80e3047200940018887045e001402580cd006200f445d845509960194236802d124a233c2ea80ae807b001c0188dbf004a003444880011142038c11c8003110e08bc002804b019a2e6c2ff807d04ce0b7c46784d1007a23445088393071222bc44688a900c2046c1d7830f01f100f60038dbf045e0014001888717363aa4022888d075e00f2018c0071b7e00940068891000222840718239045e0014001888700962e6c0ce81bf035a071444688c9011e051c0be88d1013e1a4c01888bb0bfe016413388cf070e134430e85e311520b6427c8ea68063033422a84cb00ca11b42f48c4d0901000600380e304720094001888717360204169807900fa06fc02380011119009600380e30006221c5cd82d105720b1446788a5020a2282006c007001a000c6df8887173606e4071822f000a012c01888a500f2228401283f300ed01e66df80e3047208bc0028003110e012c04082d31d1601f401cc9a3117600b44674031800e00340018dbf110e2e6c0dc80e3045e001402583ef0062233c01681f91176232401c87a50fea096c2188b91111a1c7439788d10a4a01e446a40398c9603344a087d902820c92018c0071b7e2e6c0258003110e08bc002800d07de009445080810372038c06689a305d623cc132821f0b9608f4457807b02762234730838711a222a401c81dd07621a0446a871d0eaa264c2a488c8804b06e406683b5014e3b2c3fa87f712821e2a006c007000636fc4438b9b037208bc002804b019a0034262802511420b141da80a700d203dc446879512821f2c3fa843308521c741f18095006222940278b3101ca027602a88ae812b221c1628005119e13d402281d3178e2342018c0e30472268c16f865704ca1a040f88e1e804b001c0718003110e2e6c040802505a20ae446788a513463a2a012c007010236fc0718003110e2e6c0dc800d00621714262822f000a012c066802513460994745821f047a229445783e900f62234730838711a222a401c83b108521fd44a087d901ee0a4c04f826d01d901ee066806103ad00960038081098a36fc0718003110e08bc002804b019a2e6c27988cf09ea17fc03e8e8b0b9e172c11e88a5115e192c012816911a21cbc0a188d48063001c04084c51b7e038c0018887045e001402580cd17360aa416982eb114a13cc46784f50c9600944688a110a4622bc11683e902d20a6438e87db0ae228c40e9832500c22232012c007045e00143258887009603345cd86930e82178c0b482d7115e22340e98108801b001c0018dbf110e2e6c0dc80e3045e001402580cd004a0aa400688a101020b4c17588a5119e192c2688031005a234445d87410bc617fc0b48175115e0ec44a988a8801b001c0018dbf110e2e6c0dc822f000a012c06680a700d2223400688bb0996019408181cd005a2344039c8c9181a233a034c0a7076a06e4030811512f21e543cb8915150205e427b807a801b001c6df80e30bfe000c44380a717360ed40dc822f000a012c06680c911a20114467805911921d0c288800d091901660e98c4e808b134430e87410bc62862012c007000636fc4438b9b0372038c11780050096009446784d105a200b445d803111a21d042f1869305ae223402288a10c3a14ba022c5ff0102170c74585c5092a013c0b1815d01d100c60038dbf045e012c0018887000a2e6c0dc82d1005a22ec0718a21019222340308115064a1e5c3ce8a8110ba01cc03d815101a22324286813901f500b626880cd08aa019423685e51249009600380031b7e221c5cd81b9045e001402580cd13460094468802d11761154265806508da00c445082c5076a029c492857f0b0a259a018cdbf045e001400188870996038c02580811d16398450888a5111a0754457402d800e36fc0718b6d11aa268c11780050006221c0258b9b176e0324464888d0a261cc4030805c804b001c6df89a30006221c5cd81b901c608bc002804b005a00944468031117602f430b803911420b141da80a7127607c410085c5007b0e1c4544039800e185c6df89a30006221c5cd81b901c602043198e8b11a6229415c83288063132c0328d0c804b001c6df8b9b01c6268c016822f000a000c443804b06ee009405e88ba805b1c7439586870caa2352012c00700962e6c28c81170f52293c030822f0d2606e400280cd008a1b4c45085830c66033c6814003800e36fc577822f1736012c00280e3004a233c4d182f7005a2234034803111a2146402c80031192031c0cd803d1122235445081b506ee01ec39583b511762a0405e87f3012a10b401c884e8007001c28c80e3045e) (ReplayFast.packedGroup 6 0x1410e80e3001623240048887007601ac2f6802b0a1e200c418800f111a02b444881bd0a7636ac3a28030801f022400280b90002087403585ed0056200c3d2847b0106002c464803b038600a41828217114a233c00788ae801702e40028001011208740048887007600f44468365002e0c7400c88cf059a005445d803306fa002c155889111a622a404580b2802b000405c821d00760d9403384e90a4615bc2b6819d08ca1c743a8801511a9006610e8009110e00f400b831d176e00fc45d401781720224000800501c6087401d888d06ca019c2f586930a32097446784ed0082234c42787610032005c45087a515920092020c00501720004044821d00762234033851906ca1a4c12e88cf0bd61dc40c4886711222b2405d82a9001900fe10e803d0012221c23d8033107100f605c8089000208740048887007607a45c188bb00d617b4015880310ce00844688367007214543b8874111a6213c46740218172022410e8001170622ec2f6806b007630fc61e8f3f119e1c7446a82cd004100ee0038b9a802f005c05c40398002022405c84550bda0d9c349896a8053001404480010172088c15985ed08da0d947db4027817200040028089059a2b2442b89270b1225a2012c0010112024c05c401b8002389c002400b8172001400080890bda11b403586190e7602c443d885b0b1a002a007c0e313423d92004c0070172038c00080050112087401280cd00c622dc46182cb0052009c44881b901f21e5c3ce89031232217423c801b115e22a400788c9005622ec5db8a0f0a46233c00480b10d46234a015c00503ea02e2007c0b9000e000404480e3043a001445b82cb00c603340128029004e22440dc80f90f3a2514461800f119e2db446a85470e62014a014c00700020224071821d000a02e445b82cb1186018c2f385ed119e22ec5b68bb711aa23240e285470e6207fa013c0b90002038c0448007043a001445b82cb00c6009c3cb891908f222bc3ce894510ba230c012801b001a22a401f88a103ee337c11188a5082e235406888cf1342004c38e8767119207142a38052804f02e400280070002087445b82cb019a018c07c80f5033a009a012c089000e000400280b9043a0334031831d0bd622dc46182cb06ce0094448800d0f8a1f1c518871102be03e407a88c900e2009e0df809f02fa023c446400d800e000404480b9043a22dc00d8ba30019009600380050002022405c821d063a22dc1b382cb118617ac0668063037203e43ca87970f3a2504012898912321c443fa88cf04f22e8c4648e8f11522284469863307b63082012c00101120d9c3a080f0800300041e540218172001423684c90c8e3e3a00ac13507e624d2002c00511ad003e3a284cf038a21744a280a5067d00066df800109320016002822e80070aa42174001800e000c6df8b9b110e038c0008343002a0084012888d001e009c13385cf047a08e401c88af114a1f641f48351068a1fd446888a900fe00a401580ef14ea0f84370803b0d461c7406188d3085e0ee4448402b845e001402585290a4e22ec0e688c88053001c012888d00022e6c0718021001e0d0c0138267047a22bc1a288a900fe0d444688003110e06740e280ef0a4e2322013c007004a22340008003110e2e6c510802911a206740d68351021222ba007c0070006221c5cd80270056003c0ce81b902fa224201cc007002a00046df80e30006221c1178005009603345cd821f047a08e445788a507d20d4414c88d10c96194c018c8cf005b2db446a4029802a36fc11780050006221c0258a3b0071003e0038dbf004a2234010801500020d0c0718003110e2e6c015807511520d741a288d1115e288435f823d04d200a429480c901de2ee433e856b001d00a600380e3045e001402588bb010600b42e988cf0cea004a012c007004200040718b9b06d20d3c1ad88d1115e049c4544021800e00546df822f000a000c443804b17362d3c5ea888d117606fc26585170219005600380010686038c001888717360aa416882b9004a233c452802113463dfa000c0071b7e08bc0028003110e012c5cd800100be2d3c5ea888d117606fc26585170202200c48187a50f2e30d40ad80a11122046c162800d915200fc4504001800e36fc0718003110e08bc002804b019a2e6c012800d11220004452804f002a06740df81ad038a0074446810901d2035446483a1011e00bc457813307c605f404f8029004e024401880f500ca22ec2ff8c4f0a4a0bec2e184928063012c1168793128228143f487f505320ce4021842a802b001c6df80030002013c4528025001a2244443804b173600544468061006200f421387971502096c6ed813301d100f6003822f000a012c5cd84c5099e134446488cf0ae61c743aa804111a900c60038b9b009608bc002807b115e033401e88bb006212c426784d11192233c5db807111a204d41f782028063001c0258061045e00145cd84270f2e1e74540894504b6376c03881331192039428980f31b56235200ac0071b7e000c000804f114a00940068891110e08bc002804b019a2e6c047802f002a0e8400e818303be030c04f8091119203dc4508941075e0edc3fa88a911a627fc07388d0805f131426784cb119222ec29281df0add0056047804b019a00540be809f01ee25043fa842907c60fbc06a40158096))) (q (ReplayFast.packedGroup 5 0x22ec02c8bb700e21d842fb888d1122004c03488a10c660142018c21d0172000400288c3007600c4006402b843a02e4000800500760034461802b110e00c62328425022223244468891005a144c033836500b900ae05c80050012000410e808911a6230c014800f007600340ce8063099e132c16588c9117601645db8071111a2344102889080530014004821d001a1334268802708ca2322013c21d110d003e10e88ce801b00ec05c8005001200540008089043a230c007888700c6133c26584d10596232445d88cf0ae601645db871d0ec2223446888d306ca06fc2f582050d120034448400f843a02e40008089003a006c018800f111a019c1b28027005602e4000821d0446089c45280a9115d009e10e8089003a006c05c800101aa032c0708133114a088c237400f817200040028009043a00c404680ad1122009c014803700d622ec5c188c9099a06f4467800f114a00b400c83e307d2027406540198032007402d402d8012001410e80e3099a233c3a18731005a2342014c21d01720004044801d003602340138031005222bc113802b805604cc23740318002005410e82a90566025c07088a480570874000801d0112006406580e907c6038445282b3032900a610e80b900020074044801900aa032c1f180a9114a0acc0ec4027800208741a18359069a22a4457807f02c9003e00a80e1001d009600484b10009007600484b50009006e00484af0009006600484b3000900562628009843a0024461400f85ca025a005c9a10eb62e7a004c0890002001410e803b0012221c00588c9001e23442f583670e861a4c28886d300720c64433886911761f1c01389bd010a0094467853b00ae2284275889105e2036a007c21d01c6002c464803b001e1d143988030801f0004071821d0172001400588c9002a2234289803b03860d940338009110e003c45d808500ba224400c88cf16da13ac46a806d1b4e044406d8945003a0aa40e84019843a02e4044800100162324289803b03860d9403382cd0bce092200ac0e3000a000405c8089043a002c4648009110e00ec0568891037a14dc00a88cf059a1d1400c88d50d76006c418855f00ae12f425f8425005222941118169010e04a4457402981c6196c055871a803702240028001043a038c2f3803b10ae009c477834d006a229200cc08900020874002800b119200ec3a285e70a8e098400d401581c6087405c8005001623240048887015a224429b803b037a003c45d8529141e02145b684eb11aa12542a3873108d21724029882d10562ab400882e501322292008c21d011200ec02486830022185c46986990635003e05c80010112) (q (ReplayFast.packedGroup 4 0x133c2688072800700040028009043a038c00e8025000e005401d800d06ce23441a688af0d7e0d644548365111a0d0c46180ad1872023444888c9034614dc26384cd005a22ec00785f70a522db400580230136235446985c902660fcc1dc818f0f6e1ed455687ef00060042006c01b0172000400e8025000e038c10e88c300760034443801311a2005c4648021111a019c0d481351bc2123c3cf8223044e1ed445288af0216105c46a4017800a00240718007043a02e4000801311a20034443803b099a00b4037800f16da23541f9801705520b9445282230031005e00380b9000a00240718015043a131c45d84cd001e17dc00988d1118600ec5b688d500da223429480230b92003444380ad112214dc1f9806f005a1a1c008875b10ee234c3fc833a8027022400380b90002001410e800d110e230c01d85eb0d26004c464802d0a2201bc50f804d10d222344de80ad091a2242009c015043a001405c80890002230c34985eb001a221c00b81e9170615cc2b788bb0e3a14346608282801b001c00a8009000a087405c80890002230c01d84cf0996134416581ad119222ec0078bb711a21a4c00f888d1d2200bc38e87611122234c1dc85410261001e004800101c6001c05c8005043a00ac014800f007600344618031004e133c26582cb1192) (ReplayFast.packedGroup 0 0x20014004821d002a00ec006836506ce22344688003004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41539 : (runProg 6 (evenMask 217) (s41539,get4 s41539 0) p41539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1820 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1832 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1836 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1910 := (m.upC 36 1 [37, 44] (by decide))
  have Z1914 := (m.upC 36 1 [38, 44] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3904 := (m.shareC 4 0 44 1 (by decide))
  have Z3906 := (m.shareC 4 1 44 1 (by decide))
  have Z3945 := (m.shareC 44 1 52 0 (by decide))
  have Z4178 := (m.outerC [1, 37, 42] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4431 := (m.outerC [2, 37, 42] (by decide))
  have Z4440 := (m.outerC [2, 38, 42] (by decide))
  have Z4662 := (m.outerC [7, 37, 42] (by decide))
  have Z4671 := (m.outerC [7, 38, 42] (by decide))
  have Z4848 := (m.outerC [11, 31, 37] (by decide))
  have Z4872 := (m.outerC [11, 37, 42] (by decide))
  have Z4881 := (m.outerC [11, 38, 42] (by decide))
  have Z5062 := (m.outerC [13, 37, 42] (by decide))
  have Z5071 := (m.outerC [13, 38, 42] (by decide))
  have Z5233 := (m.outerC [14, 37, 42] (by decide))
  have Z5242 := (m.outerC [14, 38, 42] (by decide))
  have Z5363 := (m.outerC [19, 31, 38] (by decide))
  have Z5386 := (m.outerC [19, 37, 42] (by decide))
  have Z5395 := (m.outerC [19, 38, 42] (by decide))
  have Z5444 := (m.outerC [21, 22, 37] (by decide))
  have Z5522 := (m.outerC [21, 37, 42] (by decide))
  have Z5531 := (m.outerC [21, 38, 42] (by decide))
  have Z5642 := (m.outerC [22, 37, 42] (by decide))
  have Z5651 := (m.outerC [22, 38, 42] (by decide))
  have Z5747 := (m.outerC [25, 37, 42] (by decide))
  have Z5756 := (m.outerC [25, 38, 42] (by decide))
  have Z5814 := (m.outerC [26, 31, 37] (by decide))
  have Z5838 := (m.outerC [26, 37, 42] (by decide))
  have Z5847 := (m.outerC [26, 38, 42] (by decide))
  have Z5916 := (m.outerC [28, 37, 42] (by decide))
  have Z5925 := (m.outerC [28, 38, 42] (by decide))
  have Z5982 := (m.outerC [31, 37, 42] (by decide))
  have Z5991 := (m.outerC [31, 38, 42] (by decide))
  have Z6037 := (m.outerC [35, 37, 42] (by decide))
  have Z6046 := (m.outerC [35, 38, 42] (by decide))
  have Z6048 := (m.outerC [35, 38, 49] (by decide))
  have Z6091 := (m.outerC [37, 38, 42] (by decide))
  have Z6099 := (m.outerC [37, 41, 42] (by decide))
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6107 := (m.outerC [37, 42, 47] (by decide))
  have Z6108 := (m.outerC [37, 42, 49] (by decide))
  have Z6109 := (m.outerC [37, 42, 50] (by decide))
  have Z6110 := (m.outerC [37, 42, 55] (by decide))
  have Z6111 := (m.outerC [37, 42, 59] (by decide))
  have Z6112 := (m.outerC [37, 42, 61] (by decide))
  have Z6113 := (m.outerC [37, 42, 62] (by decide))
  have Z6135 := (m.outerC [38, 41, 42] (by decide))
  have Z6143 := (m.outerC [38, 42, 47] (by decide))
  have Z6144 := (m.outerC [38, 42, 49] (by decide))
  have Z6145 := (m.outerC [38, 42, 50] (by decide))
  have Z6146 := (m.outerC [38, 42, 55] (by decide))
  have Z6147 := (m.outerC [38, 42, 59] (by decide))
  have Z6148 := (m.outerC [38, 42, 61] (by decide))
  have Z6149 := (m.outerC [38, 42, 62] (by decide))
  have Z6158 := (m.outerC [38, 49, 59] (by decide))
  have Z6205 := (m.outerC [42, 49, 50] (by decide))
  have Z6208 := (m.outerC [42, 49, 61] (by decide))
  intro h43 h73 h81 h109 h117 h121
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u37 := Z1890
  have u101 := Z1891
  have u102 := (R u109 (R u101 Z1910 101) 109)
  have u103 := (R u109 (R u101 Z1914 101) 109)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u110 := (R u109 (R u105 (R u101 Z2307 101) 105) 109)
  have u111 := (R u109 (R u105 (R u101 Z2313 101) 105) 109)
  have u125 := (R u109 (R u105 (R u101 Z2319 101) 105) 109)
  have u77 := (R u109 (R u105 (R u101 Z2320 101) 105) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := Z3894
  have u5 := (R u109 Z3904 109)
  have u69 := (R u109 Z3906 109)
  have u53 := (R u109 Z3945 109)
  have good : Claims4 f s41539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,Z1599,Z2665⟩,⟨⟨Z172,(R (R (R Z4187 u43 43) u103 103) u107 107),Z172,Z172⟩,Z1121,Z1860,Z2888⟩,⟨Z399,Z1281,(R u41 Z2123 41),Z3216⟩,⟨(R (R Z721 u77 77) u110 110),Z1450,(R u49 Z2524 49),Z3338⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,Z1625,Z2749⟩,⟨⟨Z258,(R (R (R Z5522 u43 43) u102 102) u107 107),Z258,Z258⟩,Z1188,(R u37 Z1928 37),Z2983⟩,⟨Z478,Z1347,Z2243,Z3266⟩,⟨Z779,Z1519,(R u113 Z2557 113),Z3433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3783,(R u1 Z102 1),(R u1 Z102 1)⟩,Z979,Z1663,Z2792⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R (R (R Z6091 u43 43) u102 102) u103 103) u107 107),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1213,(R u37 Z1993 37),Z3043⟩,⟨Z546,Z1411,Z2348,Z3282⟩,⟨Z795,Z1539,(R u113 Z2603 113),Z3510⟩⟩,⟨⟨⟨Z146,Z3859,Z146,Z146⟩,Z1036,Z1773,(R (R Z2837 u103 103) u117 117)⟩,⟨⟨Z334,(R (R (R Z6147 u43 43) u103 103) u107 107),Z334,Z334⟩,Z1235,Z2048,Z3103⟩,⟨Z607,Z1428,Z2460,Z3304⟩,⟨Z817,Z1570,Z2638,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,Z1603,Z2669⟩,⟨⟨Z176,(R (R (R Z4671 u43 43) u103 103) u107 107),Z176,Z176⟩,Z1143,Z1874,Z2892⟩,⟨Z403,Z1307,(R u41 Z2127 41),Z3221⟩,⟨Z743,Z1454,(R u49 Z2529 49),Z3343⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,Z1646,Z2753⟩,⟨⟨Z262,(R (R (R Z5747 u43 43) u102 102) u107 107),Z262,Z262⟩,Z1201,(R u37 Z1933 37),(R (R Z2993 u106 106) u121 121)⟩,⟨Z499,Z1353,Z2269,Z3270⟩,⟨Z783,Z1526,(R u49 Z2576 49),Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3791,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z988 u81 81),Z1672,Z2796⟩,⟨⟨Z305,(R (R (R Z6107 u43 43) u102 102) u107 107),Z305,Z305⟩,Z1217,Z2036,Z3073⟩,⟨(R (R Z562 u73 73) u107 107),Z1416,Z2391,Z3292⟩,⟨Z805,Z1549,(R u113 Z2613 113),Z3527⟩⟩,⟨⟨⟨Z150,Z3863,Z150,Z150⟩,Z1040,Z1784,Z2861⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R (R Z6205 u43 43) u107 107),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1239,Z2074,Z3169⟩,⟨Z615,Z1432,Z2480,Z3308⟩,⟨Z821,Z1577,Z2642,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3679,(R u1 Z40 1),(R u1 Z40 1)⟩,Z925,Z1607,Z2674⟩,⟨⟨Z180,(R (R (R Z5062 u43 43) u102 102) u107 107),Z180,Z180⟩,Z1148,Z1886,Z2959⟩,⟨Z470,Z1331,Z2235,Z3255⟩,⟨(R Z771 u77 77),Z1458,(R u113 Z2549 113),Z3380⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,Z955,Z1650,Z2773⟩,⟨⟨Z266,(R (R (R Z5847 u43 43) u103 103) u107 107),Z266,Z266⟩,Z1205,(R u37 Z1979 37),Z2999⟩,⟨(R (R Z510 u73 73) u106 106),Z1358,(R (R Z2273 u106 106) u107 107),Z3274⟩,⟨Z787,Z1531,(R u49 Z2586 49),Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1006,Z1731,Z2806⟩,⟨⟨Z309,(R (R (R Z6111 u43 43) u102 102) u107 107),Z309,Z309⟩,Z1221,Z2040,Z3077⟩,⟨Z586,Z1420,Z2449,Z3296⟩,⟨Z809,Z1558,(R u113 Z2617 113),Z3533⟩⟩,⟨⟨⟨Z154,Z3876,Z154,Z154⟩,Z1070,Z1803,Z2865⟩,⟨Z374,Z1243,(R (R Z2078 u102 102) u103 103),Z3179⟩,⟨Z685,Z1442,(R (R Z2484 u110 110) u111 111),Z3330⟩,⟨Z883,Z1581,Z2646,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,Z1617,Z2745⟩,⟨⟨Z184,(R Z5363 u103 103),Z184,Z184⟩,Z1173,(R u37 Z1892 37),Z2963⟩,⟨Z474,Z1341,Z2239,(R Z3262 u111 111)⟩,⟨(R Z775 u111 111),(R Z1513 u77 77),(R u113 Z2553 113),Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,Z1657,(R (R Z2783 u102 102) u117 117)⟩,⟨⟨Z285,(R (R (R Z5991 u43 43) u103 103) u107 107),Z285,Z285⟩,Z1209,(R u37 Z1989 37),Z3017⟩,⟨Z520,Z1385,Z2343,Z3278⟩,⟨Z791,Z1535,(R u49 Z2590 49),Z3463⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1012,Z1747,Z2822⟩,⟨⟨Z319,(R (R (R Z6143 u43 43) u103 103) u107 107),Z319,Z319⟩,Z1231,Z2044,Z3099⟩,⟨Z590,Z1424,Z2456,Z3300⟩,⟨Z813,Z1562,Z2634,Z3540⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,Z1111,(R (R (R Z1836 u97 97) u103 103) u107 107),Z2880⟩,⟨Z378,Z1247,(R u41 Z2119 41),(R (R Z3207 u110 110) u125 125)⟩,⟨Z697,Z1446,(R u113 Z2506 113),Z3334⟩,⟨Z897,Z1588,Z2661,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,Z1600,Z2666⟩,⟨⟨Z173,(R (R (R Z4431 u43 43) u102 102) u107 107),Z173,Z173⟩,Z1132,Z1861,Z2889⟩,⟨Z400,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u41 Z2124 41),Z3217⟩,⟨(R (R Z722 u77 77) u110 110),Z1451,(R u49 Z2525 49),Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,Z1636,Z2750⟩,⟨⟨Z259,(R (R (R Z5531 u43 43) u103 103) u107 107),Z259,Z259⟩,Z1195,(R u37 Z1930 37),Z2985⟩,⟨Z479,Z1349,Z2266,Z3267⟩,⟨Z780,Z1521,(R u113 Z2558 113),Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,Z1664,Z2793⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R (R (R (R Z6099 u43 43) u102 102) u106 106) u107 107),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1214,Z2002,(R (R Z3049 u107 107) u121 121)⟩,⟨Z555,Z1413,Z2349,Z3283⟩,⟨Z796,Z1546,(R u113 Z2604 113),Z3512⟩⟩,⟨⟨⟨Z147,Z3860,Z147,Z147⟩,Z1037,(R (R (R Z1778 u97 97) u102 102) u106 106),(R (R Z2839 u103 103) u117 117)⟩,⟨⟨Z343,(R (R (R Z6148 u43 43) u103 103) u107 107),Z343,Z343⟩,Z1236,Z2049,Z3104⟩,⟨Z610,Z1429,Z2461,Z3305⟩,⟨Z818,Z1572,Z2639,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z1604,Z2670⟩,⟨⟨Z177,(R Z4848 u102 102),Z177,Z177⟩,Z1144,Z1881,Z2946⟩,⟨Z404,Z1324,Z2143,Z3232⟩,⟨Z746,Z1455,(R u49 Z2531 49),Z3345⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,Z1647,Z2754⟩,⟨⟨Z263,(R (R (R Z5756 u43 43) u103 103) u107 107),Z263,Z263⟩,Z1202,(R u37 Z1934 37),(R (R Z2995 u106 106) u121 121)⟩,⟨Z502,Z1354,(R (R Z2270 u106 106) u107 107),Z3271⟩,⟨Z784,Z1527,(R u49 Z2577 49),Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,Z994,Z1673,Z2797⟩,⟨⟨Z306,(R (R (R Z6108 u43 43) u102 102) u107 107),Z306,Z306⟩,Z1218,Z2037,Z3074⟩,⟨(R (R Z564 u73 73) u107 107),Z1417,Z2392,Z3293⟩,⟨Z806,Z1551,(R u113 Z2614 113),Z3528⟩⟩,⟨⟨⟨Z151,Z3864,Z151,Z151⟩,Z1041,Z1790,Z2862⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z6208 u43 43) u107 107),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1240,Z2075,Z3172⟩,⟨Z616,Z1433,Z2481,Z3309⟩,⟨Z822,Z1578,Z2643,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,Z926,Z1608,Z2679⟩,⟨⟨Z181,(R (R (R Z5071 u43 43) u103 103) u107 107),Z181,Z181⟩,Z1169,Z1887,Z2960⟩,⟨Z471,Z1333,Z2236,(R (R Z3258 u111 111) u125 125)⟩,⟨(R (R Z772 u77 77) u111 111),Z1459,(R u113 Z2550 113),Z3392⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,Z956,Z1651,Z2775⟩,⟨⟨Z267,(R (R (R Z5916 u43 43) u102 102) u107 107),Z267,Z267⟩,Z1206,(R u37 Z1980 37),Z3004⟩,⟨Z512,Z1359,Z2340,Z3275⟩,⟨Z788,Z1532,(R u49 Z2587 49),Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1007,Z1742,Z2807⟩,⟨⟨Z310,(R (R (R Z6112 u43 43) u102 102) u107 107),Z310,Z310⟩,Z1228,Z2041,Z3078⟩,⟨Z587,Z1421,Z2450,Z3297⟩,⟨Z810,Z1559,Z2626,Z3534⟩⟩,⟨⟨⟨Z155,Z3877,Z155,Z155⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1820,Z2866⟩,⟨Z375,Z1244,(R (R Z2079 u102 102) u103 103),Z3184⟩,⟨Z691,Z1443,(R (R Z2485 u110 110) u111 111),Z3331⟩,⟨Z894,Z1582,Z2647,Z3616⟩⟩⟩,⟨⟨⟨⟨Z61,Z3688,Z61,Z61⟩,(R Z933 u81 81),Z1618,Z2746⟩,⟨⟨Z186,(R (R (R Z5386 u43 43) u102 102) u107 107),Z186,Z186⟩,Z1182,(R u37 Z1925 37),Z2964⟩,⟨Z475,Z1342,Z2240,(R (R Z3263 u111 111) u125 125)⟩,⟨(R (R Z776 u77 77) u111 111),(R (R Z1515 u77 77) u125 125),(R u113 Z2554 113),Z3397⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3778,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1658,(R (R Z2784 u102 102) u117 117)⟩,⟨⟨Z287,(R (R (R Z6037 u43 43) u102 102) u107 107),Z287,Z287⟩,Z1210,(R u37 Z1990 37),Z3030⟩,⟨Z529,Z1396,Z2344,Z3279⟩,⟨Z792,Z1536,(R u49 Z2591 49),Z3465⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1013,Z1748,Z2831⟩,⟨⟨Z320,(R (R (R Z6144 u43 43) u103 103) u107 107),Z320,Z320⟩,Z1232,Z2045,Z3100⟩,⟨Z591,Z1425,Z2457,Z3301⟩,⟨Z814,Z1563,Z2635,Z3542⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,Z1115,Z1837,Z2882⟩,⟨Z379,Z1251,(R u41 Z2120 41),(R (R Z3208 u110 110) u125 125)⟩,⟨Z714,Z1447,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3335⟩,⟨Z898,Z1589,Z2662,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3658,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z903,Z1601,Z2667⟩,⟨⟨Z174,(R (R (R Z4440 u43 43) u103 103) u107 107),Z174,Z174⟩,Z1133,Z1862,Z2890⟩,⟨Z401,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u41 Z2125 41),Z3218⟩,⟨(R Z723 u110 110),Z1452,(R u49 Z2526 49),Z3340⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,Z1637,Z2751⟩,⟨⟨Z260,(R (R (R Z5642 u43 43) u102 102) u107 107),Z260,Z260⟩,Z1197,(R u37 Z1931 37),Z2987⟩,⟨Z496,Z1350,Z2267,Z3268⟩,⟨Z781,Z1524,Z2574,Z3436⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,Z981,Z1670,Z2794⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z6101 u102 102) u106 106),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1215,Z2030,(R (R Z3051 u107 107) u121 121)⟩,⟨(R (R Z560 u73 73) u107 107),Z1414,(R Z2353 u45 45),Z3284⟩,⟨Z797,Z1547,(R u113 Z2605 113),Z3514⟩⟩,⟨⟨⟨Z148,Z3861,Z148,Z148⟩,Z1038,(R (R (R Z1779 u97 97) u102 102) u106 106),Z2840⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R (R (R Z6149 u43 43) u103 103) u107 107),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,Z1237,Z2050,Z3109⟩,⟨Z612,Z1430,Z2478,Z3306⟩,⟨Z819,Z1574,Z2640,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,Z923,Z1605,Z2672⟩,⟨⟨Z178,(R (R (R Z4872 u43 43) u102 102) u107 107),Z178,Z178⟩,Z1146,Z1884,Z2957⟩,⟨Z405,Z1328,Z2223,Z3236⟩,⟨Z748,Z1456,(R u49 Z2532 49),Z3347⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,Z953,Z1648,(R Z2758 u53 53)⟩,⟨⟨Z264,(R Z5814 u102 102),Z264,Z264⟩,Z1203,Z1950,(R (R Z2996 u106 106) u121 121)⟩,⟨(R (R Z507 u73 73) u106 106),Z1355,(R (R Z2271 u106 106) u107 107),Z3272⟩,⟨Z785,Z1529,(R u49 Z2578 49),Z3454⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1000,Z1676,Z2804⟩,⟨⟨Z307,(R (R (R Z6109 u43 43) u102 102) u107 107),Z307,Z307⟩,Z1219,Z2038,Z3075⟩,⟨Z565,Z1418,Z2402,Z3294⟩,⟨Z807,Z1556,(R u113 Z2615 113),Z3530⟩⟩,⟨⟨⟨Z152,Z3874,Z152,Z152⟩,Z1042,Z1791,Z2863⟩,⟨Z353,Z1241,Z2076,Z3173⟩,⟨Z617,Z1440,(R (R Z2482 u110 110) u111 111),Z3310⟩,⟨Z823,Z1579,Z2644,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,Z927,Z1615,Z2680⟩,⟨⟨Z182,(R (R (R Z5233 u43 43) u102 102) u107 107),Z182,Z182⟩,Z1171,Z1888,Z2961⟩,⟨Z472,Z1337,Z2237,(R (R Z3260 u111 111) u125 125)⟩,⟨(R (R Z773 u77 77) u111 111),Z1462,(R u113 Z2551 113),Z3393⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,Z1652,Z2778⟩,⟨⟨(R Z271 u5 5),(R (R (R Z5925 u43 43) u103 103) u107 107),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1207,(R u37 Z1981 37),Z3006⟩,⟨Z517,Z1372,Z2341,Z3276⟩,⟨Z789,Z1533,(R u49 Z2588 49),Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1010,Z1745,Z2818⟩,⟨⟨Z317,(R (R (R Z6113 u43 43) u102 102) u107 107),Z317,Z317⟩,Z1229,Z2042,Z3094⟩,⟨Z588,Z1422,Z2451,Z3298⟩,⟨Z811,Z1560,Z2628,Z3536⟩⟩,⟨⟨⟨Z156,Z3878,Z156,Z156⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1831 u97 97) u103 103) u107 107),Z2875⟩,⟨Z376,Z1245,(R (R Z2080 u102 102) u103 103),Z3202⟩,⟨Z693,Z1444,(R Z2487 u110 110),Z3332⟩,⟨Z895,Z1583,Z2659,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),Z1622,Z2747⟩,⟨⟨Z187,(R (R (R Z5395 u43 43) u103 103) u107 107),Z187,Z187⟩,Z1184,(R u37 Z1926 37),Z2965⟩,⟨Z476,Z1343,Z2241,Z3264⟩,⟨Z777,(R (R Z1516 u77 77) u125 125),(R u113 Z2555 113),Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3780,(R u1 Z100 1),(R u1 Z100 1)⟩,Z971,Z1659,(R (R Z2785 u102 102) u117 117)⟩,⟨⟨Z290,(R (R (R Z6046 u43 43) u103 103) u107 107),Z290,Z290⟩,Z1211,(R u37 Z1991 37),Z3032⟩,⟨Z543,Z1408,Z2346,Z3280⟩,⟨Z793,Z1537,Z2600,Z3508⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,Z1014,Z1749,(R (R Z2834 u103 103) u117 117)⟩,⟨⟨Z331,(R (R (R Z6145 u43 43) u103 103) u107 107),Z331,Z331⟩,Z1233,Z2046,Z3101⟩,⟨Z601,Z1426,Z2458,Z3302⟩,⟨Z815,Z1564,Z2636,Z3563⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,Z1117,Z1858,Z2886⟩,⟨Z389,Z1254,(R u41 Z2121 41),(R (R Z3209 u110 110) u125 125)⟩,⟨(R (R Z719 u77 77) u110 110),Z1448,Z2522,Z3336⟩,⟨Z899,Z1590,Z2663,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3660,Z35,Z35⟩,Z920,Z1602,Z2668⟩,⟨⟨Z175,(R (R (R Z4662 u43 43) u102 102) u107 107),Z175,Z175⟩,Z1142,Z1863,Z2891⟩,⟨Z402,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u41 Z2126 41),Z3219⟩,⟨Z724,Z1453,(R u49 Z2527 49),Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z1645,Z2752⟩,⟨⟨Z261,(R (R (R Z5651 u43 43) u103 103) u107 107),Z261,Z261⟩,Z1199,(R u37 Z1932 37),Z2990⟩,⟨Z497,Z1351,Z2268,Z3269⟩,⟨Z782,Z1525,Z2575,Z3437⟩⟩,⟨⟨⟨Z113,Z3789,Z113,Z113⟩,Z982,Z1671,Z2795⟩,⟨⟨Z300,(R (R Z6102 u102 102) u106 106),Z300,Z300⟩,Z1216,Z2035,Z3052⟩,⟨(R (R Z561 u73 73) u107 107),Z1415,Z2390,Z3291⟩,⟨Z804,Z1548,(R u113 Z2612 113),Z3515⟩⟩,⟨⟨⟨Z149,Z3862,Z149,Z149⟩,Z1039,(R (R (R Z1782 u97 97) u102 102) u106 106),Z2855⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z6158 u103 103),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1238,Z2073,Z3158⟩,⟨Z613,Z1431,Z2479,Z3307⟩,⟨Z820,Z1576,Z2641,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,Z1606,Z2673⟩,⟨⟨Z179,(R (R (R Z4881 u43 43) u103 103) u107 107),Z179,Z179⟩,Z1147,Z1885,Z2958⟩,⟨Z459,Z1330,Z2234,Z3246⟩,⟨Z749,Z1457,Z2548,Z3349⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,Z1649,Z2771⟩,⟨⟨Z265,(R (R (R Z5838 u43 43) u102 102) u107 107),Z265,Z265⟩,Z1204,(R u37 Z1978 37),(R (R Z2997 u106 106) u121 121)⟩,⟨(R (R Z509 u73 73) u106 106),Z1357,(R (R Z2272 u106 106) u107 107),Z3273⟩,⟨Z786,Z1530,(R u49 Z2579 49),Z3455⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1003,Z1677,Z2805⟩,⟨⟨Z308,(R (R (R Z6110 u43 43) u102 102) u107 107),Z308,Z308⟩,Z1220,Z2039,Z3076⟩,⟨Z571,Z1419,Z2435,Z3295⟩,⟨Z808,Z1557,(R u113 Z2616 113),Z3531⟩⟩,⟨⟨⟨Z153,Z3875,Z153,Z153⟩,Z1044,Z1794,Z2864⟩,⟨Z367,Z1242,(R (R Z2077 u102 102) u103 103),Z3176⟩,⟨Z621,Z1441,(R (R Z2483 u110 110) u111 111),Z3311⟩,⟨Z826,Z1580,Z2645,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,Z928,Z1616,Z2734⟩,⟨⟨Z183,(R (R (R Z5242 u43 43) u103 103) u107 107),Z183,Z183⟩,Z1172,Z1889,Z2962⟩,⟨Z473,Z1338,Z2238,(R (R Z3261 u111 111) u125 125)⟩,⟨(R (R Z774 u77 77) u111 111),Z1503,(R u113 Z2552 113),Z3394⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1653,(R (R Z2781 u102 102) u117 117)⟩,⟨⟨Z284,(R (R (R Z5982 u43 43) u102 102) u107 107),Z284,Z284⟩,Z1208,(R u37 Z1988 37),Z3008⟩,⟨Z518,Z1382,Z2342,Z3277⟩,⟨Z790,Z1534,(R u49 Z2589 49),Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1011,Z1746,Z2820⟩,⟨⟨Z318,(R (R (R (R Z6135 u43 43) u103 103) u106 106) u107 107),Z318,Z318⟩,Z1230,Z2043,Z3097⟩,⟨Z589,Z1423,Z2455,Z3299⟩,⟨Z812,Z1561,Z2633,Z3539⟩⟩,⟨⟨⟨Z157,Z3879,Z157,Z157⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1832 u97 97) u103 103) u107 107),Z2876⟩,⟨Z377,Z1246,(R u41 Z2118 41),(R (R Z3205 u110 110) u125 125)⟩,⟨Z694,Z1445,(R u49 Z2490 49),Z3333⟩,⟨Z896,Z1587,Z2660,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,Z1624,Z2748⟩,⟨⟨Z247,(R Z5444 u102 102),Z247,Z247⟩,Z1187,(R u37 Z1927 37),Z2966⟩,⟨Z477,Z1344,Z2242,Z3265⟩,⟨Z778,(R (R Z1517 u77 77) u125 125),(R u113 Z2556 113),Z3432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3782,(R u1 Z101 1),(R u1 Z101 1)⟩,Z972,Z1660,Z2787⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z6048 u103 103),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1212,(R u37 Z1992 37),Z3034⟩,⟨Z544,Z1410,Z2347,Z3281⟩,⟨Z794,Z1538,(R u113 Z2602 113),Z3509⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,Z1015,Z1751,(R (R Z2836 u103 103) u117 117)⟩,⟨⟨Z332,(R (R (R Z6146 u43 43) u103 103) u107 107),Z332,Z332⟩,Z1234,Z2047,Z3102⟩,⟨Z604,Z1427,Z2459,Z3303⟩,⟨Z816,Z1565,Z2637,Z3564⟩⟩,⟨⟨⟨Z161,(R (R (R Z4178 u43 43) u102 102) u107 107),Z161,Z161⟩,Z1119,Z1859,Z2887⟩,⟨Z395,Z1255,(R u41 Z2122 41),(R Z3210 u110 110)⟩,⟨(R (R Z720 u77 77) u110 110),Z1449,(R u49 Z2523 49),Z3337⟩,⟨Z900,Z1591,Z2664,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41539 ok41539)
