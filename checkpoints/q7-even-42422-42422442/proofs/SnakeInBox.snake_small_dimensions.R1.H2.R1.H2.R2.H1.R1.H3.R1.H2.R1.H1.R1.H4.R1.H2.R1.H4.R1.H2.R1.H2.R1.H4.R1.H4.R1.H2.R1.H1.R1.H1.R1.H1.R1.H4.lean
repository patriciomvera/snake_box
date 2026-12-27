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
private def s47311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (lf 123705863954577) (lf 1548349) (lf 7852564517)) (node (node (lf 92918464454791) (lf 3457353) (lf 92918464454791) (lf 92918464454791)) (lf 31339370061863) (lf 140200551866543) (lf 136905372803241)) (node (node (lf 97317584773263) (lf 864774696439644184) (lf 97317584773263) (lf 97317584773263)) (lf 35737416622097) (lf 119311039013063) (lf 8892402629997261095088)) (node (lf 7969822190145161576584) (lf 93696104730988573316399126) (lf 581655) (lf 70927023824991))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 106115557187757) (lf 7986815079)) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 96716463925156082222497824) (lf 139104396091621)) (node (node (lf 29138736029701) (lf 12214435894) (lf 29138736029701) (lf 29138736029701)) (lf 132503030849709) (lf 7315497029) (lf 136355885383860)) (node (lf 103364831715468) (lf 31339772813353) (lf 136904298930329) (lf 70927023841377))) (node (node (node (lf 2617368583) (lf 3424553) (lf 2617368583) (lf 2617368583)) (lf 125905424130181) (lf 35738356244535) (lf 16577781959)) (node (node (lf 94567664820356) (lf 3539303) (lf 94567664820356) (lf 94567664820356)) (lf 103915460010125) (lf 9445602263833815416992) (lf 69826438094895)) (node (node (lf 2080563207) (lf 15033172046) (lf 2080563207) (lf 2080563207)) (lf 132504104607889) (lf 53331750412361) (lf 139654621749430)) (node (lf 104464343359630) (lf 66524816023593) (lf 8523604047) (lf 70926620958785))) (node (node (node (lf 13745036271623) (lf 3522869) (lf 13745036271623) (lf 13745036271623)) (lf 56628003266567) (lf 69823216672799) (lf 57731139051561)) (node (node (lf 96217938927759) (lf 3539321) (lf 96217938927759) (lf 96217938927759)) (lf 91277957943850287122137102) (lf 56629748359175) (lf 111225898279995991999184944)) (node (lf 84628054144109948558278664) (lf 101716973740197) (lf 132506252353737) (lf 9445854497302812360888)) (node (lf 53328528777241) (lf 101716973658265) (lf 123709555343520) (lf 141304224686273)))) (node (node (node (node (lf 872488965) (lf 3457287) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 68723839311931) (lf 16443580645)) (node (node (lf 110512261111943) (lf 3440973) (lf 110512261111943) (lf 110512261111943)) (lf 89464347826477860678582308) (lf 140200551833759) (lf 9150666052578913616040)) (node (node (lf 114910844559501) (lf 10469621788) (lf 114910844559501) (lf 114910844559501)) (lf 26941055115281) (lf 8560262142083443769540) (lf 2007157)) (node (lf 15944730714125) (lf 135802102669463) (lf 6510288969) (lf 115457138711701987074490430))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (lf 29139809902597) (lf 139100906021021) (lf 7449927751)) (node (node (lf 24740957921293) (lf 3440993) (lf 24740957921293) (lf 24740957921293)) (lf 12483657899) (lf 96718788228421268019740704) (lf 131957302001836)) (node (node (lf 99516071190661) (lf 12885524544) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 7315496973) (lf 8523817079)) (node (lf 34636696838159) (lf 35737953558553) (lf 136354476007576) (lf 70927023808577))) (node (node (node (lf 9597689991) (lf 3391789) (lf 9597689991) (lf 9597689991)) (lf 125906229436549) (lf 35738356211759) (lf 1908841)) (node (node (lf 25839664226311) (lf 3441009) (lf 25839664226311) (lf 25839664226311)) (lf 8707709976289488486564) (lf 55530236715013) (lf 140203773452463)) (node (node (lf 100615985504407) (lf 16643981390) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 53331750412305) (lf 70926621122617)) (node (lf 18144022470681) (lf 101717107974313) (lf 1843297) (lf 141304359002337))) (node (node (node (lf 40133852209159) (lf 3506487) (lf 40133852209159) (lf 40133852209159)) (lf 96218610196615) (lf 106115691405471) (lf 132506789404873)) (node (node (lf 95668115988614) (lf 3359103) (lf 95668115988614) (lf 95668115988614)) (lf 8781442908838841073806) (lf 6912794631) (lf 111225898279994892218925104)) (node (lf 84628054252200188107194376) (lf 134702859460773) (lf 131956429430984) (lf 9445854496202495295672)) (node (lf 35736342700049) (lf 136902151184553) (lf 23757373540) (lf 141303956119745)))) (node (node (node (node (lf 1409392645) (lf 3375377) (lf 1409392645) (lf 1409392645)) (lf 106113677861009) (lf 68723839311925) (lf 15906676933)) (node (node (lf 92919001325701) (lf 3440975) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678565896) (lf 35738356228145) (lf 62129722662957)) (node (node (lf 7674566190327676371080) (lf 11274911784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672337) (lf 8560262142083443769480) (lf 68727329300533)) (node (lf 51129237020685) (lf 105015642742935) (lf 5973286937) (lf 140754603131118))) (node (node (node (lf 13221798021) (lf 3359007) (lf 13221798021) (lf 13221798021)) (lf 55528894341157) (lf 106115557073053) (lf 108203214782563847118569510)) (node (node (lf 42333143932933) (lf 3539297) (lf 42333143932933) (lf 42333143932933)) (lf 90671650296583557193433100) (lf 106115691389089) (lf 62129856897103)) (node (node (lf 98966516703364) (lf 639052) (lf 98966516703364) (lf 98966516703364)) (lf 97318390276241) (lf 7449747535) (lf 8523800679)) (node (lf 86441664369572614550798350) (lf 66524279136281) (lf 68725987057693) (lf 70926889590897))) (node (node (node (lf 10134610055) (lf 3359023) (lf 10134610055) (lf 10134610055)) (lf 30239724216359) (lf 69823350956079) (lf 66527500755017)) (node (node (lf 43433863553039) (lf 3539313) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488437388) (lf 13423386756) (lf 139654017630382)) (node (lf 100066162573463) (lf 12483723443) (lf 44535388905489) (lf 113643491687329514818043960)) (node (lf 18144022437905) (lf 106115288719513) (lf 106390194929471084095471648) (lf 141304358969537))) (node (node (node (lf 40133315338245) (lf 3440961) (lf 40133315338245) (lf 40133315338245)) (lf 127004935774343) (lf 140200686117047) (lf 128108608430249)) (node (node (lf 82209907356971112272592904) (lf 3506559) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1450033) (lf 15436669062) (lf 141303419347177)) (node (lf 119309428007063) (lf 9002839869819446395028) (lf 778329) (lf 141304224719085)) (node (lf 88521357631641) (lf 34638710399003) (lf 7315726437) (lf 3416479)))) (node (node (node (node (lf 4630683653) (lf 3490065) (lf 4630683653) (lf 4630683653)) (lf 7084274890716363292816) (lf 33538661785629) (lf 15369543845)) (node (node (lf 110512261177481) (lf 3359063) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 70922862567457) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 11677564974) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 6241787981) (lf 136905641205941)) (node (lf 85837127663781805736230924) (lf 9076653869361651826838) (lf 66526963769369) (lf 140204243271870))) (node (node (node (lf 1543577607) (lf 3522847) (lf 1543577607) (lf 1543577607)) (lf 95119098552453) (lf 139100905971885) (lf 15638257831)) (node (node (lf 95117487743109) (lf 3359079) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 7121298999747529801888) (lf 62129856700463)) (node (node (lf 2080579607) (lf 16107044940) (lf 2080579607) (lf 2080579607)) (lf 132503030833297) (lf 6375989263) (lf 140204444672183)) (node (lf 105014166282391) (lf 31339638497305) (lf 6510338079) (lf 70926889525313))) (node (node (node (lf 13355901063) (lf 3522863) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 34638576082975) (lf 62129454227529)) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (lf 61027123585063) (lf 56630151028807) (lf 70926084186217)) (node (lf 31338296188949) (lf 64325524332597) (lf 62128917192777) (lf 136905775325369)) (node (lf 53328528793617) (lf 136901614297241) (lf 123709622460577) (lf 141304224751857))) (node (node (node (lf 22541666230281) (lf 3547567) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298439) (lf 105015911309487) (lf 136904835899593)) (node (node (lf 82209907429036952849055752) (lf 8993210374) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695688749) (lf 99135754491495030974873608) (lf 141303419314353)) (node (lf 6789122479188201341064) (lf 93696104730989123407855654) (lf 778311) (lf 1153060609204256956)) (node (lf 88521357598865) (lf 104466222637234) (lf 7852630117) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3358983) (lf 1106053) (lf 1106053)) (lf 123708011454623) (lf 35738222026805) (lf 6778560549)) (node (node (lf 110510650499207) (lf 3490121) (lf 110510650499207) (lf 110510650499207)) (lf 31339370061861) (lf 140200551866527) (lf 132506789159081)) (node (node (lf 114909770817679) (lf 10201169944) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446959) (lf 128107668971721) (lf 9445818464107209818288)) (node (lf 7969822190145161560200) (lf 101717107957911) (lf 974871) (lf 70927023726655))) (node (node (node (lf 11074084997) (lf 3473689) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 106115557187741) (lf 7047274567)) (node (node (lf 15944059559941) (lf 3318163) (lf 15944059559941) (lf 15944059559941)) (lf 32438747504683) (lf 96718788228421268288241712) (lf 132507057823917)) (node (node (lf 29139004465157) (lf 12214452278) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 5167947789) (lf 138554908639412)) (node (lf 103364630315148) (lf 31339772813337) (lf 136903761928345) (lf 70927023841345))) (node (node (node (lf 2617434119) (lf 3457321) (lf 2617434119) (lf 2617434119)) (lf 99517413499013) (lf 35738356244527) (lf 16577781927)) (node (node (lf 94568470126724) (lf 3285391) (lf 94568470126724) (lf 94568470126724)) (lf 130304812884133) (lf 1613893) (lf 140203907735783)) (node (node (lf 3691241495) (lf 15301640270) (lf 3691241495) (lf 3691241495)) (lf 7084346957107568115856) (lf 62127843434569) (lf 136356019617974)) (node (lf 855771900802154638) (lf 66524816023577) (lf 6375989279) (lf 70926084087873))) (node (node (node (lf 22541129293831) (lf 3359031) (lf 22541129293831) (lf 22541129293831)) (lf 56628540137479) (lf 69823216607263) (lf 66528037642313)) (node (node (lf 96217938911367) (lf 3391869) (lf 96217938911367) (lf 96217938911367)) (lf 105015105872015) (lf 6912860231) (lf 111225344864161882050265136)) (node (lf 84628054252200188107210772) (lf 103916265447589) (lf 123709085524113) (lf 9445854497302812229816)) (node (lf 35736342732817) (lf 136901614280873) (lf 140752589619360) (lf 141304224555201)))) (node (node (node (node (lf 1409359877) (lf 3490055) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 68723570860061) (lf 15638241477)) (node (node (lf 84122371432581) (lf 3457357) (lf 84122371432581) (lf 84122371432581)) (lf 89464347790445215167578120) (lf 140200551768223) (lf 1941613)) (node (node (lf 114910844559497) (lf 10603823134) (lf 114910844559497) (lf 114910844559497)) (lf 62125695672361) (lf 7969930299079227113608) (lf 68727597867109)) (node (lf 33537319477269) (lf 135802505322675) (lf 8120967257) (lf 115457101795695841518534718))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 106115557138605) (lf 7449927719)) (node (node (lf 42333143965709) (lf 3473761) (lf 42333143965709) (lf 42333143965709)) (lf 12483674283) (lf 96718788228420168508112928) (lf 138554371768492)) (node (node (lf 99516339626117) (lf 12885540928) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607919) (lf 100344827939109294114897932) (lf 8121147495)) (node (lf 86440483642843358226989070) (lf 66524816023607) (lf 136354006106264) (lf 70927023743073))) (node (node (node (lf 10134560903) (lf 3440941) (lf 10134560903) (lf 10134560903)) (lf 1026915284316102788) (lf 35738356211743) (lf 66528037642343)) (node (node (lf 43431850270727) (lf 3457393) (lf 43431850270727) (lf 43431850270727)) (lf 8707655931444491223180) (lf 55530505150469) (lf 139654084813030)) (node (node (lf 100615582834823) (lf 16912449614) (lf 100615582834823) (lf 100615582834823)) (lf 32439284441139) (lf 62127843434513) (lf 113643749955258445950943320)) (node (lf 18144022470673) (lf 101717107974297) (lf 106390194929471084095537232) (lf 141304359002305))) (node (node (node (lf 40134925950983) (lf 3522871) (lf 40134925950983) (lf 40134925950983)) (lf 127005338443943) (lf 140200686117051) (lf 132506789404841)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 8781505959783715651726) (lf 127007083520135) (lf 141303419363565)) (node (lf 101715094462613) (lf 6936804533563976614036) (lf 123159329702032) (lf 69827377979451)) (node (lf 53328528744465) (lf 136902151184537) (lf 1892581) (lf 141303419248833)))) (node (node (node (node (lf 2483134469) (lf 3408145) (lf 2483134469) (lf 2483134469)) (lf 123705863905425) (lf 35738221912093) (lf 15906676901)) (node (node (lf 110511187370117) (lf 3457359) (lf 110511187370117) (lf 110511187370117)) (lf 128104447402149) (lf 70922862583865) (lf 68727060930637)) (node (node (lf 7674638247921714299016) (lf 11274928168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 8560262142083443753096) (lf 1675407238955302964)) (node (lf 85835946946058649289785356) (lf 7010591510958326464662) (lf 8120901657) (lf 140754603131070))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357404677) (lf 139101174472877) (lf 16040927463)) (node (node (lf 42334217674757) (lf 3260771) (lf 42334217674757) (lf 42334217674757)) (lf 90673421238059478307651620) (lf 106115691323553) (lf 62129856897071)) (node (node (lf 1237015) (lf 15033172044) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 5436465167) (lf 8523800631)) (node (lf 86441664369572614550765582) (lf 35737953542185) (lf 68725718491165) (lf 70926889590881))) (node (node (node (lf 11208351879) (lf 3440943) (lf 11208351879) (lf 11208351879)) (lf 25841275035655) (lf 69823350956063) (lf 66527500754985)) (node (node (lf 25840603750407) (lf 3277173) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 15302434948) (lf 1974385)) (node (lf 100065759912070) (lf 12483739827) (lf 62128917192781) (lf 113643749955258445145505848)) (node (lf 35736342749209) (lf 136902151184567) (lf 106390194929471083827036192) (lf 141304358904033))) (node (node (node (lf 22541666164741) (lf 3473729) (lf 22541666164741) (lf 22541666164741)) (lf 100617059360903) (lf 106115691307167) (lf 136905372803301)) (node (node (lf 82209907429028706310520840) (lf 3539327) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941189365801) (lf 1646665) (lf 141303419347153)) (node (lf 119307280490633) (lf 9002857884217955877012) (lf 729159) (lf 141304224653501)) (node (lf 88521357631633) (lf 34638576115739) (lf 7852597349) (lf 3424517)))) (node (node (node (node (lf 4630814725) (lf 3522833) (lf 4630814725) (lf 4630814725)) (lf 8264866511433774596240) (lf 68723570810909) (lf 9003074085041038983332)) (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 35737953509409) (lf 68726792429613)) (node (node (lf 1220629) (lf 11677581358) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 7315529805) (lf 139104664461493)) (node (lf 103914386137229) (lf 9076653868811560468630) (lf 66526426767385) (lf 2105473))) (node (node (node (lf 2617319431) (lf 3309863) (lf 2617319431) (lf 2617319431)) (lf 125905692598437) (lf 139100905971869) (lf 16577847527)) (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 9445602264933595545776) (lf 69826438291535)) (node (node (lf 1677910023) (lf 16643981388) (lf 1677910023) (lf 1677910023)) (lf 106114751733905) (lf 7449731087) (lf 136905775440055)) (node (lf 105014031999119) (lf 66524279119913) (lf 69825498701903) (lf 70926889394241))) (node (node (node (lf 13356032135) (lf 3375413) (lf 13356032135) (lf 13356032135)) (lf 56627600613383) (lf 69823216705567) (lf 62129454227497)) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 91276186993368266130636814) (lf 43435608825863) (lf 70926084153393)) (node (lf 31338296188937) (lf 93089501971846011145191444) (lf 53331750363153) (lf 141303956283577)) (node (lf 53330676293663) (lf 106115288703145) (lf 141302345441441) (lf 141304224751841))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (lf 1035923583082487942) (lf 105015911309471) (lf 136904835899561)) (node (node (lf 97316511015053) (lf 8993226758) (lf 97316511015053) (lf 97316511015053)) (lf 35737416622121) (lf 99135754527523827993837576) (lf 141303419117745)) (node (lf 7969714099905612644488) (lf 93696104730989123407855638) (lf 974943) (lf 140754468896956)) (node (lf 106113677910169) (lf 104466222637226) (lf 7315693637) (lf 3490053))))) (node (node (node (node (node (lf 1097860) (lf 3383707) (lf 1097860) (lf 1097860)) (lf 88521223381137) (lf 35738222026797) (lf 107598678076773038304034852)) (node (node (lf 92919001325703) (lf 3539273) (lf 92919001325703) (lf 92919001325703)) (lf 31339370061833) (lf 105015642808479) (lf 136904835670185)) (node (node (lf 114910844559503) (lf 10201186328) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688721) (lf 128107132035209) (lf 9445818464106941382832)) (node (lf 32437673631771) (lf 105015777091735) (lf 12618104422856315682838) (lf 69826975227967))) (node (node (node (lf 13221568645) (lf 3490073) (lf 13221568645) (lf 13221568645)) (lf 24741763391493) (lf 139100906021045) (lf 7047274535)) (node (node (lf 24740152582149) (lf 3375457) (lf 24740152582149) (lf 24740152582149)) (lf 102816082665643) (lf 96718788228421268288241696) (lf 139104396091565)) (node (node (lf 86321931657349) (lf 12482871354) (lf 86321931657349) (lf 86321931657349)) (lf 97318524493969) (lf 7315628109) (lf 2023543)) (node (lf 1302559) (lf 66524279136309) (lf 136354476007624) (lf 70927023808625))) (node (node (node (lf 4765048839) (lf 3506473) (lf 4765048839) (lf 4765048839)) (lf 125906229502117) (lf 35738356244511) (lf 15503777959)) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (lf 130304812884109) (lf 55530505183301) (lf 132507192058031)) (node (node (lf 3691175943) (lf 15435874382) (lf 3691175943) (lf 3691175943)) (lf 8855301943827497320616) (lf 44535523123217) (lf 139654554501302)) (node (lf 104464276177038) (lf 66524279021593) (lf 8523603999) (lf 141304359002361))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 40133315338247) (lf 40133315338247)) (lf 10847144912193109417990) (lf 106115691405495) (lf 62129453998121)) (node (node (lf 86871083442310) (lf 3416479) (lf 86871083442310) (lf 86871083442310)) (lf 7010555477762724118670) (lf 5302181895) (lf 111225898279995991998988336)) (node (lf 84628054252196339615170568) (lf 101716973625493) (lf 132505178546321) (lf 9187586568371679461560)) (node (lf 53328528777233) (lf 136901614280857) (lf 140752589553824) (lf 141303956250849)))) (node (node (node (node (lf 2483101701) (lf 3522823) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 35738221977645) (lf 15638241445)) (node (node (lf 92918464454789) (lf 3539277) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826474012186542088) (lf 9371810785588751548574) (lf 68727060930661)) (node (node (lf 114910844690577) (lf 10603839518) (lf 114910844690577) (lf 114910844690577)) (lf 35737416605713) (lf 8560226109437932765320) (lf 68727597867061)) (node (lf 51129505521685) (lf 135801968418983) (lf 6510288921) (lf 141304358953151))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 106115557138589) (lf 7986798631)) (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (lf 1417261) (lf 106115691421881) (lf 1957999)) (node (node (lf 85772108734596) (lf 13422395464) (lf 85772108734596) (lf 85772108734596)) (lf 132503030849681) (lf 5436465223) (lf 66528440279095)) (node (lf 86441664234464075638292494) (lf 31339772715033) (lf 68725987057741) (lf 70927023743041))) (node (node (node (lf 11208302727) (lf 3506477) (lf 11208302727) (lf 11208302727)) (lf 1026919682631049348) (lf 69823350956087) (lf 62129454243913)) (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 125907571875973) (lf 131957436235950)) (node (node (lf 100615985488007) (lf 17046683726) (lf 100615985488007) (lf 100615985488007)) (lf 102816619602099) (lf 53331750395977) (lf 113643749955258445950943288)) (node (lf 35736342749213) (lf 136901614297269) (lf 106389051217826615441096736) (lf 141304358969585))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707719) (lf 106115691372719) (lf 136904835915977)) (node (node (lf 26940249612301) (lf 3441023) (lf 26940249612301) (lf 26940249612301)) (lf 8781505959783715618958) (lf 15436677319) (lf 141303419363561)) (node (lf 119307280507029) (lf 9002857885867424759972) (lf 131955422724240) (lf 114852565098911132447113276)) (node (lf 53330676293657) (lf 136901614182553) (lf 1884388) (lf 3375365)))) (node (node (node (node (lf 4630618117) (lf 3440913) (lf 4630618117) (lf 4630618117)) (lf 123708011454617) (lf 68723839311917) (lf 16443547845)) (node (node (lf 110512261111941) (lf 3490127) (lf 110512261111941) (lf 110512261111941)) (lf 6789194545579406164104) (lf 70922862583857) (lf 68727060930605)) (node (node (lf 7674638256168252850316) (lf 11543347244) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446953) (lf 647245) (lf 139104933028069)) (node (lf 85837127537679366701088780) (lf 9076653869361651925158) (lf 66526963769417) (lf 140754603065534))) (node (node (node (lf 1105927) (lf 3473695) (lf 1105927) (lf 1105927)) (lf 55528894275589) (lf 139101174472861) (lf 16577798375)) (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (lf 90673421184014633310388236) (lf 106115557105825) (lf 69826572574799)) (node (node (lf 17044108140551) (lf 15301640268) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766673) (lf 5302181903) (lf 7986798647)) (node (lf 86441664369572064459407374) (lf 35737953542169) (lf 6510338127) (lf 70926889590849))) (node (node (node (lf 13355835527) (lf 3457327) (lf 13355835527) (lf 13355835527)) (lf 56628003282983) (lf 34638576148527) (lf 57731273269289)) (node (node (lf 43432789794823) (lf 3375481) (lf 43432789794823) (lf 43432789794823)) (lf 61026184060967) (lf 1630279) (lf 62129856913489)) (node (lf 100066162565254) (lf 64324987412517) (lf 53331750395921) (lf 113643749955257345633878072)) (node (lf 53328528793625) (lf 101717107875993) (lf 106390194929469984315408416) (lf 141304358904001))) (node (node (node (lf 40133852209157) (lf 3506497) (lf 40133852209157) (lf 40133852209157)) (lf 127005875364007) (lf 140200686117039) (lf 132506789388489)) (node (node (lf 82209907429036952849072140) (lf 8858992644) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622125) (lf 99135754527527676485877828) (lf 141303419347121)) (node (lf 119309428072601) (lf 9002857885867424645268) (lf 974937) (lf 139104664527037)) (node (lf 106113677910173) (lf 34638576050203) (lf 7047258181) (lf 3449251)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375385) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8265006124671624773784) (lf 68723570745373) (lf 1892455)) (node (node (lf 7379454317793767399558) (lf 3473751) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8560118009301034123400) (lf 70922862534705) (lf 59930162339885)) (node (node (lf 15944596496389) (lf 12080218164) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783085) (lf 5436448781) (lf 138555110105316)) (node (lf 87971467526284) (lf 1515577) (lf 136904298930377) (lf 70927023841401))) (node (node (node (lf 4764803079) (lf 3375401) (lf 4764803079) (lf 4764803079)) (lf 99517145063557) (lf 139100905906333) (lf 16040911047)) (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125925) (lf 9445602264933595545760) (lf 69826438291503)) (node (node (lf 3691192343) (lf 16912449612) (lf 3691192343) (lf 3691192343)) (lf 132504104607913) (lf 100949364644900102929432590) (lf 140204310323383)) (node (lf 87971601760398) (lf 66524279119897) (lf 53332689936415) (lf 70926621089889))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239724199943) (lf 34638307647519) (lf 66527500738633)) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (lf 91277957943850287122169894) (lf 6912811079) (lf 70926083956785)) (node (lf 48932092911641) (lf 93091568025198314593337380) (lf 62127843385361) (lf 136905641107641)) (node (lf 18143888220177) (lf 106115288703129) (lf 141302345375905) (lf 141304224751809))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 40134926016521) (lf 40134926016521)) (lf 1035927981531652230) (lf 140200551866551) (lf 128108474212521)) (node (node (lf 114908697059469) (lf 9664299024) (lf 114908697059469) (lf 114908697059469)) (lf 26941189333009) (lf 99135754527527676485877768) (lf 9445818464107210014928)) (node (lf 7969822190145161576596) (lf 93696104703966975552176150) (lf 778263) (lf 140754468831420)) (node (lf 123705863954585) (lf 103366643826858) (lf 7315693605) (lf 3514795))))) (node (node (node (node (node (lf 1089541) (lf 3424519) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 35738222026781) (lf 15906709733)) (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (lf 89462576903014139050622984) (lf 140200551833775) (lf 9150666052579047833768)) (node (node (lf 114909770817677) (lf 10469605404) (lf 114909770817677) (lf 114909770817677)) (lf 35737416605737) (lf 128107668906121) (lf 9445818463007429755056)) (node (lf 1286173) (lf 135802505339063) (lf 1777753) (lf 115457138711704186097745982))) (node (node (node (lf 10000375941) (lf 3522841) (lf 10000375941) (lf 10000375941)) (lf 55528357437477) (lf 139100906021037) (lf 7986864231)) (node (node (lf 42332338626565) (lf 3408225) (lf 42332338626565) (lf 42332338626565)) (lf 11678351531) (lf 96718788228421268288176160) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 12482887738) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 6241755149) (lf 69827109511271)) (node (lf 18144022421519) (lf 35737953558569) (lf 123159866572952) (lf 70927023808609))) (node (node (node (lf 79187223900077411688054791) (lf 3522857) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 125905692565637) (lf 69823350956091) (lf 9076870068535266164902)) (node (node (lf 17043571204103) (lf 3408241) (lf 17043571204103) (lf 17043571204103)) (lf 6936768500368374268044) (lf 42336097181701) (lf 140203907735727)) (node (node (lf 87421443301511) (lf 16107044942) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497320592) (lf 62128917192783) (lf 2039929)) (node (lf 1318945) (lf 106115288719541) (lf 69825364353055) (lf 141304359002353))) (node (node (node (lf 22541666164743) (lf 3473719) (lf 22541666164743) (lf 22541666164743)) (lf 100617059377319) (lf 106115691405487) (lf 136905372803303)) (node (node (lf 95667176464518) (lf 3441021) (lf 95667176464518) (lf 95667176464518)) (lf 8781505959783715651750) (lf 56630151012359) (lf 111225898279995991730552880)) (node (lf 84628054252200188107210760) (lf 103915996881045) (lf 132506252353681) (lf 9445854497302006923448)) (node (lf 53330676293661) (lf 106115288604825) (lf 843877) (lf 141303956250817)))) (node (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 35738221977629) (lf 16443613413)) (node (node (lf 110510650499205) (lf 3359055) (lf 110510650499205) (lf 110510650499205)) (lf 89464347826477860678582280) (lf 1581121) (lf 62129722662989)) (node (node (lf 6493974569610265067656) (lf 810740297138339880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 8560262138234951729288) (lf 66528306044981)) (node (lf 51129505521677) (lf 135801968418967) (lf 8120901705) (lf 140204310388927))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (lf 29140078338053) (lf 139101174472885) (lf 6912794663)) (node (node (lf 24740957888517) (lf 3514795) (lf 24740957888517) (lf 24740957888517)) (lf 33538393350181) (lf 106115691421873) (lf 69826572574823)) (node (node (lf 98966248267908) (lf 13422411848) (lf 98966248267908) (lf 98966248267908)) (lf 106114751766697) (lf 6376005711) (lf 8121147447)) (node (lf 86441664369572614550798358) (lf 66524279136297) (lf 53332555702301) (lf 70927023611969))) (node (node (node (lf 13355786375) (lf 3522861) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 35738356146207) (lf 62129454243881)) (node (node (lf 43432789811215) (lf 3506545) (lf 43432789811215) (lf 43432789811215)) (lf 8707709974640019669132) (lf 15302459589) (lf 139654084812974)) (node (lf 86871620378758) (lf 12215287987) (lf 62127843418185) (lf 113643749955258445950812216)) (node (lf 53328528793629) (lf 106115288719529) (lf 106390194929471084095537184) (lf 141304358969569))) (node (node (node (lf 22541129293829) (lf 3408193) (lf 22541129293829) (lf 22541129293829)) (lf 127005875314855) (lf 106115691372703) (lf 136904835915945)) (node (node (lf 82208726765350394861289480) (lf 3473791) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 8781505959233624260750) (lf 13423403142) (lf 132507191877809)) (node (lf 119307817394327) (lf 9002857885867424759956) (lf 131956429430928) (lf 114852675792886373586534460)) (node (lf 53330676293649) (lf 9150449853405433594024) (lf 1876069) (lf 3391749)))) (node (node (node (node (lf 2483200005) (lf 3457297) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 68723839311901) (lf 16443547813)) (node (node (lf 92919001391241) (lf 3539279) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123428) (lf 35738222010417) (lf 62129722466349)) (node (node (lf 7674638256168252850312) (lf 11543363628) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 5436448837) (lf 139104933028021)) (node (lf 85837127663781805736280076) (lf 9076626847213796245654) (lf 53332287234073) (lf 1153061708850118846))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1006706695) (lf 1006706695)) (lf 99517413531813) (lf 103915996946589) (lf 15638257863)) (node (node (lf 86321394720901) (lf 3424613) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307651596) (lf 141300197695649) (lf 69826572574767)) (node (node (lf 30238650343447) (lf 15435874380) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 7449862223) (lf 140204444672231)) (node (lf 88521357582479) (lf 66524816023605) (lf 8523620447) (lf 70926889525345))) (node (node (node (lf 11208417415) (lf 3506479) (lf 11208417415) (lf 11208417415)) (lf 30239321546759) (lf 69823216705591) (lf 66528037642341)) (node (node (lf 43433863536647) (lf 3408249) (lf 43433863536647) (lf 43433863536647)) (lf 34637904994319) (lf 5302198343) (lf 70926084202545)) (node (lf 1253401) (lf 33538930286613) (lf 62127843418129) (lf 141303956299961)) (node (lf 35736342749201) (lf 136901614297257) (lf 141302345441489) (lf 141304358772929))) (node (node (node (lf 40134925950981) (lf 3522881) (lf 40134925950981) (lf 40134925950981)) (lf 127005338427527) (lf 140200686117023) (lf 132506789388457)) (node (node (lf 82209907429036952849072136) (lf 8859009028) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189365777) (lf 99135164195684672269221896) (lf 132507057660081)) (node (lf 119309428007049) (lf 1499191) (lf 729111) (lf 140754468897004)) (node (lf 123705863954589) (lf 32439015923739) (lf 7047258149) (lf 3457285)))) (node (node (node (node (lf 9463472261) (lf 3408153) (lf 9463472261) (lf 9463472261)) (lf 8265006124671624773776) (lf 106115557187765) (lf 7449944167)) (node (node (lf 7379454317793767399556) (lf 3490135) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8560118009301034107016) (lf 70922862534689) (lf 68726792233005)) (node (node (lf 29139004497941) (lf 12080234548) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526737) (lf 6241755205) (lf 138555110105268)) (node (lf 103364831715476) (lf 35737953558581) (lf 123709622395033) (lf 70927023841393))) (node (node (node (lf 1543626759) (lf 3408169) (lf 1543626759) (lf 1543626759)) (lf 125906229469349) (lf 1564735) (lf 16040911015)) (node (node (lf 85771571798148) (lf 3506535) (lf 85771571798148) (lf 85771571798148)) (lf 130303739125901) (lf 9445602264933327044768) (lf 61029808201775)) (node (node (lf 30238650327047) (lf 17046683724) (lf 30238650327047) (lf 30238650327047)) (lf 132503030800529) (lf 1712209) (lf 139654621749478)) (node (lf 104464343359638) (lf 35737953443865) (lf 69825498701855) (lf 70926621089857))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 69823216672815) (lf 66527500738601)) (node (node (lf 96216999387271) (lf 3506553) (lf 96216999387271) (lf 96216999387271)) (lf 91277957880799342247591950) (lf 4899528711) (lf 111225898279995991999184976)) (node (lf 84626873552489231146975240) (lf 93091568025198314593222676) (lf 62128917192721) (lf 141303956054201)) (node (lf 35736342732825) (lf 136902151184565) (lf 140752589619408) (lf 141304224686305))) (node (node (node (lf 84122371432583) (lf 3424585) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 105015911243935) (lf 136905372803273)) (node (node (lf 88520417992841) (lf 9664315408) (lf 88520417992841) (lf 88520417992841)) (lf 62125695688745) (lf 99135754527527676485861384) (lf 9445818464107210014896)) (node (lf 7969822186296669536392) (lf 93696104730989123407757334) (lf 974919) (lf 139104597409980)) (node (lf 106113677910161) (lf 104466155454634) (lf 7852564549) (lf 3522821))))))
set_option maxRecDepth 524288 in
private def p47311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c2527c0df04e60172526c7f910a9292e4758850949311c41cc4a4784220f440bc4a458f1223ce40088f2948308445204a43842a29061e88180947f08440bc4a3d9472174a51dc4710f2d28e63a98a37942622a251ac8e511ad0bae15282ea946728ac4184a318e2e0dd2517c6e9145b20044684a2b91d62352511ca230a1528a6285860b0a21289e40288310359289621583749447144430584d294430dfc3fe8868943f284c40a46758cea17b250ec44b0f8612a250dc7fd10e9286606f8329021d277e4ef8850942f21d450ac8af115925564aa87529427236c46c49e990aa27a42544a118952283e4ef8862941b20cc46d889a9417084c0c04a0990a2281e47588c4940b25744214a038dd2280643f89ff91b623224fec66b0cee17b24fdc6670ce617b24fcc33d053927de237839893eb0f9c0c049f38ce227c6269850c93df119c18e82a505cd0b6e22182a305b527b60d98831100a204440e80f1002205824f5c81713d3233443949e791d620c24f2c04701de27264e4880293c7050c22581b30952278641889df91d621b24eec7370cda1d9a4edc8e510b9276633d87190ec9275e342850f0eca185426949d581ee274e29e881113a323ac44749cf81de273641889c991d620424e3c4c7014e13fc4bd80f0936303c44d0c97b09f92606077853301f1256e041808f00091bd62da85490ba6261c07b46f3847a023401946f1878201bc14844258232012408a43639086092e46688dc83730c544ab40ff81fe179c28a870f0be617e438587090bde24dc49e8939123a255c178824b08721dfc3bd83631252256c18a830311fa244448c8237037209ac00288f9011a139414c82950ce20f2449689210b1e150c4df85370dbd06e611b808104e2037c14c82950c6618dc1e483e105d20bb402e82bf02a206e408743638a2a1f2c3f1893f12661ad42a386de8497145449c89150d5225643bf842f125103fe2f385150e1e17cc30085f90e161c242f780ff1362000449b893d123a134c47c89b51252092c2008439084a10ec48a8925120e02bc1b1891107820c1c15c88490fe220fc43782911302017c03b806f126624b447e856709d626821b1c4010a2a09c433586f10de623f419f829906c60a72379c1e3061a0ae442487f110de12ac253839d08860a7419389188de3145402f8081011223f4496854503c61bae18680f905720d96409836191ca2122125c5150e121c2c49e870f123a179c4da892901fe26c400088f90bde134c49b85f30c0217fc3bf877b0d4a1bc437587df0f8e1bcc37a8915126624fc2da858b0e522724488827106ca092c1b08081010a271c0608903023a272e0d1890686c30a641b0829c9393000447c83c1060e1d4c46e87f910860a4402f8077125a13ac28643658236000428a88f904e2271c14c83650539271e000851511f2017c04088fd03de152418680a501f20dce00e881306df23943f7424b927e1ca43a3837306de092c1ce827107920f843a989210e82240c46a8647027a201426a89c5913216124e1c8d90ea52706137829c936f0eac4d7c72f0ea525564c688d881ff1c3c2f986010bfe17e438587090a2a179c4d789110a2a24dc49e891d0cd603fc49989b70b1616d4001851511f2139411e89bf124209bc1e4829705360bc44aa49bf87561cbc0a289bd8ea626ee2c288d5137323ac44c49558006145447c805f011a025447e892d019607bc2a4897c81ff08f433580030a2a23e449e87df0eee1dec3528401085e109421d8915125224941548907137203fc1ce83c30756240c4908091056709bc14d40ff8a2a24f43ef866b056617043948447094621b44378871100a1fc43fa88e9109223643c4895505721d4c35689190152161c135832705d223f42f180ff053126e6178830d05ea23f448c808d136709ac14c42b3927a1f7c4d9893f0e4a1cf431d89210f2a0acc1fbc2f1061a1c142b388fc8567051422084a310da21bc43888050fe21fd44188863109223641bd837f12aa0acc3a9804112320fdc2b881b50916242a4d7c5e70a2a000c38785f30c0217e43858709135e24dc49e891d11f224cc3ef87770ef61a94200842f084a24544948925060e0f044bf883f10821fc43fa884910e225542518919087e111c3628795127d1de621787e10ef126be001870f0e161c2428a893d123a23e44d789b7925226d621787e10ef526be1e084e50b1616d428a85f30c021c2c2f789af0e4a1ca42f689b3927a24fc36187c70f2126c628a88f4935f1d4c46a88dd100a1fe444c88430b0a26b60218039051926ae27d89a9908a269e457888292e325c43c449a5900222c24d1c333046e0b424d0c6690a19267e36187c70df926764c380f49337233440b4999905623944534997814603c24cac66b0d8a0c9c380499390922646472886e931f04740b4498d91b621c24c5c9670ba52626044850c930f205c46688aa930b1ff445689838b9e14bc2ea498183ce0f04255497f851200ec148497d81ee13e44bdc87f12f3236c40a4977902a25d646d884092e723944154971914a25be47588e892db173c4b5c82111b622a24b4c1f901d1259e454896591b621fa4b1c7070c661c0a4b0c16512bf22044aec8cd1045256e2a583190dd1256618789578dd214c43704955880a0a8c15949538606254635c86e6929f0cc411c80b905a1) (q (ReplayFast.packedGroup 6 0x2cfa5ebcbd70a79307e46d8890983b2d4c27e4b9d919a236c46588d91739306e1028125158a05240bc4c19860e10542554c17824a00123fcc5ad0d321fe42ea4c158cb2304e26f84f498230cc457f4c0f824e05e2606c44b028606ca605c691081a30263748a5d09452fde1928bf693a314f44e888a4980f0cfc14f4c05915204ec3fa4c038172044a600c1ef06262ffe2e98a1709512ff6476878897f71ae44a98bf98be21b925fbc0e1021d264e4c982b897eb2d2c1474bb7881e047c5db4b7781022dda584c25105e62c225f9c5830ea12fc6397874f8ea617cc3a74beb8cbe2faa5f7cb8d14d61b7a5f6c6df0bf21d2a5f5c70f07761d525f4c34b074a1cbc1ae885d0e9d2f9e042809100092cb63b78b2d114d2f965dc8164944f22940c28a268feb1fd4410816697c707842d885ce97c322844354bdf8282094c5eec0d3008d2f6e01b804105192f6629e84fd17af223c20cc8eb10f50d960f2841901520d9415c4bd5810a081c19d84c1052a015c02981790336043a51aca3511692006400888497a703e45e8c97910411fe6455852b0ff2222a5e7c4cb00392f3627f836f803a0dbc43e4193830a064a4ccc99903312a9655281b29053065c41481ae979706140d74bc9847a0a7a533c16714ce06ca5e3c0b702312f1621784c09787137c27d4bc1817604625dbc35f176e058a5dfc69112b12ef619d811697770ca40708b7e97730d7c5dbc9db103d2ed60e6840f09552ece4d582908fe31fc43f7801c976319841df822d16d92ebe0298116975b0144025811697571714394858497532de427e4ba7919a22025cfc65f173d2b465b08168956306740d08437025d20164028ad086e70dcc4c048a18b0a200445047fd8f7e195c18c83c31732208441287f50ffa232446f8ab10dd12e963fe882502c92e8e40088269743031c0784b9f8e1e1d425cec0ff0ea92e6e01780048e931d243744b6d96da059a5ccc1e902cd2e5e20a82b8972b1ca42e089bb0e9d2e4e08d816497231a0c04a8512971f22bc4124b8d8e161d2a5c5c7ad0d6a1b9a5c4c22b05212e1e23984be970b0c1406680f69707135c2998b8189fa17d427b4b7f822a007c08b4b7d8e161dba5bdc01d06de207a5bcc24b11012dde046800496eb26a41484b738ff2208c0b34b718cb213142a7868f0dd223243fa887f11b213d42bf875296df1ccc5084b6d940a0a425b5c82302bd2d7e039812116be0a425b4c7ad08a62c342544b679192233c3fa87fd10822064148801313012a6654c82e096cb13c42844b6384d20ba25b0c4a9131b26344104b5f940a057a5aec09316b7021c002485d946a21724c8c99111c52d66092818302f60f540aa4b5781be0c7c0894b398dd2181459c88c693ff27fc42049df93be0b825aac4f916a728043734b518176043a5a7c7891616128a5a6c363051d2d2e466884296930f645a3c14b03012d1640288b90c612c7e3188b1f0dbd2d0e2a386b116412d0635786e6940f281c4744b3f8d5e2c8259ec259074e112c5084b3b8522181441f8b3991ca22d259bc53b15f12cd607a800901ed2cce22583ab0951216e1a5840306b60dec54d885a9663206414887fd10892cbe0a381f102f52cb647288e29657281c4474b299006011a593c0c7139b06cc4e680f6964b1a0c19382990062144a508ca1106fd2c8e46d88ec964318c43738b1f940e22e258ccb19051d2c763578b1b851e18c441e88eb11712c664228b17808e1ff44054b15808e272407b4b1384720a7a588c97b01f12c265848286961f129c586c789161725bc4364b0986fe2c1e54d883c960b11cc1764b038ea615ec2e94b018d4617b257fc3e3046e0a7a57ec201022d2bee3e8876891a70fa423b84be9187230c4694af994ae1b9a57bc14b15792bd6232835095e71c0438387d50da12bc602a850c95df0c8c134829c95db0fb45054ae786622b9a575c7190ed12ba6316875295cf08dc14a4ae5847617b2571c33f05392b863fa882095bf201446a875295bb10fc1764adb8fc21c1a56cc9a50ba52b5e3cd85d295ab09a414a4ad38a1a18642694ad191d21e22567c3ed02fd2b361998298959709042f64ac98d5a191a563c02d053d2b160888119065a03a2561c9870ba52b0619484be957f18e414a4abd88da0e6255dc8b50c092ae63ee8ab78e2a1da255ac73b0c8d2ace4008846956317e43aa4aaf84720a62556c8db10592aae3cd8704905320c4475882893871fd44e142b58d220ad2554c7df0d552a9e3f58704954b20c4344c8eb11491a1e34485eb0d0d2a8e3748aa1909223944634a9f8b16174a54ec8d5153723ac43146758cd219d254cca4b10790d961b280f4952f217c46d884a951f0c9c5474a958ffa20da549c26d05352a461928a8f84d20a62546c80111c12a2e133829a951313c42864a87864a2a16133829893c327842524a8394d61ba2540c267052929fe3a98825115e237a53ec6710cfa17b253dc33b023129e63748a77903222bc4674a7591b62192539ca4b1039286e40c8a1b094d29c63fe881894df0dd41b8841f06a529b651686e694d7284c4644a6994962042533c9e710392996337867b0bd9298e40e816294c31f043aa4a5f8cf60a7a52eca5710e5296e2ea86e914b322ac52bc8cd119529561eb826f0cde0a6a529c33b079e0a52528c66d0cf217b20d8c8051062) (ReplayFast.packedGroup 6 0x72678c4fd189a01946444cef8e4a1ecc67687290b1615ec397894d0b96248c3618799114e11c423e88e51256249c47184090edd33b62d6893099d70c1435b86e699d3197432882ce99cf0f6463d4ce5889a0e7c2524ce38a9a079c6534859816220ac443852b0a7e15344a087e50bca071c1098199023a241222ac2f106060c3c18a891b122e244c046826b0cde2aba1cac7e50b3a0e0e2b085de84f71f944fd870682d7337c47d894509d217b4002808b066a091c05c8119021e14fc06280e1123609841c1842b0842249c155835105961a2c35186070c22251c01986b302d60a7c489827b0c9e0bfc37188d1119221e446d885911760b84318843f08aa1c941ca892282d712b40b581be8707091c16882c70c220aac019846907f204a425c81bf07060d3a670c54d1866244c2c484ff09ea017c2bc84dd09be174c2e5894511f6071c2d785ad0bd609c40018909129623dc038807511fe241466f890d03b624ac21a833b07ce06840cf8295024e02ec1264cdf828e336e06e81bc99b3336c345868f0d2e1a4c4a18917129617ac66c8433128a1b9c3be86af0f96253266dc6e30dd21ab43cd87bd0f5625244a687950f2211d439b891b0d662512294c4f30b921b4c2b4854d186621fc46d88c9102a215418b8cdb1256337429480ad0dd2336448b4cdd999e03cc07c8905018a071c0ec890d038206f423981471236032447d4cdb8f8607bc374852901f133663cd87bd0f561edc4a4894d129610cc3be868b0d4e1b8c2f686ad18d930ce2c48855126230cc27f8cd7928a131416e4cd592621e6c3ee87d10dd2252c4a688cf0b5a16dc45788ad0b95334e3328855042a17942f0879b0b0e1ba446788af1106334627e8ca109be3222667c4f302ae320c0e381eb128217942f087e90b55320e498855101f2320c40a88fb11b6000c43f8ca111ed33363f485de9997107c1a683f899930bc4148828f045a089c47b891700060c7447d8253123530ce498854d10aa19546194cc78e5216dc498800111ee154c66389430bd62514274864b0d5e2cfc6248043138b23ac4e24cc79262154c34786570dd2233c46488af11b622b446c85cb171a1d2c2d7894b0e1e242448f80b7087604940d14cbf997e33160e381e5198706744844cbf926215542db8cbf007200f46294cc1800a134c043850c92d3044c4b48118997f24c465e85b7158532f607c80f70142029c05588f71212000c092819d03e223ec65dc0c7121932e63e68cb78d8e1bfa65ac3e316ee0a7a659c65510aa13ea658c715195f1a843bb4cad8e0e1a8c3088a890a1a000c02a80c3022532ae39b87928ffb04e400385eb09a6250c00088fb09d624c405381c70a7e177410785d90ac224ac4a3831901f2205440b88db119a208442088730ffa25243368cab0a1e0e74044815f1226005c32d82908ffb164c3fe4cab89d619b44ee87670a1e253439d808908a61eb44918913074e12a2654c9050272069449884cb014e03ac00088fb000e071c29f8187023a0864096821b0ac2251c5c2868f1026205447288db0fde221c410801d0a56057c0b08221046a16cc1ce8593123e252c4a48717085e0dd25c2c90d038e2e1407c80f112360bc41888317018a245c489808914fa09a414e829909620f3c11d82ed02a217b431e805c98bf16442638161104623343fb8881003a13fc27b85f70c460b3a42ac06b00ee322216ec5eb12850b3e6438942854323fc00188f71262155c6528a69019a243462f81bd121202fc0fe89410b5e1f0c65388ab1162233443c8855119621dc16e86e5094e0a843458401059d329e2e885710ba929a659a8a6905c132960e381d7194706f44864ad586362b52650c931098e327e27f8c9d8ae613e264dc9fd128e19244a285ed0d6619ec3738c998f7e252264bc9fd06660a7a64ac319061a0c044a38917123627f411b8a8e9927017413889449923096c184828e991f157407c4c8d8f7e2cca645c06f00c6322647b800311f5321e2f58944990b319c07c490f849209044874c8380d2137c2c8855d16232c4427e4c818a9207bc07a4c7f853a31f6011829698f71cec3b34c79867e0a7431f870498ef0cfc3824c75846e0a5a639c27118d531c6275850e98df1b0c636c7370f2131ae04b8ae298d31c5c3b04c6792f613fa4c8c991094d3196137823d053531462c28c510b9d318e44f858492e316dc4b885d2953b2a741bf4c61974a21a24efc9df0945214e1bf82e110ca236c4294c5f83e2303a62ec461075a0dfa62dc1630016059a62cc98701f1315e3598b2098ab22bc45685d298a716142e98c518d122262627c34b06f530961bf8631184a219a552c1db154a174a626c4fd001e13d2506c585141a06ca625c25f06fd2c8e2c287891646226a624c8a5118a172c29286de96570344182853d16561b9a623c1390b86033c60fc5850a7a307c44d4c458192011a621c14708e6038c0e14419827201ec2c284fd08322262515c25f076222e63188753145622e2620c45b179530fe21a877a987b074c09c8c2c98770dfc54e875298731b1c3c84c378856130261ac8db11521752619c4dd09f930c60f98116985f259c2e64c2d82ce26e62c289b9103930ae4af84fa98531f043a94c278a2e13f2612c8cd1179308e21f837e98431af43c4424b9196092c3a94a5b8d2616b452d4b3f8e62))) (q (ReplayFast.packedGroup 6 0x243449385510272271c62f8297024208dc48f4c01800623dc49880a70092012c02f8d45125e02244898d3311b620840b38169027215f408e890d121206f40fb89410f5e15546004d33902a21c46994d45814e131c2a880f9102a236c410887f02ce160427b439b800623dc49880a70dde253402680490096017c6a181c502ce243441085c508a6236c40a883310e206cc066891b1a660bc4189830d06320bb44898917128e1b14695839b128a24bc39284dd187934ce49880f9095215442ab85550f5224bc4a38941072a25224e3c3c907ae247c4a4812108061ea40b4898d09490e6e1cc82e507360f2415283508ddf000c47b804d0092012c02f8d3300fe021404388ff122624bc69f89c712560f4423883991a621cf44a284dd126207140538551121a2c440e381d912821f5c25f85e50f2a1bbc2b649c79a6602144898087125e34fc03f88ff0092012c6528d450782252439c89c69a8b017c00188f71a660214489807f11fe0c4c043892f1a7e2cec49888db0aa2131c43f84fe9a67000c47b804d0092012c02f89051a660e746a2892b08e20e64392873d0e72350c4a28949078a0ef449881c51226247c4868b771a5623fc49781d1014e154467484dd18be1064588811d0b720bc44848941085a083c25c4d459a660e74482800311ee0134024804b00be0efc6a283c3122625245bb8d2b0e7223fc4978399087e121c244891b121a0c040668d37126215444f685791a8e029c62f4d4780220064077881511b621fc27b4d33920a000c47b80490096017c6998d49125611c46a381c71a8605946a6c11b023a0484484891f1a9710b40cf4d499a662414024804b00be35146a3cd3702cd35160e381d3121a12240df4d379a8604e4244890c9a672414024804b1a6e34cc49584711a8704e46a0c1c5121934ce41188cd000623dc026804900be34cc47f808112b6244c4978d3f1a7a34be178831505f6251c48d84871a5d34fe3308655059d34f6440884305220a3c116801b128613ec2f5862f128934ce41088db1a66241269dc55b0b9934de41188cd1102208446d8815120a000c47b804d0092012c02f89311a6e23fc0538d33125611c40e2890d03a234e469889131a560f3c4978399098e154439e84f709ba2512698c2f105fa0c5c6984d3981f203bc2ab80cd128e246c1958d2e9a6f24c441188cd1102208446d88a9000623dc024804b00be02044ad8913125e349465984c7128e25142f5873d0d86250c3c886610f361f4c67089409a67013402481e916760bc41808d33090e246a59dc00311ee24c40538871102a0124025805f01f2145c28d85570aaa15444a38941125e1f4c1ca80891292244c69a84a1095210043da894b0ef61df438486a50d42245c4a182250cbe2cea69ac43f038a1e5448686c7089e246a699c301063234c648d89471a5f1b1c1764cb389ba24c42638cb3110a21e4413816702ca071c08d811d024206f4484891f121a067c0e9842d125534b61ce83bf073211c449549c7926213cc00188f7009a0124025805f11fe027c2a883d9073211c424384891256246c4868ca5019a271a695c089012a0012694c6e70dc61e6c3dc87bf0d16252c4a48d278e2a1dda692c699126201dc2a78ca090bf236c42f4d2385e20c4c18c8917122622344a34d1d837e07040a380e699f7000c47d874703f60b4c2c581c1037e33f4073813312461cbc67d825d1a3a3464470887910d60dfc22f894d0faa34863c987951a3f18ec3a14d1d81160d04001864919d224bc2b28969017200ac289850d151205c431e85eb097e1c0468dc7e10d5534663a987510f361ecc3d38709129625343bb86a10f261e5431d85ec95bf10fc23b837f129a218c3d38ade837707ec3f383eb097e06ec0bc4d1383f6343c48d8cdf000a022c49886d31a2625042b48cd905e20be44b48d178172245a689c1fb1a1e246c4988d110bc617946898477129a1e9435b86df0d161a4c34b894b122e3456219877c9a2707ec0e081bf02e2041425f4d118f361f5c3f1894d12961adc34986de9a1f11cc07081c09a1b1fa4685c5a10bc5342645d887f03f6337c47d84df000a022c67e892312622524674858f0e5e13f427a885500761314489894306760f9c2f58241128a1d0c14a863104fa1ab435784731a0f1e644a64a0389be24c40fd84f311fe154461189470ada17842f285870b421e6c3f18949129633a43498a0319e1308e0fd8d051262154467a8cfd1246051426f800111ee1fac2f185870b422524674872f19f633c443f888511b621e440a886b01e603140208c230381341649880a1015a02ac48b8d039212340621881a099ff000c47d81cb018e242407981250142067267ec46f029206fa67dc39d075e0e94489891f13fa024419e8bc899ef000c47d81c70a7e078c0eb8909121a04940ce819f0142007c20080f3018a0324020803f194a070448d8149087e122c491894d0e6633e4507839d075633dc0c14a0f86fe283c2514cf98f361ea42f18cf78b42252267ac06500e23222679cced194d325e4f58cbc911b27f464b829d047608e42f6827100091a6632d864f059d0b3610581a0831702ac20b892b083a245c19b841b123e102c49385b30802268c16682d112260a9411082450486322c48d894311ee0bf434c84cb0a56221c44688e510f2204c3ff80f90316) (q (ReplayFast.packedGroup 6 0x273c62f4c0182360474484842d03452f3e1978c748f3b24144fb892b126200d4491800311ee0134024804b00be1e74497808912b6244c47f89cf014e04f40b388211046207446d88cd11d6205445487f710c6320c4a08c01037a24346a68bce9907155407c830905fa0c5c48b891b128e31744a684751a6131762db85d30b9a1e6c3d085af1296242421a86a50ef93006053813d041e080c484890d023a2f3e59d89430bd6251412c873506fe317421f894d1a6234e259dc22d179d1e7601a8923120a04f44fb892b000623dc02f8b3b11fe02043ce8912967713cc01a8923120a04f44fb892b009a0124025800300be03ac04f89cf1262154447b80a701d635140b38c5f05e2208c08d811d02422334484891f110210b41ed8ca10346192463a80c093ef24c400188f70092012c02f89f700fe021404388ff122624bc0538ca50aa20c4c69f84c7190927de01a89230092012c02f8905075204f413281671042236c4fb892f0112256c48988ff06262cec4a6844d180127de0258049120a099401a8923027a0ea4498800311ee017c4fb88ff0102244c5d8ccb3128a17ac4a1822d1a7e131c23c8bb110460c1c46689170fee220427f851d0a9a00744a0811b023a24241068c3f817606724fbc00311ee24c426384f3006a248c482813d0752013402f80eb014e07a45cc8551013e35144118c5f05e20c3418c88cd0242245c4a38881123e08dc4fe84ff052e33a41f1894893db0fac3f389fb0ecd20ee12c8c868ddf24240e4890c8c531c642f641c38402070a0d7c23b122d00d602680490096000c02f8035125606bc1ce862916ee34ac04288ff125e241453989cf126223fc2a888f7014e317c08d811d0242242448f842d03460304197823714ce0a5c1ba89470c92182464185ed0c6a20ea314c1af073a00d4495800311ee0124025805f122618a447f895b00fe24bc482878b07720f145398885123e252443c88270dde05840e381bd121a07240ea8909128210b43f484c102161792377c11b023a24241058d4a8c53244c0d78035125601240258629010e351c0e381bd121a072c0ec8909128234344a483bb123e049c6a5462981d6244c0d7839d006a24ac377800311ee0134024804b00be241404f83b9078a29cc48f89490c52273e0e381d1194518a649880a7129a27dc392873b0c5210fc237846d139d18a62f68719128a24c44a68ccb038a249c48685c508b627b41ca89b51282252c2aa8ced0f423144314897093db249c4a6845b128e1b2c2ab89ed019a246c17782ed063a0aa24fbc399157a27dc21f89cf9236243417e80cd0b8a273c0d94a6793fa0cf414b480f88de070a0d7c0351256000c47b80490096017c0d788ff0102256c03f8913125e2414539879d8f16221443c882702ce05940e38d4c8f1724c469f8d251942251c29f854d1282085c317c7eb0bc906be01a892b0dde253400188f70092012c02f81af038e24c40de890d03a2072c0ec89051212250404280871a1a244c49789491a7e131c2a8872909fe220446688dd0ea21d4c384879b0f3a30fc4a541af81d600d4495800311ee0134024804b00be24c405381af1a5602141e7892f120a131c2a88d4514e6317c17881670236047409088231212247c466842d0346220406084ff046e192414b41af806a24ac377894d000623dc02680490096017c4898d47010e241453981671042236c41988ed0c5e0bc418482fd062e245c48d894708da0b940e282ed054a243435686c5124e17144a285ed08b61cc435181af0f161e240c2876b0f3624244a584310ef918be539816710462334421882111b6205449880a7101e03e4533853f0aae15543928947128218bc1ca87eb128a25242f5863b0c6a250c382865f199129ce6a1813908de2432317c62f087e11bc236890d123604e412a86bd019a059c53982e08c5f350c0e28167121a208c40e85c5119a23ac42188990b0a188c317828e94cf2af44fb83991236243421f81390b8a03345334d479226000c47b8931014e03ac01a892b0dde0134024804b00be24bc04f84d11a7e131c2a883d109fe21fc46d881501f20bc418482fd062e245c48d894715ee11b4172839305da0a9436283510bda1cfc633c245138f1a8c4fd88a38e32186a41dc2f1079e2af41cb83991236119418282f706a2251c48b89fd18e9203e1e383d3123e2524114812102d2208c466884305220e6e32f8653059d00d6024804b0006017c01a807f010a021c47f8913125e329469f831311ee24c4263855118ce32f201ac0490096241401a8265838e074c6514035920a1bbc4a6800311ee0134027804b00be00d41ce83bf076a0f0c489891f12922ddc69588ff125e299449880a7098e154413280f905e20c3414b8237122d0996408881511d6236c474887f09ee15fc26e8579128a1cec32383990d5a10fc3c4879b0f46036e3b08717129500d64828377000623dc0268049009600d402f8931073623fc040895b122624bc69f84c708f2208441188db119a20cc42188811a7a349427d82f105f6251c2c084dd0af2246c4a285eb0d8a250c176822d087e1214146890d04ca06cc41d80db1146203a23cc16702d204e408e890d121207cc0de439b92621bbc4a6800311ee013402f80a7073610fc60082f106260c0418683191226246c48b89471a56121423c89fd125e) (ReplayFast.packedGroup 6 0x358e2838905077e244c695892f0786252453283b5123e0ea449181e9073a00d4002802311f6017c09d859109be24c42a88d5b162203e440a88db10fe13dc26289430bd6251431289e50192193448d8947064e099c14b4d5b926200d4002801f004202ac0568909122e1db621b81a28a4724bc498855101d6017c369856d0bca357440a88db10fe13dc67884c50c9a0b3a283c905006a001447d805f027624c46b58d5b0eda24ac28389410b1a15540b388211046236c466881511522204291892f012a244c18482fd062e245c48d894718ba25343ea8d3b8d8e2e1e23a87948a47155401a88fb00be137c27b8cf10a3e148c69d85d501e216dc2dc879b0db603244a6890d128e239e48d84770f031b1c3ca4507920a24c46ad876d12560bc401a80050f020254489830905fa0c5c48b891b128e15843f585df0a0e1c1438386c516011e0648289311ab61db449582f11ad600d447d813b01d6017c497809d0b22137c2a881671042208c46d88cd102a220427b8cf10a4633a40788949018e03243f483e9121a246c1018b868edb0bc401a88fb02760014011801f004a017c1898301061a0c64489891b122e251c69589fd125e164426f855117322084411881d11b6233447588e71102226427b8cf10bea148428f8ce9128625242f586a3128a186c1688cb90c421c2438a8401129a16144a5876d0f021dba6adc9051ad624c401a88fb0276017c6ad892b1ac625042c6855502ce208446d881501ee03e406380ab1a0a24346b3c1f51211358e4828d5b125635ac498803511f604ec002805f1ada24bc04a89131ae225242c9839b02ce359c41088230a3a236c46688151086358c0774d71806a00144828d6d125e02544898d5b125635ac49888fb0276017c3f4859d199a178c29f820f0406359c484890d029e15cc05580c713ca093c12b825304b6248c48d89451adf0f4c39d8abc9adb356c4958d6b126200d447d813b0b2215446b34d6b806a001400f8021038e07746614d679262017c0b3882111b6205407c8d5d1a09356e498803511f604ec002801f0042017c0f48d57125e359c4a48d5b128216342aa8b991042236c40a88a901f202ac05685271212245c2ea81a3087a35a63dd894a9acf00d4002805f11f6355c4978095122607a409d859307362e64410882311b6233440a8843051e01046b2c0f70a3a03ba6adc035000a025448981e9126223ec02f859d072a251c2ab86991ab61e6c3ed894b0d261ba446788d1115e21e440c884701ee358e020828e9ab724c42ab81e9006a001400f802100be178c6ae88151ab6236c20088210346057c484811f082e247c6b0c94b1abf1c5c3bd4d5d806a23ec02f80f701f2031c055890d03ee24226adc699006a23ec02f8815102e236c466884110e60a3c25584a104b61eb421f89451ab332ac4a64d5783d204ec2c884df0aa22e64410882311b6233440a888101f2355629184f69aa722ac45888cd10f2210c413828f0086059a6a8c6c50bd935263858942990f27f43834c858ab613f20b9c29704ce246a025c44b164d00d601a8c8702e600d46a4804a96d71c6448f409f824e247a025c0eb00960e74642891302e600d42c3800311ee017c482809f07720f1448f89490b1a25043f48ccd0bc6141410782030ed2242448687191952250a025c035190e32144898b6b038e012c02481bd121a05cc01a858701d607440ec89051282021c2f185e10fd615b26a7c317128d2dae01a8c8702e600d45b58d49810e24bc2c785891292273c4a04b6b81d609fc0b980350b0e000c47b805f120a027c2bb858d0b2625044a483950fd233344a385e30a7e0c5c34c820f18ea2424466811d16d5351e3f387069a731b1448d4cc98452247a0b9c0350b0e012c4958173073a321448983bf0766241448f807f11fe33240e381e302fa049c4844c85806a34ac0428c84999305cc4958035000623dc02f8313077e2414043892f1a7e15cc49884c70aa232ce27c8ca392f632f20b9c03502e6321e47f895b00fe32164978591120905ce495800311ee0124025805f02e602140438913125e0c4c69f8ca51262029c2a88c8381f225ec6504c75902e210c07c89f780260a422f4c291051e08b412c85e882e724ac01a800311ee017c48281e91262029c2bb85910b1a164c4978941129202241ca8913128e0c4c0b9479d929a1eb44a341738aae1a6407c881511b62084420815f002e0a4201ac00311ee0134024804b00be00d4491893113ee24ac3ce807f010a021c47f8913125e029c2a88d3f098e13fc43f88db102a22a40b983af1292273c4a08c83038e076465149cf842a34320b9c79d010e24bc02f893100fe23fc2a8800311ee131c04289131a7e13fc44088cd11ba27dc49580351246012402589cf038e06f448681cb03b224244a08d0d12921cbc3a9879b0bc605cc627c19f033a10c406049cf8f3a021c497805f126201fc47f8551000623dc2638085122634fc27f888510f221ac43f88db1152205405389f7125600d4491804d009232f464182f106120bf418b8941122e246c4a3821518861fac686890d0bc625240a181770e5e130425f842b084210fc48f8c4f124d1e764fb892b126200d4491800311ee0134024804b00be241409e879d073a0e8c1d883ad123e25244898a6516ee34ac47f892f014e15445e780c11802)))) (q (q (ReplayFast.packedGroup 6 0xd4002809d11fe0234489808b120a0efc4ad892f1a7e23ec02f89310276164426f817702ce208c46688810a53309c5e14177806a001404e88ff0116241400f802102ed0e064408cc50a2e2f0a0bbc1c703be330a04ec035000a23ec04e8093012224bc4898d3f0e3a252465189310aa2137c2c78cf110fe236c45481770f360e044a085290ee2251c67987e112950e060bb8ca3006a001404e809112261fac6a78a0282ef1c744a48035000a0274049892f0b1e02444898d3f1262154447d84df19e221fc46d88a9102a328c02f8177128214a43b88947197a0c2417e89171236317469d894c82ef1c744a48035000a0274049892f0b1e02444898d3f1262154447d84df19e2221443c886b194608542f1817714060bc418482fd097e130448b891b087e11b4233842b1246249c48f82570e5e05141a583809407328c04e82151a0a1c744a48035000a024c497858f0122244c69f89310aa223ec26f8cf110fe236c40a80eb00be03cc5018cba99db1fac4a34cc590862204147804509f9328e38e8949006a001404e8093125e02444898d3f003e008447d805f12560c4c498855109be163c678887f11b6205465e81c703c6330a61bc7c9129529e620789089347114c486471d806a001404e8093125e02444898d3f0e3a24c44d1892b0fd21f9c4a08529128d268e4988035000a0274049892f0e3a30dc04889131a7e017c18989a3126200d4002809d012624bc38e8c370f3602444898d3f01d616843f287db128e15b44a585e10d26071c53c8d5c986f156c2ae894114df1f944a3471d806a001404e8093125e02444898d3f01d6017c38e892b0a46273c49889fb128215ac2aa8589186621fc46d881511521dc465e82f106120bf4382891712361b1c62e894c8ee300d4002801f0042331238ec035000a0274049892f0e3a00d4002809d0122244c1898093125e34fc02f89310ee2268e4a081ef194630ca3b8c03511f6001404e8093125e137c04889131a7e017c2d085e3038e07f4104890d1212031c0a080ab12fa2794262825b059d148e498892f1a7e03ac4a3856d0a52141e4a0838b8b42177a0b9c0c701ed027601a8005120a141c1ce817312560e2c178809d012a244c1dc83c506120bf418b83ad123e252448b891b128e248c282c42b08da1f9c25d409d81d600d4497809d0a0a148c38ec551126114161c582f102e624ac283839d120a00d40028023003e00844a483b1077a248c48f89a3128e0c1418885051236245c133842b052e0dd416886090ee21c724d1c507120a0ef448f83b112460e2c0b9892b073a00d40028023003e299c133826f123617b417b891708561a8c4d1452381d600d404e838b05e205cc4958507073a2414002802314ca0a5c53787e7128e0c14291891b123e099c5b5c3a3124529be01a80050046141c1ce80eb013a0e2c1788a65052e24144978a6f1282165c0f588fb0b4e04ec26f87670ed22c543218b6a94df03ac01a892f02e624ac283890511f6017c6b5859109be29bc3f487eb129216ac2b683bd19d2178448f82031ab6243406389b094df00d447d892f01d6027426f89050b2235ac0b9892b0a0e0e7402f8a6f12920ec41de8ce91246247c6b18d5b136129be01a88fb125e03ac04e84df120a164409d89311ad60e2c17881731256141c1ce80050046017c5328297049e29bc6b18047100623ac408887b1aaa03c2537c035000a008c283839d07160bc4532829702e624ac482802112460e8c48f8523128e30dc38c8a6e986f17b4321863f0ece1d8438286ff0e2e176461b86aa8a4700d400280230a0e0e741c582f114ca0a5c0b9892b00420c14188891b122e09ac21585ed0e320dd2282c2f1060a0c4448d891708da10ac25d438b8a0a25041c5855512610e2e2838905006a0014291809512260eb449183c512920ee448f8505128207ac0b9892b073a23ec02f813b0b1a356c49880f9103222bc467838f128e1f9c1c5438f8d3233621c5c05f1ab603e440b88cd115600d40028023004223ec4fd8a5b128a17b4274825b0e3227941b88761018a031c1c5838f1a81296e4fd873b18de1d844a687170b6e252c67685cc8a472414282894103d6141c01a88fb00be24bc2ad859709be148c4a483bd19d2247c6ad8b108a4700d447d892f09be241409d85050b4e24c44a085970ab603ac04e81eb02e624ac283839d14ca148c48f83a312462c543cd87e70fba251c4a58a5b1ae3193432c82ce962b1da43b387250e761ce42f6894d0e2a16dc4a587a118a5148e01a88fb09be24c42ad805f1ab603e440a881711b6233443f88ab09ee147c26285d512861e6c575450582e624ac28389051262141449785510a4514161ce8035000a025448983b9078a0eb448f894912461fa42ce8ccd0a0a1da43b387190e7617b2291c1731256141c48280eb00be24bc29187e90fd625244a3856d077a33a46678d5b123d148e01a88fb125e137c482859101d602746b5813b02e624ac283839d000a008c02f8523128e299c1278d711ac62c524e4c9c9008d35c64828d6b006a23ec09d81731256141c02f892302a60e8c48f8d5b13ca0314063890d040606f26b1c0c70192243448d820308de0c8c25f4b6b924617b41d18b6a82e7141c1ce8905006a001401183a9077e0f0c4918913129229946b182f1060205ca6b6c4850731) (q (ReplayFast.packedGroup 6 0x2df649888ff0096120448480ab121a08645be879b0bbe161c2cf85a1125e252467a855119d236046bfcb11102a137c46d88fb10fe000c6b288f696fb24c4055892b1b0a21cc43788cd11ca205c4718d7f000623ec06380f501de154428c851b0aae322c49789471226167c1ca8b910bbe252426687df1286252c20b8b7c9aff361443688eb11d221d4457882f10e6233446588811086205c49880ab125600d447b80051aca35fc64580710016244c4978a7d1446144c63884eb00b618644a2829b05320fb41ea83e11292248c48f872b0896050c2078a1103321894315825f0a321b9c48d8327128d35fe2ef8005126224ac01a8cbd01de15442ab80cd125e251c48d8a230cea0e543e984eb0a2631c44a4894d128a186439485c508a61e24547861f0c560a3c4894d659262167c2d0892f129233d42a88ce919411206498892b041207dc482890d111a04e424088f7000623ec0638d7f0f36177c2c38b991042236c40a8d649aff223449883470f02147407b448182722234498892b014e1e043cd85df0b0e2e646a28821125e236c2ce881510e2252407787a90f7e03344a6894712361b1c33a87050f2a0c8421f8481122e128420289268f0304e4446893112560d1c07c80ef0aa2155c066892f128e246c1ca89490b262e6441088db10e212a421f8453129a1f4c3c04347827222344958815102e236c466882110e635fc0b384a90b26114c4a487cf1299012e47f8931125600d429f85dd0bb2012c48480ab068e07f4482888d01f2205440b88db119a20844398d87023a047c47b891f000623ec09d8d5702ce24bc2c985611292251c6b084ab09421eb421f894d195617b427884cd0cf2143a6b0c92b0802105c6b04d8782d215dc0af4347926223fc0258909015617642ee853f121a08641a3800311f6050406380f51026205440b88e511b62334424884110fe21cc6c28d870ac224bc67a84df13ca093c66b89131b120fb44a4858f19d22c426c4c9fd126224ac01a876b0536245c110824108260ae434e894299af34fc12d8cd709f1361e47f892b128e15b43d687b90f7e25344a589491b0e244c53e83ed0ed2277438a85ec9b0f322c34c828f04ae096c491894507b227726c2c92b095212ac21f844f088a1004209891b1b07249c1fd87fd854a245a1a3c9090a7e23fc498892b006a23dc1a387fd0ac224bc67a8cbd102a205c46d88cd10fe21cc650864919d234fc4a4891307da1d9c3b5891708261284229844b129a1ce449147fd800a23dc29f88ff125600d44a3856d0f721efc4a589490ffa244c53e8c7518e11ff64988c8b0d3232f440a88db10820a4411682250452250c48b891f0e321a9c3bb43478a7e23fc498892b068e15844978cf5197a205c4668873095210fc227845312361e044a64347800a23dc49888ff121202ac29f892b006a251c2b687fd122629f463885eb128a31d44a4864b0542247c091840f176a21cc43a88cd115e232c41786e90a4a0662150c5eb128a251c495803507c208fc14d829f049e09a4029805712360d1c22786b3054131d61f687690e321854098850f00b205fa638c5ed09a631c23fec9311256322c34c8cbd18ea206446688af10e6233c25486e7087e114c35687951299012e2ee853f126224ac10481f7120a243444681391b02205440b88db119a20846bf8b9902be15c42c88593125e25242b089470f5a1ee44a6894b0ffa23dc00188fb00962c9c491843f0f0d1ff61048905111a07dc48685dd0ffa04842f6891f0e2a10ec3bd4d8181f203dc05380c7191135fe09c888d1256208c4398b990952164c21f8453089625246bec94d0f0e248a6bdc70f128535e60e689089aef10040d04d7585ea246a69ec8551a7e34f26b9c0df123534f642188811a7a0a3c14888f7000623ec12d804509f6251430182dc9a4700d41868d229ad71dac4894d6391ca21bc2534d5d923e0e7c4914d5b902e03e26a7c76b128d34ee12089170bda331617a8cc384d6246a65dc3cb025205fa65ac23d00092e8e4588ba302d1328e03380731911325603a80691911317611e8cb4984f09b402e4bc3806a23dc0028121192a247a5ddc45112352236030806d19111dae199888c82ef184c2f6410b882e252a04ec6350bd900d601a80050042007c04e88ff01162414085894102ee071c0f08cc282ef017c01a88fb013a23fc4ad892f000a02344898d3f1262022c482810b1282165c294888510f2209c43f88db115204ec2a681771256007c0108167078a0eb44a489230ed6067448485af194e17343cd85b70b7225344868a0388ee1e1e39c87928ed7017c01a88fb013a23fc4ad892f000a02344898d3f1262022c482810b1282165c294887f11b622a42a68177125607fc105890d121216e42d785cc821705dc495809d11fe256c4978035000a02344898d3f0116241447d805f042e24c42c8852910fe236c4768a03073a0ee41e283ad123e252449187e90bca042c2b384bf0982251c21f846d08ca11c4237842f1236249c4a6890d12961dac2e2879f0d6e1e1a501c05f006a23ec04e88ff12b624bc002808d122634fc498808b120a1644294888510f220344238827004205dc4958217003e067448484df0276059c0e4890d1a1e246c129828f008e0bc417f80c5128e159c08a452989be14a23b8cbbb12191c7609a816682ef) (ReplayFast.packedGroup 6 0x3f40ce46d5895212ac21f8401038203f40d045db925604e4085882111b621c4254843f08a6112c6be42dd920a012c495820d04022424486813905ba1e6c4cf85db0a7e177c2c381671042208c41288db119a22bc43888df11c6161c29f8931125624bc2d58d3d0a9e244c4a38a65067e1c144f584a1089e114c36a49eb9256103c6b0891e933f1e6c4958c95194624bc489856314fa177c2ce89490f6a1ea43df894b129a251c19f8c870e0a1ff635086c30bd9176e48282dd0f36012c100890d02720834484892b0bb6177c2c381671042209446d88af10e2237c3fe88e38b3a25243da87a90f7e252c4a689470cea238c361899f0f2a1a9421f891708261282471c675006a25142f6872b0d4232b43bb833f0e12244c1cd875090df17ac27589f08ffb241409c858702ce20744758899104623344408809126224bc2d582ef1a7a23dc489800314ca23ec29484df09ee13144a185eb128a19343128621128e011c2c2833f01a6171438286d592361b1c4a645db8402243409c820d121224c42b38563128e24bc2c8810b1046233444082ef11ee000c47d83479ae214a2177c9310162047462f42dd809608044868139041a2424498892b006a3614439887510e221bc46688af11b623944658825105e20dc44f88d911c6042c497856305ba147428c851b068e328c4898a7d05de176c288851309aa1b544a485931756058c4a6800b0f9223dc4a584cd082e35243b746d592561f3c3ed894d1296114c2e284170366066401b800b19110bbe100890d0272042c4978ca3122629f42b1820d121200d42ef85870b3a058c4a4800b023e23dc48f8003047a23ec01e8bab129a1ff43fa875305de1b821a3c2dd009608044868139041a24246c28875115e2094085892f0ac620dc43988cd108624ac01a81671b0e161c2ba85710b26047408f85df129223dc48f87e50f9e000c4a3894d11f6114c5b481b30daa1abc0208945051e28444898923047a295216ec04b0402243409c820d1212361443a88af104a042c497856310e2236c46c889f10e62334465803505ba059c0b18ca30016047c48988f7123e29f411e800311f600f41a385db0a22144c2788645099a0a6c4a183e3079225245f88922868f29f42b180350bbe16744a48bab129a0d1c3fec947067e1c1414c829f0d8e1b0c1e4827c868f0d1c3fac64b0cae0b3a1a3c7530dce0bbe39286ad0f210b760258201121a04e410689091b0a21d44578825021624bc2b1886f11ca238c43988cd119624c449585870aea15c42c985df12921f943e787db128e25344a58b690d2616cc20b876f0d5e1ba44a285f305b9042e64a859102cd012e49888ff00960d1c484810b120a0bbc2f085e50b3e1e6c497878119ea154464b42ef8216241449888ff068e2424055804b0a7e0bbc3cd85e30b0e167c2d0892f129233d46748d7f19790bbe29f810b120a24c447f8347121202ac025878110e6233440b80f901ea33d401b892f11f6158400182ef1aae24323c0c92b1b0a12a4255890d087e100420984071b063472085c93111fe0d1c48480ab0096223408580f90a7e17943cd89ea821723fc44683471212012c4958815102e236c466882110e6361c08e88f7000623ec09d81670b0e164c2f189490f361f6c08584aa868f012c47f89310ffa17842f2879b068e167c5dd892f19ea154465e434780961ff42f2879b0bc2161c47f8931125624141a3888d0a3a155c5be878101de251c48680c50fa606f40e0894d026610fc3fa8d328ffb012c47f89310a7e35143fe879b0bc6161c2cf85a1125e252467a8ce9197a205446d887f1aca14a464447fd9a8a14fc02588ff12622eec65e87fd1aae000c09288fb033a00dc05080f49aaf23dc0028b35028e2d6606281bc8ffb351447f89310a7e2eec65e8cf5125e167c2b08c8b1226012c01a890d05de000c5ac42ef809623fc4988cbd19ea24bc2cf85e3128e322c4898a7d125600d447b8005166a31c406280cd0bd60a8448d8945123e09a44eb89490e56192c17788db11b21d4c3a685710e1a252c3e4894d0d5e2da2177c871119212a425586e7087e111420686ad05de1ff449349d78b3e1f3c5a483ed0e8a060402c89d69777012c47f892b102a205c46d88cd10fe21cc25484ab087e10040cf81a1024a049c06088f7123e359420884030bc6252c49387c907f625341528bba9a8b14fc02588ff126224ac482888d068e1e6c2f185871b1224bc6a28d57191136262b0859d193332644a34b73911a24c46c0813916e6205a1a3c8ff120a2234025893112560d1c4868b7d01f203dc05380c511ee06f40e0800302a623ec24280c912352df640a881711b6233441088731b0e1206255811b0802067a1a3c88d12620d1c6c0404b91fe24c4495804b090224240558b7d03fa241444689eb0f36177c2c38d8911ee000c47d813b1aae059c49788210b3a236c4a488150f521efc077894d128e032448d86c709161e526c4c5870f36223449880ab125604746a28d87125e20842ce88db1292205441687b50f7e03e44a589470a32066420084130efa1a9448b49eb911a24c4055892b1b12236c4108d87023a23dc00188fb0276059c2c385930bbe25243f287db128e252c2ab841701f227ac2554d89926202ac495881510e203e425585570802104c20b8947122e252c35287df0ef9))) (q (ReplayFast.packedGroup 6 0x23fc1598555121a0fe44398875119a22bc40b88ad1aae32f465380030a4e23ec01b80f487f30acc48682dd020e24ac25484ab0f0210fc2008909037e067c0a38c1685bb041c0258941126224ac01a82dd03f2081448689090b7208742d78875115e22b44178837194e173c671853f0a3a154c2c385770b1624bc4a389490cea268c288851303320fe4001802b11f613c4320863d090206cc21f84531a0d120601a80c501a6044c196891a87f3046c01a88f7000a048c02c891f07ca05fa16ec10700962504498892b11fe1554159890d03e2242405585af194e22ac45888cd10f2205c43b8cbd01ea12a40628037087e23ec0a381c4856724c4025894111fe155408380350b7208744398875119a22bc40b88ad1b02329c2e98c8b19ea149c2c3858b122624bc07a894914fa0fb401b80cd11f6246c0018c7104d20a6c14e8619064e15bc289421d925612a4255843f089e112c22284011236248c49383f907f60d34152891f081a245a083c04b128224c449589050b1a041c10e88ff05ba14fc2a6851d0a32154c4978947090224343fa84a910ea21c445788db104a22b446c85cf0afa059c0b182b30016046c4a488f7191227c448447f58cea00d421f8bbb037e07044a68051000a054c64b85ed0e7a1b0c3cc44819262012c4a082dd0aa6251c2a6892f0a32147429f8905043a23fc083858d125616e409c87f50b9e252445889f110f2242441388770902058a16ec905043a23fc083804b128224ac16e890d11c622bc43a84a9095610fc20081bf03820144070800502a6246c221892707f20fec1a682a7123e02e46bb8a7891c716344988825115a329c2e985af0afa24240b381630016046c64488f685bb041c0258941120a163449585b90272174c4588879104e21dc0b184ab1b0a046c200819f1211087602589411262155416e410780962504482858d126224ac01a810711c615542a6851d0a32154c47f892f128e19d410e890d03e624244f889490b52144453784ab10ea21c445788db115a20bc46c85cf033215ec08e874f11ee325c4a14a6f9256100420b840f0826252c48f89170d4a0ce43bf87010e3618f42f649f18cea012c4a0858d125600d44d184ab10ea22bc456882f0b9e06642db811d129a23dc3e68c6f13d7325c2f649a39256105c4f587d912950876498804b1282238c2aa88ff0a3224142c6892b034a16e409c821d0b9e22c443c882710ee059c0b184ab0236002c20081a3016e23da471c90500962504498892b05ba23fc4d1890505ba23fc02589410b1a24ac0d285b90272238c10e85d3016e22c447b8879104e316a083c90500962504498892b0a7e0b7447f810711c6268e48681f3121216bc65388b110f221dc25484ab087e10042078413080e247c48b892707f20fec1a682a5133f248c224891a91c716340d285b9027208742e988b110f2209c43b816309561b5608d840103450b7602589410b1a24c4495888d01fa236c4108b99027615f447d85d3000622ac47b88cd014e356a07ec815115203e42938ca6809724ac02580fd04260b743cd85e30bca16842b38c9885bb012c07e8213126224ac16e853f0bc217942c3859f0b4224bc4a4854f0da90b7602580fd042624ac16e85e10bca161c2cf85a1125e25242ed86d599d2251c3e9894d0e521d4c46c88db10e21b5216ec04b1262159c2b18947125e35c447189490b1e0b72471c04b01fa084c2b389470ac624bc2ed85e31ae224c449587cf0fb625344a586930dd2234443c88770dab12a459989a28bb735c449885870b42252416ecb71128617ac4a284dd0e561d4c46c88dd11b6233446488810dd2148427a40fd8096241416e80fd0a7e17842f285870f36176c2ce89490daa1fd6482813913e221d443888af11b6209446c82b28bb724c449785ab0a9e29ba07ec2dd120a012c49580fd0f36267c2f185e50b0e36242b3892f128e1eb44a68d7119a2221443c8827021604cc09d813d027223ec491890d01ba34da07ec2dd120a012c2ed80fd0bc2161c47189490b561fd436ac90d166621d443888af11b6209446c86d5056700d40b381631946046c005891311ee29f46448909023e247c11e8c97128617b45f8892307920aca64bc0030bd613345444c89816e0672599c04b125612a4255843f177610040df81c1129a01443e480051296105c48480b703411fd6471894905ba03f42f085870bb624140258931027227c44398875119a22bc4658825113e059c0b1800b11ee000c47d803d175625343e987c9128e252c34987f50dd127c64958d85095212ac5998909087e11142008923124e067c0d083f9016e0d3409748e385ba03f42f085db120a012c498892b0b3a1f943e787db125e251c4a6894b11c61a4c4868bbb13e212a25ddc92b087e11440e08b7d81c2246a07ec905009624c42b38563128e24bc64a859101fa25246748b71128617ac4a284dd0e5613f45b0cb790ea503f60258563125e159c4a385db05ba2414498892b0f9e1f6c4a6894b0d26238c48680fd1212105c25589f190e621d446688af11962094372810b0d6e04cc48d80e10379238e495813908a62d8408545db85ba2414025892b0bc617942b1892f0b56176c48680fd121227ac2558875115e209408586d5826604ec0de80dd11f503f664a892b0daa21d445788250216361c099811b037a) (q (ReplayFast.packedGroup 6 0x14864988cf51ae232f440a881911b622bc43f88cf09f214843744c45928e299400188fb11fe012c1ce892b006a250c2f68bbb125e168c622891f073e248c39d8a5519ce1d9401887230a261f6c2b74c458b46000c11e8129053629540bf81830c8a05540fe856f0a212eee4988cf509be13146b88cb2888f0da400188fb11fe03f4025839d126224ac64583a7076632f4491891f102a205c40c812911b62334457887f10e622ac467884d0ff2251c5dd871904920dc41ba834d0802249c2538443088e246c4a686c70f9a305e39c87909777250c2f68b41125e168c1ca8ce712821f64679894a968324c426f84c51a7e13e23fcc9310d321ba4345868f0d261a5c4a1894b122e1c643fc484d926219244fd89470dd21a2c34786930d2e250c4a589170c121fe621c877e86d323fc07e804b073a24c44958035000a0da429f85550aae154410c8941128e24bc4a4859f0cea288c1e083b718e2016c489891f047e0a6a1b4c93111fe23dc053800501fa012c1ce892b006a21344a483c107560edc4898923123e09b44f8829b053a088411f8237128617b42658ac5166624bc638886f0b0e167c37b86fb12821fe44a5877706d21df2599c931014e33d46748c82958b24c448b89430d3a251c35486570dd22ce446887090e1621e44a5884f0efe100415c49f19262029c3248a7d125e33d4641484d800a23dc47f80fd00960e7401a884d13e2244c53c892f0b4631c41508ac504da0a6c14e86190c2e144c37d8768958b17ac1ce892b12460e7c48f871913b21da43e68744854300d400285a318e20e74150814b04da2d240bf829b047e18640988513041215ba150c5eb073a24ac01a8923073e247c11f871913b20a8414d87690e8a243402980570f1a071253cc93111fe23dc053800500960e7401a8cf5098e03e4409881511ca236c3f7884910fe32846b889470ed6245c0608a79128617ac4a284dd09ee161c2c489410fca1da42f187190c2e0824098829b00ae05fa53cc9310d3a17dc00e82b9023610044d181a3121127c647b884d1262029c00280fd00960e74495803519160e9c1d980f91246247c40988151032052c47288db115e20ac43f88cf12f224bc2d18c7102fe17ac38c811b024e25143b2876912121ce44a689f1128e268c1ca87d9033225042d6894a93e31a645a049799a7e3282426c931014e192453289fb1226251c64580f9102a206446d88af10fe233c65086e9125e1a3c33c894281fb012c1ce8931125600d448283bf07520ed41e189131246247c4a48a6501fa213429f899f047a0a7c52a833f0bda251c64b8978933f14fc4988035000a09b414d829d047e0cfc2f6894710de25e62a7892e909b29944988035109a000c11e88fb053e2a1c52a833f0662246c4a285ed128e245c34b86b30dca233c45788ad11060d1c4978c97099a04242b18033128204ac471cca710cb16bc4844347926232542c88346909b2994498803511ee0014136829b053a08dc11f833f064a245c4a185ed128e1aa405984cb0d3a1cec41b892f18e213ac2c3859d0c8e250436787f912961f1438b8776906f32541fc4367833a0d9c0d043f99ae21ba45008ca081fb012c4958905078625241df891314ca0ed448f83a912460e7401a88ff111a086436a80fd1212041c001812b047a23ec0ce829b14aa04ec05083f8820f23fc49888f7020e029c3c0c7f312f203e210cc9310aaa155c2a88941128e0e5449740fd920a23fc446804b12560f0c4a483bf122629941da891f0752248c1ce8931006a086436a890903ee250407e88db0fe6201c0838003047a23ec14d8a550276093c1338945123613a4622410791fe24c447b8107014e213453880f88dab22345328931006a02ac07c881311ca1fbc16e8003047a23ec14d8a5502760fe61278267128a246c27480c913c90b7601a88f7000a0474136829b044208fc00e82b38996250a10cc90511fe2234025892b078625241df891314ca0ed448f83a912460e744988035121a086409c8d811022204c47588e510061fbc4248107000608f447d829b14aa031c127894509d2011a083c8ff126200d447b8005014e09b414d8221046e08fc48b80c11286132c34e801d0daa0ae2025c92b00962504083879b0f861f043d787bb128e252410ec94d129631bc65885ec820f012c4a08931125600d408382dd05660fe429f854d0a32154c49789470cea087466f852511f600142548c9710ea21c44a185ed115e236c456886511b21e042e7857b0b6e1d3c4a689490feb1f346374781806a161c2ba85770b16144c4a4802f02f6060c0a483ed1246244c12b837e843b24c4025894107f215344978553128e19d428c853f05660b740838035121a16e410e8875115e22b42e785870aea15dc2c5851312921e04001802b15891e0601a86750a2224ac0028b4900aa21bc4918117128a2cf419f891287f30acc16e810700962504498892b07f2243466f80050a4a12a443a88af115a329c2d7848112111496495843f037e07040a480e1133d0fe615982dd020e012c4a08931006a16e410e887310ea233445788cb115a329c67985d30a4a16bc4a585870b12162c484892f12920fe44a386750aca1f642898cb109a612060928c8887f300d437486e50c921a6430f8913128a0fb42f58183024a31c400242b385ba041c02589411262) (ReplayFast.packedGroup 6 0x31aa1b4c04b01fa0b6c0848197125e0014551890d1262146428e853f073a24ac01a83a707660f04491891f1292052c2d18b4902fe288c1098205023613ac4a089090bda154c33c8719128e1d9447187390332253441584531ac5065e29f839d126224ac2a7854d128e250410985e10b4225241e083ab076e244c491891f13fa267a084c2db01fa012c1ce892b006a0da4001884d1226065c4978a7d069a17b42788241192e133414f81090a1e00cc2d18375825225241db891e869b29f41ce892b006a0d344a483ab076e248c632891e869b29f4001839d125600d459c85a302fe060c0fc815504de295414e8031021a144a0cbc84d12260da416d80fd00960e7401a8b970482065c4a38677180d065e495804b073a0b6c426891306d2000c47d84df01fa2e5c2f58241197625241d58923128a1cac6748035032e0a6c543824f18ae246a0cbc0fd06d2012c495839d05b62134489800311f6137c5cb85eb048232ec4a483b7123e04a41d589230b1e33a449886090c160dc41ba86f3069a100405080b70172249c48489170d2e1ba446788d1115e21e44178883109e21dc27a82b7094e147c1fa819699772514498803514ca0a6c14f824f067e0cc41928947122e246c3668d710d2e1acc59f86e9163e253446787250af615d43c888af0f9e22b42e98940972f000c47d839d125600d44a185ed197625241d583b71246247c137823d02520a6c5cb89fd128d32ee2f68943000623ec1ce892b006a299459c8b97128e0cfc635829f04de08f46ae4b979262131401a868f1ae21ba446788af115a220c6708b9718292ce601a802d025229546ae484d86d20b6c07e804b073a24c44958035074e0ecc1e08923123e25240948b39125e168c65d81830292084c102890d128224242d78ca7115622c44668879119621dc42687f9128e238c2b284a7192e144421f84530bda18f43208d06967303f41b4892b00960ecc48f8129078225241d38923000623ec16d839d16721c64124837106ea0d342008927177621fc46d8871094e32ce222890d193707e42924bbb90aa34fc49880350a5230cc5cbc5871282084c0c14b39800613cc27788551a7e04a447d8931006a250c2f684cf16821cec43f888511b621e442588c9108e21343fc894711c62ce401982210516093c1298d390c8d2ce605080b9122e089c34e82b886d30b6c07e804b073a24ac01a800506d22ce448989fd067e31cc635829f0bda09b411f8d5c96730da400288f705b603f4025839d126224ac01a83a707660f04491891f1292052c4fd88e316721c645cb892f072a168c4a08b4902fe1da4102811b0fb224244a580b10b5e26646794b97967217ac07e82db06d224ac02583b3123e0f044a488e3000a0e9c491814b1546243447b803509e62b9c276887f149e236c48d8871089e129a59cc0fd05b60da4495804b0766247c1e0894911c627ec00283a71246052c47b839d006a17b4549843f094e21cc466888115ce24bc2d18c7095cf21544bc4aa383f2337a549c2790e760e62471c401134624241028127033d0da600288f705b603f4025839d125600d44a38369122600244978a7d07fe17ac4a285210b4625241d5864b124611ec54945218a421864287851300b2016c0c0810d0539148614f829b00b6015c511810d03010ffe53e8005073a24ac01a85ed18e209c4275886f0b460a74082894900ba0eac0a589228013251c00288f7073a24c4495803509e6131c6b880090bd6251427684dd08f60ffc53289490756163c49184f50296293c43f891b11b6232464d447b926224ac110823f0476247c48b840d01661a5c223caa305710ffe01a8a910536246c127826d0d66248c39a8b208013251c6b888f71262131c002839d125600d44a185ed0d1e09c41fc86e9001a002446788d1167222bc43c8709115a220c4278ce112820ffc4a483b7158a2b9c48f43ff806a29942d0829d0ed20cc43ed8917172e252a1b4c00511ee0b6c07e804b126224ac01a83a707660f04491891f12921fe446788af115a220c692892f0b462d24109820511c6250216dc0fd00960e74498892b006a23fc1b482db0a7e15542ab8551043225044a3892f1292167c33a8c970782144428985ed12261914018829a85b70da400188fb11fe03f4025839d126224ac01a844712920f041d583b71226248c48f823d025211ec3b589fd122e0a7c14d80ad064e093c48d82a7019203d4408881711d62334428887305b6249c1a6836b07fe100421f84a688f7000c47d88ff006a251c23d85eb128a13c42748521125e29f464b84cd0ade167c287447b806a250c2f68bbb04de24bc53e829a888f0da400188fb11fe03f4025839d126224ac01a844712262994659876b122e02b467185eb04822514278829f053613a4193824f1236039c13e80c901ea2044475885105b6249c23d89e519ea320a23dc1330282243423d81c499c7012c1ce80350ed6245c532800311f6250c2f68ce3125e168c699823d0062143c32087650ece1f643914d33853e0a6c32286430a221bec3b34ce392621a74056804b073a24ac67a84df098a32f4409881511ca236c424887f09ee13e42c385890bee250415c87e5082a10343b4894b0e2e247a659c447122629941b4800311f623fc07e8035128e31142f5894509e213a42908c83925e168c62dc4cd0a1d))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec2658947020e23fc02582f1125600d418382fb00ce245c48d80b90ede24bc1ca85651282044c2c680e102ce243441085b911b622a42e9476f80ce04ec2c884df1a7e042c36ac95f09f918a648284cb128e24ac02583ff020e23fc01a88f7000a18a4489875907c60f5c36a891f124624bc090813d072a159443789410bda16340b1882111b622a4679894b0ebb1f64658475985e200d43b5829d122e09a46ba46d5920a325447b893107c60f5c48f812f1246048409e8c5f1b0e0bbc05085271042242446d819d1152083465389408c53001447b84cb128e041c47f804b05e224c44958035060e0bec03989171236037c305892f072a15944a081130176242408e85af1b0e25ac653460b80e61644573888510f2209c0b3813308f1132e495804b07fe0bc401a8303061e0c5448d89171226148c1ce83ed09962412291c29d053e09a411c80048997012c495831512260c3c48b83ff020e23fc17880350996000c05c823908aa23ec14f85ed09e204ec283892f192e133428785630066161c3ae89410236058c30d88210d4e236c4a58521915233ca283c13b0216257c1a344cb809624ac18a8913061e245c181891b07fe041c47f82f1006a23dc002826915220a7411d83d70bda248c09e8493125e31c427585870b3a1d644a086470d5a1b244a6844d0e6625c2249cc95021635c44af8ca087ff29944fd8913062a251a083c04b05e224ac180830d06320c4c48d8917128e244c4fe810712920ffc3cd87b50f52252c4a686a5196d0ffe08389491256012c69183131226036c1ea89230e5e0f8418c894713fa0e7418689170602246c178803507fe000c11c88fb0532051413589450bda13c43a184e90d46124c4978c97099a143c2b0861b0b0e250438f8c530b6e25343e38c388927163c6748b6107f90ffe495804b1a460c4c48980db07aa0f841a7891f1246041c4a48319128e27f41ce830d122e0c0448d8035000a09a4547823b128617b438783ff17e2236446e88db119a22a444082c3132a0ff4497856118e213ac4a0817100ba174c07185b912190ff667a8ce919a10b0e110892b0d4a0af4161894b07fa10445f4892687ff001401a85870b1e31c449740db820e2524495804b0632251c189891313fa348c1ce830d122e0c0448d82f1006a241444680db0b26000c11c88fb053204ec127826704d6059c4918153128a208c40e872f09d22334475880910c6011c1bf80c5018e10fc6a041079256012c18c89470626244c4fe8d23073a0c3448b830112360bc401a83ed07ae2414491888d027a036c11c8299049e09ac4a285ed0e6a1a8c65c894d089a0dfc43188eb103a059c085858d01fb24bc1ca894081b72234495804b0632251c189891313fa348c1ce830d122e0c0448d8931006a23dc0028bc3014e2a3c6c382210476208c4a188cd09961fdc00e404b926224ac02580fd0f36036c47f81070a7e15542a88219128224bc4a485df0786167c48240db8f3624ac06d894907861f043df89051282251c1c6c5670543084c2f240db8f3624ac06d8905043b04244a087c30f5e1eec10e89468213084c68540db8f360e7401a83bf07520ed44898923123e0da406d826d04de00142f6823d0e320a7c3b0833f0e721e7206dc3690f3600d414d829d047e0cfc2f689470e761ee406d410781fa1e6c025839d125600d408382a112260da4084894907560edc3da87bf1246247c4a58947047a0a6c13785ed07071a8438d8776821324ac07e82a112260da40848905020e000c01a83830bd60e342788c82871b0a84489804b073a24ac07e8369006a041c1c182410536093c14f85eb0212241400188fb11fe124c3cd893109e633d465e881111d621441c68cb1064e252c48d827d0f460324170894d0d5a305a1c6c79b1256251c2b687c30a0d0e0e15089130212241408388ff19c631121b4ca6513fa3262150c109120a041c00188fb11fe03f43cd804b073a24c44958c8b074e0ecc1e08cbd1246247c4a4881511b621fc15082db125e168c3b48ce70c510b6e64584df1a7e2d0467889430b0e2baa150c9fb14a2148a084c10711fe03f43cd804b073a24ac01a83bf07520ed41e189131246247c4a486d5047a2994484829b14aa04ac2f6871906e20e343b0410791fe03f43cd804b125623dc0028107120a042448989f105b624bc15089490f821efc4a089470b3e0e0a150c0050f360e7449580350542168c1ca876918e2250438a8d6885b723fc47b8005020e2414084891313e229e45998948821324c405380fd0f36012c1ce892b006a322c1d383b3078232f4491891f1292204c40a814b11ca236c3f7887f15ce24bc2d1817f02362cec4a1867915d5041e47b88ff00960e7449583bf07520ed41e1888d1226248c48f894913e21b54083890881fb012c1ce8931006a03f416d81090a7e0da41ff89130a3624bc53e834d13d5146e29f80350a9e15344a3894113fa0cfc109829f005204621ffc3691262042428d85190a7e0b6c07e804b073a24ac01a83a707660f04491891f129204a41fa89410a9a154c49789470b4619d4471817f192e05242f6890d0e76339c3b287cd0fb21c244a6894b0ede114c4c843f5842616842f0436982120b6c07e804b073a24c44958035000a065c4978369122629f41ff85210b3e168c4a089490aa60eac4a3892304da) (q (ReplayFast.packedGroup 6 0x34bc4a647fd99d2163c00288f7125600d44fe86370c72244c17d8ae71236220406f88cd00ba23740a589b7124510260028455020e23fc02582f1125600d4181830f062a246c48b891301be09a4204892f14fa2a44291823b0bda31c4275817100b91026025892b062a244c18789170606246c01989490f7e001447b8455020e23fc1788931006a131c2c78d71091a25142f5840912862a44291868f044208dc1ea891f12461c3c4db8495946a1812246c58f0e5613743a98b79189910266b880331292163c025892b062a244c181891b04d2041c47f80df061e245c3df845515460bc449880350c6e18cc31a805d05d20bb40a582a5087e123449189270f2226dc46c88dd11b6233443888a9110212946708409186e250222ac0331292041c47f804b05e224ac22a8947092a1e6c3e087b50f5225044a5894d0ace177c2d586750e0a1ff4383449588aa251c0198949120a164c49583c3020e23fc02582f1006a125400188fb0276132c49785650cea325c4a185ed0d12244c3f9891b05ea245c05c82390226046414c882f81d2191410085a90a211fce13586c5132a0a64592870504722aa42d4468987860bc418382fb0736328c48b891b02ce1b144128701115e1a9446f894b0e161d52265c13b0b2624c464a8ce90216257c294449588aa251c0198949125624141e1810711fe012c178803511ee001424a892f0aca19d443789450bda1cac26589130c16246c17a89170d4608ec380870705321b4402d87d30b52288a305c0df1522044c08b823b0c32030c10685a90a25132e01989490b2624ac1e1810711fe012c17d839b1946246c3a980df11be0874457882502cd12562c98931192a131c67484ff110a220443c88cd104e23740b385830ea511560198949125624141e1810711fe012c178803506060c3c18a891b122e244c24a8003047223ec283892f14fa0a6413585ed09e2133464b84550a1d1256482803511ee001406f821d092624bc53e8a91047617b4638886f08ab158c2d4421d826604f409c8d43124612144864033820e23fc49580330f360874025892b0066125424e879b07fe041c47f82f1006a241422a89470996244c3058629125e159464b884d18f217b2314c00311f604ec4988035192a164426f810b1046207446688eb1102218c29484f7098a250c2f58241128a0a7c312862107ae0dfc491460b920a132c4898455128e00cc3cd892b00960ffc08388ff05e200d447b80050eb20f8c1eb891f025e248c090813d0c1624bc1ca85651282321c43787bb0bda1a844a5460b820e23fc498892b192a0bbc62f8909014202cc0d1819d122e10f4106894b0f762502265c455128e012c4958033093a1e6c1ff810711fe0bc401a830705f6245c48d84cb000623ec3b7892f0aca325c6a88704899700d447b800501be182c4978565092f1c1c4378b0088ab012c4958033092a12741ff810711fe0bc401a8303061e0c543e186db0dae246c48b89131282148c1eb8923027a125c001845511f6251427482630e6a309224bc03511ee00142498a91125e08ec121c59d18e100ce495804b07fe041c47f82f1006a132c4a38629105e0e7401989130eb231ac3b5829f1a760012019c92b009620bc24b839d020e23fc26589470c5226444a083ff05e224c401a830705f60a141d383b305060a0448b891b1246247c3f98003017204a412188fb0066219449785a30aca05fc0898511183604cc06284d51212011c2d788030d12329a432c991128213cc2c48bbb13d6133a3f9c991128224c401a88f7000a2a8c0a5890d0b72219449785a30aca05fc5ab85130236049c05084c3121200742d78199155a1fca432cae70b12262a417c6290996251c495804b07fe041c47f82f1006a2194417891307da31ac3b58d3b053d29e666185ec905f219400188fb020e23fc26589470c5226444a0892b00960ffc1788931006a0c1c17d8917123602e4417892f0b46159464b8113023214442f680c501c2081431e890d12121c140a085b90b5e1f34653894d1162114c43c8839036520be495804b05f6246c1838917020e23fc26589470c5226444a083ff05e234fc4178589186627ae351887f1972236c4a688a9133f16dc2e949918ace0fd2417c855020e23fc26589470c52012c4958307122e20bc17d891b10ca000c47d89430bda2d04362887f11b621c4252843f19362434229894d0f9a1e52432c6290996251c495804b07fe0014432891307da1d62432c629020e23fc0028aa3121a23dc2658947009624c44958035060e0bec48b891b01be20bc4c884a510e621d446688af110222b4573892f072a15944a08b57194e02ec43249919256112c2298923129a052c3e68d34905f10044d189090f3b081405d81a08c53132c4a3892b00960ffc1788035120a18a41ce83bf076a244c48f8759196a0a7a314c9050996251c495804b07fe041c47f82f1006a18a43ce8913105e24bc2b28c970bda21343b5829d198a245a426c03507fe325c2f682f111c6246c17a891704720a64322863f109a1442471c26b0d8a2c94426c75f0e0920be00188fb027624c401a8c950b22137c08588211046207446d88cd11d622a444088990a5213dc28f84c5194e250c4a085eb0482159c3f28945053e0a642f287050c420f5c13e82010d8e16143f7c90d0b8a25323cec00311f6) (ReplayFast.packedGroup 6 0x1f9446d88cd0bca20b4440820d0a52242469f89a31226066408f8c5d123d182e4fd86751292132c4974479806614fc02582f1126224ac01a854f06060c3c18a8455925e246c48b891314fa101e64b8239136617b2161c0330a7e012c178892b006a001408389470586246c17d830105ea244c47f891713fa1dac2038455125e21bc43285ec88ab24ac02582c312360bd448b8035020e251c17d89130ed6101c1ea892307da2524397830111fe0d3c0028aa3121a113c1f0891f006614fc17889310a9a163c67489410ea6084c46c842511b602ec43889090813103c2524407820e251c495804b0586246c17d891313fa0bd448b8005006614fc1788035120a101c497886f0bda08ec35182990e02321c02d86d10a221f343e985a8880f041c4a3892b00960b0c48d82fb122627f417a8917060223fc00288f7126200cc28e851705e200d42c88c9505920a64127826d00a609c402b8923128a11e409e87350892288441242c9844208dc48f812116f6361a161c107128e001449880330a3214fc02582f1125600d4161840911fe037c089811708aa24bc43789450bda0b245518213040a24344a08909195a030c2dc879b0d461c0435686c7129a1cc4229878911d223ac452886d0b9e12942c38a6f0a210b2601a82c3000a00cc29f8455125e21bc2f6840911fe041c4a3804b05e224ac48282c912261d64547860b0c32184c289875f190d0b2601a82c3000a00cc29f8455125e21bc2f6840911fe012c17880df0226041c4a388f71262146428e851712560c1c651891701761a8c484811d1b0e208441188db119a20b43fb8199003a1004203822105920a944934455806a0b0c20488ff006614fc02582f1000a037c08b8107128e23dc49885190a3a24ac279854d1282084c10689051212087408e810b1042236c41681991346105c2d5894b0fbe177a204c107128e0014019804b126224ac01a830d0626036c2aa8551122e244c4a0892f151e167c11d8c708587041c4a3800511ee00cc29f804b05e224c4495803513fa27ec33a8913129224bc189830710aa15342c788ff122e250406f8b57022e02ec1098909120a16ac08e821d1762177c0b180570f361bb43ef882105da252c46d843f082e21c42524107800a00cc29f804b126224ac01a85570a9e0c0c187831511fe24bc48d8917122629f4548886f15c900ce02582f1125600d401989490586041c1ce83c107560edc4898923123e08f414f829513fa099c4a383031235041e161800308aa041c47f804b05e224ac01a8409128e28d44978565153a2c0648d896905ea345a54ec035009600cc4a482c3000623ec2048947020e23fc22a834f0ffa28d44978565192e17b417886c50e022a744898aad84d60a7414c8b25005205d408c4a9d8d1600d4025803312920b0c00188fb0812251c08388ff08aa0d3c3fe8a35125e159464b85ed12860bc449583070736245c05c86a50232252c109870b1282162c6778c29146e33ca51ac04b00662524161800311f610244a3810711fe11541a787fd05e224ac01a858f19d228d448d82fb05ea244c48b82390ed60a641ea824f12461cbc0a28449153a26da51ac2c3000613cc2778033129233a42c788fb09be012c2048947020e23fc22a834f0ffa0bc4498892b006a28d44a285ed0e561d4c46c88dd11c2236c46688791152220445e886b0a5213d442a80390076147c4898631194e09043568941150e159c491870506fe1f4c226894c946b33a42c78931125617ac3628943098a13d444088cd11ba26dc3a989230e4a27ae13a86468ffb24c4495864913fa19d4489892f05f621542c7891b0a52220446688dd136e1d4c49187250e561ca44a2894d0c661d0e243879888130b0c00188fb0066252408388ff00960bc4495803506060c3c18a87bf1236245c489823908120a64543824f04d6248c3a189450bda13c4397814509d2192c3fe89b70b0e163c62d892e8ffb237447088cd10f222f4435863106fe1ab4357843f1a0d1026161804b12560c54489830f122e08e408388ff01720c0c48d803312921efc00188fb08aa0bc43248a7d125e163c20489450bda1cac3038753129e0b2c46c8401054a236c493887119661292204c58f126200d42f5826b12860a542628c1507aa220449188cd11ba2fc2161c0331292012c178892b006a0014161839d07820eac1db89131246247c136829d052a27f411b8947061e245a161c00508aa00cc4a4810711fe012c178892b006a10244a3834f058624bc2b2867510de17b43fe891b05f60bd448989170eb2219611d829900a6016c08b81750a211ff60198949006a041c47f84550812251c1a782c3125e1594002867510de251439585ed1546243402582f11256037c0898117042608144a080c30b161a8c38086ad0d8e25341c6c45312e10d3e495879b0f820e344a042c380662524674858f0812251c22a810711fe0014551890d11ee012c178892b006a12344a285eb12861ff4432891b05f60bd42278913122e31cc138829907aa0f84491891f0e420d3c4db870f11b20b0c46d8871094a1004208877f1295219647b8ce9091a25143fe85eb1286163c00282f1125600d406f82770d8a0ba4432891318e62a3c1ea83e10442248c48f824d0e1e0a94493840317d12196674858f12562b9c44088cd11ba26dc3a989230e52))) (q (ReplayFast.packedGroup 6 0x24c40538551068a2b9a141c0db000a00cc0e3892b006a0a0c47f8aa3121a07344848405122611e4181830f1236245c06f840688f310144898033038e036c14188ff12560014551890d03b625041a6892f1ae224c42a781cd1212041c47b803508f225242d083ed02122bb40c1879b00ae0144093829b080e11ec12644799ae224c42a7892b0b1e1efc2468b71059d101e1988b50880b00cc0e380db050623fc4958005154624340ed8941069a24bc6b881cd121223dc18a88551a4a221443c8847052208a4112891f122e049c61f428381b6041c00288f70066071c498892b006a0c640f781e303ae155c4a08909121a051c65281bf018a038c21f891b0506244c1b4892f0b3e31c42f181810bd6275c1ea89451292248c325825f0d6634a41fcca0905c10da649880a70aae35c467a8ca1068b25ec07942839262029c2ab80350d32322c079881511b6210443f82911aca08a404f8b2e81b7001447b8033038e24ac01a890503d207b40ef81d311fe2504484890d00960374132814d1246036c1418947067e159c08b428391ee241401981c7125607a447f81df1212012c00281d3121a0374132814d1246036c02c81c1122e07b44a08107126200d434b830f050624bc2b1851115a616742f2886f0b0e2a444a4879b128a246c397864b0d661d4c53586e0850724ac18789310d2e02cc01981d3121a153c41b8d71192a328424c87ad10fe253446d84830916212c493891b05460ada06dc92b0066074c48681c7038210fc1328133122e07b44a081e911fe00d44898ca3044a036c2b385e5022e1f94196894912361cbc58440db9226251c34c80da820f001447b8033038e24c449580350c92041c14189fd14fa0da45328947125e25242a7858f091a25142f5894316e20bc4181830f0632246c48b88ff01be2a8c087890d017635e2141c1070c92001401981c7125600d4489828313f619d44a4892f0b1e0d1447f8aa3069e24340ed89410ace179437c87d3022e253406f872912361d4c17d88dd119a34f21a2c8550b1e001447b8033126224ac18981d70aa2029c1fe890d10fe051c46d8ca5102a031407942839226041c00288f70066071c498892b128e0c5414188ff154624340ed8941069a24bc343834502121a4c3ed894a869b158c2cf85e0868b251c489893109e6153c42a868707f21e6c084428392560c540838649000a23dc01981c7126200d40f781d70aae322c0538941121a051c65280c501c603cc48d881511b6210443f828f0522359412882290302248c1e5891e820f192400288f70066071c498892b120a07a40f681df03a623fc4a08909121a03740258917020e251c34b830f01b629f41b4892f0a9e20da06dc9171256251c187803303a624340f6894103d223fc4898ca3044a0a44420884511b622bc425888301b5041e4fd86750ace16ac2f040db9226245c112892b060e24c40598033038e070401a89470d2e349415c892f080a158c493811708fe0d12025c0bb156100ce498892b006a012c178803301b60e7469188ff020e11e44a38283120a0b0c2038913053e146c120892f069a17b2203c92b01b6041c23c89470586012c1418905000623ec1ce8d2311fe1244019853f05e224c401a830705f60a141e08281122e246c4a480b907ea044c4a080c501c21534486892f028216e42d181b30a2220d426a83ff919a202402342c393fa27ec48983c112910a0e1ce82f1006a0f0c1df83b51292244c48f83ff1791041e495804b01b60e7469188ff093a124449880330a3a145c29f82f1006a23dc0028107128e0b0c4828197154624bc486867510de1d644a285ed12260c1c17d8285074e0f0414189171236248c4a486a301be052c1398d2f0b461c040bf894d0d5a046c39885c50f12007447488eb0fd90b0e1ce83c3077e252448983ff0eb1036e019853f00960bc449580350586000c06d840711fe2c0420388ff0fe6244c02582c3000623ec23c894701b61a24019853f05e200d43f7892f192e2ab42f647ef880e23fc3f9891301b60b0c23c8947000623ec019853f00960bc4498892b006a153426f851b12820fb41ea82131292248c08b85e5069e163c67480e10fa61fbc4df44078fe6244c02582c3000623ec23c894701b61a24019853f05e224c4495803506020c342a8891b122e101c49747f380960b0c00188fb08f2251c06d8689006614fc1788931125600d4189830705f623fc48b891b0172044c08c80c501c2084c102890d128224240a0854d0b7224bc64b85ed0d8a1c0438286a50f36252c20b86ed087e112c2298923129a1cf43cc46ed93c206ca344c92b13fa27ec489894906261ff41a788fe81b70b0c23c8947000623ec019853f00960bc44958035120a036c47f860b0dda24bc64b85ed0d12246c17d82f51226245c05c82390ed6044c08c8299109a20ba344c0350586000c47d8479128e241430580330a7e1bb44978c970bda012c1788689122609ac3f988e305391a261618479128e00cc29f800311f62414305804b05e200d4376892f192e17b436287050f36250c06d88ff027624c428c892b060e328c48b80b902260384486886512820e544a485930d1121962c685b912da059a376c2c3000623ec23c8947120a182c06d88ff027624c401985190a3a14fc02582f10a9a132c2c88c95021625044a488211046) (q (ReplayFast.packedGroup 6 0x83c48480a3023a036c4a387eb1262361c410882311b6233440a87f701f203bc29f85170aa2033400e892f1236088433a832b151e21bc38389130bda0894351891681b723dc004820f1212047405181c7111a24c42ab803397a6361a004c035125600cc0e380db073a0b2c47f8265120a0024240890903ce07344a0890d032e248c0a4818102f216841ba4197806624ac0e38265120a0b2c47f8009090224240f3894101b60e7401a83ab073e252448f85a10252060a004c265120a0b2c47f892b0066036c24f849b073a071c01a8005154624340ed8941069a24bc0cb834f122600241618567067e2ebc635434f925600cc16588ff04ca2414551890d03b6250406d81c7006a0e9c1e08923129216845a44265859623fc06d8033038e24ac0ef83b51212247c132800502563222132c0db12560ea4491803303a6243416588ff01ba053413242cb806624ac0f481e3120a24241a7812511ee0014165847b128d0d3e495803303ae24340f7894103d2241406d839d038e00d40c181790b4205244a483ab12450b2e495803303ae24340f7894103d2241406d849b073a071c01a88f7000a051c6528181018a167c141c369125d036e01981c7125600d406d828305960bc41a78905090224240f381cd1282243420989470ace046408b80b901c235d448b4413806624ac0e380db05060d3c48284811212073448682cb006a0c54181830f1226246c48b80b917ed0d3e16582f10506036c01981c7125600d40ef81d3082624244868947016e0c0c5be810e85970a0c06d8033038e24ac165894708262414240890903ce07344a0890d069a26442b38525125e25242f28ce90b1e0d3c3ef87d31296253420b872912aa128a209c28301b6000c47d8033038e24ac01a81ed03be04ec4a089090ace02dc64485e10bca04640d0811b0256161c3f287df067e0ce4200891f1292252c48989170e1a328c1118be485970a0c06d8033038e24c44958035088e2414240890903ce07344a0890d069a1494497854f093235c4489851b0826245c19880b904722fdc28e8c090d161a4c4a782cb1296109c155451d81b60a0c05c8033038e24ac240890903ce25041a68401081e105c4a7891f12961a9c09484cf0de5104e20986971811146e495879b0f7e04244a4449981b6000c47d8033038e111c48282831256120448481e712820d3449784df1262153c0e6890d0a4a1a6442a8499037a0314070891b04a60a3c42288af1016220c023857709f9126642a84df026605244918257051e211442188af119a220c43384fd0aea0dfa223c28301b6000c47d8033038e24ac01a81ed03be250448480b71912068408d812b0802247c2238913092224bc53e8563192e17842f281191286161c2ce879b0662252448b86570e1e08c41af885d0ea9124609d8591192a25841a34447850600cc0e380db1256077c4848c89023602dc0e9890d03da250400188fb027624c401a8ca30d320e0449785630bc204442c380e102ca246c411825317e90e0609d8591070225740b2428381b6000c47d8033038e24c4495803511fe07a40f781e3120a25044848125033a028405e8029122e0c342238479125e137c67a85510506244c4fe8491018a039c079832710220a64475824f04ce200c4918145008d124647f89310066071c49581e9120a07bc4a0844708f224bc2a88cf501b6000c47d84df03c62424092819d017a245c18680a103ae243465281330292248c248891b019209744e480f2892324ac01988ff03d224140eb890d194a052449181c7038210fc09984470506244c4fe80db03c62424092819d017a245c186819f080200a40f78941006a0c9c2458299129a093c67c8733141d0a0e47f89310066071c49581e9120a07bc4a0844708f224bc2a88cf501b6000c47d84df03c62424092819d017a245c18680a11a7e0a0c06280f3102a236c420887f19ae0a3a223c8ff1256036c01981e31212071c0f48905024a067405e8917061a067c200802b014207bc4a08003126200d44a385570d2e12444898499125e29f42cf85e30306143c3cd83e107da13c448f89490bd6250c32b8231088d127655082b8893323fc49889470aae24ac06d803303c624240e381e9120a04940ce80bd122e0c340f7894109e615b42f085e50f36176a248c93101b624ac01981e31212071c0f48905024a067405e89170d2e155c186819f0802028400188fb0d32322c14180c501e6204c40a88e511b6212442082b91922089c1674283991624ac06d803303c624240e381e9120a04940ce80bd122e0c340cf840103ae24340f78941000623ec65281c1029210fc4918257051e210446d881510e233dc25181078f36179206dc033038e24ac01a88f7000a041c06d8283128e11ec47f8aa3121a076c0e6894112120d344c88567125e25242f2858f19d20d3c3ef87d3129a114c2e287290ea6236446d88ed0f121ab42488913067e045c212870100a602ec14c86130d55124601981c701b623dc0028283128e11ec47f892b154624340ed8941069a24bc4c889490b1e0d3c67485670bca1f4c4a687290ea6237446680351a7a0bc417d8d73022d11ee01981c7126224ac0f781d7014e25044868147194a0314071891b060211e44978cf50aa203cc40a88db10fe359465085e319d21f944a444798b3e15842f044059916) (ReplayFast.packedGroup 6 0x125c4a3844712260f144a48219072a317c4974497920a23dc004820f1212047406d8203121a04e447f8931014e071c1ce888d0aae0b0c07c892f1026205447288db105620840b085870b2625243f48ccd1952250c33c87690e321c5448f894b083616cc0cc4455860a0c5c188891b1226245c134829504ca08dc4a483bd123d111e1ce8009006a27f419e829f13f209c413685ed124608fc1d1891e81b7241447f888d0012036c00188fb126204ec2238d0508aa25040f585550b1a059c24b8821121a236c2498815018a03c222ac00911fe241406d84471a0a000c47d813b126222341ba819708aa0bc424b890d0926039c23981bf02a612644a387eb0bc6179425f856107a616aa24cc2f1001200d418b83111226245c13383cf04720a5224bc1d1018e059c5e880f088ab241406d8447032e23fc49883750012341400188fb0276223422a890d08f607744848493018a039c0798473102620540df88e511b6054c424882102ca046c0ce819f017a00a4200842d086a245c48f894b092e1a7c4a382b90fd60cac11184bf079e244a24bc931001200d4161892f0d2e0ae411882231286244c33e83231509124e0e081bd08de054a23dcbd302cd11560e88b72888f000c47d813b126223fc4468009038e11ec22389410aaa16340b388211046236c46688151152220422a8947092624340fa89090b5e02ac2e68ca701e216dc3cd80c911ce2532249c555018e16e407885270b991156178800311f623fc01a86d3068e0c1418b83110ade1152223c00311f611ec17881c7027624c44468009006a080c107890d1212031c055844702ce208446d8815106603c429f85570aa2251c49787eb0c16325c38285ed0d861b144a6891b0b8a118c0d9444785e2002401a85910b2624bc4a48395088e251a23dc1c7027624c4446800908f625042aa858d16e6059c486882103ea236c4848815015603e223dc1c7027624c444680090406083c4868909018e02ac0778811102a23ac46d8803106220846c38167023e15cc2b88593123e011c0d681b312920f7c0c2843f0fd2249c20f8ccb0976248c12b825d12260c8c48d4447860a0c5c188891b1226099448b424388420a94163421d88e6246a06dc90511fe223400488f7000a036c68289311a9a090c4a081eb0aaa16346c3882111b6205445480f901e2031410e8947056616e42db890d129a109e23b81c0856724c447f8555001217342e985ad0b5e1e6c4a58909086a1df40d086a50181090e06d800511ee23fc4828009006a0acc0e8890d04860b2448d830505fa0bdc4a38913122e1fac3b585e30bca0fa4209c5610b550b2607184730381090e0cb88ff11ee001415981dd12120744486893106ea00246a68d05111a00d42098133029a01440b289230382207421f847308d211dc475891b124e2534431873306fe0dec128834b1226247c21683db0342090c6a780c0848723fc47b80050566074448680091a0a35344988375032e104c02881c108e6246c0a6892308ee2534399843f026622340b2881d11d6218c1bf825f128a17ac128891300b200d4161892f14fa090c1644413911a00240de81bf018a11bc0798923102a04f446d882102c90b264a486d3111a0024099814d00a2015c0b289230382208440e872f087e11cc23b88db11d6246c4a686cf0e82232443187a50c8e0dfc675862512890b0e36988ff111a00242798d710ada333a0cbc0090b0e164c0cb85e2856724c41ba80091a9a34144468d871042208c46d88cd102a220407c80f1018a08744a387eb0bc617942c38561125e131c62f8133058508761788931111a00d418283170622246c489891704d20874249892f14fa0a6411d82b305910dd6004853f0aae33b42f24369869e03cc40a88db108221fc148801b09fd0d3e009801505af0a444d484fe85971a3437442c3806a13fc27b8d3f09aa188c649891284cb0fa45328522832f1fa44a440db91ee241447f888d0012071c06d82f11262029c0cb89410aaa16341328947058607d4484811d0b5e361c410881d11b623ac40a882d1152218c07881990b9a175406284010afa15ec2db879b129a11dc3c987950976071431d86c70712251448d892304be0b5c1bf42c384ca251c48288ff032e25042c689310aaa23dc05381c7111a0024486821b027216e40b388211046236c46688a90fee174c2e6879b0a3e16b44a584350efa1a843528943122e030411981a302360072132c905126223fc0cb89410aaa036c17881c7000a23dc4468009006a1b4c18b83050ade244c48d826904ca07d423980e31212071410e805905de24bc53e82af95a60a62132c905032e25042c689310aaa23dc05381c7000a2234004890d0272059c2498821125e236c40a8b84832f23dc49880a7120a036c17881c7000a223400480350406083c4868909027204740af88211046207446d88cd11d6205441687f71132065c29f85170a32155c2a8801d0332251c49782af0fd619d424b8916832f24140048203121a04e4107890911ee24c405381c7000a223401a82ef01e224bc0668b851236251c3f58675072a1584383870510de252436385ed0b2625343088bab09aa143206dc1c711ee223400480db121a080c0fa89411212028c08e89310aaa00ca06dc1c701b6250449885550b1a2dca06dc1c7000a23dc4468009006a)))) (q (q (ReplayFast.packedGroup 6 0xc47d813b014e002401a8563015a17944a4879b0fae2534394851912260cec28dca7d0232325c014802b0bda0a64322850c8a33328c34c8a7f02cd11562c681971281086607e80a7120a00240028931043211544a081d503c2154c1a9890d1212343c06e804b123606f40e08917029a10fc23b8697124625343d587330d6e1e2450386e488ab00141b580fd11ee00244828d4d1262029c01a819708aa244c19d82af125e141664a854f12c20b0a22ac90501fa065c002836b11ee00246a680a719461a640b28823104a233445788431a7a237c148828f125e08b42b180ad128617944a485eb0f362ba44a24219800a0dac07e88f7001224146a68931014e0864489833b05b625042c6835302c625ac16e436b814e24140048133027a04e4491890d01ba29ca1a9c0090b7216dc486894d01ba109a16ec5530012174c2e6879b0f6e1ef42d7894b1292242421a83e909810b6e00480a7067623dc4828d4d1262001401a8197055e24bc64a8d87104e21e42a7888505850abe53e8563022e015402982ae858735c4668421981fa23dc00489051a9a029c65186991b0e208c466884305220a3c11682250452250c48b891f0bd60cd4215894504aa096448d892308da0f1c25c40fd814e24140048035038e07fc1058217121a24244a080db000623ec09a89310aa616bc2dc858d0b9a22ac45888cd10f2232c413838f19b2058c4898649023e0cec48f80ef87b62f2206dc009014e085c4a0820b121207fc48681c7120a23dc08e89310aa616bc09c85b90b1a17344b58162814f2414004803511fe036c1ce80a705e203f4077800481fb11544a38353088e244a053c0a701b60e7447f8905001200d4161894705ba141400188fb073a223400483b9078a247c4a487e713f6341410c83571212077407c8815102e236c466887f11560b6c28c80fc86af04ac6a542dd91fe223400488f7000a111c48983c5075a34144a4892304320b744978395128207ac62c851885bb0024682888d12f2101443f80c511b6205407c81d1121a05340de42c3814e036c1ce890511fe223400480350da60b7400188fb1a0a24c41618557027624bc1ab891314fa146c4a480ad128215bc0f5858d192e03e42f68817119a22ac1b5890d0926039c292c3230a3b09ac14e451b920a036c053800911fe3414161892f12620d5c4898a7d05ba000c47d813b073a223401a83bd0762247c491823d092e0a6c48d80e7049e09bc0648493128a243427481d113c9125e1918a8085bb23fc446800911ee34144988d4d0586155c4978357122629f416e8949015a25040f5858d01f2205446d882102c204cc09e81391246243423781be85bb24c400488ff1a0a00141ce888d006a0ef41d8891f124609b45e7829b01820d9c48481dd0f020b721abc557111a00241e28699129202b44a081eb19b229dc07c40ad8fd216742f140a781b60e7447f8905001200d405380ad05e203be077894706a6244c4fe89f90ed60a7c48b824105ee29e21a9c2f1073a125c00440ef85e2002401a8305062e0c4448d8913122e1264132892307622522056c0a7000623ec0e380db073a241447f888d001200d4498813b06a6251c07789410aaa163428d8813102a205c47288db119a212441088ab02c2146448989fd067a1dac14f89170442090411e80ad1286247c34e8357057114662c6839d00120ee41e283ad123e252449187e713f6296c2f68cb10e32252c3b08cf30f421ce44a640ef86a6251c053800311f6241409d8931038e036c1ce88ff111a002401a8203041e243448480c7015603bc40a88db1042146448989fd067a27e414f824f047a279448f8573023e058228cc0db11fe24141e28519043225221a9c0a7000623ec482813b1262071c47f888d001200d436985570a36204c40a88171032239446d88cd115e221c43f88ab119e0d1c4978353128215bc2c68cd90c92325c4a185ed0d1e195c2fa894906d624340fa89090b5e02ac295436b9262155c2dc8b270ba610fc3cd87ab1ab10d4e053800311f6241447f888d1262155c28d881511b621fc1a3892f104220444758831100604ec0e380db073a002401a8203041e146448689091226031c0558a7d0a3a058408d811f123e08f414f829b096a12cc191832f049e0dac15389e507f615e428b83528a3b031c0e38009006a15cc2b88047164e06b4127843f030a0a7449384b506460cbc15383fa8a37071c0048d8101f224340558d668a33036c48283ad12460f144a483b9123e029c00188fb027624c40e388ff111a0024101820f121a053c48480c71b02204447588030a2e15e42e28047129a093c39c8d2c8a2f24c46c0881111d620c40638009164e06b421f81851996249a282c91313fa0cf44fc829f048208f42f6891f04de2daa24fc31d04c9029e06d839d11fe24140048005014e0bc422a8947088e244c24bc3b9078a0eb418482fd123e252449189170a0a246a22ac2f1073a002401a8454814f23dc47f89051262029c0e3888d0012125c4a085550b1a03e440a881711b6233441088ab093e24240fa890d027216e40b085cd0ba604842d6879b123e252c2168c010ef61df406087170d4a25243de8946893f163408e85af02c215f42e6449b8b1a04e42dc8584892f23dc47f890501b624c40538005038e22340048203041e24344848139023a) (q (ReplayFast.packedGroup 6 0x244c22389470aa60b7445588a9119a236c465889b19b2192414e805300ae09c40de8945121a188c310849a8847029c1778105128200141a987fd11ee24c407e839d120a002401a83b9078a328c48f89490846208441188db119a2324440878b125e202c4a386750aca1f9c4378707023213042f686a3085a030a405c0090aa60e3a3fec105128224141778455126203f405380090676175448985ad0b5e0ee41e2894b1212247c4a484350fba357a082c2ef014e002401a810512260cec3fe880b125e158c28d480b920a1ff400188fb02760024053810512260cec1778781128e115449880fd073a00d42798c950a9e35c416184df110a21e4413816102363224484811f123e08f4077829514ca18e412785ab128a178c3cd87d7167e25323fec009014e0414489833b05de1e044a3890508aa24c401a8005055e24bc64a854f0586257c21141058012029c1778781128e241422a893101fa0e741dc83c5075a328c48f8949124602b43f4892f0bca153c161887f110a236c43c88c9104e20343fc8423000623ec26f8105098212fc217847112961e7c4a64105920a23ec09d8ca305de029c0048329020a246c249825317ba2432211c90505de115400488f7000a35341b5816085df24c407e839d014e24140048035038e07fc1058217121a24244a085b90b5e1634177892f084617543fe891314fa200e14e80ef053e247c12083a30bda09bc49147fd814e24c40e38009042e25040ff890d0b72082c48485af120a16342ea842305de24bc07e8035078a252425b89470cea15943f387f3992e1dbe38286890bd912de25b80088bab002419d83411226251c25bc5530b9a29641c7442385de24bc4828009014e085c4a0858d1262082c48485af03fe24342dc8139038e03f41ce803511ee0014058811d084612dc0ca891314fa0a7414f805b15a506561ce8009075a328c49181611042236c41688a9033206542e78401030a1e6c4938465097512de4828009014e085c4a0858d03fe243409c81c712620cec1a08913128e328c34c855302c2175466c4423920a029c004820b121223dc08e893101620014177892f042e25042c685af03fe24342dc8139038e03f41ce80350a7e159408685cd128e22ac45888cd10f2222c4658827071e33640b089130c92003c14e829f0a5609c434b81af0bd90bbe4828009014e085c4a0858d1262082c48485af03fe24342dc8139038e03f41ce84f3192a15342d382ef0b9a23dc45588b11152000c466887911b623ec44088271136137c29481610b0a13dc69f8ce9023e1c9426289131292247c4ec8942856f27f407740fd814e2414004803501fa251c1a084b7126211543c08941099607540f0890d1212343c48d876f000602dc64488fb0232068408d813b0a7e15942008431086a108c49789171296249c26f8c950d3e0a8c0b288211046236c466884b1102355415b476f920a03f44a384b70996002405387811282078448481d5121a11544988341006a23dc002804b1a9a0dac06e8917037a045c05980570a7e159449784c7192a059441188cd0fee220469e801d19a2244c11086490531132e00480a70f0225041a08905006a1fbc00188fb0c16132c49785650232325c01585ed0a2614342d4863d0c531f9c38244cb800623ec30589310012132c2a689490ede1f9c48983e90c5210fc25f47ef8012029c3c08941120a11544988341006a23dc0028d4d06d60d4c10c804b122e02cc3f6892f0cea159443781170bda0154514850d0b5218446a347ed992a153462f47818fd61dc62b385e4896f002405380fd128e0d044828035038e07fc1058217121a24244a089310b5e04e42dc858d0432000c47d860b021624bc2b28c970bda1a2438087050f3612dc3f088650d56328c6b546898aca000c362863d01d214340158112821716342a6810b070325ac2e64219921224c42d78009014e0d04482803511ee001408e81631042236c45485cd0b9e14fc2a6879b125e19d44378cad0bd903f60538905001200d407e821900061a241c08913067612444978a7d0a36158c4a081d503c2243448480b719120684016829f079e12b40a981be89230024053833b000623ec482813b006a137c64a83470922221408d88791912203448481c9023e243448f849307b608f406282950dc3093c02343818d12241407e84550432000c47d813b1262029c0048ca3070224bc370894103c2154c484838f1912233c08d8ba48dc31a6400188fb0012158c05685e512921e6c3eb87e3129a252c39486930ea6236446e88df11b6233445788c91086227c370828f0d6e011448d8bab0ee10e0634c890519461a244988219000623ec07e80a700120d1c1c08885023621e4644884712120a3c0e48253121a1d66687891a8d13241407e84550432000c47d813b1262029c00480350a0e24bc28c89410aa61a24489833b14fa148448485af01de247c08f81631042236c45482dd194e16e42db879b0f7a24344a688d312911486498800311f62414283892f0a3225042a984550276029c00480b71912068408d843502c6252c41087b711b6148237cc009014e0cec482845511f604ec01a81671042208c46d88cd1152202416e85790b7216dc486894d092611dc06281bf008e054c12783cf05391a262a9800919460e3c0b385d5971e233a28cc90508aa) (ReplayFast.packedGroup 6 0x68448d8431032d072607e80db016a0bc40538905001200d417f830b1236245c05c810f01c224340e48d02821703f406d80b505e2029c4828009006a23dc002893106d6353422a810b1226141449782af05bb25040ea81e1121a2424687804b1236065e17c89168217036c07e80b5014e2414004803505fe0c2c48d89170592286405d86ee81fb036c05a82f1120a042c07e89470996065c10cc91313fa1ff20cbc0db01fa251c00484cb073a02d41788197120903f608580fd01b602d417880a7120a002401a86d304320e7416d89130ffa29f45328569129204641d880b90052248c48b849705f2246a16dc39d01b602d4178890500120bfc18583b9075a246c48b891f124610ac23684b8850b08e448b42198216000c47d80fd1282036c05a82f1120a002401a82191226141c2908931125e24242a9858d027629f42d780ef0df2247c01e803b023e058c410882311b6233445488bd05ba329c2bd85b90b6e1e6c36b86db0f7a18c4486894d1292251423b8caa8433042c00188fb01fa250406d80b505e2029c482803519460bfc185891b122e02e408c810f0a7e038448681350a4224c4484858d0b7216bc1c081668217036c05a82f1120a0024002810b128e1fbc1ce84471226065e1dc83c5075a247c4a489230fce12fc260846d0856246c0cac2f3122d042e48280fd1282163406d88f700123534002836b016a0bc401a819502c605841ce8285192a042c4894195926203f44a08553014e036c0028353120a163447b80091a9a02d417888211046236c46688a90fee0b742e985cd12261e6c3db87bd0a4e328c1858b3b1296252448b89430d4e349a07ec0db016a0bc40538905001200d40ca839d01fa000c47d89310f0211544a3819712261ff43248a7d14ca24bc4a485ab192a153c29483bd0762178c43f891f1246236c11e88c9092e06be688891a81fb065406d80b505e2029c4828009006a23dc00280fd12620dac3c08d4d128e065c48982af125e32542a7816112be0b0a0cbc39d01b602d4178890500120c2c1dc83c5122e247c4a4842b0fd213020cac0db120a065400188fb0996251c2838519125d065606d80b505e2029c4828009006a23dc00280fd09960dac6a6894702c60b6c4118913119a328c17f888112361e2c06f892f0ac6045a07ec0db032e241206dc0b505e2029c4828009038e07fc1058217121a24244a080fd122624c42d785b90b1a036c0ca80030ffa23ec3248a7d125e32542a68c2f0a51065606d839d120a002405381ff121a04e449880fd1226085c4a0820b1212071c05a82f1006a23dc002811d0162111c3f68947021724bc53e829d053e2bbc138891b0bda0be40d740db920a00240538217128216340ff890d0b7204e41058909126216bc07e8913038e02d41788035021624bc53e80db01de247c08f81631042236c45485cd0b9e14fc2a9879b192e1dbc4a340db920a00240538217128216340ff890d0b7204e410581c701b503f600480a7042e2504105890903fe24340e380b505e2241401a80fd000623ec09a858d032a0e741dc83c5075a247c4a489230432251c3f389fb05de15943f942ef920a06541e28949016a071c00480a703fe24341058909042e250407e800311f604d42c6839d0772247c1d689230432251c4fd87e7126224bc2d3854d09be2c5210cc5b9126216bc178800905fe154c185891b0b9a245c23688b1085612ec66588790fa2249c41c8c41129906564828009014e085c4a0858d03fe24342dc820b121224c42d780fd000623ec09a8ca3038e02d4178803502ce219408588210f3624bc46d88a90b9a14fc2a989470c161fca07ec009014e085c4a0820b121207fc48681c7016a0bc448288f7000a0474498836b0b5e02c42dc858d032a036e06d8219128d02d60538905001200d407e82ef016a17544a081e112122094489833b105200143fe80b714fa27f42b4811890530024053882512260cec48280b50baa25040ea890d05de03f41ce803501ba111c08b81bd0ad2015c53e829c904b241405a85d51282078448481d5121a0bbc07e80a700120ee41d6891f12460d5c237800501ba07022eac0fd120a02d40ad82ef08aa24c405380090f02251c2ea8913067620943fe864914fa299449785ab0a9e0b0c2f1887f0f361f8c46d894b11921a4c37448258012029c48280fd05de02d40ad8781128e1754489833b02b21154498839d006a23dc00282af125e153c16184c7110a21e43ff87f914ca16ac2f1879b0fc620dc401c69312951fe614e829f00a608840878787814200722eac455126200241dc83c5075a247c4a48923015a1fa4497854f058621fc46d88c90ff204144a6879f1296108e2178d5e820b11c43c340b5920a0bbc22a80fd014e00240828941084602d4489833b0ffa29f44fe892f0baa251a3fec39d001200d440145d59262154c0048c951ae2126e1618a0119b102d64828423000623ec09d810512820bbc22a893101fa0e74053800907720f141d6891f1292248c1ab89090b5e126c2ea84b7128e1f9c26084bf080210ac20f843f08de245c493890d016a061441445d5801216e42db890d129a11bc3e88786893724c40048341066a17544a389170b7216dc2a986990d2e24344a68cd51405108e0828941120a0bbc22a893101fa0e740538009006a00141a987fd0846))) (q (ReplayFast.packedGroup 6 0xe741e880db12462114421872f115e233444188dd1aca1d4c0acc79b0bc503f61cd800511ee029c0258009006a161c2c785750aee17842f1892f0ac21e6c3eb87e3128e25344a586930dd2233c46888af10f21fec423886b01b606040c181470296046c4868923167611841d7894310760dfa06dc04b00120e741ee8cc9052102fe4988009014e341464580eb000a23dc02580f9102a205c40c88db119a22bc43f88ab119e2b9c49780ab1282202c4a380b5056616e42db890d129a051c23b81be816b19d400280a70096002401a85870b1631c44a483eb0fce1da40c0861500b2143a055c81511b621fc573892f103222bc4678931014e012c00480ad1aca11e44a485e3128e0e6c3cd87e310061ba2053c04b001200d410381fb04220854484890d11fe250405389471262155405f891307ce0cf44fe876b053e0a7448b82210156000c077824111f6247c4a185ed018e1a74135836505ee246a055c009009602fc48983e7006a029c4a3876b122e27f419e829d042a250410888ff126215541038909015607ec48681c7000a02d4134891b05ee033407a40bf809600240fd890d042a25042dc8207121224c42d7821111fe155405581c71916036c1788309122e02fc00188fb018e05040788811102e23ac4668831115606b40d98ca70b9a061421f879b0b16249c4a4842107d612ea05fc0090096084447f80db05fa246c6458215128224c42aa8207121202ac0e3803511ee001405a80f1018a03f4497815902b602fc0b785a30316248c139846d1a622af402e84eb0e7d062e02588f701fa24bc05f85a312920e6c00482151282071c1038909126216bc0fd890d0b72084447f855502b2173445488db11b2036c17e891b014e251c085c3af0e5e1d4c68c87a708ea253205fc15902b6029c4a388f701fa24bc33a8009009608544a0821111fe24c42aa8207121202ac0e38c8b016a03c406280bf000a036c17e891b0612245c178803518e217ac4a2810b1292062c491814b04e611b4698873f1579062e395839b0012012c10a8941038e081c48489310b5e07ec48685b9042223fc2aa85cd1152236c46c88b110f221ac0538947075e050c12c815d86fe10fc68c410b8d4617ac085415b8012012c10a8941038e081c48489310b5e07ec48685b9042223fc2aa85cd1152236c46c80a7128e0e741e883eb0962248c4a4872f073634620acc0a7128e23dc07e892f0cea012c0048207042202fc00288ff01b60bf448d8309122e0bc410a8941006a161c2c58c71129217ac35183eb021727b43f387691972185c38c87450486052c139846d06a20e4a07ec0090096084447f8c8b03f6243410a89410b72081c48489310b5e15540e38589185e25e206dc0090096084447f8c8b03f6243410a89410b72081c48489310b5e155405580a7128e071c07c8817119a22ac2e685870ae615dc2c5894913da02d400188fb018e279412d8257128a1cec49140b58012012c10a8941038e081c48489310b5e07ec48685b9042223fc2aa8817119a22ac2e6858b12920fac2c38ca70f36029c4a38589125e19d43b4881311ca20ac055803511ee001405f8c7119621c64307894b123e062c0918198814f002402582151282084447f81fb121a071c01a855f014e000c47d85b9028202d41788305062e0c4448d8913122e12641f3852304ca248c53e89490e5e24bc2c587bd09be314a05ac04b001207ec4868215128216e41038909126216bc10888ff01561b4c2b780a7000623ec063855f038e00d407a8813102e206447288cd115e221c45588cf0b9a329c66c85870b12192436c892f0a26130c29540a78012012c10888ff042a25042af81fb121a081c48481c7006a02d449885af0b72029c18283170622246c489891707ce0994291894914fa162c49785cd12ce0ff2053c6d30012012c10882150ade24c405a800511ee23fc4a0855f03f624340e38035014e244c1f389f1053e0a74577805b12362b4c0668282816b23dc004804b042223fc10a89410abe07ec48682071212071c17884b5096624c42dc80a712260c8c197891b054e03341fd8b35124e20440c284590361029e004804b042223fc10a89410abe071c645880b14ee32f2025c009120a029c05a82f101b603f40858159128e012c3c0894103c224241ab891f077208620acc10b073a03f406d80b505e22414004803505b6244c0ac80030ffa23ec498864914fa299449789490b56153c1a383bd076221fc48f892311b60d5c11e88c91212125c0f0891b128234442f1415981fa036c05a80a7120a002416e80db01fa02d41788005126223dc08582db122624140ad815d02b20e740538009006a0abc497854f1ae2131c161887f110a236c43c88c90ffe1fe453289490b560ec42f189231a2209b448d8a53143208843c3410b81fa036c05a82f1014e241400480350216251c025800311f61e0409d8455128207540f0890d1212343c24980b71912246c06281190342046c0168565086224bc48b8c9509be0bcc0b28913104627f4466829910121b82025c0fd01b602d417880a7120a002401a80050f0225040ea81e1121a242468780dd037a0704025891b00ae245c179891313fa0a741ed84ad025e067a085c0fd01b602d417880a7120a002401a810b0392244c248892f0a36158c4a081d503c224344848d0f016e) (q (ReplayFast.packedGroup 6 0x37c50c84670dfe0ba416282a88433002405580a701fa1e044a085891a7e215447b8ae7110a21e44238881119a23740c9889d0ffe00141a98931013e0bc402580350302060c099814b00a2046c491810f01422cec4a185eb128a137439a8584832723dc0258009073a0f441f583dd0432248c4a4891f128a1cbc2f58d7b0ea103f6055809f05e20014053804b001223fc64582fd1a0a246c621890d02de25042dc81d9032624bc05a82b3115622c445488cd10f2236c40b884310d6236407880c501fa168c4a482650216248c0a5846d04e60e641768d310d8a1cfa085c39b02160022132c00511ee012c01a817104322514275824b84ee017207ec675016a001447b80a70096002401a8c710bd6251410c8181026601640a5892301fa1cd412c894907360ebc0ae4219809600241ce83d107d60f744918949123e09641cd82290519064e47f80050012012c053809f05fa246c621890d015605bc4a081d90b7223dc2c48ae712ce0aca0b7c0050012012c053809f05fa246c621890d0612245c68282f111ee1fac2f18d6510fe236c416816f09821004218842b0842242448f89270396048c0c9416f91ee012c05380090fd6178c6b28881119a237444288790ffe24c423c892f098e161c686894907363414645839d07a20f74491891f0e5e08a43a8801d0e121c3438781231296250c48486a1086a1dfa055c931013e0bc400280a70096002401a8947062e1a6417f830b11fe246c48b8aa301be286448681170176242405589410ad20d4c0e785af02de161c2d185010b9a252445487bd11b623640d7892303930ebc4d741af8296293a0b7c9470d3202ac4a0809f062e23fc053800506a60c2c48b8009006a0bfc48d8a19017624240258aa3121a073c05f82f101be045c2b4818100b2052c49180fd12921ef42c583af0e5e28f205fc04b00120e741e883eb1246252439787bd0b1628f2055c09f0616245c18b88ff001200d4053800505fe246c50c80bb1212028449882f111ee012c686834d125e131c573887f11b62224055894b0fc610cc260877d0ef60f74353872081571a4c2d9852a813f00140538009006a027c47f8931015614fc05889410aa615344a3892f068205ba058c0a7009600241a68781125e153c4a340ab813e23fc002804b1546243447b80a7001200d4055894106a602fc2c380b10b4625240d7839b1262029c0258009128e202c3de88cf119222bc46d88ad11b2174c2e581cf0a4e147c2d68909129610d40cf81a1024e02ec48f822907762b143a985eb0e562512058c0b1017e02ac4a08931013e23fc00288f7014e012c0048035125e16942638ae71a7e215443f888510fa236c43c88e511921ffc423880b128e0d043f384c10362247c11482910742248c0a58a47023604c400e84310166245a0d8c401098e0024216842b085e242448b894b0b5e1a7c42c40b1817e161c05589411262027c47f8005014e012c0048035073a0f441f589231292169439780b1128e06be1a081978aca05be33a811710de037c02a85ed02b7143406dc61115e502fe498809f11fe001447b80a70096002401a80bf0302060c0a580510236248c0ad894706822eb40878565014224bc26884c715ce34fc42a888510f21ffc423801d1676036c11082250452250c1d78917123e271c4a4415b8156250405f815b000a012c05380350302052c4918059126223dc004880b119e22bc4418ae7125e03f40b6c949075e1cbc05840fd81fa17b433c850f0c2a1da43b287d10e89056e002804b014e00d40c0814b1246016449880090b1215cc2ba858b125e252405a89470d32202c46488db117603f44a285ed04b219e4318850f0d5e185457d894c81fb17ac3368c7081b70a3c1488259045a0b3a05fc0ab128224c404f88ff000a23dc053804b001200d41ce83d107d6248c4a4872f0b1602c44a38341017e24bc2b28a2300aa045a05fc00900960fac4a4839b186621544428ab301b502c61cd880b0f7a092a055c931013e23fc00288f7014e012c00480351a1a0d343c08949125e251c1cd84c70b1e2b9c42a887f110a236c43c88c90ffe211c06d816f0156248c0a58a47023602fc1dd891f024e2424058801d167608944a189170bd60cd421584ed0982293c0d740bf95ce221443c88470ffe2154053804b001234344a4858f073624c41a782910bb62cec11282290f361ec44a18917123e252c21586a70ef902ae5738881119a23744428879108e2154053804b001234344a4858f07360ebc39782910bd2176c3a8822d045222cc3d888c30e25027e053809f126215541ba8940813f322c00288f7014e012c00480351a0a24c405f809f128207644868147188633f40df81bd1236248c21f8477018a01540298251129a1014079892f1022206447588af10a2233c170880b0d5a1af44a389450cea17ac3238c710b461d0204fc0bf126200240538d051916001447b804b006a3434055894901e6031407e815b02de167c6b2892f110a131c43c87ff02da06f40bc890d0236072c00e89090452027a0b6c0eb000a029c0258009028e05b448681cb189e24220c5c92f1262029c0258009128e15b466985e50d261f8c4a5416f8736029c0258009006a178c0c0879b0fd61f5c3f1814b128e25344a589230e661a4c1d78a830ea5056e053804b001234344a4839b1916) (ReplayFast.packedGroup 6 0x4fc47f81d9191616e400188fb028203f40ad8949008a0eec48f83570a2e242209fc6750682159464b81190bda02e4344815c808b027c00188fb006a012c05580bf014e0024085892319fa24340a08479128203f40ad89490b1604fc46d884111360a3c022825304b62eac48d8945129a11b436287d50f2904fe2dc8931014e012c40a88a902d623fc24089090b5e0652085c0fd006a012c05580bf013e000c053800906ee04fc178810b11fe159408c80b9004e245c0bc82f30eb20552085c2f1006a012c05580bf0012029c04f80fd02b6252439783af000623ec12b814508f225042c5830905fa245c48d810b11c221e4435837f087e12fc25c87d50842253422b8926827f02ac01a804b017e029c23c89410012027c07e815b12920ebc00188fb028a095c397858b027e23344218675051e25fc64588ff0682159464b8119128602e4113891682b719d400185a3030627b4017850f0c8213c207ec035009602ac05f80a708f2250433a809f000623ec004839d07a20fac4918949028a095c397839b0b1604fc466884301fa0bc40ad828d191623fc2b28c97023217b405c802b0a1a05be31e815d8e02346c382415b8012012c1ee891f07d602ac05f8675013e088411582231286245c26686a30c361c7c3f08d1481fb02ac01a804b017e029c23c8941073a00241e8892307d6252404f800311f6051412b872f0736162c09f88cd10860f7448f867501fa25fc645822b11fe250c2b28c96827f219c46e815c817f02ac04f800311f6029c0258009006a24bc69f88551262137c05f89411866162443f88851102236c43c88cd1152211c406886b113a237409f82f102b6062c4a485a50302060c09281291212247c2d783bb0326248c67e816f121906560e785cc832704cc04f800311f600241bb82570e5e055456f8d188317027c00188fb014e012c00487e7097e064c0c5892319fa11b44868bdf1235062e0a2818b0b09064e00485b90b6e243423b894c831700243f387350e662514637894c82b7012c00483eb02b6252209fcd3f017e25046198881119a22744428879101a211c43f88db115220542c4809f000623ec26f893110aa029c0258009027e248c67e890d02d623fc24089090b5e05be0e785b90b9905ae053804b19fe32f209fc0fd013e000c47d80a70096002401a8377028a095c0b78047123e0314094817902aa070423b894d0b6e1ccc2c240bf90aa34fc055809f000623ec053804b00121e043f58d0d11fe178c4a4858719a221fc442888111b621e446688151066211c43588dd017e0bc418482fd122e246c0ad84c1097e10c4210843f08e611b44848927121a248c0c280c7039604fc0d5415b813e000c47d804b00120e741e883dd1246247c0a282570e5e0a343a8835506f902fe00480a70f0223fc498800311f6012c6118cbd19fe2432055c09f000623ec053804b001200d44a386990156056c4a0816b05e20bfc185891b122e02e408780c501c224c44868481121205042dc85af039e02fc0c5892308da12fc25c879b0842329c51389268317251c34c816b05fe246c05580a7006a0bc404f830b122e02e408780e1121a056c4a0818b0b72012c2408909039e02fc49885af00060ddc0aa81810b0e168c2e6894911521ef40b6c72f075e270a0b5c18b02b6250405589470d32027c053804b001212044988909071e16bc46788d1119222bc43c88db115a211c46c819302d6248c67e890d0b72073c25b8ca70b161e6c3d58949020a25320b5c9310d32012c0b585870b4605b20b5c377013e000c47d80a70096002401a8183030204a40aa891f074225fc11582231286245c2f5816a8327012c004839d07a20fac49189490f7a162c4d7418b82b6250405589470d32027c0538035125e30cc498856910fe236c464880b05e20c2c68b811882df095c1d0828e82b702ac053804b069a029c0258009013e02ac68689491262251c34c800311f624bc42a84df0b1e14a443f88851102236c43c88cd1192211c44e8d13121a05045d5894d0fae056c17882ff123611d425f87930f2a0f4468f415b80121f5c053804b013e34344a489470d32000c47d80fd02b6248c23884bf0f261e54194873d0d99056e12b83af051d03f604f800311f6012c004839d07a20a3c12b89228157251c04f800311f6029c00488ff19160c5c05589411a0a24c41c788cf115e206407c80f303b203f2055c94711fe0c5c6458699013e000c47d80a700960024055859f1a0a24c42f1879b0fc6252c34986e9119e22bc40c8cbd01e633fc07ec0c50192243410e81c08157251c47f83170315027e053804b001200d4002809f05e224c4055853f01fa251c0b788ff0f02045c4a080df00aa1534497867510de056c660416f81fa251c05589310aaa05bc4a040fd815624c404f8553062e02c64a080b111fd02ae04f82f1000a029c0048035015603f40cb80090156029c07e8781128224c404f82f1000a23dc0258035125e16245738d3f10aa221443e888110f22394466884711ba064c10c85a50fce130425f81b104ca248c0a58a4708da04c448d84310329099647b80fd1262002405580a70f02250449782190b4a2b9c43e88e50b1234fc42a888510f2211c44088cd11ba064c04f82f10fce13040d8891f045212fc4fd8005006a0e84146824f04b209444a2891b0d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d414f891700a6016c02b80b315a606f42b2890d11fe16e40ec80cd05ee267415940bf815600140228913004e29f4053804b001200d405f833b0ade042c4a485a313ea0164288410b928e002401a80451226009c53e804b07ce02ac0028aef123602fc19d856f10de251435985ed12620cbc48b8697014e23fc68282f11282162c3de872b0c961b7c46888c910f2236c42788d90ea61d2c085829b044208fc15c8359123d042e4a38009006a0114489802714fa012c1f380ab000a2bbc48d80bf067615bc43789450d6624c419789170d2e192c4a087bd0dbe233c45788ad0e56162c47f82f1014e093c0298057164206f42bc890d01df07642e940bf928e002401a80451226009c53e804b07ce02ac0028aef1236250449880a7053e0a74127805300b6015c138826d15a606040de89450bda248c2b785870b462434359823f0e6a050c1a9894908ba247c3de864b074a0dfc54d8c48815725040228913004e29f4004804b07ce029c01a800311f602ac19e876b02b627e414f8917129200b401482410062162c0bc85ed04d609bc322891b124605542868cfb0e5e159423b88ff129a0bdc3d38cbe8157000c47d8941008a244c0138a7d1262002402583e7014e00d44a380ab05e20cec191832f11fe15bc48d89171a0a032464b8697128602fc07a8813103223944578887119e336432b85f5129214ac2d185af0306049448440bf80120114489833b11fe0c8c053804b03ca0764484890d024a067c2578d1c8157251c00188fb12820114489802714fa002402583e7014e00d414f829d01de08e401682410062093c48f8917030605e44a185ed0b0e168c099826b0c8609bc322863f1292246c49181550a1a1ef432b82f90e5e0e942b78cc715be341a013c9310012012c022891307ce029c01a892f004e0cf44fe876b13f20a7c48b822101561e043f58d0d11fe178c4a48cf51a0a161c6748cd1110a21f443c88e50ffe22d405f88f7000a131c02b801d023605e205fcce9006a0114489800900960f9c14f822101de090448f89430e1e131434e860481570f9c19e89fd053e27e43b580ab000a2bbc02b8271030217b42d286170c261f9c37f84bf0ec21e3c36840ab87ce0cf44fe829f13f200b412081830bda1694321863f0fce1bfc26087610eea1aaa013c92f1262011448980a7009600244a38d710156250468689490b1e009c47b8005098e02fc47f856d07fa179443f879b0fae1f8c46d894d1296232439486931a221ba448d82f104d2042a05fc005014e012c0048d0d129224c4022891307ce00d419d80bf0f361f5c3f1894d12961ca4349810b00a6015c5de85d70301042e004804b008a244c1f38035053a0a54110860d12862e343858494817f002402289130676001402583e7014e00d426080bf02160a740298057021e05e4160819b0185042e1108009008a244c19d804b07ce029c25f84c1126200d43068293128617b434786330c6a1e444a687a50e52042c46d88c90dbe1adc48d80df1432119c17482c10551042e00488b711b218145c6870f129610bc48f40bf86760f9c2608bd5052a014c02b810f02f2030c2158130804f24bc053804b001202ac4a08d0d1292163c4a38d711262011400188fb09be009c47f856d07fa179443f88810f361f5c3f188db119a25344a588c911ba1ca434986e90e962e34178870d1286243c05f4027925e000c47d84df014e012c00480ab128234344a489471ae224c4022891307ce00d419d8027097e1e6c3eb87e3129a252c3948693017e00b401481830bae29ea05fc0090096011448983e7006a0a7c14a824f0c7225143578b1e804f029c02584811212002402289130676000c47d80ab128234344a4892f128e35c41f38035017e236c41988c91a2624340858155004e2b1c0bc410b828210fc004846d08ca11c448d8927129a034c0c285c50369009e001815502f200b40138295021e18e4171827c817f002402289130676000c47d84df1292163c6b8893100960f9c01a887f1136342429484f5121a00e42628bab128625342f5824108ea11c413e8294815724bc4a38d7112620024025804512260f9c05380350b9216242b480ab000a02fc4a48a6515de246c07e88ff19ea0c1424d40fd86762ef4029829c817f02ac002892f0b1217240228913014e012c00480350e8e1ef42d289f5028e014448685b9177a23fc1fe81d9131502ae49785891ae20024025804512260f9c0538035000623ec26f80ab1292299405888ff19ea3414678887f11b6205466e82f106220a1414f40b1867629ec014829e815724bc2c485c912620024025804512260f9c05380350e8e1ef42d28183024a009c48485af14f623fc1fe81e5186a21fa04fcabf053d0116053804b001200d404f800311f6011429f80ab128e24c4058892f0cea11e44a0855511fe0d0409f8119022e33f46878027005606ec491891b0a2625240a28257075e1cbc67d858707362b7a058c931008a15342a880b08157011449885530aae02c2022c09f014e012c0048035015602fc07e815b12920e6c01a804b015602fc05384791282002404f80fd02b625242c5800311f6042c4918cfd121a16e409f88ff1916341406381d9008a0bf407882f11236205c23688cd097e22ac56b4045814e012c01a80ab017e0024085892319fa243423c8941013e) (q (ReplayFast.packedGroup 6 0x226635c8292912f033c18e407983d601e407b48958d422b6a449c273157922460438180909321242554863864e218a302c3330c09223e09e83ad185922362dd85d2911719ec445488987ce2222445c23b07d20cbc2a74889810a2b52443c6ad0f2922160a68c26897b083c25e480983c62022441c5b10ba122062dd887f8f4e174a43cc7d7097d21be3d8870d0ea9219622d897090c709a4025485d8d9220b2233c46705d1216e13a8859890a0bb2232c46508cf0bb423382a890ab1c0c303870490a3045c0888335018518a61a08628909f037457e484d81b2170c0d9484b83a604e40d945b9889e16e45ff4849942e174a1adc7bb077e07b460c42b186b60ac2421ca6d108d2106120833b0c2920a641481629077022c08c483790ee1292418c275157920be06f832d022520b619282ec90570f3c136804a90532b644134191832217321adca9706b520962a188218d721b8a40cc7bf078612a240bc3410fd6258a406c0d91017170c1a34809882e12aa403c3251365200e36487988fff1efc3a947fd8a5a13ea3fdc33b047a027a379c1290de51fe61e789c08fef191431b82988fe7034407947ef8a4a09ac63e47ed886a10cc061418d8b1a07543f6401d831a00721b1c3630ea512de5a58a57096d1fb609c81668d671acc12a8b1a8ec71da431a87628f1f089c4bf478b87a6054a3c3c4750d920bb23c0c3d308de053454947758272058a3b8c33b07d22994055c00516ee02aa3b7c5ed0cee0cf43f584bf08e611dc23786d104fa1bfc3098a668e3f198464e871e8a47193c291476b8d262d923acca590ba51cfe0a189c48e5b299439b8766856b089c15a471f8cc213fa389c43103451be638487508bef0a3c2fb82868de329dc37146ef87ce021431846e18276059a36dc36105710d3e037834f16211b6600c84f68daf25945d388a911ba2c0a35bc3db046e2892357c7bd0ba511ee07c847b103615f456c46a78bda093413882988d3f2cb4653469d93fa2b8a305c9fb0c151a6612c8b1a8d2f2cc407c46938a26013c284468f8e761d92344c121077a05a2318c33d0161183e13683c9053506c610985eb021216840d8867b07da1f3c307805705361d1430b87648c47159c2f085e50fca16aa30ac3e914bd183e1ea8b468bbb19f42cf85eb07da183c30c86170a261da42ee89d68c1f19f42cf808507da0a6c02b805b030228a410485dd18e9183633a85610e0d182e3f287688883110407c46058476153a2f4c95f0985176e062805c8baf0cf464345d587be2baa2dbc08513e916ce05d8d00814f0f9c33e80a68b5f08145e045ad80b6144206dc3410bd619d42b2811700aa037c06d84208aab1554148458587da0a6a2bcc3ed0ed5157e0c0817f040e04c220cc1270831155e1f3833d0a9d155651788468aa713fc2a8ca010dc5153e14f804d052d153610883dd0a7b1f845e2452b940a0a3a294c23b0531149e03f8211022d148e12a828a8a432e8c2e942b3877e0c54159451f8aca0264089451b87da1d9228cc3ad0725145e1a08d468a0f28dc5304505847e228a220c97b0881140612a88450515132e275895b0841131e1168218898b0814607436386c60a42259c34107b612ca261c07302d106d61f081b48977295c36f44b7852217f437444b3810202c2258c0e31609126e071805c89330bf459a4497838e05a224ac68d0dbd12464c380f0891b0f0453044818fbe1dc221ec19f033a10f406044658092013417444598ac219d428444578d861e4222ac0bb086e0b42223c7bf0ea9110627f862309ed108633a85650a1910661038d4a880b07bc18980f887fb0c54148439b92ce13da1c9c259051d0dae43c836a85c721e4171438f915e318a1a3c8af068d0dd64668374863b233418e435591b60d521a6c8db06990b6e46d82da8703239455d42dd91d60b721bbc8eb16510dd645e863086d723043184359917e18c21aac8bb0c610d4e44e8584869b226c2c24347912a14f218ec8930a790bbe448853c85c7225c29e42dd911e14f2023c80d008d0b6e4038046803b1ffc00e42af80060aba167c00318e10b163968a2a8587164420c42c18636148a159c0671aa50a4e2a58b2a850b0ee45af42838882216a07ec08101f90996328848c8487000c437422386062fea10ec1db1439086618986f0837717ac4f941b58cd631ca0d8c09715d906be1e88af6835701fc0d74197842e1e020cac3cf092d064e18e82428317084c1a6417787b62f3a0b5c1fb19f905760fd8c4282b70204548413f87c62762082c7d10209042e1028480819b07fc68740bf88ca332a05ac0030bd61334278850e81672dec0b440b18bda27f4055c2710539029e197823b053d012e14a860d053901163e88790806b0e64013caf5072d002601a80090096029c022891307ce009c29f80ab128202cc4a380b1125e29f42cf89f5030614442898059173502ce19e89fd13f21fac14f87050e0e18fc0bb40b1804e153c49840ab804e14fc004804b008a244c1f380a7006a02ac4978a7d1262155447f80b101fa0012055c0270a9a24c2013c0090096011448983e7014e00d40138a7d0156167c4fa818301660014638805900ae143c30c829a8167000c016802f0536143c32284f081570114489802714fa24c4004804b07ce029c01a8941015623dc0028aef123602fc19e876b13f2) (ReplayFast.packedGroup 6 0xc7459a80f7007a23d400188f88d97196c34886e28baf24dc271854b068e0b744678811052603cc0368902871334ac53283e9053e0a741c4800300ae09b4138805300b623d449089370bda1cd4271823f0c322474287859d0b4624cc48185b5027a0e8c09088a1104e058c3ba81c7037a242a1c4c3e914ca34ac14e829f11f2001427280d7048200c42f687f90c8618fc3228921008a14340a2893f0a7e17043608733183d05de53283e9064605dc4968d2b15de0a7c2928acb000905de0bb832314ca0fa426b87150bda0e2447e8b7715de0a7c120800487130fa4532817709ae1c5449b83231206151403d85d7049e09a413388f9124204ec0658735008e22842da85370711175e2a283e914ca135c38a85ed126e13cc48a832300960a5c30b8613048223d400280a508ca175c49c896d13421b2a2ebc6ad01d629941f486c70fce175c49f87690ad6170439885d9125d1b2e36983110d96260423a87d1038e12fa38ac915064617ac29287ef04d624d402f8b7711ea001447e84c908ca151427b86ad0d8a259449c88c912da1a444444177864629941f48903093e017c6958b77125a23f42a284d70e2a17ac3f7826b126a23d414b81770992088448e812f09ee048443e87f10142028c389c713120d1c5624f8d2b125a135c5bb88fd0a8a017c1918a6507d2240c49b85ed0476222c14b88f9049e099c09d80cb11c62484023887b0e6a13f4450861f0b6a0e261c48932872716442c9892d127634ac24f438989c615c42e185c10af6242c49f8923129211cc3eb81bf0f2612fc1c48152852724dc35884e30a9603ac3b5871512660e4c373829305e20c5c18283190ae217042bd8911123224a449f83e708ea248c43c471581d61dac49b86b10bda152c2da82930f361f0c3db87bd125224f449d87150ef61ddc219868b122a222618886e2852703ac3b589370d62138c2f6854b0dce0a4c178831706320c4448c8911125224541f3823b111223e400280cb01220bbc025849f049e24ec39583548ed717b449b86d30c9225b4325864f125a24ec48885a307da34ac05a80050bba15bc3b585110c32016c489499d8f860e4c499489d89c61ac416e439381d61b4c3cd898b042a24a418c86d301d61e6c4c5821512521efc49d85a10bbe15b452887b9127a1eb449f81fd1216033c0e3854b133a000c04388f5059e2cd42f5889d0bba205449b839d07b224444ba89210c9e01bc1c9499d94a2170c47c80050282024c05a85ed13ba32ac1f6843f1222018c593498b8bc617942cf856c92f71e6c3df8109127525e65fc86e692db1964326894092c710fc22881c101c224624b0c6570e5226f24aec6bb0d6a24dc49c85eb09a61084311495580da2e624a7c43f0a6e14ec4a68921129e242c23b84731295253e0ec814314192536238846d129724fc493c6c1123101462da8051087e252c4a7893f129a1eac49c892711f2000c47a895512160764067831d05ba0d4c408813902862cd448189210dde11b448882fd1231255649388f9087e0b242378919124203441a3831d10ae0d4c09e89030dde244417e825105c1249e065831d06a605040a2890b08de2482028c5b500a2000c47c80cb063a0d4c0998141124d253e2da843f129624fc4a687a70f421eac49d893d0eba24e24a6c5b5164625c43c4813303b223bc4858b590639252e23a847108ee2464490890b01a2050c60f4051800a23d44a5890b00a207024a5c5b503b2033c18e82dd11560d4c40885d30272050c59a879b1206248417883d1097d252627189471246109c49749478d5a1ac435f86bb1272246449f87eb170d109e2e185c1121624fc23b842700a301440df492f925e242c067831d05ba0d4c43d8133027205040a1890311f224844e78003127623d44a2892d0b3e05f2497c0eb125e24fc4a380c501a207042398918928f0d1c18e82dd11e20d4c43d8133037e06f421f847308de1e2407389210f36000c09e85e311ea240c2cf85a1125a24ec4a2cc4d128719743288941926a24c62f58936925f11dc49781bf063a04cc1a9492f818a033c213890a925704cc09c8927837e242a491c2150406240c623890a923f15b42ef85e5042a16aa48dc55d00ca13f248bc7bf07561d4a489ca7d01120a6a487c1c7040208344858907027204744e28a62921b1ea41e1845115a105f61e88a4302fa2d6a484c7ad0d6a2fe45c5477583aa1dd2482c7af08a62a9247fc0b90116043a47dc5eb0c6a1aac37f409d90aa027438244478786111a47bc61f0c4a23b616d82ee91d7002428a8910822b083405d811491d31aec2dd82dc826b162c61440d3826a113c069884b05b620ca473c5c31095239622886bd05c1238e274813b06ed23865a288d50ea1236e273826101ae0dda46cc58302cd009628480250a21234e21583370981009e0138a9291a309e439e814b07a22922466c5750e99232e3b287dd0e45230e399837888cb0124232432f865e08dc04f48c1865e2aba45fc239065e0f9c048809e8fdf0c8c3f748bd865e08e414b402393f2008c53348bb86461e1a07ac1dd015203d245bc11f03ba058a45ac1eb0ba522ce39e8398916316542e9449b828e126a457ca5d09551e5e3e9879690b30c9c42c48ad84d6191a451c5b5071d05f60be8180913f14ec37a417d804205f244ec7db156d226e33d83e91571))) (q (ReplayFast.packedGroup 6 0x251c2f583d105ba280c47e891f00e20adc37789109407065c551893912161ad40a189d7927e234449043d1826608542f1859f125a135c2c389cf129a031429d81bd125e242c47e814301b2248448c83d108da2b024a3c587139e25342cf892d09ae000c47a893b128a21ec4e28133134e25944a1893709da25244a3835911fa0bbc127807f0bb525362e185c1121624fc0b587d708ee348224ac9e513e6139410a853f129a0bbc16e834d118a161c4d485e3125a1e6c3f587e3031624e449e88fd052617ac49a86570929253610a894d0b0e178c3f587d712721ad449f494d928e24dc2f58935000223d44f284e5042a14fc4e2887b11aa275c496894309fa304c02f806b00ca17fc48888fd0e961d441f3833b0ff61e6c25f891d129a0e961d2892093af08542cf89d70bc61f5c49f49f58b4627b24f9c0d50196035c48588fd13e3033448c494f8a7e1e6c3de87a7127224fc2b288fd00a2253c44349e5828227860a289d9921605ac49049d78a7e158c2b088fd12721ad4497492b925604e4237890a938f055c00188f5084e1d1c49685ab09ae178c2f0879b0fd61f5c29f8939127e251435a872910f625bc4e28789087e24aa0d4c72902d6062c485892d128a21ec4b789c503521e220bec587135224b44e3893b0b26162c4818933029605f24e3c9a9125a161c05689330b1a240c0438b4890cb11b449a865b138e1a2c3468691127a2454219877f0efa1e6c3ee87e30dce24ec3908933062e1ca41e388fd0972033405f81c7121624942c98864938f1b8c36f83170f361eac47e89330963158c21dc2170bc90b0e494833d12210ade2f5893511ba000447c89430012151421d89a9056e135c4908279138e2464362832b08da1dcc258893f1216171439487510e960b0c1ce879b0f4e240c25f82151265271e4d480090a8a250c06882fd06d203cc1e283bb0146240c48e83f78832241a15bc8dd056e0fdc49449c18b26163449d89b3872a24ca4d7c27709611e162e189e705ba27140d986ad0e4a1e1421f8799127d26a62c785910b1224ec48189a3939e24ca15bc5eb126a10ec397875107620ebc1d2890312222474377833d000a024415b443b8e121c2c387893d136a24721fbc3ab11ba21cc39789b718521d443cd87b50f5224cc384893d127e1dec3bb84010d421a942f68935122a1b0c38787910f2a247431a843f0876241c1fb84a1038e078c24088fc92f710fc22e81c5121501ee03d859b09f925861988c02838712140e1463990b2246449b863305e218e44fe8911062624a4258890b000623d433a89fb127600241848915062624a449b85eb126a24b426480710c921514067871f09ae163c43d8ba71362279c41180a101462584483890312e3081c6804961800223e442c891905e224dc31986390e8e1a2448e896113fa24441e2831302ce24a409c84b11215258617886330c7224e43438319062224a448a83db09620cbc48580490b86033c09c82ed087e06ca42cc30505fa24e44fe89109007121407181c48c6f1e244788347018a03440de88fd038e08044b8893282072ddc004832504ce17ac49a863701be038447c890b09ca05042e1810312721dcc49f84530f5a1ad4401829d14ca29f449d892d0e52163c5914803873a0f541eb89031276164c4b047738e7a121c40141038c6e038448580df11f2050400285eb126a2ddc19282670d8a27f434e8a87073a0f241ea83d7044208e4014802d123a240c49d870f0b26074c5db89071912068c08189950e0a1dcc35546378bd624d45bb800904ce217449f863712721b144fe869d105a21641ce83c907aa0f5c1c3890b123a240c49d86470e1e164c09c87a909aa2e5231bc00910ba24fc2e08b77064a099c3d686b512f60a743198a6514fa18dc416893b125a10fc242872909ae163c591890b0266050461388f892f7002442e893f0d6a1eb42e085eb126a2ddc133839d07920f541eb891d120624ec38785930e52195c3a588d512de1e2421f8453105a242c31981c1038a2a1c0e381f3026608845db890685830f5c53282c090bb09d4243885c8e872a3451680090b861efc4bd88a10e4a1cbc394872b124224fc49b85eb126a195c07f8755088e0f04481891104de268411187431232031406784870d9220b447e49a18012150c2a58547125a23f40c589328e8728b417182230d5a1d0c48c497b951a28b4271857f126e17ac49a8657111303fc3a5471580121cbc39a87330e2a24ec49b893f0fea24e243cc3a70ed51c5622581430b861c942ba872f0e6624ec49f8879111223f418c871491131ccc49f8735126e1cbc49d85750e4a112c0a185c311120bc418a830f0606244448a891914ca2ddc13582c115fe1b2414c839d07da24743c8823912061e6c3e789a111ea074c4998533024220a2444c14308961c942ba872f12761ccc49f88790e6a24dc2f589350b86222429980d912321b243c8879b0f9e25e449988cf03b63152444c14308961c942ba872f12761ccc49f88790afe170c4d088890f8624cc4bd890311ce20d418e853f0a86177c2ce892c9113050c22585750e5e24ec399893f1342170c44489330212240c1d481d313c526862e1879b0f9e24cc444c547154921e62e186ad0a6214ec3c8879b0f9e2a94499476b89c61ac4327873504b2309238ac54b03ae033c0d988351336) (q (ReplayFast.packedGroup 6 0x55c09782af127e0ac448581d308a6100c1068907081e11fc25284a10f521e8c3d682f1127624f449c8a650ace09ec3ae86a50d4d11fe22985150272074c43a886d171e2a544b78163109615d42c8853b125a1e244e087ad1271100e22980090a2a04e40e983b5110a11fc25286ed10ea14ec5c784030aea058a158c0090a2a0ed4090815701ba08040e081bd12c622140998059029a257449087330562241c0ef840319ca11fe3cd87ad0bca159c49c440390ea21b41c7896f0b0e05643c442b1910a06740cf80bb122a08bc141892508fe10a448c893d05ea1e8c5a742af876a002428a8121055e071c0ef81d3110a241c485819d017603740e0848b09061224050891512322494490822f05ea0a8c1a582b0855f002428a83b5092e24cc542861902420abc0b1853f0a6620744138ae113ce21c441688e70f361f3c3e98403127624e43a1890a91cf145454288e70bca10fc1008a96950b161c2c88593125a24ec2b187cf0bbd0abe0048515092e24cc1da81210c32058c411881d104e2b845d389e710e220b4157879b11ce271454287250f212a1621f80090a2a2ddc356831d150a24dc39a872b124224ec136848707ae1a743664a858a2a1b0c364893912320364181890b09420804442490f8a2a135427184d7126e24b42b181ba91cf14543ca87930e4a18ec45084e3126d20b628a80c501ba037c4858919089e239a157c515092e24cc1da840312160abc1068907081e2ed425282f1087e113c2228919124a09a417282a5105a2454363830f12710abe28a849712660ed45bb888509560bc408b82af0ace24b449c84d700ea25b427e48858802103c0cf8906880708040e0843f0906129420189248c3304cc09c85830b02242c4878cda892f14541da812103da16342da8619092e14d429d8533138e174c41488a9026604e42c1813d15c2242c4908885038a246421f84890c6e24fa4e3c7c10f861eec3d7893b12722a1449e449782420ed430c85150b6a07b45bb8497123209a4442881d138e10fc4168a9d127e114c2268a9312152a860a681c4953b14542da86c90d8e24dc49c85471139271e40e89e70b1a07b41da89c7152f212c48548858b1a1dd40b1890b026604f44018920892f04841da86190a2a16d42c681ed16ee125c4858a97138e058c0b481330b0604f403a81bd038a248449681f3110a122448384eb127e103c49b87af18422c2c2524a97887e1124549c1c5029a24824e3cae110e221ac49e89c70f821f0c3d7893b12722a1649f87f50eba17b24e3cae110e2209c4d284a50952174c20782f10a7e30c4483486b88221eec25244978b1a125a30cc5150b1a031406e80df1216246424bc775089e20744f388e6871318b40908157001214544758b770676125c062805300aa037406f890b1232170c43589330b1a0e2449684d7138d0e2628a8a7d07120a642d48a910c32143a4e3c1d50b1a04e428a80750a8205843c2881c90d70cec5bb8515042e0abc0cb892d127226a426b80750d7225b42a18bd8892f0cec5bb85150242125c2f5882b126e24842718735027a0e8c4e3893b07d229940258aef049e015c48c897b06fe21a443588a31266085c1578427125a26a445048a38b1a228a4e3c13d0e6a138c28a8593138e24cc2da88a1104e21ac3ba81631216071c16481c1123210fc625449786762ddc28a812102ae24d42f682350ee224ec1de8593138e24cc2d48a91125a135c03a8541128a2a145d380a11046125c0874a9194fa0b3a542c5150b26135c03a84c906de25124e3c33b16ee145410b82af138d2a0e13188e2950313942da89c494ff134c2874a3f80fe28fa53dc72b137929e62da854918a529de22687af142129ce0f7858b0f821bd22ddc7a70b761e22537c3230095126e13b849a94db09741bb4a6784ae0e9c1bf4a638e5e30ea530c473037d297e5d3835294bb2de43a84a5b84d2037c5bb805c94b30c545c54a498e521ea44de4a43904620745d389c50a5e13f24ddc7c1137528f63e884be946b07e40de4a2f8b261b82515c83d0515289e30884d2944b035c35f831c944323a445249bb8e5e05141d589bb0e9d287636084510f120d1c4784a178f861ae41118a0985ba2312503c8cf0dcd11662cf8458940b03542e189e4940729f404c850c93e701845cc47558e9a15d43aa49e587fe0d4a4a8ca57125d25365a6875280f7194403d49478a920bf40688078843b0c541d3821c925f0bfc4a848f584ee1b14323473f886a067a270c4e109f918b647a84958a2a00221e8c62d051906a632b864b128105f64e7893b0e7e0f443cd87eb0fc624e449e894702fa15cc27189370bd624d432b868d17dd05f639f83d10fd624e44a387d7127e1e6c4e7894d127608540d48587135217844968495031623e447e817d124224bc3c488ef063a247e06880cf123d24be22f8461123f24640ae890a8e7f085429f89a10bca1fac49c41a9939e253449d821507a21e6c3f587d7127224fc4a3892f123e23f44f9818b11f224b40018aa3128623d448581a9189a248439f887a87a3273c4a6893b042a17941e8849511f1251e35686b50d7224fc48c87d7170d247e4e7894d1276085418e892f05ba0d4c47e887b13ca062c47c892d0006251447a43d1800623d44e7894d127608542f185870b3e24b426b894510f62e9c4b289c5102a) (ReplayFast.packedGroup 6 0x268435882eb127e1eac1a8892102960e5c2c385a3125a13b403b8a4f183a0bfc48c439787b2052c03f8b4908fe05fa1a8c14308c21daa175c5151546242c150892102861dac21f844b125208441f58a3c8543052c1ec873905410a9639287310e6a24fc490814b07b20a86150839881b7002428a819b127617ac49b80db0e4a1cc439a893f12421f340a583d90f260a861cb847d06a1036e0048515033624ec3ae893d13f617ac49b8aa31216170c03f8229054a036c32a892d0b460fba06dc0090a2a01fc4fd8aa31216170c2f589370eba24f41528407054224fc06d8929138e0baa203c5870b1224b41f7c5650a26184438342eb8a2a2a8c48581db0b8617ac49b875d127a0a944fd84e305d6081448385b118a2173c0a188a91242217c1ec873908061c243b042eb8a2a27ec2f5893709c62a8c48585c300fe0bac29f85410e0e045c496861115e10bae2e98c531156050c5d38921189a2d2415dc5a31259036e00485150bd624dc2718aa31216170c03f821101b604144968921135215040a18a5f18990a8600485151546242c2e185eb126e1d7449e82a509c601fc35d87a1054224a410880db07d624b425f89a90a8210fc626878912de21ea150c7a103b60a82152c5150f361f9c3e68929127e076c35d82a188a62c34435419b801214542f589371546242c1dd86530e56069c49c819b054224a43cd8497054a24cc0ed8135142621c425584a505f60c1c21f8453088a246448a893f124a037c36382ea854b145439586530776138c03f82130902159c2f087d3022e24f42c3893f01be1c3435d891904aa23820d3c5150e56138c4d086b1034e24cc0c5817d125a24a41418264834f170c2c587bd137a1d4c46e88df063a28540d385d28543002428a85eb126e1cac3298aa31216066c4948283054224b42b2818b0cea24cc38381db026a1a843518a13127a24544388c1885431454132853f0a820a84499419b801214542f589370e561d1c2718aa31216170c03f821102fa036c499892d0b4a162c2a0894510f62714099814314822482081c0090a2a17ac49b84e300fe00343168389049e014c02b810312520844293810f033624ec1dd86530e5605f4499858b054a1e6c4a787b30ad224f43f686a10ef90a9628a872b0a7e138c1328753125a23742b283750d6224e20cdc21100fe273c1f58a3f0abe04c42d1819b0ad21f9c26041038a2a125c1d9810312760a943cd89c7021224ca152c05700b6093c28a8aa3121601fc1398921149e246435f80d9089e0bec4ef42738a2a112c38a814310f20dfc49c8a9b132221b449981b183b61292081c48f00ae093c28a84e31546242c2e1807f04fe1d1c32982830e5603f448c827312420fbc22581430576298c4998587141503f635f844f05f60dac43b84a2801b18b41c480090a2a0034475890316ee2a8c48585c301fa24a40d8893b076e0a0c08185eb126e1cac2418497054a093c134826d080e24644908915089e050c2d78a0e892f103435389148907145427182f1067e0c9449c891913421ac40d4880d140d101e127826904da2464490844f05ea050c50742a5801214542f589370e56138c1418aa31216170c5bb804b07aa248415d8933054a062c49c892d13420992152c2130bd62ddc4fe82990c260a9215dc1430896162c0ed88a1106d0a9623c856709da17945d687010fa6296c3684103801214543168389001a240c4758aa3121603f449481b112760a0c5bb89350bda040c24b827109050a0e4e387bf0f6a24cc49c893d04261202081c5151546242c2f687430d4e24d424b870f046a0edc2e18b7709fe040c4908715028616bc48c80df050624e40d4874d11ae284c4ed88710806129448381c7080d0a0e06f8b7713fa2a3c3628b6305760a940878925040a0a0c09189068b5f145406c83030dda24e40e681db120e24cc2b385ae820717b45bb810307aa2464058830312711d0e229844f089624fc48c892101be2172353c401081e1e7448344ff894621c442f835f0806046c4838205187d120e28a8935076e2454126840d052a0a641ea864914fa27f4490892d1272112c2a187bf061e120a24bc3b705e20cfc19283311272246448a89a10f7e06a42278c0a89071a4460441b1801214544758389001a240c551890b01fa24a45bb8a6507da06c449b85eb04e202ac14d8331049906c61f6851514ca2a8c4858b770c3a138c2f681b11266271c0ed848305e20cfc19283311272246448a89a10d62113c206880d10ea129a241c29f053a08ec127826904da245448c892105ea113c1cf87150286284207ec5150b862ddc19d821107ce120c49d877114ca17b449b80fd15de0a7441584e30a7e246402b89210d7e03642db873502860c742c3835289070f9c108833b0a2a170c5bb84830bda24dc415804b09c61cac490805300ae09a40a185270b6e246429f85870d7e036460f44838e8e0f9c108833b16ee14542f5809f0156093453e85b3026228fc0c1814b0b4a2484397817c88ff08140984403881e048c1af43898012145448e437b8ffa13fa158c0750a821482157c4d90c9a150c626400d871218b409080090a2a244449483b5092e24cc15785710afa15ec2e185c1121624fc06e82010382120c244843f124a24841a5828306f6003463042af80122ddc28a862d092e24cc48783b50242)))) (q (q (ReplayFast.packedGroup 6 0x266c50a896f166a267c29d86198aea1e2204ec45112320edc1e8893f013a0314067890b0916071402b82ec87a31ca42e087a90d4e12a41e886188d4f10fc229844d121624840718aa08c3312a4439886d133625bc59a85310f11114618080d10c3224ec1db809d127e1ca436084510f5212a443b85c114890276353809d0f211a9e3cd87d3126619962a4847d130e2cd230cc0d1060227ec382879b0fca1f643e68933127a24fc2a4841108a2286c59a45bb802226022cbc597056116be3ea84568a13166429045078b161aba280c33d0e0913fe315828c806704841da81e9006513b64228218894b0ecc251c2870c4a0a421ccc22f0731125e35183210e0111ee2c6847a89070294186898088ff26045e88d8688fb07bc2da8a9e88cf07bc2a485b50b161f0428385d2888b18b420dc00105a910262e989671701101e09083b51772361a1f7c33f0e010f46436853b10090e6620682b8872f1efc132437983fe03a4089435f95c20bba1a8c58d027226e43ba42f393720582175ca510b3a1422006c62d0002003416ac49511f10afe4c984aa854b0bd422884a716163082150ca6507da0a7a144c70f0702207c46b8bf302c90a161dd870f0702163c43e88d709f615fc3a8424b82420e8c09e81648363194c32f8940833719840cd4115867204520a8c6b1062a1f0c37341018a8e285a06dcb0706f1017606f824a801f01cc2cb85410daa130a006c00d0c5a0e2411480090a2a003c4818121077206c4041805d0b0e16342bb8593138224cc49d89390ac6294466685e1048624a40e38937062a193c142405d8a2a240c09083b90362020c039822901b6208c40e882715c22d2c52b8a8d10e20a24150805d126e0a0c08084e31389040604185150b6a170c499890b0ac60404427814d05e2248412c828680bb020c28a89030bd613ac49a84d3084224e432d8291051a0bc417f8315049e246449480df0f0e033402e893f02a21ad443242a18a2a14fc297852d138a0a0c49b85eb048624d4324867514a20a4449c893b0dba2faa144c1330272040448542838c420f420d8c515120601cc49684d70b22036c411881d104e2e9c4f381b1051224e4150853f0a8214bc4998619032e188c49481c70402242c0d9828308a616ac49f87d30bbd0a866268b8103350a262a1866518990a0e09c85c313ce14540e9884b0f0a114c29f893f0f9e239a0d8c4d70a2a14cc5c18c4d033724d432a8930820303740e281bd087e071c0ff81f3040224a44838933138e102206dc073098605940e381330272336c485400f801a18b41c482290012145403f80db126a134c2f6800f035e24b403b84c9004e1984080887b174e269c43988450335009e1ce83a107662484494814b0e7609e4013419b8012145449684d71546242c2e1807f05220a34178824f050626444fd8933033606c448c80d905aa0b720d8c991126627ec551890b01be1b14176843f051224a424b89c703610a2606f82e900fe08443f3846714320afc37f428385e2002428a893905fe0c5448c892901be273c2b485268203145426b81011272268427c41af8b462944167410180fe14544c889fb020224cc0cd8273035e24b2139c5891899066e28a853f0a82040e121892c8203145426a84d7084224b2007c0090a2a036c2f684d3126a2a8c48585c300fe00343168389045224ec39083bb0cbe1c3c0808103125208440cd8919034e05f4499858b0ea2237446f88d7169628544ed800f122a16cc4838123039e0d7c200841b127a1dfc3bd86a50f3624e44d085d2801f0bcc1488077001e24b41c08691127206be2758420834f1ca439789d68337084428a8aa31216037c13b87870a4e24fc29f872902fa24cc2c587a717d6237c46a8a1512de22340e789070b66119c356863b0b7606bc230892082071c3c32f83bb0452125c14180fd11ba235c5a589db08060d7c483811b001608140ce829101760c1c48a41018012145406d8935001a197c1c4810112320ca4196831f125224e448a82830d2203f453581b882030bc431683890012145406d89350e1e003432f83bb0bda01fc114810310c2211c148828900ee002c1278251125a0d7c49084eb0802125c0a5805d1252040407d8a47034204c2081c2f10cbe14545168a8d01fa0a0c49483350682245449c89a10d22208207ec70f0cbe0eec4668bea81b7002428a8aa31216003431683890bd624dc27180db020624ec1dd86530e56069c49c8341065a24a448c84970506095407e410381b60bc400485150bd624dc2718aa3121601fc006862d071208a4081892102960e5c2c385a10b4624cc49684ed0caa01dc2a08c4d149e269c2808918820714541d08143033624cc08189c712520ca41a08919127211743b541038a2a066c499873504b20bc4271810312520d0449c864f1685040e12c83a10a2a040a0cdc259074214544e7810912521e6c081c49704e5036e00485150bd624dc271807f001a18b41c48103033624ec15280db1266273c10985a1031604241fa899112522d24496879b0a7e24e418a89210caa1ac412c8b2081b7002428a862d071200340cd893b020617ac49b84e300fe036c1d0892102960a841cb893f0b0e168c49684ed0caa1504626805d10f6031447440db801214543168389001a066c49d81030bd624dc2718aa3121601fc06d89390c9e) (q (ReplayFast.packedGroup 6 0xd844398399094217e41ce840705350a162f580090a2a24d411a82f10e1e0a14488866b067a0c9c19989291232245415e80d1081a101c121892d00e2151426b84c9128625f2142c5eb0012145449a870f046a0bc403783bb0cbe0a44422883f108e2d2c5c78a7113b62a343aa879b054a24a415b828509d624b2152c515057a100c2338497120e24cc48182090bc90a160378747001214542f584d305e20cdc15b8915125a02943348cc10d2626042d481c70bc902760138445001a18b404e82f10012145447e893712520cf4195833711d6246448a82a7045201bc06886bf014a036c4c080f3038e1524317893281b709541788811102a292c4ba82df05c20a1c14582a3087e0e741dd83b90742195449283fb1276240c490892d096a168c0a58890813b009c1788445001a18b404e80090a2a23f449b82bd09c6036c48883270666246448a80d10d7e114420683870a8a15244968933072a24ec39582850bbe161c2cf8903024201b40b48bd109050a163cd87d3054a24fa06dc0090a2a0bc4114806f094a211441e8b8f14e2292c2418981122a00441908d871232240c06886bf04aa2cd447282e10a8a152449f843f125a24cc3e982e70f2902760138445001a18b41da83b3076e014417888eb00120c9c28a891911fa24ec15e890301a21afc271845107160e1c2a4893280a3125449b4027892a0274494891d001a23f4222862d004e04bc481812100da002402880db06be24b426b8591050a1e6c3f387eb127624cc4a183bd128a07ac36b428590aa1c1438189350c9227f44fd868b046a1324475828512750d7e06d89030cea1c143f387eb127624cc1de81eb0c19036e2a28549125a24cc33a8aa680a30024481806d06be24b44e080510a6614bc296854912661fac1ca862f040624ec0e3890b0d1204e440e89e7138a06cc3928729087e1e4c49f405192060d7c49689c10cea0024036812100a216042718535126e1b141218919011223ac1dc82fd02ca208c4cd80f3166a028405181c7033a241a028c90306be24b44e086750d5a0024036812100a224ec1ca893303d6036c1258d8712420e741dc891104da022414e40db801216d43568823104e0c744d280d10ba6246436286c7126e036c49f40518cea240c1de8051038e05a4411860d1266248c101857b112e242a306c7470b9216d428485a90f361a4c513870680a31d1c33a862f126616a402886930e5624c4269435f8012240c03681210a8a135c2c8835f12760ef44a28ba71046155e12585299b0e059449081c712550d7e48185910012135c2a286ad0fce0ac42bd85b51266248c2f242b19206164400484d70a8a01b4090815f126e0d7c49f86d101b61cc40bb894911d624cc1dc81eb05610d7e2c884d70a8a1ab403686c7020a246449080d106be092a0afc5450d5a17ac362893512322e040688bd681b7002430e87310bda25243ae89330f4224f2013c91d0012155c49985490b6a009c0e381d9121605740b58147123224840df80d1087e11a423b8925127e0d2c360873301b617ac49b86d109c6215418e879b11de308206dc9350dde23ac03782fd0742094406d85f6804f00242ab89330b6a152448e815f123214a449d89fb0fce1c1438386ad0c1a24dc2f5863b126a1bbc4fa89ed11d624b42c38661004e0bf426b834e8c1b034430e84e30bda0e1c35182f71229155e3f582150bc914a600480d10a9216d42c5827b126e17b435f84e3063a0e1c45588590ba622543d9893c84f7162c004854901a217ac0d389350dde23ac1dd82fd173e287c59a415f8012057448585c3019e057c49d827b0bda24d4377861d0d8a069c475817d077624cc2a4858b173e237446f899b142a2cd42e98639155509ee00485eb126e138c395817d126615242c5827b10aa1e6c3ea85d3144224fa13dc6ad0d8e0b7449f88a510fd057e004815d1216033c2e189fb0fce0e2c382870712661ab43628549126e17b427186a30c260e1c48a8557061223aa04ec445001a18b424a88fd123a002415e809d0d5a057c36286c7126e17b449f87310b821a9c13d8903094e14a449d875d071624f449984110f762c3a294c3b707a1129e189830d122224544fe8269010a14a21c5c7e5071509ee00485c102420ed40368d87104620744cd896f09061e2448a89c70f521a8c499827b1275057e00482bd013a246418080d108a2057c2a28549125a24cc1ca893b076e0b9c481812100da164c6c3890d104624fc4cd86c30fa6120c2f6860d0d462452173c59f010e177c3e982e6892f164c344415f8d5a2cd41c3881509aa160427184d715c224dc49685eb0c663304121890300be04841da815e88a30344180857d0b6a14bc2e185c112662cd4485893f0fa620542f28ae103fa240c09083b500da057a1c3c9d316690b9e004891901a21ab449f86d10b8218cc121892d0a8a01c426b89d4857b071c0f481d703de240c4858933028e11e42f285e1037e06f4496879b0fca1f4c2c3843f01c6151426b893b127e246439485c10d8218da04ec45112320274189830d122224544fe8269092e1c0438285ed126a1a9411a893d08221c4420380b105320af417482e700aa191c3ab83870f1a1d02203c05f010a101c481409d88a2246404e893b13f61c143cd87e50fb21f34499893d127e15242da84110d4e129c439887510da) (ReplayFast.packedGroup 6 0xc74068891882bf23f403780090a7e24b42b584d7033626a427e8169174e208c053890302420ee40af8528814f00244e7817d1276069c3958936809f002447e853f13fa029c496856b09ae26a40b4804f055a273c0be89210e5e24ea0b4c57b0a6e248c213404f92061fac4d4800909ae01c44fe816902be2484027817082bf092c09e8823103a2e9c4e28b810e6a2502027c04f009a1fac4d489fd00120f3c2a7822102be24dc2f689490c2e1c9439587611275057e090800909ae01c42f5815f0c8e24d437f873b09921a2c49d8943051105a648189fd073a0e8c1de854f124224ec13681710562013c37f8613156a17b2053c9fd001214fc2b08089126616d40b88921014e240c1d18168814f27f404481711242002437783e70bd6029c4fc8863126e2454127805300ae246435f84e305ee03444bd8347035f215c1704169801224cc2da8903024201b44e081eb02d2207441389a50ba606bc1388269126e246435f84e301a20b720d7c79b126602244fe89f905320fa449d85a90f660b3c49e86170c261dda0b8c26d079e27e2071c0db001a23f448e80270a7e111431681af122227f40e280e3061a0c0448a891904d205c4481812100da07a46c38827134a08ec2b089c1058624cc2be89c70ba508ee4fe81c50242361c4118ba70012134449684d70b222e044a284f7126a24ec00d875d0d4608ec49e82990c36104438484068587002429f8561138224cc2da89c7105105c6180891904d20c3448a89fd038a14fc04282ad094e15e414e89210bda24d449d870f0e5e0b7c4968a9109d60b0c0b885da85bf002426b865d0b1e29744a242c38bda0214004853f0ac22a4427589330b0e126c2da89c71216112c0a18aa4838b0ed41cf8903055a2482071c445035e24444fe800901b6003447e891d004e14fc31680e300be01b40388903125a0ab42b08921126616d40f789c7058619944f18b351276242c4cd83ed028e21cc14e80530389038e22281af122227f400480db001a23f448e80270a7e18b40198085055a248407181c703de075c499890b0ac2051c49681bd09ae03140298299053a0fb449d872f1286163c6268ba712ca237440a875101e61c3c052893504762452071c9fd055a2484004853f0586038c59a890b1022170c4f38c0c855b021413683d50539038e29f89fd05862cd44cd8873102a25940428009028e071402980e3053a24641f683d5127624845398449126612a40fe879b055907160de81c503e210fc483840f09410b0e0428009018a033c068890b1232051c13481c5053a122c1f6893f07a224ea019c009001a23f448e862d025e240c090803303d2361c05080a310462b84483899b10e206740d18b350802033c255890b138e07dc49941af8012036c00688fd123a009c29f84450c5a08a4189806f076606bc142812f120604840198d870142028c4118ae1120e266c5a5887103462cd42528287080203140688937049e128448c86c515b90a16037831304520024142884514e2260459a80a3018a033c48382a59216051c0f881bc850b0ecc14884a50362066c49b893b125a08be2f5809c835f01bc189853f038e07bc0f481d71266240c4858561028e24b40de819b018a0da42c3858f0bc61f9449d40db801a23f448e80270a7e111431680db12320cac19083271252245448880a5045e10341d98285038e075c48580e3037a051c0d74285801201bc17882a50d2e266c0d8819b10e624ec49684ab072a048e4e3893281b70024178800d11fa2474013853f088a18b40688285166a205457080db120604840368d87076a0ee416140db91fa0344178853f166a266c439812301b6158410a81fd041224b4494890b120e135c2e1844f081e0e1c25086bf0d820edc15bc93704f724fc3fa893a81b723f406882f10a7e24cc2b585b501b624ec13d809c824723f406882f10a7e2cd440a89650df60ab449985b501b624ec091827b8bd624dc35f84e3070d036e2da80d105e22cd440d89a50b16174c4e38929066e09ec06d8936855b14fc2b085e31a1624b42c3893b09ae2512142c027001a23f406886fb05e2247429f84450c5a071c0d7828512760ab449985610bc624b42c3807109ae250c4a28965134e205442280f30026029448a8337066624a410c88ea855b071c47e81ef03ca0764494890712160cdc0a380c1056d0a160e386fb11fa14fc09185eb126e342c49981ef12520cdc06dc915045e029416982a70d7e0344178833d11d601bc06d80f2835f071c00688fd025e240c0f481dd1252241c19b80c10339048e04e8d0b0ad5027604381ae804f1114006862d004e0e2404e85eb0012145447e82851276199c3fa893f0b82040c11a81231232034436082ad038e0af449483370c5e030449981eb03ca076448189071216051c15bc1a1095e06fa156c0090a2a134c17882a5102a2b844ea84d509ae24b44c48cc111d6240c09083b91b0d048e0048515004e0cac190892902462452152c51505e2260459a80a501a224541908918846b002428a85450a9226cc4964123888a002428a800d11fa0af4247862d0712027401382851276199c08185eb126a08d417882ad014a120c126881306c20e6434585fb0d361fc449e81230fb21df448386fd08521b1431f892512320d0c22182a48207017c0388102854b103411a88131336))) (q (ReplayFast.packedGroup 6 0x1cc2148872887b0c1c112843383be01cc08e8d87104610a65a584a2884f01b423f441187ca182a201c58d171e285420144078f9e1d12201c1ed0ba615f40b343f393f6145a165c7b705950fc638d877887a3023414f43bb867e0ee6046811887431f3c39c83d70ecd0e7e363879687331b244f5438b8b1215642e943898922174a1b4c3e7067a0a7a1afc66116ea2e021aec5150bad05762a3815c86a3080c3b7434b811217720bbc51502ed0d0e28a891e865f076c2dc432189ae290a18dc4e711ed0a4e28a829285cf14544ce42df82822812161c64f0d6503f618580fc8067025401942b78f8211f20a8c54702a10ad62df890485630c2c36542ad8c7623ea152c4e71449070e07081c2851b0134232428987b61fea142c30b05690a0e17f852284a302344b0424d87b60cba125c67b0a0908ee2b38816845f0d042a64227841616ca10fc14d100505c63938374828f01a4270412f8e66117c1bf41218e7627aa081c3bf05f617da07ec65b044e1b2c4ff828a81f32ddc14a40e384b6019c58c40db83c2263a027c59f0bbd00ce33587010c7a18fc28680310531009e135831b0531003606d812f001a002428a88fd120600cc4948027038e07746278906804f18b406d812f0012145400688fd006624a407184450712009c49c804f120601b4090854b01fa03e449e881510362b845168d87092e0ee41d1893b12222484082893f0d6a1e7c4bc86e5126a1a544458914806718b400684450712036c09780270012145449c804f11fa240c036854b076a00ca07ec62d001a11141c480db025e009c00485151272013c47e890300da04842a580e301f220545708d87092e0e741dc83a3127624444908a65020a24fc07e826d0d9e170435a891901a20e1c2eb84d5156903f62228a6501b6002428a890302ee09a4191858707260a5c44d824c81c7028405180a502e1013e004851511fa240c03681210a960c641828311062e24a448c891512220e4c0bb893b077a06a40718823104e266c546886f127a10cc07e8103009e03c405080a31395013e2a58515019e14e4485804f040624ca081c51511fa0b2421e890b120e033c4cb40fd91fa071c0ee843d120d038e09080090a2a155a06dc0270c5a11141c4800d01b6061c09880090a2a24e447e89a10146038c1788319060a0c4418b89291232245448880a7123e09a404283e712660a7424f81e50c9229f449d892d0b2a01c426b89b081c7002428a88fd014626840c380e31252103c0f1899d050a24440428103125a051c49d83b702ba12ac49988730b3e295c07e85eb0525040e28a807112da040c0e28815126e25942f58c9f099224d20a3c3ed010a02742d185dd159e060c0a3821e81c7002428a89a1014e247c49985b503ca057c59a85eb10362694283893b01c608a604e892c820701c464740db804e18b42228389001a036c08141c580e2152c358864d09b21b9c5aa88cf002a29c44c041038012145447e8939120e24a44d0899d063205a408189330412262c0be893b076e06a40d385eb126a1c3c3aa88dd14ae2424374893f0d1a1f2449e41a78a2a06a449b829302be1cac4648571138503f60048515035224d454880fd11d505f64c580090a2a24e44d088fd0b421f3c2f0893f0ada170404e85eb02bd040e0048515127223f418c899d134217242da81ef0ade0a14488808502ba24ec532815f0486040c49685890de905a628a80c5019e0a920aec1ef063214540d4847d0cca2cdc45540db804e18b42228389001a036c09882070012145447e8939014e247c4d089330ade16d40ae893b0b1606a43de815f0bd6069c49a870f01fa1d2c48888df010a285428381d91216051c0de85b700aa06ec2d240fd81fa01bc1dd8317096e23720afc515126e0a4c44e88c482bb14541f580e3125a021c2d18a2300b20602071c5b50a2a25b426b827310f6227416e89370d5a1ad449f87370089036e0048515120e081c627407991961d9a027c7bd0a11009e24a80db001a23f448e80270a7e111431680e31252013c488822900de057c33a8561126601e4043816902ba0e741dd83a1127624842d1814b0abd0576004891f0b6a08a4117886702ba246417e81c5038e0764485816b028e06fc490843f08d211dc1288925127e0d2c461415d8452002448f822f11ba16d4037815d121607640e2817d1022205416e89750d5a08ec49b861f09fd08ee04385eb09d609dc49a809d059e191c49d85870e4a2e7a0e2c06f00120e1c59a881512ea0712117cb4b133600242da806f063a05f40e2c2910362187c49d822f126d05f6037830905fa245448c815d1216076407880a1014625c44834169801216d42b985810afe138c29a89370bd624d404e893b077606c45cf870f11ba237c46b8b4b152a276c148828d06120bf4127891512320574362890b13de07640d681b3124a0fcc1f8835c80f3009c316800d088a2474071892901b6013c488815f0ac224cc47e806f0452002429f812f120604841dc81eb1b0e208c4cd81690a6a01e407883090142028c0b8c713122905a603781eb1b0e208c5a5881d138200242da8169124204f44e282830e5e1ccc15b416980de07ac6c38823133620744e080090b6a05a44e28351026624ac48581f51006241c48c80a305fa1fca0b4cb4b0cea1c94141893704f213ac32386ad0d8a) (q (ReplayFast.packedGroup 6 0x24820d3c5eb0012145449b89390d6219ec49f87cf034e1c9439a87910f26248424386cc834f17ac49b8355164223243dc86e3127a1a2c69340e382761ac4272851500ce096c1df80e309aa1a2424d8b1b01ae1e6c49f89210e4a24642438792830b1ac42c9872b07861efc31c89bd11ba14bc57c404b8bd6002428a893712721ac400182d509ca0614475824117ce069c17882a112761cac32583d111fa0a4c18c88c912520d541f3824f00950f462f580090a2a24dc0c288eb17ce090417882a11276192c39589a10d62000c16a84e503260d641e8890b0d0624a41f380cd02d609f4025468383f20bc41878303122a246407088fe87a313942e180d5068d069e0048515127206144758be7048226842f589370d62000c16a84e507a223f4065829302be233c2b885b50b82170c4d38933127e242c0fe898b0f361f3c3eb893b1252192c0d3824712360e74127892d0cfa0a6a1e8c18511d62f9c0048515134217ac49b86b100060b5427281930d4e0f9c19d83d10d061924303860912761cac590879b0f621ddc49e46a780060b540048515030a23ac5f381930216241c4d085eb126e1ac42728929048e24ec05a892d0c9a19ec49f86990d2b24cc09181e70bf1091e3258694832717ac49b824f04c2098c48c8921064a0f540254185801214544d085eb126e1ac400182d509ca193c12d86a70d8e23f4108810b0d5e241c17882ff0616246448a80cd048e02e447f890b032603142e18141124a0d1c18e818506b220d40d6872b039e268c49d46c78a2a24dc12d84e501960a4c031815f119e15f458b46af8d4e17ac0048515126e000c16a825b0c9e268435884e501160844357893b139e24cc33c80b5125a01ac2748c1d10f61eac5a286bd927e1cd4359c105124102d62d180b48cf3002428a8587135224b405ac67901691abe12d864f0e562d14590887b0f361ef449985e30316161c496806b09d11a9e2f580090a2a24dc00182d504b6193c4d086b109ca24a418a86a711fa0b9c065815f0af62c82353c5150d6226843278929062a1a5449d867b127e042c48386991266048c2da815103ce2c84467857518a91a663e781088d2b1cac3df8b208d13193c3988b1c8d0709045f386148cf71eb459f466f8d7a22e2332c7d70bc918e639587fe8c6f257c5cc4627849e0bc459044e18b12138230ec7ab133d186e26f8c848c2f0bfc161455b8fa22e1a26ec4dd0ab626c2270c65509c114ae29586e089d31934270449f93f6127a133c7c50e721d820b1c72b09d2164c09d86e11046209c1ff8a8d0c4a1d4a08fc11f02c50926065831901ed000630b8001073a17ac16a80090a2a24ec4948903126e24cc2dc8123076a0ea409d83bf0b1a16d42fc891d124223ac496824914ca02542668a89053614fc13385dd0ba6246446d88a48c2f00042db82d48c1b1644034813b09ca208c40e8ba7028e188431289c50a72238a2fcc5890a8216d427285d3115622945d385dd09fa188430f8a81007e0c722eec5b50ba622ac2728039006e314c313831c8bb701a437045b78bd6002428a893b120624dc49985b9024616dc29f854911fa175c2a0892c8baf19e44ad8c968b6f16342da813b09ca314c2e98627115622a418e8ae1006e1b82000c2d50b6e000431645b78b6e0b522dfc72b0ca626f22dbc7470b5216fc2db85b311d6002428a85d7078a0f0448045d78bd6145448181b1126e24cc27285b50b1a04ec53d45bf80121454091c123125116de00485150b6e16e6494890303da24ca2dbc5eb0a2a240c49b8933125a13942da858d02761cac2a08c528b6719f404a80b489b3152c26c449180e60f0418981e909861244411409b8d0a026a2cbc6830137026c14d442783ba109a2bfc217066a13022bccc2b08d115ce33787ee88fb0f0423e434f862616441df834e8abf233c50a8a710aaf174c29c8b348a4709045f3852289ff19dc27f454d819e114c4e644098b6a135c2c484088a53084404581828a4719dc1b443718fce0d04260436d86e20db4216812c87a30cec1e8452192ce260a28bc33b0ff1002e2e988a915c2059c00588288a13163429045058676023404f402393fa008a27fc33f07a1128e2a484a287a309041e844e7842e0cec2604137826e0dfa26cc30501a203da26ac843051d08664bb821887fb01cc11683fc896f16d445a44b591b21d3a252c4ab115502ce08e81dd014602ca04bc097094912ae2a5899b14ae12ac59a44a784d6129a257c7cf0e5912ae29d8978894f0264252c3250539128e1e082b7050f0a1c45544a18a820992201c64f02a2151c3e18403119d127e39c87cd0ec110a60f08428891b16441908164880b197c24643b986620ee2143c06f0626266c5a58287080a18944fb428780de0c4c4cd8b4b080a004c14342ed8d8a0bb224dc4e30d621cd43278698884f028c08e8426892f01bc18984ab10e612464cd8b4b1302004c10c42b78a920ada23fc0a303c6260223ec65f045a135c2c784c900ee2eca23dcb7909e911a60ef898e869f07a41a7446794d6255a1cbc543072d1196395815114d604d222fc30f115e2562228c6b10c961b9a222c69b0701058e255898d02c5110e5168a8d01fe1d521b1c0730b260d8a1cdc54908f500662c685b509ae15042cb80750ba600641cd4429815e16c408e899917c50d6e112830706b6) (ReplayFast.packedGroup 6 0x1840d3892d0a8a01ec43d88e31506093c12d892111d60f3c01141a780060b54004851502c6240c0c988fd00c2032c2f589370e56164c3a3813b01a613940ca89330b5216d42d989e504b623aa0cac04b0cea17ac0048515126e000c16a84e50ac218bc64b8203012a242c475825b05bd064e2f580090a2a24dc39581631206164c00182d50276034c02584f101c6065c496893302e315040a38a8110f5058e069804b0bd6002428a893700060b5427281a70a4623ac0b1893b139e18e449985b5032623f40658063016a24b44d481708327002428a80d302c624ec4e789330bd624dc31c804b0a4623ac0d3800305aa139427880e3011624b433c854100d6138416f887b12162d1406686bf1231058e069804b0a4623ac0d385eb0012145449b800305aa1394395816311fa032c0318195126616d42c5817193ca0b7c4f041638bd6002428a89370e56034c025852311d6069c00182d509ca13c40718197125a24cc4d4854100d613840b882df10f624fc4858b450faa11dc44340d3809617ac0048515126e000c16a892901a623f406581931206000409d806103d2058c49d89fb046a0e5449685910c1a051c0b3887b073a0efc47188db11d6093c48c8241064e0a5a0b1c1e900c204ec2f589370b261cac1e1816317321e6c3da8827127a2a3435086f90eed064e004851501a623f449485eb126e000c16a82611276064c499812303de17e4131c92d016b2d7405a4193809608d40d3800305aa002406585eb0a2a24dc27284f1032616843f2892d0bc601940e381fd1216170c0a082db06d620cc35686bb036624fc21f879484c3000c16a80090a2a034c47e80cb1252012c2f5893709ca1cac0ca8933024616d40f7858b056e15244df85f90bba22ac4548921125a29cc1528a1316ba19d41898919026a23ac1ce8241151506560d3800305aa0024065804b0bd6145449b84e509e2064c49680650a8a163c27e819510f5069e02585eb0012145449b800305aa093c12d826311d624841208be713fa0f5414d41958e56139428a837705be05c45a28145121624fc356892109121f4c3ca4193899a1162069c0090a2a24a402585eb126e000c16a84e509e2064c481800101c624b43118069038e08040ca8591121624ec2e180d513f61f94069825b04c2098c4758919124209040468a8681a704ec4f280d30e4a1cc448c8c39127d0656034813b0b261cac1e183210dc1038e04780e28327002428a8929009617ac49b800305aa1394278808b0216241c071892d032a159c4c8821312761794395858f0f361f4c49f86bb032622e41ce83c109fe23aa0c9c5eb126e096c0c988ea82e31aec2e0872b09ca05c41aa8353007e0bba0cac5150d2a24a2071c4cd0841012e2f580090a2a24dc00189390096038c178819503521934327893b125a23ac04a85b30482167430a8000832b002428a8939034e06542a585d711f906560d380e305e2000c16a80090a2a012c481813b0bd624dc49c86b1053e23f403080cb062e0c44182836b11d6245448c824f04c609041c9892102ee0f3c0ca893b117a008400f80950c0e182435b892d05a224743068431077a22dc483429f834e000c16a80090a2a012c481813b0bd624dc49c86b109ca0f441eb813b09ca14542c9872b09622d141ac893310f60e3c10b81470b8224b449f85630cc9069e07182f100060b5400485150096240c09d85eb126e24e435884e5000224a418a830f06060c644758915123223f4120808d0172069c49d8a6505820a6414f8921049e0e7439a8c250896242c1008bf6834f04ec35884e50a2a164c39583c30f7e26f445c85390b8600ec0b1890b038e2fda071c00305aa002428a804b120604ec49c85eb126e038c47e80610196152c0d381a90c9a193c18d893b125a23ac2da85b30b3a24ca0d3c0090a2a069c494893901c623f42a5800305aa032c025890300c204ec2f589370d6213941b5824f04b6098413188eb123224841208323032a0f3c14b809514ca24b42d5856d127626a460e879b0f7a13a62ef893286d71394023836b0af60b8a0d3c0090a2a24e407188fd0a96000c16a80cb0096240c030813b0bd624dc35884e503d203dc4ea8811102a15c44718ae112ca093c312825b173213a40c288eb073a24b449d824114ca025414d40e38096002428a89390bd624dc07183d10bae069c0d4864d0c9e24ec49688eb011e21022ebc00305aa002428a804b120604ec49c85eb126e1394278853f0a5e151c2a18933125a085c266808f1452175c2f28a030b0e24ec3cd88eb078a16fa0d3c00305aa002428a890302761ac427281a707af24ec31c84b11266085c1eb80ad00d224b231cc7310d791356359893e8963228c1ac43d780121454481800305aa139410b87e90bc602b42c3892d09fa21ec47180c501aa124c48543d18bd6002428a893700060b54127825b04c623ac4908241011a294a0d3c72b0b2604ec35884e50a2a2d141ac8b2110f6228c3cd8147126612c449640e38096002428a89390bd624dc00184f10002038c324864d0c9e24b447584cd012a158c28640e380121454494800305aa012c481813b127217ac49b84e5030a24ec071853f0a86175c49640e38012145400182d509ca17ac49b89390096240c09d8929030a24ec00080e311d609040468a65034e093c131829b07ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2449984a1125a34ac3078a8f1242246435f825f08920a0447e833f0aca0e9414c85a90b590a062a481ef01a20dfa0c2c001001a08fc33b82a112520eac1e1892108ca240a0b9c5eb00a1030e000800502e6030c000800d11d6002424a893b030a09863cd87bf0f6224a449e871b038710bc3bd41858e56138c327826111fa0a04494831507820e5c496818b120601cc0c282c3093604cc09c89191242070c485428184c223f439584e30c9e029c4818073078a164c0cc8617137a24642e180cd1215098639584e30d62193c18b854b08a22c84467825904aa248448c821f1216033c4054173800200140618001001a23ac3278009092a24cc49d87bd0a8e138c395858b0b6a05cc47e82810a0e0a941308928854b162c0c98903078a06644de4193954610640c9890a85031ac432788ab1152295c1ba8a1308a20a043a941738e56128c26c89288187000400280c3054a23ac0048495127224ec0cb865309c61cac49483c105e6240c2c981730ea61d443cd87b50e1232bc49e4173892a002427182f31206164c039819712520f04329856711be23545c78469120e083431185e512b61f4c1b5893f123209540b942f3832e24a41e086530ace084c03f85e10bca0dac2c3879b0fa6246449f82550635030e0008005054a23ac0048495126624e449d865309c61cac2c585b50186240c03983c5079624a409185b9187a16fc179890b027a0bec49083f1843e24621e5c58b000200340cc89c5137a23543d98751127a1c243508778833304cc09c890b01ba07fc0de40c38002002424a89330b6a24ec2c5872b09c6194c0068aa300fe242c0cc892902460f040ed8c290b7e128446f8133028624b450a89210aca174c4c183cb0a62131445c890704aa16c448c893d105e1a8438d877f0872030a0cccaa3121601fc49985b51276162c1178341083208441ee893d120e1ecc2d881cf130631444538133028625cc0c081791242169408d80bf0aca2494212840b03310a9600082a500090bce2c983630ea6005c46f8b8f1b0d0a961f88001001a23ac0048495127224ec47e806f09c61cac1798929054a0e0e3cd87b5070624f2152c31307821cac3298265125a125c4818593054a005c1b142658a8a099224bc3c10ac211e415e804f0412125c3ef8907082e24f2179c93b014e0e8448181c70406083c2c9890b120e04e42e1811d05e50fc60008005000200344758009092a24cc49c893b11fa194c39584a3125213643d9893d0d420fc226cc5b50b1601bc26689030713152420c8343120e07940518388899b162c2a483c5147212da24fc53b01e512662ca82ae88cb2f9c30743558d621b8c46488c506aa292c29a82e0889714cc29781b2826f112c09b4447942a29c422344618d620abc2a18b52888f07bc2ab443181820682209c66318990f5e03884d887a309a4537428392a222aa009c31701a2004c14143cf8a8e0c5c2af86e6877b081c0ce43a5847e0f842a743a18fd618bc20985e2872719dc302437f860229a21b5c0df065a045a1acc4530f1104c60bd818107ca04c21a8c25908c20d545fe43338b8e0b72190c0d109310c6e393866e85a31f643b342c18666153a15bc9a7108a259440a806f01a2095417e828b0027004c07942a58ca61242150c33d07b6153a14fc6c113a906660508198852f10fc3cc428f8b7a035416e427d8b36198c2a18ba9088d05ce35d817284c7028407942618782119212dc5430dce30744678571068d090630386090eed07662d585de80fb0c5c2ae807d01e506561d2891c8327073c48341738e4e2d120b8c3ff10ce0dfa0b1c20f0981051e0ec80f081c7094c17d828e81a7075c0b940b58bca02b42b6407b8b4204242b685de8097075438e4001800617ac16a80090a2a139449b804b00f618843128001016a240c09d80d3125a250c4d4865500d224ec47582df02ee0fa4485891906a2035c49985b513c9034e00182d50012145405a8903027600042f5893700f61894310804b09ca13c407189c111fa032c03089e5032a16d449940b5800201ec02580090a2a148c47581b10336098c49d40018bd6002428a893700f61894310804b00060b54272892901a624ec0a388fd019608d4000892d00ca02d4481813b0b2218344f28b990b820e741da83a9127e24744908719093d02d600182d5001217ac28a8937028e23f4025892901a624ec000892d02c601ec32a88eb0482019411a80cb0c3e19242728be705420fb41788327053602d413e41638a2a24a4499812303de17e205ac5150b421f942f183a1038e24fc2e089d48003000c1ca80b50001051e00485151252034c49d85eb126e01ec31286210096000c16a84e509e2038c496865511d613fc1ce83ed0b6e240c311859100d2080416f890a81a717ac0048515126e01ec30f86490096000c16a84e509e2194c32888eb125a02540718c9711fa14fc2b080cb126616d44e882b680f7012c2f580090a2a24dc00182d501a6058c481813b00f624ec31c817111fa032c11a8061032624b44d4814710f6238c46d825b1232069e0bb88ea832704ec2728515072a270449985b5069a279431582ee82e3002428a85eb126e034c03d893b0c72000c16a8163120604ec02584f101c6065c4968933135205c203dc0090a2a058c48180d3009617ac49b800305aa13940c988fd0196) (q (ReplayFast.packedGroup 6 0x93c02b805b0e6a11245a1896d125a03e448185b9027a0ea450840f9898a168c098810d144501560008009092a16d4006801311d608fc0298a6507c6153c178817309c6152402a89390d6203e4481806d03d627540e280d1125a2464134891281f30004006823f0bd62f9c0af829b01a209a448c40558a920bc41508327125224640f786bf01a20e1a009c1730002002424a84e300a6003402a89390c9e1ac407c8933026a240c039801311fa04dc4948315077e126c49083cd02a2161c2c885710aea24b41618563123217842ef821f038e1f3c4858b69127d05460b9800100121254271800d00a61c64230892d0ac6167452885e10eca0804392890b0b8630f209bc1730c9e000424a800900a600341ef87e9042e02b42f1892d0b0e1184178830b098210ac48a401380e61ac432783170a961b9c46788c9118a29c44ba85190026248448c821f1216033c2e1889c826b24e4358864f014e268449483150dce233c4628a7112de04d45518699121624fc2e1873106b104d649c80a712520c5447e806f08fe241c104816902f903e60048173092a015449c86b10c9e014c2a380f9120601cc2c6812d11fa04d449483bf080504d62c685b509c618e40cc8c530962075412a89f1121504b60f583ce81f3000400484950b6a015449c854702e61ac432784e3001a014c38c83e501f223f4551890b025a24a418a815103b6233c46289a7142a25bc13985d3125a161c2bb857514a22cf43b289210e720d6449f412d8002125402a893901f223f4551890b00fe014c00683e5001216d42a381730d62193c27187190c7208440c9812d0b0e26a45a4892d124229441a887690fa224fa096c5d318a622ac0998ba7030209cc15d40f9801212542da85470bd60c5c037829302be233c1a1816914e203e4494405580021254004805302e6003402a839509a224b46338915044a016448180c311fa065c3118929041a0c1c1df8433120d030e2c8865500ee138c11a8309014a0d3c27e8b1112520adc0e381d112320b2448540598e321684208405580021254029875d127a00240b9800d126616d406188fd00aa24a402c890300e616341df835b122a0ce4351824508aa241c5f1896b01b50166000849500aa24a449980c311fa00242da80530eba24f4339800d0e3205cc2f58aa307ca01fc48581db00b2161c2bb85750ed21d943e6893f0e8a1aec2298b490f1208144788907142a2a542d881b30a66329a02cc001092a24cc02a8929018623f4551890b03b601fc029800d07ca00242da875d127a19cc38c8173025a14fc2a08531125a168c3b4876514461f343928059127e131422989070f1216c44c288f0825b076c2da84e30ba622ac5d3812d0b4624b432a8272825b076c3b487650f9a1c9449f86bb0719015600084951266030c47e80090b6a014c3ae893d0ce605cc271800d0e321f9c1a083df0c721da42c3812d1206169c0cc856512b627141f988a50c222f8c210890700aa082c08b412d8b0e138c20c81930b46241c49685b10caa150429082728187000400484950b6a014c339800d0e3205cc0378235018624a40f78313025a240c2c683bf050e174a096c1ef00a608d40008009092a16d4339817309c6003438c85eb07ca04b42c385770ed21d943e6893f0e8a1aec2a68387121603441f8412d83de16d42e986f5115605a44cd80f988fe241a061c23500de16d427187e707be18e43b485870712240c0f584b718a622ac09e813913362484485832107e1014e00080050002003424a893b026e24e41308001001205cc24a813712721ac449d864b09c61cac00680c3047e014c096808102ba24a407c89030786164c1cb88b9125a29f40ad860f1232097c49040f9800212540b9864b00121ac40ae8929001a08fc1f0818b125a0e5c09a83ab05e2248413680f882bb0204000800909c6125400683db0676029c1e8882b120624644908593058904b6000800902e6125409b89390d6224ec32584e30e560034061823f11fa152c09689290632114412388c9049e284c09a892d12260e741f087530b26240a09ac64b0b1e1182096c001092a04dc49c800911fa152c0b986b11276192c271872b001a030c11f83db025a29f448986270a9d04b60008495127605cc061813700a6029c4818593001a0f6c47e89390c96002411f856d125a16ac23085e105e20c44107854f122a04b430486b680a705cc24a89390c960024271872b1266151c2c585b502ba23f40298929030a240c2dc83c30a0e28dc09a4185800200242da85470d62192c271872b092a003411f8aa307c2242c0ed85071156295c1ba8451049e0bc407c405381020004004849512721ac4325800d047e0f6c19d882b07a20a542a789211232014c33e82c50ad2149c481415d8002002424a85b50b16151c0b9864b09c6003411f815d113224a448c83db04d20f444898be7125a240c24c8967096d04de0008495127600340b980c3047e19dc1508929070605cc0618001092a24ec0c2800d047e19dc15089290012138c395828104ca23f4040833f0ace183c42783a5053224844858903049e170c0a181370b262f82132c001092a0614006823f0cee0a84494800902e6099449685611a560af43078a8f1242246435f825f0892034418089e905c10a060b980c30002125449d8185001a08fc33b82a11252) (ReplayFast.packedGroup 6 0x21ec36c8164862308cc18840f581a20bdc07a43118e161112058c3e101610b9e173837a833313240f4859100ea08b433083bf0626066414885811355005e2c9865f002d0166138805885f3113c426418f823a07840b0401d8b6a1624264825f0b96063c00e42f38676020414e42e796f226da16bc08504990b26119805a84331efc0f484ab1046237410c4185899201dc348830b03090a3603980a305190b1626485430d220c44052849f0aa50b0e3d282be85831ef42da84a50a0d0afe32b86b50e522fb215ec5eb0b3e0a0215bc66b0a010abe041842082a3103417a82be81db01cc2c884d70cc213242a2815106be2e0407685e8854b164c09e872f1389003e0f6800e854307744c742958b1a151c2da87c303da1d641114293895221cc43a8a57152a112c4bc428d83ba1a5a144c68d050d00562fa80150bf61bc4079428788ce1d52140c67109d6022453f40ad814a02b2139c54b0b6a1ef40f288b084db156413942698b8e1532133c549088d015e2f5805681f301d407c42498a960922132c5890c3509862c684b684bf150420441478a92051a0a1c659028505f62c5817c82bb0cac0ae41158ace045212cc671094d095605c83b8849702341444247876e1efc3aa424594ca1612120c7af133d08fe13c8ab48477001c00640358e7600d204dc3ed013508960388c9e843f1a14288421980da164c0f481c4830b1964116818505ad082603983c5052101562c6857b00a908163ec86aa80af0d0410b823b0fd614f402b86aa83a30ce4352870082c7196c0b141c587861efc25a41c388de11dc3a041998cc216445b64193879a1a3a0a6c14d101d061643e8965070223243a4417d8f4e267a0b9c19d033e10dc06041698f8228b454680ff0809058e1df83fc8157001c19d86710155057e11b8acc82bb1b14146415b8f6e220a09ac3c50b3204d20a3c0cf028d05462a280711799050e34882f9104903e626484d70b2213ea02dc4c909ae03e2008c5490b6a016c0088508827f2e3c53885bb1b0d04de2c687b700a504d60378291108a2e3c2a481eb0d2e0044261413183d615242da8593078a0154266410d87c61a0405a40f98b220dbc27d40c3885a058a05ac2370581005e039831303d21244008801704322602002c0050bd9004e394801280f71cbc03d40ad8b6a01b42c68ac3130101ee1d8813d0919016e036839a80b3020434e4057885615fa02ac5830015014e039812d03d6227a00dc41d0851004e1e28362800b00040028001001a014c38c817300121254009879b00aa23ac11f8a6507c6153c3b082f10e4a015c03d84d1125a092c345801b11fa020419f815b0676183c14d8939123224a4490824f0a8619342248354803701544758001001a014c02b807b09a2092c3458495125a2994009879b0e320f8c3b48587047e153c178800902e6151400d89390d6219342a882ae8037000424a800d00a60154475805700f624b4004854509a2092c3458a6500261e6c38c83e30ed2168448180750b0e08fc2a782f102e61d7415083930dee24f44948915057a1054052801a80af0004006805511d608fc0298a6507c6153c1788013092a00240b985eb1266048c2da888b06760a84191891511fa24e448c80a50d6203441ae405580261e6c000849500120034029871902e6015402b8109120601cc02c893900b624a418a87ad0f720efc49f893d0936090449083cd04cd016e0048173092a015402b80130f36014c084805912721ac4327890309c6085c31c8199015a178c4968587055e21ec5a289c504b2170426a405980021254481805302e600341ca819709a2188c4948c67041a0efc48a843d120d015e009879b0002125400680530e3224cc091805700a6000424a81730026048c31c800d07be24cc02a879b0012138c38c86730eba175449e87a1127e0414490825900b2240c2d38199075a159445183f310d2184c1be834906d901662c385b509c62a8c2d1890b125a050c32a854114be09ca02ac0130f36000424a8009001a014c38c817311fa01bc02a80591272193c358854b062e016c48180b5125207a43dc83bf127a2d9c3bb868b0dc502d60048173092a24e435888fd00261e6c02985eb016a080c107890b120e033c2e180a306b9016e05382e71251016602a8001092a00240298173001a0e5402c84d1125a240c63380c312290156009879b0002125400680530e3224cc091805500af24e43db81c3127901560298001092a05cc00981230c7200341ef8009126616d4037879b09c61c64339875d0ed224f42c387a1127e04144908055120607ac44740558b0e01bc2d18343083224b448386550146079426e401380021254029800d002623ac11f8a6507c6153c02a833f00ae23f202ac001092a0034029801311d6015403d892d047e29941f1854f05e200240b9893900b61934481859108c101ee1f18a65047e1c642f58d2b0b3a183c09f84070ed1016e5328001001a08fc2f58be706961684307807b080e04fa02bc0550002003400988eb047e014c53283e30a9e0bc424a871902e61d7415083930c1608d41ca8059127a24a448a858709a224b44818415014a092c03881e90d16006e220801b0dd50156000800d002623ac11f805314ca0f8c2a782f102e6002424a84e31266015447e8081067e056c19d860f053624e448c89291242))) (q (ReplayFast.packedGroup 6 0x142c33682170b51004e24a8009125a002c4948081000a02ac475865b045a1b4c11d80130cda24ec029801511fa021c0838933026a0b0448181e507ed041e004822d083612540538903078a08241468847120e110c1078106810f125447e80050cda24ec004822d083615bc28180a712060f14104828d108e241c221820f02b100560408495000a02ac475800b125224b4009866d1276014c004865b045a106c04180150ac6140c49987bd026e240c1e28087041104de2c58495001216d411d841b07ba10641088907030200340a585d3124205b44544015892a24b420d80830102001405588eb001624a4009866d1276014c00484eb0bd6001c269865b0476142c2c38015126616a42da87bd083208444838851001a037c2e9828312310056004822d083612540538014810f110c42340538012196c11684950a7e151c2a589a1126623f400ac903042e0f1410485e5108e1e6c2214013892a002420d8005125a13ac2f5800709a6004c29f854b0a1a020c47e4013892a24b40058929010202ac475865b045a08ec20d8007002a24640dd88fd00de014c053890300260e741ef83c705220a3449d8921108a241c2c9813d171e083c5c981728027125400589290836020405588eb0cb624b400a89190376014c053890311fa08b404381370fae1fa449f8013127504de24a80151232020405588eb0cb624b40dd88fd00a6021c00589290836029c481806f045a08ec09b828d0aaa241c345868d085a04fa09bc005092a0eb41e2892112761cec2ce8766810f1254496823b000a1e6c043893b0b3a27743b1893f0e2e1e7c49e40878f36125400589290836029c4818081015623ac32d822d04760f143d887a5051a24f449f8907085e11d425e4053892a23f4004841b000a24b427585eb000e134c0058929010202ac475865b0da608ec499856f0d2614342c38087120616a409b8053127a1e6c21141bb8836001413b84950012002c494823b0bd6020c19480cd01be0b3c121890b0f0e161c2b1893f12661ad43d586e7119e285444681cf03aa030648384191205005624a8009125a002c4948081000a02ac475865b047617ac20d86b9002a23f404182cf0486161c2b18933018210ac1138907001a04b44558a570dc61b9c165868b0f3604fe3be893c825b125400485b50476174c0ad85070f3624f46af893a801b106c24a81e1039e003448140c1892a00242da86b905a6002c4948081015623ac116823b122a0a9c34882b1118e23141b0896f018204b414282a3124a02fc1fd846b124210fc49f87ab0e661e22096c495014202bc1668906818308ec24a8401085a0ae40578906802b125400486b9001624a404080ab11d608b411d80d1002a1004216842b120e24540518691093a0ac200ac495015623ac0378081002a0024496800b1252196c11686d30476106c0608087120604fc49981350b1a04dc49d812d127a1e6c6af413f81d6125411d8007027e03cc40987f102360474483820f02e504fe24a80a10146241c10781a0818301bc07580050bd6125420d82cf048615bc053859d0bb2240c49d83c504120a34422890714e2098c0d040ab8102002c369823b000a17ac24a841b000e09c4494892d07b602ac2758089037619c448988fd00120a041268aef0a7e15bc14e82210b3e176448a80c112320bc44818367014a1ae4068806d120e00540ee811d06e5020624a80050bd624d2005c6d3047600142f58495027e24b410c893b00161e6c3dc893d0e2e1ddc3bd84390d51002e24a813f125a086449d800909ae00142f589350cb213242a1800b1266106c04088cf118a269c1128c4d01f223f42b8857512062a8c34c890b127e1ad422988048103125409f892d043224ec00285eb126a19640048543001624cc5df8915010225e45c586ad127e08a63e78c6c8103125409f892d043224ec11d841b06320c5447e88eb0102299460842198012135c24a80050bd624d432c85430f7e163c2098ba712ca237446489b7057e088c0d4c92102c724fc3b98918827f125400480050bd624d40b188470432240c09f893b0f7e0f0c0d48442827f125410c890302c6211420d800509d6002400589330bd6001c269859d05d629441408563059e23ac47e805f062a0efc0f4813e8433058c42384950012002c49980050bd624d420d8007013a0af449d88eb0f7e06a41e0844282c7106c00284eb092a002c49985eb000e058c481859f010e08a43248a7e82c7106c00284eb092a002400589330bd624d4003816311d6022414081bb0b3a158c49d88fd06320862114c495000a17ac49a841b000e062c04e82bd11fa24ec26388ea801700142f5841b092a1f0c00589a1126a002400c8055115622a45d38a571426088c48c8229125a027449d858b03520afc4db893f0ee62482114c65909ae09b202ac0090b6a12544d080050bd6106c283838b045224ea00cc41b092a07bc0ed88fd001b2a8c485400b8f86172424786d3092a106c00385eb126a002448184d30b720a542da85470b1a24642e988ab11522d2c52b8a1302c623ac00680550032002c3a7892d026624ec2758a511312296c2b7400d801212542f58935000e003420d839d07860ea449d892114ca1dcc49f890905e20c3c2a7823712290c8e3358c7686430f8c02c431b876201d42ca854109ae16d409e82a5103a) (q (ReplayFast.packedGroup 6 0x46c007893280270014265841a801b1254004800b127200142f5800709a624d411d841b001a240c009893b002a23f4259819711d624cc03983c50cbe006c265892c8037164c24a80050bd624d420d80f906362e9c490882301b60634483890b041603740a64015892a004c49d800d120600240058939000a17ac49a823b083601b400a88eb04e219ac19e83db016a0a7448a815d0112029448c892d05ee034432e8545068a03e200ac495001a240c03680131276164c004800b127200142f58935083608b41e2865f002a241c15080b30036109c41385ff125a0bf4546875109d619a448c872511e9005624a80050bd624d4009893b0cbe003448183c50b2600240058939047610b400a892d003a083c1d0401d800a125400589390cd2106c27585eb126a004c49d865f045a00344818009000e134c49985a9026204d428787a705e20bf40268049127e1e1c48c4015892a00142f58935045a01b407680f902362e9c0cf8823038e07d40b381391215004e24a800d120600240058939000a17ac49a823b000e0f7c3f380131266015c1ca88fd125a0054475822d0cc2006c483842d0186083c19b8430803701b408e80a300b5005624a8009001624e40098933072a24b426b800d120608ec00283df00ae23f403689a9046a17ac49a8b8112ca20543f3841b067a05dc08680c31232245407a89068027125411d800b1272004c49e80050fea24fc0068903001217ac00384d3126a106c2e487a100a623ac00a8661125a13ac15788fd046a098445588a913362b8400d4015892a003448180050476002c49c80130b92014c47580730fea24fc49e87a107be00242f5800709a6106c00a8907085a007402a892d09d60abc47e823504c1015624a80050bd624d42a0825f04c2071c1b888fc80a71f9c1ef80050bd6106c31884b3067a0434044856b0d56321a00ec009000a17ac00384d3092a24d420d88ab1152266c5d38ae101f224b427582af11fa006c47580890c61006e0368495000a27ec20d894712321b1419589af047e242c49083ad0319005624a800b127200143fa893f0476004c49e87a1001a240c2c685c9001217043f383df0bd6001c26989350836061c0f0811d0b62173c00d88ab115224545d38ae1021a234c07c88eb125a130c27583ad055e24843c0821a801b1254004800b127200142f589350476106c37780a7083223ac4998907045a003449d87f5013a24fc49684c90cc2135c03b854109f22e9c40088ab003a1e8449e80138e2e26d2006c4950012106c05389330b6a08ec20c8907000a17ac00589390dde23ac49a865f0b16004c47e822f001a24f438585b10f66173c4548a130e961c9439485af127d004e24a841b014e24cc2c580050bd624d400589390dde23ac32f80090b6a08ec20c8907068601bc2a480a303ca03c440a881b142626940be85cd0ba624fc2d8879b0d86234449e8791124226d439283af0df1002e11d80050bd612540058013001224d4494896d0a86135c26489a909ea2e9c45580151276014c47e805512661ef413982610181015600984f30da6014c2b68495001624a44d48009000a17ac49a84c912da150c26b84f512ca23245d388dd002a24ec161893f0836029c3eb81d880a7015424a8013001624a44d48009000a17ac49a84c912da150c26b84f512ca23245d388dd002a24ec161893f04760174481807500fa245419a8227120e014c08e807b12420f1c23884b880fb25944648495135200242a180050bd624d420d8185028623ac48c827101be22ea02ac495002a24ec00980050bd624d4264800b125226a44b680090a86135c27a887d047610ac2178915062224f200ac013092a00142f589350992002c49489a912da00242a184d709ea2594464887d06c208ec20d83df00aa0054200842d0856107c4838915055208cc3488143015e0ae448c82f1061609dc06f82e911d618cc179401580aa125400a8921001624a411d83df002600142f58935099226a44b680090a86135c27a8ba7104601744818075027a01f4483820b044e067c0d0891502360284164407d892a04740c7816512660eb43f484e711d501760098495000a17ac49a84c9001624a44d4896d0012150c26b84f5174e22ac11d841b014e10644998907001a04b202ac495002a248400980050bd624d4264800b125226a44b680090a86135c27a8965102a08ec20d88fd00e20b1448a805505ae10641a188eb120e028c03e4055892a23f403884f30da615b400285eb126a13244d4896d0012150c26b84f512ca20545d38823120604f402a83d702ce24641d681a680ab12540e381eb12661fa42f240538026125400285eb126a13240058929135225b4004854309ae13d45d388ab038e085c0968932802b002c24a892904760f7c00980050bd624d426489a912da00242a184d709ea21ec4f38965083602fc13c81050f021cec492893f1216170435a845b05de031406780d911fa2464194889308da04cc17282a90856089c25c8907038e2f2a009c081092a001405588eb0cb6002c2f5841b125224b4275801305e20c5c17f830b11fa246448a808304ee037c02e82270f0e04cc483893f002a14fc2b18933001a1eac0298903013a06ac02a893b124222a42c5816c80a701cc2c6818f12d6187200ac41b0106001427585eb000e134c28681170a4e) (ReplayFast.packedGroup 6 0xc00280af001214544e78933039e170c16a80d509ca26843db865b02b622ac4528a57063a001c00786ad127e156c48c420588e21cf43c94121939e04820c2c6c50c5105ce00187e7021e039c195800302e606143c584be8407000400280cd011d048600185e700a2199c1ca819702da13bc08780e70d8a06140908152840304dc65541ff87a631ea0fec00507d6024c2d187670c820094287856f005e14a20fdc0230c7e0ada0fcc4db0a86050c5008076803f00144fe833d0d861f542d787950c860ab42358475004608e446082ab095a007c16341a1815e0012000c0010009000e0018004818f050406389c9034107de15283b1103a28ba0fac257163107ce2c589ba802b152c00a41f190e220220f5c3050d7227520f2c0d704b5078612b844d074e2dba0eec453052507662da8100836f05040db41cb82e612fa0e4c7bf12a5070e35c82ee8383170435a86570b261ca406c874a837f170435a82ee837b1ca45ca85f3137906ee54c85f6836f113c0d7cb17035d06d61f680a483570974224800c834f1cbc0a289c4834b1e6c0e441a383d618720d0c1cb17410176335826b064e265414c805d0e09066603284df0276164431b8076831f16340f686e0821b113453340a7834a043200ec01d014d06360e180a6830f35b4053418594c2029a0beca35014d033606680a682d705ac0534177836e029a0b9c473014d05be0f980a6829f06940a7416d8406029a0b2c489014d057e0de80a682bb07040534159837e029a074c1a501d103960d280e482ab122c053414d890a029a0a5c1ff014d05260d28154827f0c1c3c7413d812a29f414c411f83be103c08f413983ee029a07ac975142603d44bf413788ee029a09ac7290b8a2832098c149014d04b6224825d14c5049e42d80a681871964032838b12ce0992046c08d018504761d98b88814b27f4052411b812a0fa429241158e2e10bc3ee877a821f124c053408f8006023c1a08565021e0de408c410f8aca0d0433480b902de00aa086c0930cd2000c1f585a313ea339c0aa864102fe00bc2874107825602f43b6409b812a168c10f85130c8a00c404d4103867e147a024c5ef13f6012207cc1f5014d03d6300875481db08345e340e184ae0e9c2fb40df87ca28c206ec377107a17da06dc7290b1616d427285470d6a036415f88cf071e00fc1a340d989ca237446f831d007e0e3a068c73d1475033e10080a68193018c17e80c91631030e1988b1281831cf4243839e817f07f405340bb83f2029a05ac4e501aa170c023835305ba093c3928ac881672fdc05340b183f6029a057c0010012145449a40ad821e00a42824005800a18b2055c0e1014f002428a890a814b0c9c28e40a383de0c643e186f4813b136c5c04099861e0a1a044c58f0a8611ec3a9408784a601ac02d8a2a810b001c462408394be2e02040c0d50282170c476407f8b8a1ea4394859307860064519874e80fb137c2c48a5f09be01945c0405b80d6016a03dc06904bd01de0348b8080eb1704524407381ae1ae416e88c50dbd01c6129810280df1c3c123406d8bf612ea02ec239155100ae015801f0a19016e1298376807b266c06582490d6a00f418e40598ac22e4202bc87b170101562b283390cfe1c02029c7cf0f2101362e3801880931c041028704803b07cc5e3401b8cd622b200cc1d3002f114c0d9401586322422009c0990ce2145a008c0cb00ca03da007c547125d00361fc89788017035c53640078d6a0cca002c00b0476125400285eb0836001c49a84d3127200240068929001e240c00888fd036a01fc00988eb125a01dc00a89910ace084c49d836b08fa0bec48c4015892a24a400480050bd624d449981230032097a008c495001e240c00689290012002c49c80050bd6001c269823b0836004447582710cd60214058815f05e20c9c48a8919014a034400a892d09d611644c482811266048c29f85870b6a07bc5618c80802b00240688495000a17ac49a84d700e215140798811102a25945c0858f0ae224ec16e87f50d8224fa008c0eb092a003c481800d125200240058939000a17ac49a823b000e0c4c0378011125a132426b85450cc208944b2881508fe241c0938173038e07c44be80cf1215004624a8929062600142f58935045a002400384d3083613ac22c809d1266048c49d858b04ce197c276400f892a00344948009001624e400285eb126a003c47e81e900da005447583bf0332005c189892d12760e5449981230021005624a800f11fa01b4006892903d200240058939000a17ac49a823b0836006c49684c909ae16442a2801509ee19744b2893b102a043424189148037001424a800b127219ac20d8271001a24a400788fd03d200242f5800709a608ec2758989011214fc2b0815f1266048c48a830d015900560028495001624e4335800f11fa01b4006892903d200242f589350476106c2c880f9174e259441188150906245405a839d0792255409e8920801f055c24a800d125200240058939000a17ac00384d3126a08ec20d8013125a13242c8800f00ea23ac1908059127616ac1e4865d12420c6c17389330f36159c2ef400f892a00142f5800709a6002c49c8013125a164400484d7126a132400689290476106c1168073077e198407c8579134e241c4228291060e0bec48a8919086e02ec06f81a3022a)))) (q (q (ReplayFast.packedGroup 6 0x95c16f40578006001405782d509ca16d43d381bc808f050c01ac035118900b60018005015e0b5403584e50a8600b402b40458e7a0e6201ac0d70d720b72010c58f0e520082016c0030a860b5427280d700b61ae42be82dc8027000c00286b50b8202bc16a84e50a860b7446281bf1426163c161400f8cb607d2003c003000a00b400780af0012145416a84e50bce0144481813b00f224cc2da858d002624b42d38069004200d449f87331242001c49c86670fce07fa003c003000a02bc0048515006a24fc16a84e5005a003c481807912661634009892d00ee20044b28ba710f601a42778007012206fa01ac003000a02bc004851505aa1394016800f120601e4499858d002624b403b8801174e21ec03484ef0bce01443fa80a7000e24e2009c0030002001405780090a2a01e449985b505aa003c481813b005a13942f3805114a200d401b803b00ce018447588fd07d21fbc19d8013049624640478c7f1242247449c86430c7e0e8c35c804505de24fc53a812e806b001400180af0012145403c89330b6a003c481802d05aa13942f380510102029c49f8091008e00d40a98083015205cc049893911561ad418e40a98006001405780090a2a0b542f380510026033447582531231024e00280af001214542f38051014e24fc007890300f224cc2c6802d11fa05cc0d189388107000c2c680090b6a145416a813b09ca071c07c814b02ee241c47e808305de0b8c18e8ae1103622ac0b0819101e1020e00280af001214542f380510d5a1ad4360893901262462023c003000a003c0408091015e002428a85e700a2029c49f890300f224cc2c685b505aa04ec01684e5008e0b6c4f282e3037e1c9439986ad0d8224e404189211232080c0b9817701270cac09340918006002428a82d5018a032c087814b11f9020e0018005001e02bc0048515120601e4499858d0b6a0b5409d802d09ca179c028804713ca0b8c39986c1124224641e988308103000c00780090a2a240c03c89330b1a16d416a813b005a139406a814f03aa00d402383ff13ca02044d288350e4a1ab42e981b3008a1e0c49f4035800a02bc2f38a5100121454028824f010623ac1f480950536024411e80351241020e0018005049e02bc004851505aa179c028825704a624846b7891880f3000c00280af0012145416a800f120604ec01684e50bce01443f48083125a294403c83950b3a07fc2b189390bc6248447e81c702da032c03085c303d6246408d88eb0cb60c5c1d681f481070014001800f015e002428a8903005a0b5427285e700a213cc4d4806900ee13bc43d8ba712ca20044f38823102a01f40418939000e029c087893f018a06fa003c003000a02bc004851505aa003c481813b005a13942f3805101aa02d400386350c66011449f40838006001405780090a2a0b54272802d1352003c481807710022e9c43d84f309de01a409d85e700a2199c05a812080fb000c004851505aa04ec0e3816d041e085c0b080d50b8606b448388fd031203c2016c0090a2a14fc01685410a8a23f449987e9087500b60008005005a14fc05780090a2a179c028892d11fa294403c89330a8e24e40c2808e80f31674666402d801214542a58235127100860028083015d003e00180050002003c05883eb015e002428a82d50bce01444e7816b126624840a280a7127e1ccc05480ad012600b4010802f025201f44968a510a1e190403c407d8006001405780090b6a179c28a82d509ca01442c4807d150223f443d8505170201ac47540ad8006001400780af0bce002428a89cf126602a40b5892100a2029c49f873305aa05142da84e50b0e168c5408353125a21ec5c0807d006e23f418e80cd124d02a600280af0bce002428a80510a8e15242a0893911fa080c49640938006001405780090b6a145416a8529030623f4049807d1259029e3e882008123000c00280af0bce002428a82d500a2095c12e88eb0ae62462007c00500121454048893d001e241c09282070e7d003e0018005015e002428a85e700a2003c47588bf122a024449e8115123a08c43ee83eb14ca1fbc48c80e9015a23f417b89cf1266152416a80d501520d940328691125a029c49c40918006001405780090a2a179c028800f11d622fc48a83eb14ca1fbc48c80e9015a23f417b89cf1266152416a80d50d360244110823d005a24741b2890700520ef2048c003000a02bc00485150bce014400788eb117e24541f58a650fde246407480ad11fa0bdc4e789330a92024416a80d506d2295412289391242093c3db86b908ba0032056c00501220cec10880ac8153000c0e782d50282170c06a84e50a9202a417b80c713aa0b64593400f8006001405780090a2a273c49982d5001e241c20c810b024a081c48e88fd033a067c1158063014202f42008435028e245449e88130d360c2436d400f8006002428a89cf12660b540a080d5039e003c49e87dd02b624e44d081fd125a01ac08241fd800a273c05785e700a229440fe41058006001405780090a2a0b54272858904be2e043d5887b127e0ddc08282571241056e0028003015e002428a89cf12660b540a084e50bce014433380a7125a13bc03585890a822e0443d8ba7100202d2007c003000a02bc0048515139e24cc0e782d50bce014400789390fea1f9c49f80a70f4224b4035825e801f) (q (ReplayFast.packedGroup 6 0x1ab449f8c8d045224ea04ec007034201f40048515018e032c09189331252152427285b503de02744968d2b01ce00e4030890301d2174c53c88ab0e4a0c7435680ed127e1ca4360893b036a2462076c0071252068403e87f50f3224ec21f81f3154a059449040e9800e16d428a892900fa162c2ba893b0fea0fb449f80a5143a2462073c007034227f428a892903de02744968d2b004e032c07386f51382240a013c007125201f4180830d12322454039802681cf001c28a892903de16d42728549019627f403e80e712761fd41f6893f014a2464180829e81cf001c2da84e50a2a24a406581a100fa07cc539892105e209bc1ea80d8813b019412f409b80ca0272002c09b0009039609e800481b7041c00240d998fe0012046c08d0009017607680048007000c0744001800a000402e401d803a0012015c02b0009016602c800481a3095400240cd87760012019c0330009032641d8004818f000c16a40bd91fe0012012c025000902e61288004816f1bcc00240b182160012057c00312d102b6644800481532dfc00240a780021aaa04ac0bd0009024e092800481230004354408b81160012047c0b70009020e00184ee81030004391407d800217b2014c029000901ce11c800480b704ac002405182520012022c23d000900fe05c8004806b000c07340318002133a017c02f000900b601880048047000c47c40218006052200fc00302a5001e0048515000e24ec01f802d003e24e401080350046011449f40358012145401a89330042001c49d85870b26178c10a8902808b000c00286b50e52170405782d509ca0d3406c88c9058500d60018005004202bc0048515003e24e4016800712760b542c587bd01b6008c49f40218006001405780070012145449d801f1272195c016803f05aa13942f380510f36008449f87d70f9624cc49e85b50d1a011401a87250e5e1e642388920808b000c002858b015e0b5454080448043000c002879b015e001c00485151276007c49c8657005a008416a84e50b821ad406d89330fc624f4385868d03821b7c48188cf03160d1c06588fc803f000c002802d004200fc00380af0012145449d82d509ca179c0288669003e1e6c3f587d50fc224cc49f893d0b6a162c39480571502314c45288d5038e172c5c685b10cbe241c4758357012a0cf43fc8194803f001400380af0012145449d85e700a2007c394872f127e0814490401f8006001405780090a2a0b5401080730aca23f4065800712761584499858b0b6a00b401f84e50bce01441a682ef0d5a01f449f801f040a1e443ca88eb12420634031805a80fb000c004851505aa0084039856511fa032c2b089330b6a139401680071276162c01f834d05de2a0445287a700ae220436080ef073a071c48c832b039501ce0018005007e001c05780090a2a24ec16a84e50bce0144039893f0b821ca403c834d138a232446a807d12661e9c02b80ff073a1d2c32f81fb11d501f600180070012145449d8073127e1ca401f82d509ca170403c89c5103a0d344198815005a00840cb862f009e23f4481806100f901e62c3858b09d101ce0018005015e179c02880210cd200fc00380090a2a24ec16a84e50d86007c10287950e0a23ac4908475068206c412b83af1232032447e402d80060014010803f000e02bc004851512760b542f380510a7e14c4299802d127e01cc49c86690d861f5400f80d10f221e5438288eb12421c9421f847505e2095c1d78853123101ce0048515005a24fc29f85470a9624cc47e87d7087500b60018005015e0024297803f000e145449d82d509ca1ca401689390cae1e944d089030b260d344e288c911aa2222016c0030002001400380af0012145449d8729004200fc16a85e700a200b4499858b0f4e015c5408549073a231446a88fd01fe023c12c874b0cbe23aa016c0050006001c05780090a2a24ec39485330a7e008401f82d509ca179c02887eb032e18bc02785df11fa071c0b689030b0e018409a80e505be10fc231824f12320cac1764021807e001c0048515127624b4016893f002624e401085410a8a24cc0cb88fc807f000c004851505aa050409d814513b2240a010c003000a02bc0048515000e24ec496802d127e004c49c87290b8226a416a84e50bce0144010835300be00dc034806b063a240c47586c107ce029448c40138006170416a84e50a86004c01f8037004100b60018005000e02bc0048515127624b44a189a905aa13942f38051005a23ac00f89390a86008c3cd87d70f9624cc49e85b50d1a00d4039891908ea1dcc3cc89210e4a069c022c8d5171900d628a86ad0d921b7c01a89188047000c0028007015e002428a893b05aa13942f38051040a24840a2872f00461ab4364863b12321e4c06b81370b86307a011c003000a001c05780090a2a24ec2f38051040a248439782d5028a13943c88795031a11d406a85c312320d340e1401f800a000400380af0bce014436187d5003e1e443ca864300460f6c25687210ef500b60018005015e002428a892d1352001c49d82d50bce0144035802d12721b0c3ea80d10f221e54490805b031900b60018005015e002428a82d5125a01ac13f80071276250c4d484ef09ca179c02886d30a8600b43438b8112322e9c23a86c9008a23743ca81a51241006e362801a80b7000c16a84e50e5e) (ReplayFast.packedGroup 6 0x241c49680ad0b3a016c49d891d07861c3c0084025800e00940e380090a2a031c272800d1232035c49481a1000a23f400e833f1272076449985e50f36062c1fa89a1006224b449d8223016e1964464891d142601ba012c0070012145400288fd003a0cfc49c800d1232071c0688915125203ec047890703be240c04280471259007600380090a2a003448c81c7000a23f45bb8929018e068403e81190052023c015809f120e24b41ce81df03ce240c49983ed07aa17942f0893b12421e6c2c3865d028a04b2006c007038e0014004851511fa2ddc494832501520464055808f039a241a000c0050012145447e832516ee031c0d0807d13fa1b1400080a5132a201c1918933073a00a40398113014e012405587c71276050449f858b00ad000e00380050012145447e8b771252031c03e82d300ca000c006892d0076240c09d8091067e2704019801d120e02640918025008a01cc48e8915076a0bd408f4025800a002428a88fd067e01f43388b770fee039404f80250c7e16a43af8322805701f433880050012145447e8b770055026600280090a2a23f4067848101a2029a048c0070012145401d8903001a24b416980650006031c06b84e51252001447e81a112720c0c0ec8933019e17942f080d10f36167448a809112761a441e18657050e117c384870b08021dfc49e403b800e002428a800d125a031c06b84e51252001447e81a101360262006c00705a601940018009018e035c28a84e51252001447e81a1013a24e435c86590a860c0c0ec8933019e17942f080d10f36161c48a81e5035607e401d892112060034098843f02b1027600382d300ca000c00480c701ae145400288fd034227f419f809b1206027401480cd019e24cc091807a813b031c03480090a2a164409d84e5000a23f45bb807d0532027c127839d06ee20742ed409b800e0014004851511fa0cfc0d089fd05a601940018b77125201f405d80af01a2028401489150532027c31f839d07c20fbc191891d0d161e6c118815080cb001c16980050012145447e8b77125201f405c891505ea01944818085125a011c49c833f015e045c01482130176027c4998123073a16242a0832e808f001c00480c701ae1454272892903422684023865903b2050c2b8857b0b82170c49988c9127e05f434c8a13026224ec48b8920810b001c00480c701ae14542728929000a23f40d080850133062c49c81d91265019600380090a2a24a400288fd0172245417a80c701ae13945bb81a100fa055c09d8099103a2314436809b125a19c4032844f05f220d4526808512721ae40ec881905c224cc49d825d0b3a2484289802d14a9021603e8671000a002428a88fd16ee021204dc007000a002428a88fd16ee24a406381a100fa16440a185db12720e741d489fd067e0a7413789208133001c0048515018e04ec0ab800511fa02e448a80d709ca2ddc49481a113ce0be4032892d0b2201a40fc83771272093c4fe833f022600a414c4065800e002406380d70a2a139400288fd16ee24a40d0807d0ce20194067893303b224e4042c33f020600ae01580290fed019600280090a2a23f45bb815f02ba044400f839100520e1414d406180d2136c2cd87bf04fa01dc50080fe80b31e6c0d5405394ca0fb414e404f904601a4192826b02762ddc14e80b5073a02cc0e385da804f1034011c5470f860c3c42440118cae0262002c00700fa002428a89290046032c002893913fa0274029890317ce009c00885870aee15c4027892d0a8a01942c7893b0fca1fd4685893f038e09a405f404f800e2f9c4fe892900fa11e42b08059038e02fc0278511005a1e6c3228597073a0f544f189208023001c28a802309ca032c4948011125a167c23c83950ac2177c0e380bf12761f4c0a0893f08a604d2008c0070a2a008c065892903421514032809b12ca205400880f3038e078c050890701260672029c0070342002428a8005127227f401184e5019624a409d806103d200f4029892d0a8a026c0cc887b12ca0e741bb8815049e004417880d880a7001c0048515000a24e401e892903d2008c030813b013a27f427280cb00fa34ac1ca802712760f0c5cc8823103a266c07b852f138a1c94394893f0fa6115a01ec9c10b2224b2002c0070012145401184e5019624a40d0807d0a960c6400a893f000a240c03081e9007a24cc04285930ae224ec4ea87370d5a014a042c007001214544948023019600144818061007a24cc2a581e9063203dc40a8a1312ca2b8409d81a109ca005449f807d13e601dc0e2839d125a24ec2ce84ae807b16340514005800e002428a81a11252008c06584e5002a24fc36980eb00fa00f42b78933024607bc2da81010186246449687730ce2001449081f3127500f600380090a2a068449480230196139400a893f0632152c075803d017e00d4490808512321ae40d5879b0f7e342c49d4085800e145449481a100fa1b240aa87990f2a1cdc3cd87c9127624f432b83ab0e160a2200ac54b002a1ad42e08a08806b04c40af8159029a00d201ec0070012152c28a802309ca032c49481a100fa170c01e892101ce24ec32b87bf113224643b9893f010a0052073c3d517ce01f453285a10e7629543b3851b008a1f6c040403d800e145449481d70b860c642a5802309ca032c03e8c0d106a279c18e803d10da))) (q (ReplayFast.packedGroup 6 0x247449080b10e76241c0158033127a00dc01887090bfe1d9427a82ba806f002406381a1092a01f400688fd0116139434585fb0d3613d448a892d007e0ce402a85650d8a02ba019c9fb0fb231a2015c07d0002068424a800d11fa008c1df89030162241c014893b074e248439d839d13f6066c2f885f3125a00c42d182d1127900760048007034201f424a8001018e172409185b5004e174c4548ae1005224ec3fa893f13f6003447e80230056240c04580b1120e00740cd85f10be624b42b285a30a2218f4018893d0fb2339c382892105e2095c0a2873314ed00c60038495004e172409180310045007603e8007001212540d080c70002003447e85c9024616d401385d311522b8401589030162241c04588ab169600a449d87f5127e008c00e8915007e0ce401b825f006624b43008565135a2f6c08c82b5017500de03e8001018e125400688fd067200fc014893b0fea24fc011803900d600dc15a892d017615940644033800e031c0008009034201f424a8023003a2454014893b13f6009c2e48123001a23f4071825f123224b4362856503a2015449e868b006316c420b869e80570004063802300ce063a014c007092a00040d08009004e172409185b50046197c1e0858b0ba622ac5ce88a8804f001c24a85c9001a23f401181e70b7202c4483402580fa1b240aa87988047125400389288017002c03e4021818e000400481a1062a2d2c52b897f0bfa06e200ec001034204fc063401b8002296400440158012068406380010f86196c2da858d03da0acc2e940138012031c00081a109ca0c4c0658063074e095c0a280dc801b031c0d08001000e002424a807d0026018c4948313003a205440d8975134a0384490873b002a192432d819b127224b43fa8395127e048c499826103de0904481800d0b0e0f6467387650fb2020200ac0070002031c03e81a10012125400989290626018c00e881512ea0384490873b12ca204427280cb0036020c496871f1702180c2bb85710516021c16e824f12321ab43b98647127e27ec00a8938803b031c00480070002125449483130196018c07b80f3038e078c0f480a10042241a00dc007018e00040d0807d092a24a4189801300c6038408e8921123a1cec1e6801b126607bc006c00700fa031c0008009092a004c39d83cd003624cc2da812314a224a418984e50196018c07b88111036269413086f51206161c2bb82dd16ba01440c983770d5a05fc1298131123209a4006893e8037031c00381a100121254528892909ca032c1ca859d12721d9c00a87cf127d004e00480070342031c000849500fa004c32f80cb00c624a418983c10036241c0f180f7102a25d407a80e101c61ea40d4401b8342001c0008009018e125400989290626018c0658a7312660f0432f801b003a211453880d301ee04e40f48021833a024c481401d800e00040d080c7092a24a408e878f123a036c48a401b8012001c24a80010342031c009892907820c4c32f80cb00c6028404a80f3122a20544ba878e8027125449d4001800223aa008c08b017604c40bd400d8f221e643ad8487004205fa005c275030d001605f8478800720744f3804c8003001c03e80050012145447e89290002000c481800d1272002c48c826b064a004412c80e50ac60e740228073126616e448e89150b6a16340134011800e002428a800b1232001447e80010006003449c89030a7e031c2728b771252068403e8083003a24b2005c0070012145400288fd0002000c0068939018e240c09d853f09ca2ddc49481a100fa035c0ec89330ac624b42c8806100d207e403b893b122a21ec039800b14aa2482006c0070012145448180c7034215942b3892d1266048c2dc807a8007001c000853f018e002428a84e51252001447e81a100fa02c44838003127215942b38083125a24cc09185b50b12079c2e9825f115622a401c8037063a0d34356872501da006c4a54003800e000429f80c7001214542728929000a23f40d08003127629941f6808d122a0c3c006891901ae1ae40ec893301ce042402c8920801b0fb453280050012145447e807d04d6025a001c0010012145400288fd001a2464001858b0b1e24cc2b1892c801b001c0d086570012145449487bf000214fc06384e500fa035c0e486b90606233c46282dd035620342e08921127e09bc1ea813102ca22ca001c0070342195c004851512521efc000853f018e139400288fd00fa000c49682590ac60f5449989210b6a26fa001c0070342195c004851512521efc06384e5002601f2000c007018e002428a84e5000a23f45bb8929034201f40068003123209ac19280011272004449686590a86008c481805312761efc2c78013802624fc3b989210e5e0eac4db89bf0112237429b806c8047001c0048515001a000c48c80011272004449685430106031c272800511fa2ddc49481a100fa00762c8806100ee24ec43d8ba7100229944038029009d004600380090a2a00340018919000224e400288fd064a01f41358b771252031c3388259005603941ce8113023200b402280730156144c48e89150282170c2c38175081a0c3c0118903126601742ce890712761efc08f400d800e031c004851509ca24a400288fd0342071c0688915001a246406b801d067e24e434881d9126617942f0879b0b0e009448181df03f2) (q (ReplayFast.packedGroup 6 0x161c3e98075127d003e002801d0042005c03e84950002068406380031276001c00881410046019c0e9807f03ee28bc49f892110461dcc5a580711231000e005801d002e031c000800d00fa125400a81a10012001400380110282008c1fa890300ce074c001801b062a150c00780dd125a2484129859d1232177c3b9879b03ba24fa001c00d00fa1254063800500120074011800707ea240c0e9801102820e543fa803d125a24fc00185da8023000424a800d00460efc1e0890307ea24ea003c0c7000e0024005800100fa125400e8005002a00840a080231266048c2a0854703b624b400d895b0022240c058890700320e741d983c1074e247449d89210fea1cec49f803308a624f40d985b11072269447986190b9d0066063800b0002068400b8009092a0074010800500fa0044481854700361504496802303b6050400c893b0cbe162c22189bd00ea20e4392893f03661b0c14b4019818e01f40068021003a001424a86690282008c3fa85a3127e144c229802d005e1bb4200840f082e247406f893c8023002c06381a10002002400e8021000a125403e8547003605040118067077e00f4025881d104e279c0b4801904f5001600e80170342031c000849500fa00440e38023004a006c00288fd019e02ec49989030b1a019c1df813b0dc2208c5a583ff00e2095c48c8921065a02ac3628126800b002c0d0800d002e00240638001092a01f401380250036008c00881c700c615242a28313046a004c499892d1276248400287df0cbe0f044818079027614ac03a825302c5009e004800b092a031c00081a1004a006c0118011127a009c00f8549062608d4499893b0272197c1e087b5120e03d40f84027800e12540008021018e008c00881c7019e02ec0b789330246240c483858d00ce0efc6028be2804b002400584950022151c2a5801f019e24ca00fc49511f9006e24a89388023008c063801d034200540008495002204cc0218039027605144818025124200d400d808b087e246417d81bb073a0ecc0bc8051123900460638001001a002c24a80090042005c0d080111232006c4818067003e0efc49f8027124205340ae80ab11fa15242a2854b126624b449c85e5138208d43cd81bd1275009e00080c7003a005c12b8733089a05c200fc07d0ee6055400f81588037002c24a89a11272006c47e80350026248200dc00d0156006a008c0c7092a000417d802700be01ac0318067125a240c47e801112760f040144011800e002c03e800d018e000424a818b126602c448381e7134224e433481230b461fd4289893f005e078400889208053001c00080c70012008400b81a1092a009c03188fd00d624b40338903031624cc09181f30b1606f4012892102ca24fa013c015018e068400e80170002094c17d81af01ba10fc22483bf004b12540ac89210262240a010c00b0a5e002200ec00b0a66002200bc00b0a5a002200ac00b0a620022006c53f0017031c24a81a10002003401188fd001624cc00b80151272159c010891905f6094c00e80cf0bc217942c3879b0fa61f9449f893b0cbe0f04394894c803b125400080c70012008448c8253003a005c27280230282009416d81c710660be2010c009018e000424a807d003a005449c8017001624cc272800d11fa008c01081410b8600940e3821312060efc01e8167104620741ff89e704ae006449080c1127d00960638009092a068400085c30282003447e800b1266005449c856709ca008c2f085e50b0e1f4c3f2893f1276197c1e08a488043125400a8939001a23f4196800b1266159c06780ab015100760638009092a003447e800b1266005449c8567018a035c06a8919019e006e19680a8802b002406380010342125400b800b1266003447e801b018a035c29d80d50082246407e80cf002a24540af831f017a007a00dc009018e000424a8023062a005c005893309ca003447e801b1242005448c82530d7206dc067801d073a0efc1e089031276022c2d081310301007624a80c700020684004801b1242005448c86b904a6196c0118315002e139407180dd108a15f41a3401b8012000406381a100460c5400b84e5074e051400740178002031c24a800b1266003447e806b00ce24b40c58902802b0684000807d092a031c004865b001624cc272800d11fa008c3b9893f00361ad42e088c505ba031406a80cf029a0572005c001034201f424a8009018e139401180291276005c49c865b002a240c00e89210e760f6401089190ee624fc00d86b5118a0a3c098800a8043125406381a10012005c49c85b509ca008c06b8100803b001c0d080c7000201f424a80171272196c0118315005224ec01385c902460e9c0a2802103c221cc49f821d09521cdc01284491231005e004800700fa12540638001005224ec01385c9024616d400688fd00461fd44fd893f003a161c01e85890aee15d4481892d011602c42b289070a22190431e80170ba216c449e87d919ce1d9c3828921073a0bc412b8a76802f01f40008495018e0024014893b13f600742c38589125a003447e803d1206022c2b28513005e15d42bb87f5127e009c2da80231152229453a89e7021a248400880d5002d00760638009000e000403e81a1092a00a449d89fb004e172409185b509ca003447e80230ba622ac5d3801d073a0efc1d983a71206) (ReplayFast.packedGroup 2 0x2c00b80c7000201f424a801d004200140d0800900460504001801f00c615242a2854b0626004c0eb8933125a006c49083951276197c1e08b1904a624643b9893f08a61ea40d984431071000e063800503420004005800d002e002424a81410046001c00880031276197c0078903042626842f285e10036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47311 : (runProg 6 (evenMask 217) (s47311,get4 s47311 0) p47311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1750 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1868 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 36 1 [37, 44] (by decide))
  have Z1914 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2092 := (m.upC 40 0 [42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3904 := (m.shareC 4 0 44 1 (by decide))
  have Z3906 := (m.shareC 4 1 44 1 (by decide))
  have Z3932 := (m.shareC 16 0 44 1 (by decide))
  have Z3945 := (m.shareC 44 1 52 0 (by decide))
  have Z4177 := (m.outerC [1, 37, 41] (by decide))
  have Z4186 := (m.outerC [1, 38, 41] (by decide))
  have Z4430 := (m.outerC [2, 37, 41] (by decide))
  have Z4439 := (m.outerC [2, 38, 41] (by decide))
  have Z4661 := (m.outerC [7, 37, 41] (by decide))
  have Z4670 := (m.outerC [7, 38, 41] (by decide))
  have Z4848 := (m.outerC [11, 31, 37] (by decide))
  have Z4871 := (m.outerC [11, 37, 41] (by decide))
  have Z4880 := (m.outerC [11, 38, 41] (by decide))
  have Z5061 := (m.outerC [13, 37, 41] (by decide))
  have Z5070 := (m.outerC [13, 38, 41] (by decide))
  have Z5232 := (m.outerC [14, 37, 41] (by decide))
  have Z5241 := (m.outerC [14, 38, 41] (by decide))
  have Z5324 := (m.outerC [19, 25, 38] (by decide))
  have Z5385 := (m.outerC [19, 37, 41] (by decide))
  have Z5394 := (m.outerC [19, 38, 41] (by decide))
  have Z5521 := (m.outerC [21, 37, 41] (by decide))
  have Z5530 := (m.outerC [21, 38, 41] (by decide))
  have Z5641 := (m.outerC [22, 37, 41] (by decide))
  have Z5650 := (m.outerC [22, 38, 41] (by decide))
  have Z5746 := (m.outerC [25, 37, 41] (by decide))
  have Z5755 := (m.outerC [25, 38, 41] (by decide))
  have Z5837 := (m.outerC [26, 37, 41] (by decide))
  have Z5846 := (m.outerC [26, 38, 41] (by decide))
  have Z5915 := (m.outerC [28, 37, 41] (by decide))
  have Z5924 := (m.outerC [28, 38, 41] (by decide))
  have Z5981 := (m.outerC [31, 37, 41] (by decide))
  have Z5990 := (m.outerC [31, 38, 41] (by decide))
  have Z6036 := (m.outerC [35, 37, 41] (by decide))
  have Z6045 := (m.outerC [35, 38, 41] (by decide))
  have Z6090 := (m.outerC [37, 38, 41] (by decide))
  have Z6100 := (m.outerC [37, 41, 47] (by decide))
  have Z6101 := (m.outerC [37, 41, 49] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6103 := (m.outerC [37, 41, 55] (by decide))
  have Z6104 := (m.outerC [37, 41, 59] (by decide))
  have Z6105 := (m.outerC [37, 41, 61] (by decide))
  have Z6106 := (m.outerC [37, 41, 62] (by decide))
  have Z6136 := (m.outerC [38, 41, 47] (by decide))
  have Z6137 := (m.outerC [38, 41, 49] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6139 := (m.outerC [38, 41, 55] (by decide))
  have Z6140 := (m.outerC [38, 41, 59] (by decide))
  have Z6141 := (m.outerC [38, 41, 61] (by decide))
  have Z6142 := (m.outerC [38, 41, 62] (by decide))
  intro h43 h73 h81 h109 h117 h121
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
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
  have u42 := (R u43 (R u41 Z2085 41) 43)
  have u57 := (R u43 (R u41 Z2092 41) 43)
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u110 := (R u109 (R u105 (R u101 Z2307 101) 105) 109)
  have u111 := (R u109 (R u105 (R u101 Z2313 101) 105) 109)
  have u125 := (R u109 (R u105 (R u101 Z2319 101) 105) 109)
  have u77 := (R u109 (R u105 (R u101 Z2320 101) 105) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u5 := (R u109 Z3904 109)
  have u69 := (R u109 Z3906 109)
  have u17 := (R u109 Z3932 109)
  have u53 := (R u109 Z3945 109)
  have good : Claims4 f s47311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R u1 Z3 1),(R u1 Z3 1)⟩,Z812,Z1519,(R u49 Z2531 49)⟩,⟨⟨Z173,Z3656,Z173,Z173⟩,Z994,Z1613,Z2672⟩,⟨⟨Z387,(R Z4848 u102 102),Z387,Z387⟩,Z1209,Z1868,Z2889⟩,⟨Z616,Z1386,(R u43 (R u41 Z2185 41) 43),Z3214⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1547,(R u49 Z2577 49)⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,Z1042,Z1646,Z2771⟩,⟨⟨Z473,(R (R (R Z5837 u42 42) u102 102) u106 106),Z473,Z473⟩,Z1231,(R u37 Z1930 37),(R (R Z2996 u106 106) u121 121)⟩,⟨(R (R Z721 u77 77) u110 110),Z1415,Z2268,Z3267⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,(R u1 Z100 1),(R u1 Z100 1)⟩,Z925,Z1573,(R u113 Z2615 113)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3792,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1138,Z1677,Z2807⟩,⟨⟨(R u43 Z530 43),(R (R (R Z6136 u42 42) u103 103) u106 106),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1247,Z2035,(R (R Z3048 u107 107) u121 121)⟩,⟨(R (R Z774 u77 77) u111 111),Z1431,(R u43 Z2399 43),Z3283⟩⟩,⟨⟨⟨Z146,Z3570,Z146,Z146⟩,Z955,Z1591,Z2644⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,Z1173,Z1794,Z2862⟩,⟨Z587,Z1335,Z2073,Z3100⟩,⟨Z790,Z1453,(R (R Z2483 u110 110) u111 111),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3345,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,Z1523,(R u113 Z2550 113)⟩,⟨⟨Z177,Z3674,Z177,Z177⟩,Z1011,Z1617,Z2680⟩,⟨⟨Z395,(R (R (R Z5070 u42 42) u103 103) u106 106),Z395,Z395⟩,Z1213,Z1884,Z2946⟩,⟨Z676,Z1396,(R u43 Z2228 43),Z3236⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,Z897,Z1555,(R u49 Z2587 49)⟩,⟨⟨Z261,Z3760,Z261,Z261⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1650,(R (R Z2783 u102 102) u117 117)⟩,⟨⟨Z499,(R (R (R Z5981 u42 42) u102 102) u106 106),Z499,Z499⟩,Z1235,(R u37 Z1934 37),(R u43 Z3005 43)⟩,⟨Z741,Z1419,(R (R Z2272 u106 106) u107 107),Z3271⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R u65 Z115 65),(R u65 Z115 65)⟩,Z929,Z1577,Z2628⟩,⟨⟨Z306,Z3828,Z306,Z306⟩,Z1143,Z1747,Z2831⟩,⟨⟨Z544,(R (R (R Z6140 u42 42) u103 103) u106 106),Z544,Z544⟩,Z1254,Z2039,Z3065⟩,⟨Z778,Z1441,Z2435,Z3293⟩⟩,⟨⟨⟨Z150,Z3578,Z150,Z150⟩,Z968,Z1601,Z2660⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3880,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,Z1197,(R u43 Z1804 43),Z2866⟩,⟨Z591,Z1351,(R (R Z2077 u102 102) u103 103),Z3104⟩,⟨Z794,Z1457,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53) u57 57),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3392,(R u1 Z40 1),(R u1 Z40 1)⟩,Z820,Z1532,(R u113 Z2554 113)⟩,⟨⟨Z181,Z3683,Z181,Z181⟩,Z1015,Z1630,Z2747⟩,⟨⟨Z401,(R (R (R Z5385 u42 42) u102 102) u106 106),Z401,Z401⟩,Z1217,Z1888,Z2964⟩,⟨Z689,Z1403,(R u43 Z2232 43),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R u65 Z71 65),(R u65 Z71 65)⟩,Z901,Z1559,Z2600⟩,⟨⟨Z265,Z3764,Z265,Z265⟩,Z1116,Z1657,Z2793⟩,⟨⟨(R (R Z510 u73 73) u106 106),(R (R (R (R Z6090 u42 42) u102 102) u103 103) u106 106),(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1239,(R u37 Z1980 37),(R u43 Z3016 43)⟩,⟨Z748,Z1423,Z2345,Z3275⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R u65 Z125 65),(R u65 Z125 65)⟩,Z941,Z1581,Z2636⟩,⟨⟨Z310,Z3832,Z310,Z310⟩,Z1147,(R (R (R Z1779 u97 97) u102 102) u106 106),(R (R Z2839 u103 103) u117 117)⟩,⟨(R (R Z561 u73 73) u107 107),(R (R (R Z1305 u73 73) u81 81) u121 121),Z2043,Z3076⟩,⟨Z782,Z1445,Z2459,Z3297⟩⟩,⟨⟨⟨Z154,Z3616,Z154,Z154⟩,Z972,Z1605,Z2664⟩,⟨⟨Z375,Z3885,Z375,Z375⟩,Z1201,(R (R (R Z1836 u97 97) u103 103) u107 107),Z2877⟩,⟨Z601,Z1357,(R u43 (R u41 Z2171 41) 43),Z3195⟩,⟨Z804,Z1469,(R u49 Z2523 49),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3397,(R u1 Z44 1),(R u1 Z44 1)⟩,Z824,Z1536,(R u113 Z2558 113)⟩,⟨⟨Z186,Z3716,Z186,Z186⟩,Z1038,Z1641,Z2751⟩,⟨⟨Z405,(R (R (R Z5641 u42 42) u102 102) u106 106),Z405,Z405⟩,Z1221,(R u37 Z1926 37),Z2987⟩,⟨Z697,Z1411,Z2242,(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R u1 Z90 1),(R u1 Z90 1)⟩,Z921,Z1563,(R u113 Z2605 113)⟩,⟨⟨Z285,Z3784,Z285,Z285⟩,Z1121,Z1672,Z2797⟩,⟨⟨(R u43 Z519 43),(R (R (R Z6103 u42 42) u102 102) u106 106),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1243,(R u37 Z1992 37),Z3032⟩,⟨Z756,Z1427,(R u43 Z2389 43),Z3279⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,(R u65 Z129 65),(R u65 Z129 65)⟩,Z945,Z1586,Z2640⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,Z1166,Z1790,Z2851⟩,⟨Z577,Z1320,Z2047,Z3088⟩,⟨Z786,Z1449,Z2479,Z3301⟩⟩,⟨⟨⟨Z158,Z3620,Z158,Z158⟩,Z982,Z1609,Z2668⟩,⟨⟨Z379,(R (R (R Z4430 u42 42) u102 102) u106 106),Z379,Z379⟩,Z1205,Z1860,Z2884⟩,⟨Z612,Z1382,(R u43 (R u41 Z2181 41) 43),(R Z3206 u125 125)⟩,⟨Z808,(R (R Z1515 u77 77) u125 125),(R u49 Z2527 49),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3340,(R u65 Z19 65),(R u65 Z19 65)⟩,Z813,Z1520,(R u49 Z2532 49)⟩,⟨⟨Z174,Z3658,Z174,Z174⟩,Z1000,Z1614,Z2673⟩,⟨⟨Z388,(R (R (R Z4871 u42 42) u102 102) u106 106),Z388,Z388⟩,Z1210,Z1880,Z2890⟩,⟨Z617,Z1389,(R u43 (R u41 Z2186 41) 43),Z3220⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R u65 Z64 65),(R u65 Z64 65)⟩,Z894,Z1548,(R u49 Z2578 49)⟩,⟨⟨Z258,Z3756,Z258,Z258⟩,Z1044,Z1647,Z2773⟩,⟨⟨Z476,(R (R (R Z5846 u42 42) u103 103) u106 106),Z476,Z476⟩,Z1232,(R u37 Z1931 37),(R (R Z2997 u106 106) u121 121)⟩,⟨(R (R Z722 u77 77) u110 110),Z1416,Z2269,Z3268⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3512,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,Z1574,(R u113 Z2616 113)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3823,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1139,Z1731,Z2818⟩,⟨⟨(R u43 Z531 43),(R (R (R Z6137 u42 42) u103 103) u106 106),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1248,Z2036,(R (R Z3049 u107 107) u121 121)⟩,⟨(R Z775 u111 111),Z1432,(R u43 Z2400 43),Z3284⟩⟩,⟨⟨⟨Z147,Z3572,Z147,Z147⟩,Z956,Z1592,Z2645⟩,⟨⟨Z343,Z3874,Z343,Z343⟩,Z1191,(R u43 Z1801 43),Z2863⟩,⟨Z588,Z1344,Z2074,Z3101⟩,⟨Z791,Z1454,(R (R Z2484 u110 110) u111 111),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3347,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,Z1529,(R u113 Z2551 113)⟩,⟨⟨Z178,Z3675,Z178,Z178⟩,Z1012,Z1618,Z2734⟩,⟨⟨Z398,(R (R (R Z5232 u42 42) u102 102) u106 106),Z398,Z398⟩,Z1214,Z1885,Z2957⟩,⟨Z683,Z1399,(R u43 Z2229 43),Z3237⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,Z898,Z1556,(R u49 Z2588 49)⟩,⟨⟨Z262,Z3761,Z262,Z262⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1651,(R (R Z2785 u102 102) u117 117)⟩,⟨⟨Z502,(R (R (R Z5990 u42 42) u103 103) u106 106),Z502,Z502⟩,Z1236,Z1950,(R u43 Z3007 43)⟩,⟨Z745,Z1420,(R (R Z2273 u106 106) u107 107),Z3272⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3530,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z932 u81 81),Z1578,Z2633⟩,⟨⟨Z307,Z3829,Z307,Z307⟩,Z1144,Z1750,(R (R Z2834 u103 103) u117 117)⟩,⟨⟨Z546,(R (R (R Z6141 u42 42) u103 103) u106 106),Z546,Z546⟩,Z1255,Z2040,Z3073⟩,⟨Z779,Z1442,Z2456,Z3294⟩⟩,⟨⟨⟨Z151,Z3579,Z151,Z151⟩,Z969,Z1602,Z2661⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,Z1198,Z1820,Z2868⟩,⟨Z594,Z1354,(R (R Z2078 u102 102) u103 103),Z3109⟩,⟨Z795,Z1458,(R u113 Z2506 113),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3393,(R u1 Z41 1),(R u1 Z41 1)⟩,Z821,Z1533,(R u113 Z2555 113)⟩,⟨⟨Z182,Z3684,Z182,Z182⟩,Z1019,Z1632,Z2748⟩,⟨⟨Z402,(R (R (R Z5394 u42 42) u103 103) u106 106),Z402,Z402⟩,Z1218,Z1889,(R (R Z2971 u42 42) u57 57)⟩,⟨Z692,Z1407,(R u43 Z2233 43),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨⟨Z87,Z3463,Z87,Z87⟩,Z902,Z1560,(R u113 Z2602 113)⟩,⟨⟨Z266,Z3771,Z266,Z266⟩,Z1117,Z1659,Z2794⟩,⟨⟨Z512,(R (R (R Z6100 u42 42) u102 102) u106 106),Z512,Z512⟩,Z1240,(R u37 Z1981 37),(R u43 Z3018 43)⟩,⟨Z749,Z1424,Z2349,Z3276⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,(R u65 Z126 65),(R u65 Z126 65)⟩,Z942,Z1582,Z2637⟩,⟨⟨Z317,Z3847,Z317,Z317⟩,Z1148,(R (R (R Z1782 u97 97) u102 102) u106 106),Z2840⟩,⟨(R (R Z562 u73 73) u107 107),(R (R (R Z1306 u73 73) u81 81) u121 121),Z2044,Z3077⟩,⟨Z783,Z1446,Z2460,Z3298⟩⟩,⟨⟨⟨Z155,Z3617,Z155,Z155⟩,Z979,Z1606,Z2665⟩,⟨⟨Z376,Z3886,Z376,Z376⟩,Z1202,Z1837,Z2880⟩,⟨Z606,Z1358,(R u43 (R u41 Z2172 41) 43),Z3199⟩,⟨Z805,Z1478,(R u49 Z2524 49),Z3332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3399,(R u1 Z45 1),(R u1 Z45 1)⟩,Z825,Z1538,Z2574⟩,⟨⟨Z187,Z3719,Z187,Z187⟩,Z1039,Z1642,Z2752⟩,⟨⟨Z459,(R (R (R Z5650 u42 42) u103 103) u106 106),Z459,Z459⟩,Z1228,(R u37 Z1927 37),Z2990⟩,⟨Z714,Z1412,Z2243,Z3264⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R u1 Z91 1),(R u1 Z91 1)⟩,Z922,Z1564,(R u113 Z2612 113)⟩,⟨⟨Z287,Z3787,Z287,Z287⟩,Z1127,Z1673,Z2804⟩,⟨⟨(R u43 Z521 43),(R (R (R Z6104 u42 42) u102 102) u106 106),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1244,(R u37 Z1993 37),Z3034⟩,⟨Z767,Z1428,Z2390,Z3280⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R u65 Z130 65),(R u65 Z130 65)⟩,Z946,Z1588,Z2641⟩,⟨⟨(R Z323 u5 5),Z3861,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1169,Z1791,Z2858⟩,⟨Z582,Z1328,Z2048,Z3091⟩,⟨Z787,Z1450,Z2480,Z3302⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,(R Z985 u81 81),Z1610,Z2669⟩,⟨⟨Z382,(R (R (R Z4439 u42 42) u103 103) u106 106),Z382,Z382⟩,Z1206,Z1861,Z2886⟩,⟨Z613,Z1383,(R u43 (R u41 Z2182 41) 43),(R (R Z3207 u110 110) u125 125)⟩,⟨Z809,(R (R Z1516 u77 77) u125 125),(R u49 Z2528 49),Z3336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3341,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z814,Z1521,Z2548⟩,⟨⟨Z175,Z3660,Z175,Z175⟩,Z1006,Z1615,Z2674⟩,⟨⟨Z389,(R (R (R Z4880 u42 42) u103 103) u106 106),Z389,Z389⟩,Z1211,Z1882,Z2891⟩,⟨Z621,Z1392,(R u43 Z2195 43),Z3229⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,Z1552,(R u49 Z2579 49)⟩,⟨⟨Z259,Z3758,Z259,Z259⟩,Z1070,Z1648,Z2775⟩,⟨⟨Z496,(R (R (R Z5915 u42 42) u102 102) u106 106),Z496,Z496⟩,Z1233,(R u37 Z1932 37),Z2999⟩,⟨Z724,Z1417,(R (R Z2270 u106 106) u107 107),Z3269⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3514,(R u1 Z104 1),(R u1 Z104 1)⟩,Z927,Z1575,(R u113 Z2617 113)⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,Z1141,Z1743,Z2820⟩,⟨⟨(R u43 Z532 43),(R (R (R Z6138 u42 42) u103 103) u106 106),(R u43 Z532 43),(R u43 Z532 43)⟩,Z1249,Z2037,(R (R Z3051 u107 107) u121 121)⟩,⟨(R (R Z776 u77 77) u111 111),Z1433,(R u43 Z2401 43),Z3291⟩⟩,⟨⟨⟨Z148,Z3575,Z148,Z148⟩,(R Z962 u17 17),Z1599,Z2647⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3875,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,Z1195,(R u43 Z1802 43),Z2864⟩,⟨Z589,Z1347,Z2075,Z3102⟩,⟨Z792,Z1455,(R (R Z2485 u110 110) u111 111),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3349,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,Z1530,(R u113 Z2552 113)⟩,⟨⟨Z179,Z3679,Z179,Z179⟩,Z1013,Z1621,Z2745⟩,⟨⟨Z399,(R (R (R Z5241 u42 42) u103 103) u106 106),Z399,Z399⟩,Z1215,Z1886,Z2959⟩,⟨Z684,Z1401,(R u43 Z2230 43),Z3244⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,Z1557,(R u49 Z2590 49)⟩,⟨⟨Z263,Z3762,Z263,Z263⟩,Z1095,Z1652,Z2787⟩,⟨⟨(R (R Z507 u73 73) u106 106),(R (R (R Z6036 u42 42) u102 102) u106 106),(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,Z1237,(R u37 Z1978 37),Z3008⟩,⟨Z746,Z1421,Z2343,Z3273⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z934 u81 81),Z1579,Z2634⟩,⟨⟨Z308,Z3830,Z308,Z308⟩,Z1145,Z1773,(R (R Z2836 u103 103) u117 117)⟩,⟨⟨Z555,(R (R (R Z6142 u42 42) u103 103) u106 106),Z555,Z555⟩,Z1281,Z2041,Z3074⟩,⟨Z780,Z1443,Z2457,Z3295⟩⟩,⟨⟨⟨Z152,Z3614,Z152,Z152⟩,Z970,Z1603,Z2662⟩,⟨⟨Z367,Z3883,Z367,Z367⟩,Z1199,(R (R (R Z1831 u97 97) u103 103) u107 107),Z2871⟩,⟨Z595,Z1355,(R (R Z2079 u102 102) u103 103),Z3183⟩,⟨Z796,Z1459,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3394,(R u1 Z42 1),(R u1 Z42 1)⟩,Z822,Z1534,(R u113 Z2556 113)⟩,⟨⟨Z183,Z3686,Z183,Z183⟩,Z1036,Z1634,Z2749⟩,⟨⟨Z403,(R (R (R Z5521 u42 42) u102 102) u106 106),Z403,Z403⟩,Z1219,(R u37 Z1892 37),Z2983⟩,⟨Z693,Z1408,Z2240,(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨Z88,Z3464,Z88,Z88⟩,Z903,Z1561,(R u113 Z2603 113)⟩,⟨⟨Z267,Z3776,Z267,Z267⟩,Z1118,Z1665,Z2795⟩,⟨⟨Z517,(R (R (R Z6101 u42 42) u102 102) u106 106),Z517,Z517⟩,Z1241,(R u37 Z1990 37),(R u43 Z3019 43)⟩,⟨Z750,Z1425,(R u43 Z2387 43),Z3277⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R u65 Z127 65),(R u65 Z127 65)⟩,Z943,Z1583,Z2638⟩,⟨⟨Z318,Z3858,Z318,Z318⟩,Z1155,Z1784,Z2846⟩,⟨(R (R Z564 u73 73) u107 107),Z1316,Z2045,Z3078⟩,⟨Z784,Z1447,Z2461,Z3299⟩⟩,⟨⟨⟨Z156,Z3618,Z156,Z156⟩,Z980,Z1607,Z2666⟩,⟨⟨Z377,(R (R (R Z4177 u42 42) u102 102) u106 106),Z377,Z377⟩,Z1203,Z1858,Z2881⟩,⟨Z610,Z1359,(R u43 (R u41 Z2173 41) 43),Z3202⟩,⟨Z806,Z1480,(R u49 Z2525 49),Z3333⟩⟩⟩,⟨⟨⟨⟨Z61,Z3432,Z61,Z61⟩,Z826,Z1539,Z2575⟩,⟨⟨Z192,Z3721,Z192,Z192⟩,Z1040,Z1643,Z2753⟩,⟨⟨Z470,(R (R (R Z5746 u42 42) u102 102) u106 106),Z470,Z470⟩,Z1229,(R u37 Z1928 37),(R (R Z2993 u106 106) u121 121)⟩,⟨(R (R Z719 u77 77) u110 110),Z1413,Z2266,Z3265⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3508,(R u1 Z92 1),(R u1 Z92 1)⟩,Z923,Z1565,(R u113 Z2613 113)⟩,⟨⟨Z290,Z3789,Z290,Z290⟩,Z1128,Z1674,Z2805⟩,⟨⟨(R u43 Z522 43),(R (R (R Z6105 u42 42) u102 102) u106 106),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1245,Z2002,Z3043⟩,⟨(R (R Z772 u77 77) u111 111),Z1429,Z2391,Z3281⟩⟩,⟨⟨⟨Z139,Z3564,Z139,Z139⟩,Z953,Z1589,Z2642⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,Z1170,(R u43 Z1792 43),Z2860⟩,⟨Z584,Z1329,Z2049,Z3094⟩,⟨Z788,Z1451,Z2481,Z3303⟩⟩,⟨⟨⟨Z160,Z3653,Z160,Z160⟩,(R Z988 u81 81),Z1611,Z2670⟩,⟨⟨Z383,(R (R (R Z4661 u42 42) u102 102) u106 106),Z383,Z383⟩,Z1207,Z1862,Z2887⟩,⟨Z614,Z1384,(R u43 (R u41 Z2183 41) 43),(R (R Z3208 u110 110) u125 125)⟩,⟨Z810,(R (R Z1517 u77 77) u125 125),(R u49 Z2529 49),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3343,Z35,Z35⟩,Z815,Z1522,(R u113 Z2549 113)⟩,⟨⟨Z176,Z3672,Z176,Z176⟩,Z1010,Z1616,Z2679⟩,⟨⟨Z394,(R (R (R Z5061 u42 42) u102 102) u106 106),Z394,Z394⟩,Z1212,Z1883,Z2892⟩,⟨Z671,Z1393,Z2223,Z3235⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R u65 Z66 65),(R u65 Z66 65)⟩,Z896,Z1554,(R u49 Z2586 49)⟩,⟨⟨Z260,Z3759,Z260,Z260⟩,(R (R (R Z1091 u69 69) u81 81) u117 117),Z1649,Z2778⟩,⟨⟨Z497,(R (R (R Z5924 u42 42) u103 103) u106 106),Z497,Z497⟩,Z1234,(R u37 Z1933 37),Z3004⟩,⟨Z729,Z1418,(R (R Z2271 u106 106) u107 107),Z3270⟩⟩,⟨⟨⟨Z113,Z3515,Z113,Z113⟩,Z928,Z1576,Z2626⟩,⟨⟨Z305,Z3827,Z305,Z305⟩,Z1142,Z1744,Z2822⟩,⟨⟨Z543,(R (R (R Z6139 u42 42) u103 103) u106 106),Z543,Z543⟩,Z1251,Z2038,Z3052⟩,⟨Z777,Z1440,Z2402,Z3292⟩⟩,⟨⟨⟨Z149,Z3577,Z149,Z149⟩,Z967,Z1600,Z2659⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3876,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,Z1196,Z1803,Z2865⟩,⟨Z590,Z1350,Z2076,Z3103⟩,⟨Z793,Z1456,(R u49 Z2490 49),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,Z1531,(R u113 Z2553 113)⟩,⟨⟨Z180,Z3680,Z180,Z180⟩,Z1014,Z1625,Z2746⟩,⟨⟨Z400,(R Z5324 u103 103),Z400,Z400⟩,Z1216,Z1887,Z2961⟩,⟨Z686,Z1402,(R u43 Z2231 43),Z3255⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,Z900,Z1558,(R u49 Z2591 49)⟩,⟨⟨Z264,Z3763,Z264,Z264⟩,Z1106,Z1653,Z2792⟩,⟨⟨(R (R Z509 u73 73) u106 106),(R (R (R Z6045 u42 42) u103 103) u106 106),(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1238,(R u37 Z1979 37),(R u43 Z3009 43)⟩,⟨Z747,Z1422,Z2344,Z3274⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3534,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,Z1580,Z2635⟩,⟨⟨Z309,Z3831,Z309,Z309⟩,Z1146,(R (R (R Z1778 u97 97) u102 102) u106 106),(R (R Z2837 u103 103) u117 117)⟩,⟨(R (R Z560 u73 73) u107 107),(R (R (R Z1304 u73 73) u81 81) u121 121),Z2042,Z3075⟩,⟨Z781,Z1444,Z2458,Z3296⟩⟩,⟨⟨⟨Z153,Z3615,Z153,Z153⟩,Z971,Z1604,Z2663⟩,⟨⟨Z374,Z3884,Z374,Z374⟩,Z1200,(R (R (R Z1832 u97 97) u103 103) u107 107),Z2876⟩,⟨Z598,Z1356,(R (R Z2080 u102 102) u103 103),Z3184⟩,⟨Z797,Z1461,Z2522,Z3330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3395,(R u1 Z43 1),(R u1 Z43 1)⟩,Z823,Z1535,(R u113 Z2557 113)⟩,⟨⟨Z184,Z3688,Z184,Z184⟩,Z1037,Z1636,Z2750⟩,⟨⟨Z404,(R (R (R Z5530 u42 42) u103 103) u106 106),Z404,Z404⟩,Z1220,(R u37 Z1925 37),Z2985⟩,⟨Z695,Z1410,Z2241,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R u1 Z89 1),(R u1 Z89 1)⟩,Z920,Z1562,(R u113 Z2604 113)⟩,⟨⟨Z284,Z3778,Z284,Z284⟩,Z1119,Z1670,Z2796⟩,⟨⟨Z518,(R (R (R Z6102 u42 42) u102 102) u106 106),Z518,Z518⟩,Z1242,(R u37 Z1991 37),Z3030⟩,⟨Z755,Z1426,(R u43 Z2388 43),Z3278⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,(R u65 Z128 65),(R u65 Z128 65)⟩,Z944,Z1585,Z2639⟩,⟨⟨Z319,Z3859,Z319,Z319⟩,Z1156,(R u43 Z1789 43),Z2849⟩,⟨Z565,Z1319,Z2046,Z3085⟩,⟨Z785,Z1448,Z2478,Z3300⟩⟩,⟨⟨⟨Z157,Z3619,Z157,Z157⟩,Z981,Z1608,Z2667⟩,⟨⟨Z378,(R (R (R Z4186 u42 42) u103 103) u106 106),Z378,Z378⟩,Z1204,Z1859,Z2882⟩,⟨Z611,Z1360,(R u43 (R u41 Z2174 41) 43),(R (R Z3205 u110 110) u125 125)⟩,⟨Z807,Z1483,(R u49 Z2526 49),Z3334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3433,(R u65 Z62 65),(R u65 Z62 65)⟩,Z827,Z1546,(R u49 Z2576 49)⟩,⟨⟨Z193,Z3722,Z193,Z193⟩,Z1041,Z1644,Z2754⟩,⟨⟨Z471,(R (R (R Z5755 u42 42) u103 103) u106 106),Z471,Z471⟩,Z1230,(R u37 Z1929 37),(R (R Z2995 u106 106) u121 121)⟩,⟨(R (R Z720 u77 77) u110 110),Z1414,Z2267,Z3266⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3509,(R u1 Z99 1),(R u1 Z99 1)⟩,Z924,Z1572,(R u113 Z2614 113)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3791,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1131,Z1676,Z2806⟩,⟨⟨Z529,(R (R (R Z6106 u42 42) u102 102) u106 106),Z529,Z529⟩,Z1246,Z2030,(R (R Z3046 u107 107) u121 121)⟩,⟨(R (R Z773 u77 77) u111 111),Z1430,Z2392,Z3282⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,Z954,Z1590,Z2643⟩,⟨⟨Z332,Z3863,Z332,Z332⟩,Z1171,(R u43 Z1793 43),Z2861⟩,⟨Z586,Z1333,Z2050,Z3097⟩,⟨Z789,Z1452,(R (R Z2482 u110 110) u111 111),Z3304⟩⟩,⟨⟨⟨Z172,Z3654,Z172,Z172⟩,Z989,Z1612,Z2671⟩,⟨⟨Z384,(R (R (R Z4670 u42 42) u103 103) u106 106),Z384,Z384⟩,Z1208,Z1863,Z2888⟩,⟨Z615,Z1385,(R u43 (R u41 Z2184 41) 43),(R (R Z3209 u110 110) u125 125)⟩,⟨Z811,(R (R Z1518 u77 77) u125 125),(R u49 Z2530 49),Z3338⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47311 ok47311)
