import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s59396 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 12282306727) (lf 92364748423202) (lf 12282306727) (lf 12282306727)) (lf 34638576082975) (lf 136905372803241)) (node (node (lf 43433863553039) (lf 3342691) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 1080969471201902626) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 66528440148023)) (node (node (lf 84628054144109948558278664) (lf 5772001284) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9002857885867424759956) (lf 2007257) (lf 70927023808609)) (node (node (lf 53328528793625) (lf 79170608840720) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594024) (lf 69825364418639) (lf 3244303))) (node (node (node (lf 1630345) (lf 3260743) (lf 1630345) (lf 1630345)) (node (lf 128105521160329) (lf 1080958476085461026) (lf 128105521160329) (lf 128105521160329)) (lf 140200551866551) (lf 1957999)) (node (node (lf 82209907429028706310520840) (lf 3457393) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62125695672337) (lf 136347495546914) (lf 62125695672337) (lf 62125695672337)) (lf 2703438) (lf 113643749955258445145505848)) (node (node (lf 7969822190145161560200) (lf 8264961087021922041886) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7010591510958326464662) (lf 7986667591) (lf 141304359002353)) (node (node (lf 106113677910173) (lf 900803493189926936) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311931) (lf 9445746397716005191888) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 40133852274697) (lf 40133852274697)) (node (lf 90671650296583557193433100) (lf 819754091852234786) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 70922862567457) (lf 70926084186217)) (node (node (lf 7674638247921714299016) (lf 3187075) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318390276241) (lf 138546787418146) (lf 97318390276241) (lf 97318390276241)) (lf 7449731143) (lf 2072701)) (node (node (lf 33537050976269) (lf 139646433263694) (lf 33537050976269) (lf 33537050976269)) (lf 35737953542185) (lf 12691900407449987498008) (lf 141303956250817)) (node (node (lf 123708011454617) (lf 900805692213182492) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 7852564517) (lf 3309863))) (node (node (node (lf 15944059559941) (lf 3244381) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 100062269456418) (lf 1433647) (lf 1433647)) (lf 141300197695649) (lf 9445818463007429755056)) (node (node (lf 1237015) (lf 86868129726468) (lf 1237015) (lf 1237015)) (lf 12483723443) (lf 62128917192721) (lf 115457138711704186097745982)) (node (node (lf 86441664369572064459407374) (lf 131948911804420) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115288719513) (lf 16980386013) (lf 3449251)) (node (node (lf 55528088969221) (lf 86866653364254) (lf 55528088969221) (lf 55528088969221)) (lf 139100905906333) (lf 62129454227529) (lf 3440943)))) (node (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 1433767) (lf 1116985074618007586) (lf 1433767) (lf 1433767)) (lf 69823216607263) (lf 68727060930661)) (node (node (lf 10671497359) (lf 3539301) (lf 10671497359) (lf 10671497359)) (node (lf 62125695688749) (lf 109956397858850) (lf 62125695688749) (lf 62125695688749)) (lf 99135164195684672269221896) (lf 17114800375)) (node (node (lf 84628054252200188107194376) (lf 136347495546884) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1499191) (lf 1810581) (lf 70927023611969)) (node (node (lf 18143888220177) (lf 1116971880478425104) (lf 18143888220177) (lf 18143888220177)) (lf 67624059232283) (lf 140202833862815) (lf 3440913))) (node (node (node (lf 1368215) (lf 3457353) (lf 1368215) (lf 1368215)) (node (lf 8560118005452542083208) (lf 810743593928343586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 69826438094895)) (node (node (lf 114908697059469) (lf 3178869) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446929) (lf 6711590946) (lf 62126769446929) (lf 62126769446929)) (lf 1712269) (lf 9445854497302812360920)) (node (node (lf 102815008792731) (lf 92365688258600) (lf 102815008792731) (lf 102815008792731)) (lf 9076653868811560468630) (lf 1777753) (lf 141304358969569)) (node (node (lf 123705863954585) (lf 83569594875928) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 9445746397715736690848) (lf 3391773))) (node (node (node (lf 9740205152083120300036) (lf 3195219) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 90673421238057828838834188) (lf 98961818288162) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 96718788228421268288241696) (lf 111225898279995991999184944)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1144046255204073506) (lf 132503030833297) (lf 132503030833297)) (lf 7449731087) (lf 70926889492541)) (node (node (lf 85837127663781805736230924) (lf 86863700541444) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 66524279119913) (lf 16711885001) (lf 9482770506746634698944)) (node (node (lf 8265006124671624773776) (lf 85768618131484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 2023657) (lf 3424553))) (node (node (node (lf 9887652997286160605188) (lf 3375457) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 91277957943850287122169894) (lf 1144014369366392866) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9445602264933595545760) (lf 66528306044981)) (node (node (lf 47832447049751) (lf 94564711235588) (lf 47832447049751) (lf 47832447049751)) (lf 64325524299797) (lf 14027399313) (lf 140204578824415)) (node (node (lf 122608365592731) (lf 684626310479413264) (lf 122608365592731) (lf 122608365592731)) (lf 136901614297241) (lf 139103322218653) (lf 3514795)) (node (node (lf 55528894275589) (lf 1080950779503984670) (lf 55528894275589) (lf 55528894275589)) (lf 35738356244527) (lf 57731139051561) (lf 3195187)))) (node (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 810742494416699426) (lf 57728186064937) (lf 57728186064937)) (lf 106115691372719) (lf 1639378441600868452)) (node (node (lf 95668115996815) (lf 3244397) (lf 95668115996815) (lf 95668115996815)) (node (lf 35737416622097) (lf 1080973869248479266) (lf 35737416622097) (lf 35737416622097)) (lf 99135754527527676485861384) (lf 139654621749430)) (node (node (lf 101715631349897) (lf 123152013983748) (lf 101715631349897) (lf 101715631349897)) (lf 65424767508519) (lf 1098999269854576788) (lf 70926889525345)) (node (node (lf 53328528777233) (lf 711652306290196504) (lf 53328528777233) (lf 53328528777233)) (lf 105015911276715) (lf 17047478430) (lf 3178773))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 95662746484770) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751483038) (lf 16175194287)) (node (node (lf 88520417976457) (lf 3252619) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030849709) (lf 139646433148962) (lf 132503030849709) (lf 132503030849709)) (lf 1941725) (lf 9445854497302006923448)) (node (node (lf 1286173) (lf 98962758025268) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 66526426882121) (lf 141304358772929)) (node (node (lf 88521223381137) (lf 1143997876691812376) (lf 88521223381137) (lf 88521223381137)) (lf 68723839311917) (lf 7315726437) (lf 3440927))) (node (node (node (lf 11342651529) (lf 3359063) (lf 11342651529) (lf 11342651529)) (node (lf 103915728511141) (lf 1116991671687872546) (lf 103915728511141) (lf 103915728511141)) (lf 106115691421857) (lf 111225898279994892218925104)) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607889) (lf 62127843434569) (lf 9445872513900345131228)) (node (node (lf 8117414155484147122316) (lf 98959536439300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 66524816023577) (lf 136903761928345) (lf 3227907)) (node (node (lf 352291) (lf 1144000075715067932) (lf 352291) (lf 352291)) (lf 106115557138589) (lf 1958087) (lf 3375405))) (node (node (node (lf 1206988891270258692) (lf 3490145) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015240155279) (lf 102261292744738) (lf 105015240155279) (lf 105015240155279)) (lf 55530236715013) (lf 16980582645)) (node (node (lf 100615985504407) (lf 100060793061380) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025198314593222676) (lf 132506252353737) (lf 9445881518900173848766)) (node (node (lf 8191210140077751713934) (lf 774698303697993744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 101716973658265) (lf 16980353181) (lf 3178761)) (node (node (lf 12081004709) (lf 774711497837576226) (lf 12081004709) (lf 12081004709)) (lf 35738356211743) (lf 66527500509225) (lf 3424565)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3227973) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 89464347826474012186542088) (lf 94563234840610) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117039) (lf 16980517101)) (node (node (lf 44532435656717) (lf 3285391) (lf 44532435656717) (lf 44532435656717)) (node (lf 26941055115281) (lf 5772001314) (lf 26941055115281) (lf 26941055115281)) (lf 8560226109437932765320) (lf 113643749955258445950943320)) (node (node (lf 7969714099905612644488) (lf 139646433263620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104703966975552176150) (lf 5973401623) (lf 70926621089857)) (node (node (lf 53330676293657) (lf 810731499300339736) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 106390194929471084095537184) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 22541666164741) (lf 22541666164741)) (node (lf 1417261) (lf 1080959575597105186) (lf 1417261) (lf 1417261)) (lf 35738356228129) (lf 1974385)) (node (node (lf 114910844559497) (lf 3449251) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783057) (lf 1135030259721961506) (lf 106114751783057) (lf 106114751783057)) (lf 6376005711) (lf 140204713140411)) (node (node (lf 51129505521685) (lf 123152013983822) (lf 51129505521685) (lf 51129505521685)) (lf 66524816023607) (lf 53332287234073) (lf 141304224686305)) (node (node (lf 123705863938193) (lf 783712100156719132) (lf 123705863938193) (lf 123705863938193)) (lf 68723570810909) (lf 7852630117) (lf 3162407))) (node (node (node (lf 110511187435657) (lf 3539287) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486564) (lf 900819985864507426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115557171377) (lf 9445818464107210014896)) (node (node (lf 10537345173) (lf 83569594793988) (lf 10537345173) (lf 10537345173)) (lf 32439284441139) (lf 62127843434513) (lf 9445872510601273245884)) (node (node (lf 86441664234464075638292494) (lf 109955994894340) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 101717107974313) (lf 191323345518685) (lf 3350935)) (node (node (lf 24741763391493) (lf 810734797835223070) (lf 24741763391493) (lf 24741763391493)) (lf 139101174472861) (lf 1630375) (lf 3506477))) (node (node (node (lf 11611119757) (lf 3195235) (lf 11611119757) (lf 11611119757)) (node (lf 8781442908838841073806) (lf 105558351282210) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1630279) (lf 138555110105268)) (node (node (lf 1253401) (lf 105558351282180) (lf 1253401) (lf 1253401)) (lf 134702591025317) (lf 1080987069898621072) (lf 70927023841393)) (node (node (lf 35736342749213) (lf 837748699420704784) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184553) (lf 53332690001951) (lf 3244301)) (node (node (lf 1324087980348203042) (lf 837761893560287266) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 69823350956063) (lf 16175145129) (lf 3359031))))) (node (node (node (node (node (lf 17314365444) (lf 3178809) (lf 17314365444) (lf 17314365444)) (node (lf 1384615) (lf 1008898681950502946) (lf 1384615) (lf 1384615)) (lf 34638307647519) (lf 136904835670185)) (node (node (lf 43433863667727) (lf 3391845) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365801) (lf 1116998268757737506) (lf 26941189365801) (lf 26941189365801)) (lf 48933703852101) (lf 69826975031351)) (node (node (lf 84628054252200188107210772) (lf 123151745400836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9002839869819446395028) (lf 1777813) (lf 70927023808577)) (node (node (lf 35736342749201) (lf 1008885487810920464) (lf 35736342749201) (lf 35736342749201)) (lf 9150418326558640242840) (lf 52232641437727) (lf 3326223))) (node (node (node (lf 1237135) (lf 3375433) (lf 1237135) (lf 1237135)) (node (lf 6789194545579406164104) (lf 1116987273641295906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911243935) (lf 69826572574799)) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 35737416572945) (lf 138546787237922) (lf 35737416572945) (lf 35737416572945)) (lf 1712325) (lf 113643749955257345633878072)) (node (node (lf 1269787) (lf 9371810767442782191646) (lf 1269787) (lf 1269787)) (lf 9076653869361651925158) (lf 5839052823) (lf 141304359002337)) (node (node (lf 123705863954589) (lf 83568118480920) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 8302034753247350751392) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3539279) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307651620) (lf 864790088797028386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 70922862534689) (lf 70926084186161)) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 139646433263650) (lf 132503030833321) (lf 132503030833321)) (lf 5302181903) (lf 70926889558125)) (node (node (lf 51129237020685) (lf 79167119032324) (lf 51129237020685) (lf 51129237020685)) (lf 35737953542169) (lf 15101272265) (lf 141303956119745)) (node (node (lf 123708011454609) (lf 85767141736476) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472891) (lf 6778560549) (lf 3326247))) (node (node (node (lf 24740152582149) (lf 3277149) (lf 24740152582149) (lf 24740152582149)) (node (lf 61026049810447) (lf 1080963973643681826) (lf 61026049810447) (lf 61026049810447)) (lf 141300197630113) (lf 2007157)) (node (node (lf 30238650343447) (lf 92364211552260) (lf 30238650343447) (lf 30238650343447)) (lf 12483739827) (lf 12396716473473078771728) (lf 115457138711701987074490430)) (node (node (lf 105014166282391) (lf 136347495186436) (lf 105014166282391) (lf 105014166282391)) (lf 136902151184567) (lf 15101304989) (lf 3457285)) (node (node (lf 29140078338053) (lf 86867190235166) (lf 29140078338053) (lf 29140078338053)) (lf 9298023808194401697948) (lf 62129454227497) (lf 3457327)))) (node (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1499303) (lf 1134999473395925026) (lf 1499303) (lf 1499303)) (lf 106115691405495) (lf 62129722662957)) (node (node (lf 11745239183) (lf 3178857) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622121) (lf 109956934729762) (lf 35737416622121) (lf 35737416622121)) (lf 99135754491495030974873608) (lf 140204444672183)) (node (node (lf 88520954912905) (lf 138546787237892) (lf 88520954912905) (lf 88520954912905)) (lf 31339772796951) (lf 2007237) (lf 70926889590897)) (node (node (lf 35736342732825) (lf 1134986279256342544) (lf 35736342732825) (lf 35736342732825)) (lf 94902964506261946789871642) (lf 17047486687) (lf 3457297))) (node (node (node (lf 1630359) (lf 3490121) (lf 1630359) (lf 1630359)) (node (lf 8560118009301034123400) (lf 819750793317302306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 1648386740367253550)) (node (node (lf 97317584773263) (lf 3228021) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524526761) (lf 131948912230434) (lf 97318524526761) (lf 97318524526761)) (lf 1810629) (lf 9445854497302812360888)) (node (node (lf 10604478619) (lf 783720898397323308) (lf 10604478619) (lf 10604478619)) (lf 1515577) (lf 53332287348809) (lf 141304358969537)) (node (node (lf 106113677910161) (lf 1080947480969101336) (lf 106113677910161) (lf 106113677910161)) (lf 35738221977629) (lf 9445746396616225063072) (lf 3440925))) (node (node (node (lf 10268844169) (lf 3227987) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307602444) (lf 1008905279020367906) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 96718788228421268288176160) (lf 111225344864161882050265136)) (node (node (lf 15944596496389) (lf 3383707) (lf 15944596496389) (lf 15944596496389)) (node (lf 106114751733905) (lf 1135043453861691426) (lf 106114751733905) (lf 106114751733905)) (lf 100949364644900102929432590) (lf 68727329366109)) (node (node (lf 8117288054694580748428) (lf 92361661366276) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279119897) (lf 14564270233) (lf 9482770504547611443392)) (node (node (lf 8265006124671624741008) (lf 1080949679992356892) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399599773) (lf 1908935) (lf 3457321))) (node (node (node (lf 1206980094371930116) (lf 3408225) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 91277957880799342247591950) (lf 864793387331960866) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 9445602264933595480224) (lf 68727329300533)) (node (node (lf 1252030385236410391) (lf 95664222879748) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 93089501971846011145191444) (lf 16175079633) (lf 140204578693311)) (node (node (lf 7010483411371519295630) (lf 702640708988928016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115288703145) (lf 2072797) (lf 3522821)) (node (node (lf 99517413531813) (lf 1116979577059819550) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 66528037642313) (lf 3227955)))) (node (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 89462576903014139050622984) (lf 819749693805658146) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691372703) (lf 1639371844329701420)) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1117002666804314146) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 2039929)) (node (node (lf 119309428072601) (lf 131948912345092) (lf 119309428072601) (lf 119309428072601)) (lf 93694038668630720082395158) (lf 6376071255) (lf 70926889525313)) (node (node (lf 53330676293661) (lf 756688302966587416) (lf 53330676293661) (lf 53330676293661)) (lf 105015911276699) (lf 1843297) (lf 3227925))) (node (node (node (lf 13745036271621) (lf 3244363) (lf 13745036271621) (lf 13745036271621)) (node (lf 11678351531) (lf 95663283355682) (lf 11678351531) (lf 11678351531)) (lf 1581121) (lf 140203907735727)) (node (node (lf 97316510998665) (lf 3375481) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783081) (lf 123152013983778) (lf 106114751783081) (lf 106114751783081)) (lf 1941645) (lf 9445854496202495295672)) (node (node (lf 33537051025429) (lf 864791189785149494) (lf 33537051025429) (lf 33537051025429)) (lf 66524279136309) (lf 48934106505241) (lf 141304224751857)) (node (node (lf 106113677893785) (lf 711654505313452060) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 7852597349) (lf 3473695))) (node (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 97318390243469) (lf 1135006070465789986) (lf 97318390243469) (lf 97318390243469)) (lf 106115691389089) (lf 141303419347121)) (node (node (lf 1243022086335823893) (lf 3539327) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 7084346957107568115856) (lf 44535523123217) (lf 9445872513900345000124)) (node (node (lf 8117414157133615890572) (lf 100059182284804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 66524279021593) (lf 1117015867454455960) (lf 3260675)) (node (node (lf 417827) (lf 756691601501470750) (lf 417827) (lf 417827)) (lf 139101174472885) (lf 1958055) (lf 3391789))) (node (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458762415) (lf 1080966172666970146) (lf 131404458762415) (lf 131404458762415)) (lf 178127595176005) (lf 139104933028021)) (node (node (lf 12282175639) (lf 100062269456388) (lf 12282175639) (lf 12282175639)) (lf 103915996995749) (lf 123709085524113) (lf 9408965512754617893054)) (node (node (lf 1318945) (lf 783705503086952464) (lf 1318945) (lf 1318945)) (lf 136901614280873) (lf 1826911) (lf 3227913)) (node (node (lf 1368103) (lf 783718697226534946) (lf 1368103) (lf 1368103)) (lf 69823350956087) (lf 13282196226605860028456) (lf 3473717)))) (node (node (node (node (lf 1171593) (lf 3260741) (lf 1171593) (lf 1171593)) (node (lf 89464347826477860678582280) (lf 94563771711522) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117023) (lf 16175177901)) (node (node (lf 44533509529617) (lf 3375473) (lf 44533509529617) (lf 44533509529617)) (node (lf 62125695672361) (lf 123151745400866) (lf 62125695672361) (lf 62125695672361)) (lf 8560262138234951729288) (lf 113643749955258445950943288)) (node (node (lf 7969822190145161576596) (lf 79171548725264) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104730989123407757334) (lf 6376054855) (lf 70926620958785)) (node (node (lf 53330676293649) (lf 819738698689298456) (lf 53330676293649) (lf 53330676293649)) (lf 35738222026805) (lf 106390194929471084095471648) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538393350157) (lf 1116988373152940066) (lf 33538393350157) (lf 33538393350157)) (lf 70922862583857) (lf 70926084202605)) (node (node (lf 114910844690577) (lf 3473785) (lf 114910844690577) (lf 114910844690577)) (node (lf 132504104607919) (lf 1144037459110920226) (lf 132504104607919) (lf 132504104607919)) (lf 7449747535) (lf 17047716091)) (node (node (lf 33537319477261) (lf 131948912345166) (lf 33537319477261) (lf 33537319477261)) (lf 31339772715033) (lf 66526963769369) (lf 141304224686273)) (node (node (lf 123708011454621) (lf 810733698323595292) (lf 123708011454621) (lf 123708011454621)) (lf 68723570745373) (lf 7315693637) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 3178841) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707655931444491223180) (lf 100060793061410) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 141300197728441) (lf 8892402629997261095088)) (node (node (lf 12147957909) (lf 85767141687300) (lf 12147957909) (lf 12147957909)) (lf 1378133375436873762) (lf 62128917192777) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 5234769924) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107974297) (lf 191321466445852) (lf 3391749)) (node (node (lf 55528357437477) (lf 819741997224181790) (lf 55528357437477) (lf 55528357437477)) (lf 103915996946589) (lf 1108016365787725990) (lf 3522861))) (node (node (node (lf 1171471) (lf 3228003) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 105558888153122) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 47834058006599) (lf 2023543)) (node (node (lf 31338296188937) (lf 105559827677188) (lf 31338296188937) (lf 31338296188937)) (lf 134702322458773) (lf 2768982) (lf 70927023841377)) (node (node (lf 53328528793629) (lf 864770297587580944) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184537) (lf 69825498701903) (lf 3260685)) (node (node (lf 11745435815) (lf 864783491727163426) (lf 11745435815) (lf 11745435815)) (lf 34638576148527) (lf 16712016073) (lf 3424567))))) (node (node (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 92365687947298) (lf 12282355879) (lf 12282355879)) (lf 69823216672815) (lf 1117024664621220008)) (node (node (lf 1215997190170869775) (lf 3457381) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 35737416622125) (lf 1135012667535654946) (lf 35737416622125) (lf 35737416622125)) (lf 57730333810761) (lf 1684415537923153974)) (node (node (lf 84628054252196339615170568) (lf 6711525380) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9002857884217955877012) (lf 1810629) (lf 70927023743073)) (node (node (lf 53328528793617) (lf 79171548364816) (lf 53328528793617) (lf 53328528793617)) (lf 9150449853405433495704) (lf 69825364418591) (lf 3375377))) (node (node (node (lf 1368207) (lf 3408201) (lf 1368207) (lf 1368207)) (node (lf 8560118009301034123428) (lf 1135001672419213346) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866543) (lf 69826572574767)) (node (node (lf 82209907429036952849072136) (lf 3506545) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62126769446953) (lf 139646433083426) (lf 62126769446953) (lf 62126769446953)) (lf 1810641) (lf 141303956299961)) (node (node (lf 32437673631771) (lf 86868130119710) (lf 32437673631771) (lf 32437673631771)) (lf 9076626847213796245654) (lf 7986667543) (lf 141304359002305)) (node (node (lf 88521357598865) (lf 83568655351832) (lf 88521357598865) (lf 88521357598865)) (lf 68723570860085) (lf 9445746397716005191840) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421184014633310388236) (lf 900818886352863266) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 96716463925156082222497824) (lf 62129722499121)) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 106114751766673) (lf 1117024657037197346) (lf 106114751766673) (lf 106114751766673)) (lf 7449862223) (lf 70926889558109)) (node (node (lf 51131384569869) (lf 83565165608964) (lf 51131384569869) (lf 51131384569869)) (lf 66524816023605) (lf 16711950553) (lf 141303419248833)) (node (node (lf 8264866511433774596240) (lf 85767678607388) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 107598678076773038304034852) (lf 3375401))) (node (node (node (lf 24740957921293) (lf 3293533) (lf 24740957921293) (lf 24740957921293)) (node (lf 61027123585063) (lf 1116992771199516706) (lf 61027123585063) (lf 61027123585063)) (lf 7121298999747529801888) (lf 68727597867109)) (node (node (lf 47830836387863) (lf 92365687947268) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 15101206729) (lf 141304358953183)) (node (node (lf 105014166282383) (lf 138546786877444) (lf 105014166282383) (lf 105014166282383)) (lf 101717107875993) (lf 16980386013) (lf 3482023)) (node (node (lf 55528894341157) (lf 1008893184392314910) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 66527500738633) (lf 3506479)))) (node (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 1144006672784883746) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 68727060930605)) (node (node (lf 96217938927759) (lf 3309929) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189333009) (lf 1008916274136809506) (lf 26941189333009) (lf 26941189333009)) (lf 99135754527523827993837576) (lf 16712130743)) (node (node (lf 101715631349909) (lf 139646433083396) (lf 101715631349909) (lf 101715631349909)) (lf 34638441930775) (lf 1613973) (lf 70926889590881)) (node (node (lf 53328528777241) (lf 1143993478645301264) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124558541550665770) (lf 15034212510) (lf 3490065))) (node (node (node (lf 1630375) (lf 3539273) (lf 1630375) (lf 1630375)) (node (lf 8560118009301034107016) (lf 864786790262095906) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551768223) (lf 1648386740299874350)) (node (node (lf 114909770817679) (lf 3162487) (lf 114909770817679) (lf 114909770817679)) (node (lf 106114751783085) (lf 136347495612450) (lf 106114751783085) (lf 106114751783085)) (lf 1941701) (lf 9445854497302812229816)) (node (node (lf 12483526811) (lf 94564711514156) (lf 12483526811) (lf 12483526811)) (lf 35737953558581) (lf 66526963769431) (lf 141304358904033)) (node (node (lf 123705863954577) (lf 1116976278524936216) (lf 123705863954577) (lf 123705863954577)) (lf 68723839311925) (lf 827427) (lf 3473693))) (node (node (node (lf 11342585993) (lf 3277139) (lf 11342585993) (lf 11342585993)) (node (lf 103915460059301) (lf 98962757812258) (lf 103915460059301) (lf 103915460059301)) (lf 96718788228421268019740704) (lf 111225898279995991998988336)) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 1144050653250650146) (lf 132504104607913) (lf 132504104607913)) (lf 1712209) (lf 114852675792889672658288700)) (node (node (lf 8117414157133615939732) (lf 94560953057284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 16711884953) (lf 3162371)) (node (node (lf 303139) (lf 1116978477548191772) (lf 303139) (lf 303139)) (lf 139100906021021) (lf 1908903) (lf 3506473))) (node (node (node (lf 1206988890464952324) (lf 3440993) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 91277957943850287122137102) (lf 900822184887795746) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9445602263833815416992) (lf 1675407239156768868)) (node (node (lf 1252047979033116695) (lf 98961281417220) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 93091568025198314593337380) (lf 15101206673) (lf 9445881521099734106334)) (node (node (lf 8191210140627843104910) (lf 711647908243685392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115288703129) (lf 1810589) (lf 3547567)) (node (node (lf 11544101029) (lf 1134993975837736990) (lf 11544101029) (lf 11544101029)) (lf 69823350956091) (lf 66528037642281) (lf 3375413)))) (node (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826477860678582308) (lf 864785690750451746) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117047) (lf 1639378441600868396)) (node (node (lf 9346855575561) (lf 3211631) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 1135017065582231586) (lf 62125695688721) (lf 62125695688721)) (lf 8560262142083443769540) (lf 70926621139001)) (node (node (lf 119309428007049) (lf 136347495727108) (lf 119309428007049) (lf 119309428007049)) (lf 93696104730989123407855654) (lf 5973401671) (lf 70926889394241)) (node (node (lf 35736342700049) (lf 774702701744504856) (lf 35736342700049) (lf 35736342700049)) (lf 102816351084699) (lf 106390194929471084095537232) (lf 3277077))) (node (node (node (lf 22541129293829) (lf 3260747) (lf 22541129293829) (lf 22541129293829)) (node (lf 12483657899) (lf 1008901980485435426) (lf 12483657899) (lf 12483657899)) (lf 35738356260921) (lf 17114718383)) (node (node (lf 97317584773261) (lf 3408249) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318524493969) (lf 1080987063388209186) (lf 97318524493969) (lf 97318524493969)) (lf 1062970472298741900) (lf 2056315)) (node (node (lf 33537051025421) (lf 100062269653046) (lf 33537051025421) (lf 33537051025421)) (lf 35737953558569) (lf 66526426882073) (lf 141304224751841)) (node (node (lf 123705863938201) (lf 756690501989842972) (lf 123705863938201) (lf 123705863938201)) (lf 33538661785629) (lf 7047258181) (lf 3490079))) (node (node (node (lf 13490266249) (lf 3473751) (lf 13490266249) (lf 13490266249)) (node (lf 130304007577765) (lf 1144013269854748706) (lf 130304007577765) (lf 130304007577765)) (lf 106115691323553) (lf 141303419314353)) (node (node (lf 1243022086335799300) (lf 79171548217348) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 8855301943827497287824) (lf 62128917192783) (lf 9445872513899808129212)) (node (node (lf 1302559) (lf 102258473975812) (lf 1302559) (lf 1302559)) (lf 94298575369917379513745432) (lf 1810525) (lf 3293443)) (node (node (lf 1351717) (lf 774706000279388190) (lf 1351717) (lf 1351717)) (lf 106115557073053) (lf 2023623) (lf 3440941))) (node (node (node (lf 10537279629) (lf 3539297) (lf 10537279629) (lf 10537279629)) (node (lf 7010555477762724118670) (lf 1116994970222805026) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 178127595151364) (lf 16712114357)) (node (node (lf 12282224791) (lf 102259816349700) (lf 12282224791) (lf 12282224791)) (lf 99517816152213) (lf 132505178546321) (lf 2105473)) (node (node (lf 18144022470681) (lf 810727101253828624) (lf 18144022470681) (lf 18144022470681)) (lf 136901614280857) (lf 53332690001999) (lf 3178765)) (node (node (lf 30239724216359) (lf 810740295393411106) (lf 30239724216359) (lf 30239724216359)) (lf 35738356146207) (lf 16712081641) (lf 3506485)))) (node (node (node (node (lf 1237129) (lf 3293509) (lf 1237129) (lf 1237129)) (node (lf 89464347826477860678565896) (lf 1008900880973791266) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309487) (lf 16980484269)) (node (node (lf 82208726765350394861289480) (lf 3408241) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 35737416605713) (lf 6711525410) (lf 35737416605713) (lf 35737416605713)) (lf 8560262142083443769480) (lf 113643749955258445950812216)) (node (node (lf 7969822186296669536392) (lf 711654508266242076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93696104730988573316399126) (lf 7986733143) (lf 70926084087873)) (node (node (lf 88521357631641) (lf 837753097467215896) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026797) (lf 106390194929471083827036192) (lf 3408153))) (node (node (node (lf 40134925950981) (lf 3440975) (lf 40134925950981) (lf 40134925950981)) (node (lf 59926672416781) (lf 1135002771930857506) (lf 59926672416781) (lf 59926672416781)) (lf 35738222010401) (lf 62129856946225)) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 132503030849681) (lf 131948912345122) (lf 132503030849681) (lf 132503030849681)) (lf 5436465167) (lf 16913490106)) (node (node (lf 51129505521677) (lf 136347495727182) (lf 51129505521677) (lf 51129505521677)) (lf 66524279136297) (lf 66526426767385) (lf 141304224555201)) (node (node (lf 106113677861009) (lf 819740897712554012) (lf 106113677861009) (lf 106113677861009)) (lf 106115557187765) (lf 7315693605) (lf 3227943))) (node (node (node (lf 900812294652559497) (lf 3178845) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8707709976289488486540) (lf 100061329932322) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 106115288670369) (lf 9445818464107209818288)) (node (node (lf 12147990677) (lf 85768618082308) (lf 12147990677) (lf 12147990677)) (lf 102816619602099) (lf 53331750363153) (lf 69827243728959)) (node (node (lf 86441664369572614550798350) (lf 123151745040388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136901614297269) (lf 191323345494044) (lf 3416479)) (node (node (lf 29139809902597) (lf 864777994168975390) (lf 29139809902597) (lf 29139809902597)) (lf 139100905971885) (lf 1908841) (lf 3359023))) (node (node (node (lf 25840603766799) (lf 3260771) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 1008911876090232866) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 179226167328839) (lf 69827109511255)) (node (node (lf 48932092911641) (lf 109956397858820) (lf 48932092911641) (lf 48932092911641)) (lf 6936804533563976614036) (lf 1810649) (lf 70927023841345)) (node (node (lf 18144022437905) (lf 900799095143415824) (lf 18144022437905) (lf 18144022437905)) (lf 136901614182553) (lf 53332689936415) (lf 3293453)) (node (node (lf 11745435815) (lf 900812289282998306) (lf 11745435815) (lf 11745435815)) (lf 34638576148511) (lf 16712016041) (lf 3473719))))) (node (node (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 1080956277062172706) (lf 12282355879) (lf 12282355879)) (lf 69823216672799) (lf 1941613)) (node (node (lf 1216014783430770703) (lf 3506533) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 26941189365777) (lf 1144019866924613666) (lf 26941189365777) (lf 26941189365777)) (lf 99135754527527676485877828) (lf 1684415537855774774)) (node (node (lf 84628054252200188107210760) (lf 131948912164868) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9002857885867424645268) (lf 2007261) (lf 70927023743041)) (node (node (lf 53330676293663) (lf 1080943082922590224) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 69825364353055) (lf 3408145))) (node (node (node (lf 1630351) (lf 3424585) (lf 1630351) (lf 1630351)) (node (lf 8560081976655523119240) (lf 1144008871808172066) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015642808479) (lf 62129856700463)) (node (node (lf 82209907429036952849055752) (lf 3539313) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 62125695639569) (lf 123151745466402) (lf 62125695639569) (lf 62125695639569)) (lf 1941713) (lf 141303956283577)) (node (node (lf 155035032059931) (lf 900812289685913640) (lf 155035032059931) (lf 155035032059931)) (lf 9076653869361651826838) (lf 103367511432038939215052822) (lf 141304358969585)) (node (node (lf 106113677910169) (lf 1008889885857431576) (lf 106113677910169) (lf 106113677910169)) (lf 33539064438813) (lf 9445746397716005126304) (lf 3162395))) (node (node (node (lf 9740061028098951421956) (lf 3162451) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90673421238059478307651596) (lf 98961281417250) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 96718788228421268288241712) (lf 111225898279995991999184976)) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 1135039055815114786) (lf 132504104607917) (lf 132504104607917)) (lf 6375989263) (lf 70926889492573)) (node (node (lf 85835946946058649289785356) (lf 85764188897284) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 31339638497305) (lf 15101272217) (lf 9482770506747171569856)) (node (node (lf 8265006124671624773784) (lf 1008892084880687132) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 103916399665309) (lf 1958121) (lf 3408169))) (node (node (node (lf 24740957888517) (lf 3318163) (lf 24740957888517) (lf 24740957888517)) (node (lf 91276186993368266130636814) (lf 1135007169977434146) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 9445602264933595545776) (lf 68727597867061)) (node (node (lf 47832447000599) (lf 94563234840580) (lf 47832447000599) (lf 47832447000599)) (lf 64325255864341) (lf 16174948553) (lf 141304358887647)) (node (node (lf 122606352326799) (lf 139646432722948) (lf 122606352326799) (lf 122606352326799)) (lf 136901614297257) (lf 15101304989) (lf 3490053)) (node (node (lf 55528357404677) (lf 86868129759262) (lf 55528357404677) (lf 55528357404677)) (lf 35738356244535) (lf 66527500738601) (lf 3522863)))) (node (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 783720896249823266) (lf 31339370061833) (lf 31339370061833)) (lf 140200686117051) (lf 68726792429613)) (node (node (lf 11745353871) (lf 3178861) (lf 11745353871) (lf 11745353871)) (node (lf 62125695688745) (lf 109957874253858) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527527676485877768) (lf 17114783927)) (node (node (lf 101715094446217) (lf 6711590916) (lf 101715094446217) (lf 101715094446217)) (lf 31339772698647) (lf 2007189) (lf 70926889590849)) (node (node (lf 35736342732817) (lf 702645107035439128) (lf 35736342732817) (lf 35736342732817)) (lf 103916399648939) (lf 139653010940062) (lf 3522833))) (node (node (node (lf 891803995751956616) (lf 3162443) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 32438747504683) (lf 900815587817930786) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588751548574) (lf 17114734831)) (node (node (lf 114910844559503) (lf 3211639) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318524526737) (lf 138546787303458) (lf 97318524526737) (lf 97318524526737)) (lf 1613965) (lf 9187586568371679461560)) (node (node (lf 12483543195) (lf 95664223141934) (lf 12483543195) (lf 12483543195)) (lf 31339772813353) (lf 53332287348761) (lf 141304358904001)) (node (node (lf 123708011454623) (lf 1134990677302853656) (lf 123708011454623) (lf 123708011454623)) (lf 35738221912093) (lf 23757357090) (lf 3359007))) (node (node (node (lf 13490069641) (lf 3293523) (lf 13490069641) (lf 13490069641)) (node (lf 95119232770189) (lf 1080962874132037666) (lf 95119232770189) (lf 95119232770189)) (lf 96718788228420168508112928) (lf 111225898279995991730552880)) (node (node (lf 29138736029701) (lf 3473791) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030800529) (lf 1144052852273938466) (lf 132503030800529) (lf 132503030800529)) (lf 53331750412361) (lf 114852675792886373586534460)) (node (node (lf 8117414157133615939724) (lf 95660598902788) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 66524816023593) (lf 136904298930329) (lf 3195139)) (node (node (lf 319523) (lf 1134992876326109212) (lf 319523) (lf 319523)) (lf 106115557138605) (lf 2023663) (lf 3522857))) (node (node (node (lf 1206988891270283277) (lf 3473761) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 91277957943849737030778894) (lf 102260353220642) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1613893) (lf 1675407239156768820)) (node (node (lf 10671562903) (lf 98962757812228) (lf 10671562903) (lf 10671562903)) (lf 93091568007182266614972436) (lf 16174948497) (lf 9445881521099197104318)) (node (node (lf 8191210140627843072142) (lf 756683904920076304) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136902151184565) (lf 16980353181) (lf 3383707)) (node (node (lf 12080971941) (lf 1144001175226695710) (lf 12080971941) (lf 12080971941)) (lf 35738356211759) (lf 62129453998121) (lf 3391797)))) (node (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 89464347790445215167578120) (lf 900814488306286626) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691307167) (lf 1639378441399468076)) (node (node (lf 26940249612301) (lf 3244399) (lf 26940249612301) (lf 26940249612301)) (node (lf 35737416605737) (lf 1144024264971190306) (lf 35737416605737) (lf 35737416605737)) (lf 7969930299079227113608) (lf 70926621122617)) (node (node (lf 6789122479188201341064) (lf 138546787418116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407855638) (lf 7986683991) (lf 70926621089889)) (node (node (lf 53328528744465) (lf 783709901133463576) (lf 53328528744465) (lf 53328528744465)) (lf 9224227823600260169882) (lf 106389051217826615441096736) (lf 3211543))) (node (node (node (lf 40133315338245) (lf 3293515) (lf 40133315338245) (lf 40133315338245)) (node (lf 12483674283) (lf 95664222879778) (lf 12483674283) (lf 12483674283)) (lf 70922862583869) (lf 139654084812974)) (node (node (lf 114910844559501) (lf 3424633) (lf 114910844559501) (lf 114910844559501)) (node (lf 132503030849705) (lf 1117015860944044066) (lf 132503030849705) (lf 132503030849705)) (lf 5436465223) (lf 69827377979451)) (node (node (lf 51129237069837) (lf 109957874303048) (lf 51129237069837) (lf 51129237069837)) (lf 35737953558553) (lf 66526963769417) (lf 141304224751809)) (node (node (lf 106113677893777) (lf 774704900767760412) (lf 106113677893777) (lf 106113677893777)) (lf 68723570810925) (lf 7047258149) (lf 3522847))) (node (node (node (lf 92919001391241) (lf 3490135) (lf 92919001391241) (lf 92919001391241)) (node (lf 6936768500368374268044) (lf 864791188308672546) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 141300197744817) (lf 9445818464107210014928)) (node (node (lf 99516339658901) (lf 83568118398980) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 53331750412305) (lf 9335178535360133824700)) (node (node (lf 86440483642843358226989070) (lf 105557411512324) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 106115288719541) (lf 68725987057693) (lf 3326211)) (node (node (lf 29140078370853) (lf 783713199668346910) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 2023591) (lf 3457325))) (node (node (node (lf 11611021453) (lf 3162467) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651750) (lf 900825483422728226) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646789) (lf 16980549813)) (node (node (lf 100066162573463) (lf 102261292744708) (lf 100066162573463) (lf 100066162573463)) (lf 134702322573477) (lf 132506252353681) (lf 70927023841401)) (node (node (lf 18144022470673) (lf 819734300642787344) (lf 18144022470673) (lf 18144022470673)) (lf 106115288604825) (lf 69825498701911) (lf 3195149)) (node (node (lf 1324083581899038754) (lf 819747494782369826) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 69823350956079) (lf 16175145161) (lf 3522869)))) (node (node (node (node (lf 1368201) (lf 3342661) (lf 1368201) (lf 1368201)) (node (lf 101716705222793) (lf 94564711235618) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 138554573168812)) (node (node (lf 82209907356971112272592904) (lf 3441009) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62126769446957) (lf 131948912164898) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443753096) (lf 113643491687329514818043960)) (node (node (lf 7969822190145161576584) (lf 85768618491932) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 6376054807) (lf 141304359002361)) (node (node (lf 88521357631633) (lf 864774695634092056) (lf 88521357631633) (lf 88521357631633)) (lf 35738222026781) (lf 106390194929469984315408416) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 1144009971319816226) (lf 59927477723149) (lf 59927477723149)) (lf 35738221944865) (lf 70926084202545)) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106114751766697) (lf 136347495727138) (lf 106114751766697) (lf 106114751766697)) (lf 6375989319) (lf 17047707834)) (node (node (lf 51131384602653) (lf 138546787418190) (lf 51131384602653) (lf 51131384602653)) (lf 66524279136281) (lf 12691792317210438467608) (lf 141303956250849)) (node (node (lf 123705863905425) (lf 864776894657347612) (lf 123705863905425) (lf 123705863905425)) (lf 106115557187757) (lf 7852564549) (lf 3260711))) (node (node (node (lf 1155085) (lf 3195229) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1008906378532012066) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 141300197695665) (lf 9445818464106941382832)) (node (node (lf 98966516727957) (lf 86866653331460) (lf 98966516727957) (lf 98966516727957)) (lf 12215287987) (lf 62127843385361) (lf 115457138711704186634616894)) (node (node (lf 86441664369572614550765582) (lf 6711164932) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288719529) (lf 1843421) (lf 3424517)) (node (node (lf 55528894308389) (lf 900806791724810270) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 66528037642341) (lf 3408175))) (node (node (node (lf 43432789811215) (lf 3309923) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 105559827677218) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1646791) (lf 69827109511223)) (node (node (lf 84626873552489231146975240) (lf 109957874253828) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9002857885867424759972) (lf 1777861) (lf 70927023808625)) (node (node (lf 35736342749209) (lf 79170071969808) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 69825498701855) (lf 3326221)) (node (node (lf 12282306727) (lf 92364211552290) (lf 12282306727) (lf 12282306727)) (lf 69823216705591) (lf 15638012073) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p59396 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34060eb83a905e133fe5e187c899fb1cd43564beb917e2fac2274cfb891633e65e2864e91931fbc46387c68fdb232446587ec99ef228c3e54cf58436002410a4cf386d233c6079811e99df305c3274bcf979e2322676c7450b5533ae30c86d099d318243358ce7843a17143e38ce5918e220a671c5650b552e565ca844699c3028c00280a499bf1cd42b485aa99bb16cc10e431785b20e6c175831719b731543f64cd98f1a08743b487cc99af03bc0ce8118918b231c4624cd5979e20ea669c15f17120292668c6e3199f1fec666c8b91199332e58480a6999313946454cc78dc62bf44044cc598aa1f12627c7c9189e092a661c4af017d330608b8503023d32fe20b827c997b17f41bc822a997707ac1134cb98d4232de28e859c996b0dcc0f5822c996706b40624cb181e631aa657c325172232b620582e0995701d45b84ca980ee0b4427780c6994f01dc6504ca389d212cc2568ca3018132962748b71018a12bc651c027093132861628b70993f022c15c8bdd0952031264ec2b3193707ec1154c99988e1a8a64bc0d70391325603b84b4992701dc16080c0992307ac1114c8f81c200ba646c3a90481322e2b185aa99130b3c1154c878ec21e7a5e6c54d179932161f2827c99072d042ce4c8187220b8a63fc8c90dc531f633a86ae98f7038408e4c798c3612d263bc37d023931d61618226977f159c5df4c738ce21442638c607096931be58a859c96332c643514c6d8b9a088a635c411064d3096612826698d3220c2e24c678d1a176a61ac1b5186931962dc86a296ab1d845aa4c638f5e318646588688fa71f4c463889c98bf0ebc2278b2d04813176296859c98b71f741334c599742226a62bc8b318ab232c3fc4c5388160b7419147c398121f123acc7590f851f763ee88cb0fa131465b180a2989f22e43ea4c49856e31223dac7690f69313606284a90179312e15a8c4983f6089a623c76d117d31161fa82669887186459d4c41859e19825cecb9d089130fe3d18873117930f627681c318770b2c0634c398f1a21cc4524c3797d6112261ac547024130ce3d88c3191721fea617c7690f1930b61838303077a0b8a615c8a70c9d30a645b889e984f09ac612cc090f09308e5ed826698432e843cd4c1f8d021a7a60ec71b0d45306e3278c19982a203a60bc86f182b228c4504c1386ce08042fe822898230b2c1af8222981f0f5412f4c0d8116081401747e38eca1f8a605c5730dea1682604c8cb0fb9301e20a8326980b0d8408b48d38eda234a601c26717b60572600c71b17ff0fd42264bfd83820d8408f4bfb87a61c942334bf989b61c5c5fbcbf30b392fd62bf859c97e71a845f8c8b710d92fbe46388b497db0f4c36c427b846209ea5f5c76d10252fa6339830697cf1c5c3284be58ca2229e3b688a697c70f3c1834be187e21c742264bdf8c3215c45e04bdd81160ae405e4bdb8fc6228c3d94b9b97361f725ecc81117af21cc43848b7917222da5d2c7e3174a11325eac44d17361fe25d4c1bf17512f3606d8bcc97a7193c5e8c7dd179f232c44d4bcd86ea04825e5c5a317931ca42c84ae595ca1f2a5e3c4910ca22f164138bc39172227a5e0c3df0ce61b62470c0010b5a23825dfc1b909da16aa5dec1a3177716242d24bb9859a08aa5dbc413064d2ed61bb811e976717fc5d8c499175f13fc24e4bad881a0ab41188276879b054c0a583cd025d2eae07780511753151c08c4ba78f162e96451880e974705dc03f8125013e2e240ae4ba191961eba5cfc0e907e2057c2268b9d8f5e2e6e4658808973303940be8158972f052c0a983c1025d093e1278234972b202c5c9c8c70fdd2e460ff8326971f02945c6c4cb0f0a232c41d4b8b824a01940ac809d17131ebc4658784970f19d43a185450d592e16276855f0a8a16aa5c1c09f1612123a5c0c09d097a029a5bfc1bb02a52df62af85430a212dee2ba84d716f3167458a80a496ef13bc23b847f0bee013c24c4b7588f6134c2434b73869e00d410e4b71818e006c0614b6f9636113a5b6c6a116d71f2c5b4c8a311752d9e1528ad896cb0a74053824b16c71e1c5b0c8c70fa52d7e0538b5d80321e1c5adc8c70eb52d66428852696af2c0c10e4b55916e1a825a9c67d0d412d46100822a969f0ce45a6c6810d412c6658c88b696971a8429388b31693232c4284b47891a2d163e68b4390e620aa57fcaff0dc52d063b68874967f0b0c0f5825e967b2c140524b3b8c5e1c8432b4b39811200ba59bc8a30f151ea63d488c710d52cd6030809e966714dc2678490966317e431882b70cb52cbe2258b2d8fa6231c4054b2b8db21b4432b83c90c5e1afa594c3d30e761b62593c3af04952c960658108964717dc24e4b2185160fdc58fc21d163b113458dc7c9163322e44064b1780aa126258ac78b114621ba589c5990972167a588c193069e113a587c7390b552c362698b0b814a122c584c827160f22e43c44b058f122c0e45c87c89603231c3d44aff90d22bf646588c88faf1d943eb4afb8b321e7c45c886c95f3167457bc49115eb21b4579c8b9104d2bc61e9873b0c321b642528aef8cc2171c32e4aed87ba097a575c61d04bd2ba60828ae790522b9645187a095c709e4570c27d081a08d256fc07704bd2b7626c82a90ca12b6e14f8ad98ca212ec3244ad7873a2b56117824295a70a4c568c6270c9d) (ReplayFast.packedGroup 6 0x3a6e61c80a69d0b0ab47424e998202147c2cb4e9780f6027a583cb07020d3a561df823104ad3a4e1ea84a704bd3a4631a86f082db106c0b64e8f8e8a13ac2d34e8d9d1602843e4c78911721f24413821d002e1242745c00f00223a2610e8b4509213a1e30486509c4338840534e8586f217f464d4e83802a00346e64e81801a029a3e5c8a30f9539fe5838e68973b2e740af4afb8a5e15e457d81069cfb34a4734476391461d8a441c8830b8939ee5b48dbe8f4721cc3d181069cf3041c73bc5250d4139d62bb859c9ce72b9c2474e718ec60062737c20b0d1a0c9a736c029023939ae1d784449a4314cc083478b9a421e2a5d3cba7089d39a6084851901fd399e402880a9ccb186c5984e639cba02bc115408d811a05ba730c07902a5352e39f8c8a90eb21d46a581089cbf0f7c30c86d89cbb07fc0174e5b98260bdc1004e598586380a72bc7a1021139561ec857102a5201646388049ca70f642344e51836a322a727c80f0889393621383269c971a346354e498bf21982723cc990f4939162b381a30b4d1dee44c877a9c871d043304e418f8e08723e5c78b0f96029c007821c9c7f13ac6fb4dd1857e374271ec37b0e8217d43584e3b8366035c08d4e398376332271bc41b02dd38d61e884689c6718645e04e31901e1132717c1a302a538b645188730f961e8c715c21d00260422714c5f9059a0892713c41302dd38963a285a69c47104413e459997e21662710c00d0211387e193827506520d6411882e09c3b15143584e1b87a206ec2324e198f12385e45c8827091138562c4816e9c2701d42b381b902a5384626e85969c1f179c6734e0d86be0c9a705c62f0cb93826215816e9c0f13bc68a47f191721fc2702c54f0b49380e2fc8e01840608aa6ffc411081608da6fec08b04f937ee5f886a29bf30da46e94df78e7e17d43304b5991962d626fac7270c6619626f9c3d3060d2fe629b8bf89be3166c289859e9bdf12446f6c515091537ae26f80a69bd30ca41ab82e09bcf05f46704de5806e137c0308dcd9b9a029a6f1ca9d1bc300042d689049bbf332c2474c4189de31026eec4d70336028a6edc2b71bb318c46ebc659094e197a6eacb690921374e34686b09ba307ac11242018d1a08041924dcf8406373a672c5c519ca20926e7c0571911373658484909b97082c2ed4a0591ca281255fcabf1353000448a48e58002239246cc9a90002236253fca7f11f7000447d4dc98c5e1bc437684210d79215e42b852695ff15dc57f859c9b8f11345d38ce08ff71fec45c87e09b8b06746d24dc383f6023c13e4dc18206001c0834c61962a029a438c87310e21672428c5270b3a31844284c63830e318c2ce4dbf891e002c2434ccd8a4e1b8c666885299ab020414a84cb19aa193a6dec4171b77023c0b74d0581ca0104293848f1a0a21425e7c6e3179e19226dccae7020d36c60bf80e51b61315e62b86a09b6f315c18a4db5836e01ca6d9caf50b2d36c60838b498a4e2d243cd4daf95ce12326d6cb45091d36ae38d86a099f333e42474da981e2045a6d3c2970762113a65ac2c11969369606b811691430fc4074815e8ecb1d9445086509b47194460c84468ff30ad43fc4da18b3a2f665ec844c986f064c1d58c370b39367e0cc859c9b3b189c5698d9b8b6219323fcc08d01791dbe1cd82d9088e20243b787f90626149418a4c37986e21d2596cb2d049536661f781f50516084c58d84449b2f087457281089ad30eac0668d689b2b15d42ce4d93811202fa6c8ccc50425363e292869e917f22fc176876d8eda1fda6c6c6811b171a842d9869c9b0f179c6c34d898c8e16e434c4d878cd20d243514d858c1619426c1c0650481360616c83330d020bb43f7869c8d9f1b3c462886a9aff35840824d7d831a155c2cc4d059196208a628c5c51a0a191a5f7c191076a0194628824a91072fbc4414d7b8eda20b26bcc5c50fe6221645188849aef0424583c0a70f3f2c1c3cf4d759ada0422651cca30cc135ce2488b5b80322d6c4124d7198aa1e6a3d4c7a90291318e631815e9adf0fbc2224d6d95ce12426b5cc3f0d3d1ebe3f782f080e701cc06347698f361e8c3b787690f5e22f40af851d0d3935a61788d5f0205359e3058ada9acb070c6b1c2cb018935861788d5f97261e726aec1790756113a6adcae702111d765a3821c8eb71d743ad80189ab3008c00e80c490571da4415848c9aaf2da42474829914620a26aac5e71a9131fe3b78c7e9aa72d745c048598a4e1db442c4d51868a1a8a632cc650ca1353e03c8b7e9a9b22fc0838d4b8eda1e926a4c6690d3d351e07a8bb69a8b1a5c3284d4395ca041a68ccd19020d35060ca81069a7f0ec41254d3d90e61e8a645c4eb191534ee33e8d398cca1a6269bc3d508d534d62d484a50b4934ce38386230c9d34c60ef821c9a5f0a5403e80a49a5b11ec25e8d2b891e16d42444d2980322d6c3ce4d278d322da65b488289a4b33dc10e4d23968a0872690c7651a3f1e840834d1d8cd6341a68dc5210d413466572821c9a2300e40678d110439345e03f8b8e9a2b01dc684478d96c21f1a3b0c89f114a1d843b487c90f1a08740078b8084db1f0c1364d1383f609e2688cae501fd343e05284c90c9d343646482f08fdf2fbc3f74d0b8d361b8c57e88b29a13022c15780c09a0f19442e28d0599ca2272681c0230231)) (q (ReplayFast.packedGroup 6 0x1bbc23483c107b21af27c3c0cf069604227c2c5ff08fe11dc24d4f839022113a7c0c3d102a53dfe15f846303e23df633a86b29ef708a41158f79857e07c257bcaf70b2d3dde1668e029eeb13740cb853915ee38427b9c741059a0de46eb85cf1ee31ac47b7c5010d551eae3d58f6d8fe20bc2678c36519e13dae028822a9ed31cfc3594f6780ce39027b2c49116d21a8a7b1c3d70db13d865738f049ebf01ec0174f5d985e02927adc1b9195521ee03c887a9eb30b34724427184e200ba5dac05117693d5e27681c3194d01ce0d880729ea33d4410e4f5586fa08a27a9c37d1cb13d465f287ce9e9f1cdc79a4bc589222f14325422d845a007c1124f4d834a02240b74f4b836232aa7a4c1b11db53d1e02f88789e8b1f8c4374f43809606f40624f4180fa0a340524f3f95420d4c4ff4f3d90f21eb40a4487590ea167279dc41b08d13ce61be86ae9e6f012c0de8c9e9e6b0f6479a4e4385a2390a79ac5710db13cce5f88c1c9e630b440db80c2913317ec44c4e418eb63902797c61b058e2bba796c60719cd3cae30581e710a93ca60e187430b551d7e030875e9e4f07845b94da583623692792c6a31e472dac10e4f218ae212d278fc2d1040617e40268eef1772089c0f88ca90c3611845774f1d9dc60b442598f069e3701dc5b84f198cf61a7a78bc5671db93c563a281c305a23b8c2598aee9e2715147704f118c62196a787c78903b62d5a786c1f1044d3c2e1408b709e1317d41018c41009a0b3c701861b044e0dcc0f84ee5836e3b92777c2d106d63bba783c5f51c853c1601c81089e071ce45954f0180760d446ba4eff8e7218645954efd86e2373a77dcaf70b293be660a86469def139c2fb8c429deb1e240524ef38112067c05f4ef1843a16f43284eef809a380a776c3ef04cd382e37a87171c1532fe0478cbe9dd7023c0174e0b8e1a1c04483890b121a0b4427786191c153ba62f687170c8d3b9e1468ce09dcb01d4771c4ef05a22dc2445c88b0be53b861bc87430d613b7e0ca8063053a35da76ec07918f13b6e03a8ed09db31cf427582cd1daf18647244cad9cde32b41004ed5962a027a769c6f508d93b4627782cf16e139c62488b691839365e3c780a698d30d3c60e45518bf611fc0298551093524a659b80a69197015443f48c78036007c13c48c385861962460c4f10bee12522b4c56907c2054245cc5c50fb6092a458c7190d4522b63af885489eb17dc27a84989103179c44048ab86560422451c19b0546029a44cc549092922061a7888091130d3415281991b2d221e152821c91032dcc5b58c1c90ff1524301849a90fb2bd4244487b87b62cfa433c6630d51201e2f785e11251000e40380028f07201c3c1477f900e1dfa27dc86709f520ce43388328eab219c3aa481d90ce20723bec8670ef921964338864909f2264427482f913220ba3a9c8990ea5206e44c881a8f7f22643df482191322082426c8b11099210645888408ea322c43a84819916220623dec8b10f791e4e45887928ee722c43b94873916222aa3f5c8b10fd5212e461884a907f230c41f44a1918612823a7c8c30e9d1dde46187768fd3230c3f4485f9186217a424c8c1109120f6460883c8ecf23043b3474d91821d3240ac8c111591ee646087b88f4f23043d345c5902a171241bc815106d215e4398856899721cc265475f90e61d7a41dc8a3107521e64518e70908f22e4423475791721d5a43bc8c718d120c646588308b8b22242e24855910e17122d7c8810b5d214e43f85ae909f21f42d7484d90f616ba425c8790b5d212643b85ae8a4f2154293484790a6149a27dc84f09f5210e42684fa9083212c27d483f909213ea41ec84709f5132e42084ca907720fc2654839907a132a41bc843099520c641d84ca894320c4250483590721282419c837094120be41a84a08ed720cc2504767905e128200cc76b00311d7e3b380188eaf1d7c00c40038eae000a3aac75500051d4e3a980028ea31d44001474f8e9e000a3a6c74d0005279e47089e69c3f0aac70f4e5b86ba396a682c5331a092e2e0bb8b8a95f7039457d4ecf8556326a3b7c3e70edd37263478dc899ab136466a4d11868e344218bc3e7062d2fe62f58bf89b330cd46cc4d9d85263672600c18718012f860c38be096231c6c5884b7385462dca6e7c5f91b9d34061a08d00994b013c6524cb186c232c256bc28515ad2eae0d48baa9d670afc7594ecd8096303274ac2ad1d2937461b58dd09c770db471d4db5858a36d2100c3670401376e2fc8dda98a70d5c6294c4b809a312a0fcc1cf03f107de0e781f6970f0dbc5c34b7d88ee2df247dc5ad11f523962d688e4935316b44d44ecb9a520422764c41702d537565e882688ec700643b188ba905b375434f476d85e21db44164ec7850e28c25e1cde11511209e4138bc30c8d3b0e7618646984f309c0524ec583fe39745db80909d8722945a184909d8337844ad4ebf8322379275ec90300022a6a75dc3d500f2097a75cc90700022a7a75bc2cb045600946264eb591ce000450c4eb383d60f3c12f4eb18bd6177c49b4eaf864e3ab66568324910b22142e24c6d98da08b2755c5790b2d2d3619e8b4c981b03cc6064ea98d022fda753c07d01453a9606881489d471d147244ea18bfe08aa74fc07b017d3a763a0865e994713bc2fb8ca28de71bcc37887250d79) (ReplayFast.packedGroup 6 0x37844bf89271fae403c54484cd1bc2240401b853309be14c42958483090a268c54f8aa106f638f47c687410bea1acc2e786571bae198c28386750c0e0a045239011127207042d5501183d2339c4ff500f920223f429984df0a56235c4838903201707047f4c55f1f693f5e6f08a9d1d8213346f089011fca2a2401b84df09ba2a7c54d855f0e8a3ed479781bb035e070450c89c313c2268c03181e7019603946948106924f37844bf8901124e3b047698aa10a622a22769cde1153a240428a8de11fca2a2401b85330a56268c54d8f9f0abe07044e18fb500c22a7c2f0848b104a2bcc8058789014d249e6f089271da62a7c6f08ec11fd2268c7588fe51fae2a242af81c1006e12444128af30f12402c0538de500c6270c50c900d81b23e92805cde105020a9c4ff820306ee01447ce82230242270c0ea80c900c21d6a804c1a10ada3e92769c9271bc23b045508a9f1da6268c8028a9ca00f30e432550059f3e37847f28a89138600dc2f080611bca3f8c153829513fe28c40288e849da7249c6f08ec11fd22a7a493cde1124e3b0476989a31f1a2a747f8cde112021dac7f28a890f7a00dc2f2849110522d0c45d87cd13fe078410e821905020a6414681f914321a046c6861b0d3e1bd457786630cd2128c252851101b6291a7c6c37700a23dda769cde1153a3b040198de112023f945448ff10bca0b3424888290f4222ec08381091f0e039407385250196291c4f08a5b1b16270c1ab83d103423b4a493cde11d822a843a085f5200640144d18f9f06f638f435985cf0cea375c52382811f1a00dc01a89269f1b378454e8de103d23f947c689c2a00b37847608aa10bea3fc4801c741059a0de46eb85cf0d613a5e65b8d8a9c6b3b040008a79000225fc74b8e34a00332e46df851b0a422fda7ffccf71052087400b848c9c5b22ec71688bc9fd700d47458dde9c6b00042948feb0a86152c2a489a3154200cc71a8a9f1ffb00044808a9d13fe2a6c0f085e3054e138438b8fdf0f9e087271ac0011fd6152c4d18549154214a427385f71c693fee1e883069c6b00cc0008901153a27fc0f085e71ff608743e687cf1a7a311c7c381070212291c07280e70a4a032c4f08a5b0d42270c0d0841306ae1bd471a4e2180661f2c3d08e209ff70a0414c828d143228c47fbc61b1e213fae00085291fee151c2a68aa11ff63faa6cbce8b1fbe365a7fdc0011fee153455085471ff11f2674587c9014d3fe600085010a5224043b58a89153a3f944ff8a9b0f7a00dc0f085e909ba12444148b4311761f3410e821905020a340fc86811b1a1a7c386866915462bc45234ff7800214a47f889a29feb00542444ff180660004480876b15122a747f28fe913fe1ef40f085e9153e3fc4248848d099a13742918a9b020e1d143d08f2f19ee28647f9c29904393fc64148b430f421f34083821d0432039c14681f89d2f00044bf85291d2e152c2a3854d06ee014455080011eee3fae54f8fd79d6200044808a8915363f9401b84df0e2e124465ccaf3105221b445d8cb89d2f00044d18fd700023fac54f8549154217fc2a1805509fe14a4101847f162e133474b890115362a7438b85df1fbd3a5e019878f0f4a041c08480e1001a3a5c0174feb8bfe13fc273847f162d3f5e0008fd71fd6268a7f7c59d1fdb1c442ae4feb80022a7c2948fe980660004480883515122a747f2878309be178424888290f42041c084852301ca00347418b83052a021a7f3c7a110f23f960008a8908e22a727f1c0011512286454e84df054211c40f385e11d062d7a7ebc0010a5217e41668fd71542154c27587451db2239c32f86070c3618bc7f0c00112022a2450c8a9d15462a9423881e70bca199433e888511761a7a7ebc2cd0bf214041bc8fdc9d8f018c50c490d9d8e28622ccc9010dea1cec397890b121a155c7eb85770b313f7e5a08c4719712f8e1b581eb17c53f763a08dd71fb7173c3554fd98e2e16727ebc6a30cca2412182c307060a0d5c1714fd5814e2c1c3c7851f19052d8e76e8fd506d63dda123cb63048d3f562fc82cd03e2080c11346cf8d9e37c2473cf590e8a1d042a9445b91da0e644738055003e13f4294890103e2241471481e50cd60de41af845b1212154c47885a71b02162437b890c9fa7036c7e8c0f302393f3e0df84ed009601d406c8d039a0602fa7e6c0750ada12d27e5c61d0db13f262fa8fc78c5e375a7e0c6710db132262fc8c88976f0d5c5db4bb5837a012c1658fc11769358e0268d629f8b13f42818fc380ea06dc6c98b969f83008c6264fbf86f206dc75b47cb806a1f2a7b4c5f51ed13ef61ef86d89f771b447dcc3c30d7d3ede2388e409f6b13ac6764fb38b4206bc2c84fb18c123d4266cccd9014d3c063328f009f5f152c0298fad81b2335a7d5c4e70bee3ea254cc54b00a6126a480c90100022a627d4c49f004212527d3c56d01b214427d2c3d51cc13e8e26e8f750a7231860088c611c213e863ac81f89df714dc38b8efa9f3f0dec2a68f9d81b206cc7cdc11b003a04827ccc6751f2f1a343574f958ce20f8436c4f018c1e339a494c19506a214f474181091e021e8400889289837306c2274f938a8e13ac2af81b501b2322c2d18bab0e5a16427c8c547036a3e3e06c81209f1b01840688b5e9f1701e41e64f8981b22eaa377c3b10c1e22e21e0c41b0b12))) (q (q (ReplayFast.packedGroup 6 0x17e46eb48d795e237844bf88f111da388c54f82cd11ae24366f0897f1bc2388c54f84cd065627fc54484dd15361d142af8fb5201616840d789a30b220d4c55085f51219388e6f084df11ae2a22476c8f115e2378447688d712fe13344ff8a8909be137454f8a9b0abe3ed480587450b4206bc4d1859106a63f2455048ed91e22bc46f0897f11da13346f08a8909be137454f8a9b0bf2157c7da87450b4206bc6eb862f0b2123c65788de112fe23c446b8e229d8f19dc36c4e2386563b0476382811bc224044ff8a891da63f9401a81e10bd2407479f8e2315e62d0c0308a190f121f344e182ad014a085c7ce8a3100fa07cc0fa89a313c2296c1a98d470d1a2a82763cde1059a0afc54f8de115123b4c7634be38bfa243634486b091e32bc446b890c91db2bc446bcde10656403c46b8f6311da2a841a9833d0692268c52d8fa3148d23b680788d71ec611dc23f8de1065617ec54c89a3068e0cec5238f9914b5235e807832b11c62f8c4848ea1067a0d2446b88f111da3e8e0298fd29d07036c08e4be3a01e238c23b847f1bc20cac2fd8a9913460d1c19d88ed1f3223c2486caf11bc225fc195890d1d823f9454f8a890bc23b4c7638e83054e2f8c4ff4ed39bc224042988ed315413a0e01b89011bca124474189c310523e741ea87a11346040407380e514b627842098e9b83421192711c1e700c63cfa5f1c90d1bc22a7c1508295143228c47118aa11da62f8a711c2031bc20cac71189a300a208ac11185c903d632c4523833314b5388e1018de106560d2c19f8a4714b637440f584110b8e388c1114be39bc20a5451882a11432080c19590050bfa3a144d18dd1003a4092486cde1065624047608fe5151224344ff81e10bd23a6c79f806300c228644e1861b1f3a2f8c80b4f3f806e029c5af87891d062bcc6f64e9b9bc20cac14c828d143228c430d82090c622f8c5508353067a0d244d18a5b148e03cc20880db023a388e00d827c921b378419589010bf2080c7bb8f8d2006006c4d18aa10a660d2c19f8a4714b6374450c80631b9a24343188e2297c71d042fa86b10b9e1962578cde315e237844bf8fe317c62bc46f0897f1f46150c2a58549050237844d18e9b057e3cfa750cea111c53a6e4ad8033153e2a6c5508a190bbe1c5c30580631d3619427d1cbe315e237844bf85291bc23fbc15f8ec11ec63e8c54f4fef9bc2256c7638a9e97c7378c5788de112fe2f8c7f1ca9f09be138454d854315112f8e5788de112fe2f8c6f08ec11ec62a7c8118fa38bc60a9c01a84fd0a0614a46f089011fca2a247638fdd1bca3a0c41489c30f423e940d981a11346278407281009d430d4c4844be38656080c750820315e237847608a9f0a02140c294897f06563f9454485e11f462a847638be3148e0d2c19989a314b60144079822b0b92172c80f4ec79bc22a2401b8ec71fc53e8e2948037092220a43d08af310da24043b3885d0406378419585450a9a17f454d89a3045600748138de51d06040428f8fef1f45409e6f0854d13461404281832b05420a5450c8a3117c64096523833114b640862088e6e9d430154750501f99623b12578cde115e22a7280cc5470a8a405a578cde112fe2bc41669025203237847b190210a8a152480f50198a020cac80c88e2a04b0b1c16682811bc225fc2948de11d823d8c50c803500c6029c3c48af31fba408e2a58549202f268c1a98aa09fbb37847f2901d15112bc66f1901715e214046f0832b1fba27fc810caa106a6268c2a58547203f2a2426e8a9a95e3405c578501d8bd21242578cec10a0214a46f0832b12023f744ff8aa1006a0d4c1a485e71346291c2a5854715e23f945448a9b15461244386866515e620a443688bb0b3a147434c5019a032235c1a9833b121223c480dc7410bea1a3435550198a96151c47e84dd12053f762fa8fdca02f0cac7609019099a239e2fc85010a52378448090171fba2a847bb8f8d045a01542a981d51fca239c76c87450c0e2a8c6eb86650c5e221455288bb0cfa1bdc34c50199d824064195901a9b9b00dc2f28dcca03717e428085291bc2405c7ee8f771f1a08b401880550aa607545448fe509d61d147418f2f1d8e2d7a80cc32b0bf214046f08fdd1eee3e3402a855309d61d147978ddb1219405e2fc8de11eee015454485e51fba2a8280ac56316fd404e0f08cd8a023198c34f4ffd854e00d40f085e319b138d65eb859a94f3086c2db82128f970dec3a181c10d66141c2d544839c6a120c3e588f991f2000453c47cb9d8200043e58e2d88ee240423f8e2d1346014c54c84970bf61394550852d153538b623f8477120214bc29a8aa11132139454d47cb9d8200044bf84770f9613347d485ff0bba3eac0008a9f08fe17ec7b18497154200d4153805313463ff42af88cb0dea16ac0d78e209c57106413e4e218002240454e89e103c2039468c48cb9c5a000448086a10a4a041c3d08cf7043a078454e47cb80021f2c4d1805308ee3eac0008a9f08fe403c54c84971ec617ec27280351ffa2a823e5c03308ee3eac0008a9f11962a848078f63054e17b471087cb0f121e845818e2aa01f01547c248cb88fe00cc23b8fab00022a7c44c88cb094a3d8c1538fd702121e843e585e315393f5e00080c9019e144433a8a469ec700044ff49278ad63d8a242c7172001120e71a8de114f2) (ReplayFast.packedGroup 6 0x136c24248db92023b9477189c300be032c73e4599920214bc48288fd12123a8470588e30bd2011446d84db120e0b442cc48db8a5e3f7c65c87a5091e148c083459989de3b9477188db0966166457748079bc23c7440382811d823d8c54f8ee11d922a7401c89010a5e37842f189351c4201d42b68347172e03745234ee19ec637847bc4ec986c6104c07a8e6e900f3c746f08ec11ec62a7c78f88071a232a7449ac039120214bc6f08a8913c2270c26d80e501963f745738100900f3c7c78e89011bc23b0454f8f630112313400e8ee106c60dbc79f81ef148e24dc49a81dd100e039c688829b051e24b449780771d2a04b47644ee19ec637847708f79953a3cfe480852f1bc23cfc26d8a889e3f3b047b180391202378429780750ada2dc42668f1f172e032406e8a47068e39a47b9c7a110523f7454e4f1f9e3a378454f807516e213342538f7901123c7c7b94f799ec63784480836306de3cfc0f78a47126e24d40ee880701ce344414d8c0f12593dce7b18de11dc22a7479fc0391bc224047ee8a5b10520cec68fc0e71a3d3c762778f1c9e3f00746264ee1882639ba498cde112623b4e165804d134606f41bb8eb7989a32960118cc0926324c402dc05b0bfe3292676c0e50205329623f84e9176124ee1658ca4926324c475e8de1127606ac49e8ced1c5b0b2c1bc85fd1c470134700493b92623af449d8de1059601346268089127a33b654e895b920214bc6f08e2d12b63f9454489c3153e278401d80cb09b603946b68100927b13bc78f493b8bfa0de40268eb692630b2c0db89310bfe3292498c1b71d7a24042978ed3120a24dc02680750ada3b9461d8ced1c4624ec266893d01ba1c5c758893106964002769c56d1d7a33b471180dd036e24042978de1009a01d47728c3b099a38b44ad8a8915422a7c523834b090938b654485e51541388e0db82cb009a01d46268ded81122e5a676c5fd009a3efa5ddc675060d2436808851089e313c4676448386be07fc6a340998906026447c490b89ca3ea20b6c58902d9098e3988bba846f0d5c6a340fb81de330204cc0fb1bc225fc0b9809908fe11dc7608f63006a08dc75e854309ca157c4608e2d092a16ac44c8497153e177437a87310e7a2a8402982a71346378c1a9890103c22a94551821d0cfa2dac69c42379bc2065c0c281911346152c02989e11f5a270a04cc0fb1bc225fc0b98ec11ec608dc04c832b2032239c4d182631216247c0bb892501de046c28780db148e0d241978aa1126a1d0c34686ac921705cc07d8ec11bc225fc11b809912023d8c47389a304c64064195803503c22a247f2890d1386053c0308177104a27843ad80ef0192046a473cde120320cac1a983471542291c3a18675170e116e2e486b281333d8c6f081730132268c2a38fe9153e2a7415380351bc224040f085e315123f9410e84df01372d140a740999bc22a740c4817d0abe3d8c01a8de102e624040f08a891fca27844e185e90a66116c7ee80990136137c7208a9f0192033c7f48fa5148e14040f683d1060a237e094814c88b700d40b9882516861f3410e809705321d6c50c80c91f4908de6f081731d7a065c0c28191134608dc4e1826386563d8c6f0856d1f3e03647ce8aa11f4a14041a481ed1ff6291a11bcebd1ec600d46f089011bc62a244e1852b0ada03647d284dd0bd2098c54f8ebd1bc2240454489c30a563e7c5508ff91fe1053e2f48ded203903f62dc869e81f737844bf8e2311be0cac6f0897f08b63b4c46f832b1bc225fc0b98ec101f63cfc4d140fb8656116c6f08a9f02e6065c0be818901f603f475e855f029e247c11b8aa11d620d2c13188e7148d08de1958de10bfa15143a18ee10d661a3433a89350662291a0a7c55f1bc22a244f089c30bc2098c15f8fa507aa01e4281814f08ca04a411b48e781ba3e9222dc2031bc205cc1668f8d1c52268c0cb817d03123af422d84eb0e8a3fa42368f2f11ce07c41e8891e91bf37844bf8e23121637844bf88df1da72a7c26f8a88921737844bf890b1c47378480785430a96268c0cb8ebc9217242c6f0897f02e63b0454f8e2315423b4c4d183771e7f014466080ef1bc227840c281771d7a3e444e14ed39d6237840b98901032e05f40c4853500663af42af8263153a240429a8de115123f944e184911f4a20a406480dd0f4222ec0828a471a9314946a442639bc22a746f08a89106a3f9450c87830922018c15081e70c1620945798b610f12227c12280a10c96098c0434e23840637840b983790bfa3b4c71189a29da717f41bc8de102e6065c0c48ebd0a8a1d0c770855f0d661a34331850b0a1e19d43388fd7148e3b4c7d289c29da700cc4808ed3126a24fc49b892d01ce0edc29981e31afd3b4e6f081e915123f945518a190bc2182403188ac846f105c0b482370b46129c12e4e2380a22f347bd4b639ef208a2485c5f911be240e23f805511eb11dc273849891bf37844bf8af11bc205cc7c689a3032e05f40c4845b1d7a1d142758fe91e5e24046f089a3154214d416685531db21d1427588ed1c9218bc3038fe088b73e34166890311be236c76c874509d6157c645890b1c923cbc27f850309662d8c0a58b7f02520f4422d88f495e317e47b948d783823e6a241c48311ae23e254dcc170b3927fe0748b5891e3032408048d79bc2235c54e48ed859a)) (q (ReplayFast.packedGroup 6 0x14cc4154ffb89da16b40008d091fc223ac7eb88e09bd307440e78de89ff30ecc2274f9d80be08f47ce8cf70fc63fc627685ad00023b047e38fe111c23f5c475808b1fba02fc47281bf11b23fbe1a68fe7839e07342d680010426085402285dd1fcb23fc23f8fe38a8612727f0c089035a02fa7eec08b056a03027ebc1d1039e3f4e1fa808304cd3f1e0e781cd006201347df821311c93e76407823d047e181c02f8f9d1ba713b42d680011f7e374c7c080bf0116022447083f511d53e0619585ad037e06b447088d907f20d441a6891913522394394854517c5374e7df832b0b5a00047c08173037e112c37a88d906a20d3419b89a911ca23cc2a285fd1ba53e062768f81017e3f1604488e09f7f16b4026804b11ca0d3446c4f8189da16b47c086f5089605e40bf88dd11b2012c7c848dd8b5a000446e4fa38b5a000448b4f9d901e08f411f860709da017c7ce8447088a1bd40b98f809f3b1e8402f8f9d035a06fc0b983e50c0e13b42d6800111c20fd41fc89190abe12d423b88eb11b223fc4878f790412022c29980e504fa041c15a804511c93e76407823d047e017c7ce86f5089e3ed47d189189f6b16b4000872d0e46245c30689129f470f9427685ad00020fe41f688e1011202fc00e804b02d63dcc09488f69f3b181c2768f818abe3d9a7bcc5ad000218d447549198b5a000448c4f738b5a000446c818b11b93d9e25a84ff0b553ca627685451e513d8e2a287350b553bb60e881cf1dd93cfe3408f1f81ce0c62780c4b709193b862af84e50a8616aa769c0e90d020c7275bc27d04fe0ab411a4eb18ac215142d04e0b8f8608526f4c62704d522fe45f86a296a30d7c5a84c278e5e3f1a54fc57d02bd2a762ec85cb044d2a260408627039e07446134a198102028248fc081039e074413548e78a5e06045444139827200622cccec10002247c2cc817308be268c27688e7100f150c403445f8abe13b422f48e79d82000448f8937154213b478a8a9f1d622f0c2cc8173194e00ec6f488e311ce382c5b882811d6e24fc0658a9d08e207847b38a189d6f247c276859902e63b0465380011e2a2a7c5e1893715423ac46f488e311ce382c5b8828100762a7423881e114323c04551873d1caa140c5df4ea19a7a2d0c0828e7d8a461232705c03b0002017c03a893f01962a7423881e114320a6c7204a9d80022a726f4c91f09da16640b9804d1aca30ec044807512b605d449f491f9bd2247c4808ebd0a562f0a6f4c4e9009e3b04000859911b6201c75e89a31f8a063449f4de195ce36fa48fce0b1d8200042cc81731d7a2f0c471803d1bc2268c025891f154217c46f48a9f0e2e3a8404480ef189a33041408e7c9d4316640b9895b02f624fc03a856d01b22e5a73ec00112020cac1b0836d1cfa291c34081dd1c433c8c3504de98b3205cc77282d1127e31340bd808912b5378670588e31d823af4000859902e637840c68089127e3b9403a8a9f1c423a8473e820b01ea104c0b7816b0b1604a43478de91a8d3a86480833b01ce2f0c26d803d00023dcc0824e7d8002296a710c56d00020324067815307a2291a705cec1000216640b982cb1da6013462680891bc33af40c0895a9a5333dc60a8ef0927717fc49d4d1180963ada57dc56d1f012a260728106919720a42474599919616624f0c0f317f9232e46584f38a8613cc403c04f08fe201a48ec6b30b921ab2465cde103862404276855f194e3c5449b891d1d822a7c5508bc30a6200f446589a308bf012c2a385ab0b461cc42c880ef0112330422f8c4c9197239c46549c39a7a3c12465c5ed0abe378450c829b1c42232c37a86ff0b4e1624552491d9bc2247476988e39ec6238a48ec93709da070c6538de11d823d8c55082cb009a358c063808900be01d45e1803b1202256c072893f019614d4101891d0656088c0ea8fe70201256e6f089e0923b2f0c49f80cb120214d448e879d1bc22a742388a1903ce1d6a49fcde1138524760838e6901ca032c48e493783861d0c5c2459992623af46f0859913463b047b1891f15422a7446d81bd1e6e012c6f08a3115123f9449b832b067a33040798a5a926f00f42f381e1120214b42428a9f09de0b44654893514322a8c1418f00923f3d8c46d81bd009637842a6837b1f3e3c745e6812119e6047c54f8a470192008c6268281058a2a740ee8de10bc62a247f289c314b6286401e832f1ecd236e025854b08fe13a4403c477092d166675e8de1120214bc46d859916ee11fc274804f08ee12642ee8ec11ec62a8454f803906a61c5c465829b051e286468a8a308b3316640d581b7120214bc6f08ec11ec62a841a9880712b62a7c49b85ed0909201e1a98039120214bc27782d1100e247c49280cb0af2039408087a5168224d449f870d1af924d630c873b15dd201e01c89010a5e378440389c313c23cbc37a873b15f6155c55148db91b624ae23f84e9121311dc44c48db8b3206ac0db8de11d823d8c46d8d11153d241e20c88fd8c6a09f246dc9010a5e378427787411e5e2a74403c0391bc224040f08fe51386278450c80cb00ce039469481008b3324042978de10b322ddc23f84e9009e11dc65388990932327c2ee8ec11ec62a8454f803906a61c5c465829b051e24aa2cccde1100e16647b18aa1153a0d4c01c89010a5e37840f085e71fca2a2446d8a9f090b) (ReplayFast.packedGroup 6 0x11341f2823b11d60fbc56988f30bd62e441b389a884770ad413e41638ba2013438e85ad00020a04149829f153a02f447588e9033e09f40f588dd07ca30dc47740698b5a00040a08905004e1744101804d026a244481f890f1682204c4368c8710de1f8c07c871d00be024c47080e51fa6040c47582b504fa02f41f28069089a08ec2244141840640fc5a0881310da321c09a85ad0002244438e8163089a113c1f2814111c20fd41fc88eb1232022c15a8f7904f90506101804d00be16b40008089005e038407a810311e605041f788dd11d6067c3fc4163840601342d68001026a244481f890f10da30c464380f90e3a017c04981cf03a60a04149829f11d6022c01780bd01c2040c03480f502c623cc6e183190d06410a034c4330b5a000448888e1038e15e409880690eea1de43d3879301aa41041f283f904fa410e31a8918a0832d044098869174211240ad839b024d40fe09a85ad0002244438e890509aa167481ec575121d2f56149871d039e074c2d68001121e365401780e101ea23cc1f78bd5062536562d6800108fe23fc48284db1b2940ee0e881cf174a09a27e9c1d1039e0a4c7e9503997a22b4a81bc4c108ea121a81ac4d5039e073410a87cd0f9e2f5c453859d206713143275031839e07342f78214a05f3d14137502d8656047a815c4fd096940a63ba8779204f2064812c5ad000220f423a847b0911408e1e78464a03317bc0e781cd051e085c3e687c51686302424784c31bd1405e2f781cf039a000414782170f8a302476080831bd13fee26587e49fe303bc1bd8cc09907320c3d2445f8386117a7f1c34f0be208527b3c80f08953ca639f8b849d3f13043254ca189a2189c325481b8b5a0004247848b0a6611d440d8842988b151433a8f688c3f15947b146138fe20baa09ac4ed00be16b400081351226184c80888eb11ca08240458631057a2dc40608173038606fc0d680310042013c47d88d911c223fc7df8905121e073c0e6858301ca14cc23d81071b621e8433d8cf70bb6177410c46138b5a000409a89130c26017c27685ad0002241478a88fb0c3e0a04142828b16e223a44728173037e06e40d6861b009a392470188d911ba238437a872d0e720cac1fa80831232245c2c383b3173a0394487461f89da3c5447d85ad0002311474f861f11d20b2430d8b7115de1bd439c9017122d187e27681d1039a16b400082430c3e0ec446e891703723282622c4ed1e2a23ec2d68001120a07440e6808911c20fd47eb87df0fc62d844078c4516e20b2447482430c3e0ec446e89171943159c39c86191ecd311627685ad000205cc0df81b90156236446e861f11d2186c5778df70dea3f8c48a461f83a207341d78242826b13b402f85ad0002328447d8fef188a06b447081350f8a302430f808b120a3f5c475461f826a33dc40787c518121f1c5b08c45035a23840dc88dd0b5a06fc46c817300be13b465088fb1fde000430f89170c2616b40008ec11fae404447588e504120d347948399075e0e7c47488f7055e1874118825c9e5307440e685ad0002090c22288e907ca0fac15782751ba708c447b4135988a06e446e85ad037e236402f84ed194223ec7f7861303a2073400081351e5223a41d782430fba3fc209acc45035a23840dc88dd0b5a06fc46c817300be13b465088fb1fde000430f89170c2607440e6807b011623ac2b28ff107ea1f943ef87e30f6a2d844078fe51352151439a85a10ae6057409a8243088a23a430e8dd29fcb1c647f1c3510899311602f84ed194223ec7f780010b5a187c48b8613188a3f1c05f8027120a15947f88f630fce2454453871915b217742f58fe311fd311602f84ed194223ec7f781d1039e1f146048fe511ca01348088fe1017e238403d8c449fcb1f3c02f84ed194223ec7f780010b5a187c48b86130ac2229c2d680011ec6245438c85ed15b22412650c0010b5a187c48b861309da017c0e881cd03861cf45b8828105960b1447288e90aca3d8c2d58ca1122a243c2a185470a061f343e388ff11b234f45b0804506a6090c1cc8b7f11ba04ec0a08e689943073c0e685ad00023d8c2d589150a86151c2f688ff11b2011410b461f89da017c2d680010c3e23a47f288fb038632827f2c5ad0002187c474861309da017c3898fef1d823fec7e38ff11a121f9c47588a70c4e2b6432685dd09a23f927fdc4ed1fde16b400087c50f9e30244538ffb15b2013402788e50bde23fa80bc5ad02e606fc0dc88d911ba0ecc7948cf7101e112c7c0844e9fdf0a9414990169e5313b47e380c105823fbc472461f8c26017c0e881cd0c3e23ec14f83b104863a7e3ea87d1160630247f8461f8c26017c27681c316e20b2c47280010b5a0ae447582810c721b0411c861f03a2073c0e68ec10c4e157c7948f67122a1bd42f68649113e226c5818c09042e09ac0188e9e8c2713b402f85ad0002181c30988fb03863e7480c8ca7122e244c30688e8a0330b44800c74515dd3e7639e85651ecd184e303805f012616b40008f9d00da1dd43bc877f1032224c3099001054a0a4c80c501f809a3f7280cc4ed202f2394808c04d0b5a00047ee88eaa0031d9c27685ad000223a42af890f08ea12d423b88ff09a211ec8008d091fc23fec47588e10fca401631390038106160c26550018b5a00c4026804b1f8e239446c87cd0bde)))) (q (q (q (ReplayFast.packedGroup 6 0x403d8de912092e6e09a85ad000224440a0806911f6017c0e881cf05a21e9c5b880c111d606ac0db807b11c2237413589050afa050c5b7c4bb0b2d10be2d6800105360a0c48988eb09de1e9a093c06911f6073c0e685ad000200c402788ff024e1f34109821905020a6c14185dd0be2244c47589a909de18c474e4127826a16b40008911009e23fc29c80311a7a2d0c5eb8109024e050c482890f099e15d42cb4127826a16b4000891101262dba089c4ef1e6101a609a85ad0002244402f809300d2244c0898031009a013c00d801f0042012c7df88e511fe236429c812711ba10bc3e68b4316df16b4000890500d6133c814476f8b5a0004310862f0c62246447587090dc30fdc81d462591c2239c487442f89de10cc0e781cd0b5a0004109821905020a2c14b85dd0be22dc447588e91352067c318827d04f2197c2ed82310e4e1a342174127826a16b400089110226012c46c8199009e23fc02688e51f7e00c4034891309de024c0e3812711d20b242d6800111d214e40e781cd120a133c036861b0eea1de440c838b0f9a084c10c828b0bba3c44475438b96864092093cfbf052e0ebc5b78fc6822716b40008069122613bc09a891100be073c0e681270326071c08988e10112030405f828105920b3c0d288e911ca23641d7834d089e203c67b8213008a2ddc47f41c78b5a00043124113800216b402f8069122613bc3d388eb07ea04d44888127032607440e98113065604dc472828b069e0d0419a834d135223bc47988d9041603cc346832505ba23dc1cf81250896399c1c5413784063222089c0010b5a017c034891309de1e9c47583f502aa04d44888127032604c40a08433026e239410182cf0bf2322406380c1038e009c1b88113120a23bc24e903d11fe133c61b41378b5a00043b78904824f00042d6805f00d2244c27787a711d604d448888dd024e23941458ef311c2234c0c386e1026e2412469c5ad00020cac1a08335069a23bc47988d901e636923d3c08b057a03023b7c28b026d1b8609a85ad00022444034891309de189638d87150e1226a448b89190bea310a093c8dd0b5a0004034891309de04d4488805f0126080c16785f91912404406380c1065605cc0cf807b11c224142be806b0eea1e9c09386f50e363c244d4412787ea07440e785ad000204dc14288e90c36196c310862f04de24643f287e70fc61ed4469880f02ba1b842248389024d04de1fa8ba51fad01a609a85ad0002244402f8093039e1c7403481730332064c0c388d911ba2384025808901de050405e80bf0502133427488ff026e23944878cc101b21294195837106ca052c47788f3025217663b788f6826f237438e85ef026e3fbc3e687cf1686229c32785ad000224140358779103240da09bc5ad00020cac1a08dc511dd01a609a85ad0002244438e81d103a601a41958fbf0282176447282a5069a0d3c1a0833511b226a447788f3041603cc3468e6f064a36941f282dd11ba23dc1cf844b1022202c5eb8805071604dc58989048bb304d42d68001122201a47df814106561c740e881cf040617645d9822b04520b0415a81f111d62e6c4d490391d9a00bc312890509aa40f42ce886f0fc63f5c13488e107de03d4479503d8b5a000481e46258c4218942ed868912313b362d680011d9a241281cc32b0e3a07440e785ad000217540158905121e189c33a8d950d5e21bc2a687e311b209a419b83e5064e23ca5cdc0010b5a01a41958fbf040604d44888bb304560ad44758229058207c447485d902821c740e881cf06a20ce446c88f301e6369446e83af120a189c766802f0baa1744823844b173609a2766c4d500f602246f488e10fca15f44384bb39f7e080c2ec832b0e3a07440e785ad000217742e585c90bfe17f447f891509b60d4419c88d911e63b340798e5d172223ac03d83e504ce40e448245d9865616b40008281053e388c11188e90bfa07ac48a834511dd01a609a85ad0002244438e805f00d223640258141207e21bc5a08cf71026243c5d985d50ba2176423f802b004e23fc48284db0aea3fbc4729047089a0a0414f8a9d017a23a40f581b111de30dc46e50478b5a00041f2823b11d60fbc4798e6386ca2e425d9c1350b5a0004488806911b2012c0a0903f10de33dc02f8bb311fe398c4728fef854a40c2731c5ad00d2236409a80011222012c0a0903f10de33dc60a886d116e243c823805f176623fc5a088130e3a080c73185eb13520df4115822905020b0422788e903e20ebc5e681b111b9398e10190470b5a000402f8bb311fe04d4488804b02821c747f78e6311e62d3c4d4837d045608a416080bb179a07c2731c04b01e60d9473150478b5a000402f8bb311fe04d4488804b02821c742ee8fef208a23942fe8915169e23cc07983651cba02b46605045839e073415282149fdf04d42d680011222136c38e805f1fde40c432788e52022410631389049767012c0e781cd09d2152c24e8fef1766177410a88e4828316b40008529121e14ac29688ff135211fc2fd84e9093901a609a85ad00022444034852f121d01a62d68001039e073481f886f19ee01a447282a5042a40c47e385dd0bda23fc4d4847f09d2152424e40698b5a000409a8911207e243c5a0881310de305438e805f040605042ea85d108fe00ac01388ff120a136c2ba806902c6) (ReplayFast.packedGroup 6 0x2464312857f122613bc16881130bea1d045b888dd0d56114409282f704ae241447480830506300a036c049065601a447d81350b5a0004488805f03a2073c0e6806d122613bc168893d0f4e2dc406088e511d606f40db807b0046236446e835306762e6c49a89a911e623a448b8f071cde10bc1dd860707ca316c121406d80920cac03488fb0b5a000402f806d122a02b446c83530696239447782cb18da19041c540ad8b5a000448a832b037a02b466047c3800216b45ee88eb040600bc82080aa815b06f42d68001004603cc05e88f305960cf4472406d8b5a0004024832b00d223ec71688e5015a0ae4475806d09d202ec47f862511b233045e680f311de1dd619788f28c4b16b4000833b008a23cc80b80af9d922382036c06d000216b403488fb015a0ae44758e2d11ca0124195805f017e06ac0de845511c2236419d88f31cde00ac312406d800216b403488fb015a0ae4475806d026a244403d8027011202bc5d2890511c205143f284d50c4e15f447f86178ee6132a056c06d026a16b4000891100be185c03d808b0112241447588e109aa189c2be8de90fca132c0568b7109d223fc3b9c47b121d02b604488e1000216b404588eb004e01a447d8e2d11ca06f405688d90c4b051447f8045202d185e03488fb1c5a239403681350b5a0004488814100be073c0e680bd018206f426684e911b223fc02285ef042e08f63e68b43091e243c108c47b120901b609a85ad000224440a08049065601a447d805f050201b44d48e2d11ca0a3c14d820f11d623a45ee8d09037a06dc26684e911b2237447f833b068e23cc4778411079e119c37a8737121e241448b847b0aea35f44368af30422123a036c28100920cac03488fb00be16b4000806d017a03040de88d906a60d2c47288ef18da08f41c5c1eb11d101b6140832b0b5a00040458025004623ac144828f11d223947118c6d0b9207ac47783331d5e23ca024c06911f616b402488d9037a01b447282cb06ee3442055cbd3174901b600085ad00922364025806911f6017c0de8bdd11d6073c0e6806d11fe11fc274814516e202fc48a828105a2244c5d285ed1c1501b600085ad00922364025806911f6017c0de8bdd11d604d4488806d05020b4448984db0bde40c43e287cf1812229c48286271bd2193c041871711c23fc44d4406d8b5a00045b880bd09de241403d8913051e37a43e19030809304d42d6800112223c240a0805f00d223ec05588e91946244c1628093120a135403687750ef21dfc40a87731032224c788838b11ca080c716903d122a1c5c2ce886f10da305464388b7009223fc2f58bf90d46189461d8bdd094e23ac75986270c2d18962f58c150b5a000447482c50356238431284a7015a3acc093861791de191c33386168c4b1f8c0e881cf0182404403d862704de20ec204840308f61a1a024c8e501260004240893b009218921c5c2c51e2216b40008ca3122613540a0838b11fe11fc27481451a12245447587170bda0a3c81a438b839e073402285ef07161f3410c502591fe3cc602290189e2305cc0c08fc518993c262d6800100be04d4488806911f602ac4748ca31226024c0e781cd0062013402788e511fe14e426d85ef04321f345a1806d0eea1de4813890499470b140e781cd0b5a00042778b71127a23945cd8031009e23fc31287a119ee08642f889a90c363c1a5cdc2c509de2dc40db88dd035623840e881cf0b5a00040a08d09018223ac03d89051e5e24d42be86f50e5e245c48c8d7d081218a481740ab80d223ec2d68001047202ac472804d04060b2c32089131dde24c62fc8f0c8c8316b4000806911f638b448a8135122201340a082cb00be1c5c320823d018119062d680010116022447588e105120604766423d8b5a000403488fb1c5a245427488ff0bd6133409a89110e2e01340a082cb0406017c05e8173126240f42ce886f182a049c327823d0c8d049e2d680010c42189c31188eb1c562462055c06911f604d42d680011222017c0558173031a060446e88e10112044c489829b024e133427488ff0a7201142f790310f9a1f3c5a188a7091e241480c84c111d6193c10482b9197e1c14821412780d223ec09a85ad0002244402f80bf16e200c402782b911fe23ac29c84db1e1102ae03488fb00be07440e785ad0002049c2178b9b008a23fc274864100f6022c48288eb015637a413589130c520b442fb8c27123102ae2d68001024e2e6c02288ff08fe13a40a2891500be10bc03488fb039e07343f287e117ae2c0c05582151dc617b448941458a9217ec24e40ab824e16b40008b9b008a23fc27486410112238409a8911120a15f402f842f028201a447d81b7015623740a28913126a328c48b86f51af9051604488e1026a16b40008911120a15f404588eb03a2073c0e68ba509aa3b343f087df0b2e2c0c5b081448c83017c21781350b5a0004488814100d223ec0e881cf039a030405f82d1057206ac0db891311d6238446e890509aa189c2be808304d61f943f087df17ae2c0c5b0859d0b2e051610a8641028a090a5cdc05f024e10bc09a85ad000224440a0806911f6073c0e682130f9a1f1469e8bd7181204243128bdd11d62e6c26684ef09d2244c47f8f09a03224125cdc0010b5a01a447d805f17ba23ac5cd8913174a02fa312c5ad000206ac3124ba58b5a)) (q (ReplayFast.packedGroup 6 0x2e562d6800117292e6e2d68001086a23a403b808911c224140e389110afa2f540118025003601ec09b88fb03a2073c0b981bd11b22e6c489828f09aa189c4728e2d122a1c5c2ce886f0fc609bc5cac3e50812100c48c861391e61a3c7064435826e23ec2d6800105120a0c489893d11c9071e09b88fb0b5a00042768f150386244c653828911d104de0e881cf039a074c2d68001038e24442768435026e0a0414982850516244c47488e5009a080c64485f90656089c0f588ef172a01ec03b861b018e196c0dc81bf0c42237446c826f0756033430987e0972b10d409b828b11ca01342d68001050a23a40e3891109da324a21ec089196510d61fa8fc51c2904de5ca8fbf065616b400081c7122213b402481d1039a3e743ef8b61026e10f412088e9086a238403b8fe0886b16b40bf817911b23e4446e41379f3a1f943da8b951f7e0cac2d68001038e244409b80890046241447085ad0002243c80880e511b206fc66041379f3a1f7c5b087e118621f943da8b951aba3efc2d68001038e2444276804903a207344828435005e11e423f88ff121e04dc489862709a2400c4708fe100ea01dc46e88e9075e090221ac5ad0002038421a88e12022243a6aec5ad0002080c10588e5066a23ca09bcfbf06563e6409b88e4972b16b40008e6b11c22e547eb8904972b16b45ca88d90002243c73588e101ca05fc6ae8e150fca1ed448290118106160c0af4f9d8b5a00047ce4e6b9aba38545ca85ad0002071c48884ed120a3c243f087e31606203c7e38fe1202201dc46e8f731cd623a2808c4ed1f6b01d47f04e098b12382270ac5ad0002071c48883e507de0fd41fb88f311c2246407a81ad1c292e566ae85ad0002071c48881bf172a0f941f783f507ee23cc470891901ea38525cac5ad0002071c4888547037e012c27681cd03a63ed447080ef1752032406c80db0a12237447785ab07561bd45ca82ea9f6b357402585ad0002071c48884ed037e02fc2a38fb5120937560e781d30b5a000407080f31ba93ed60aa84ed009207440e685ad00023f5c3ef855f00ee2d842d185ab11d216447da82449abb16b4000890f038e2444276807b00360224011890511c2157c2c18fd707ea1f943f187b5101e3f4c46c81bf1752151c06c80db0b56237447786f51ab93f4e0bf80e502bd375618988f2838f16b400081c702e6064c46e819911b2061c470808901de3f4c47f8c99009607440e780d90232153427e89150e36241403a8c4d017e052c14084ef0252244c47b86270bd6193c1f48dd49fa7012c23f84e9005e1734766c54b0939071e2d68001038e326447f890509aa2ddc4894c998b5a0004267890497ab16b40008141009e012c47f853911b1071e2d68001038e243a5d9c3131ae2040a0e3c5ad0002071c482443986562ecc711443581c2073c0e985ad000203d407788f311b20fbc19b8312838f16b4000843509d223fc0e389130e3a0a4c21c88e5009a050481e859d10de1f8c60a8f091fa632641f283ef07ee23842f588f3123226a407a868906ce2e4221ac5ad0002071c48982930e3a10e4472804d02823b3410180491fe221bc64988e9086a2f527f8c04d028216b4000859d207a241221ac29303a207342d680010fae1f8c12084351f3b3c244824bd58e3a0a4c0a0804903a2073440a88e117aa21bc3eb8241075e237462dc0751de5071e27781c70b5a000421c88e5009a13bc2fc8203059e316c47f8c890656050402481d1039a241481e847b0b3a21bc43487d71f3a23a414282450ede181c32d4f9d859e324c30d807b0cb618844184f69839e074c1f780e70625316e23f8bb0887316b4000828b18b6050421c88ff08fe13a40a289151ed2244c2fb8baf09e93da61a7871b0bda3f7c3e7904488730a2c62d81410b5a00047b48913087224127ccc5ad00020cac1a0834f069a0cd447789a911b223cc228c54d08a13da6277828b18b605042d68001120a15d40e3859d10de33dc3f18f0907ca0fbc1fb88f312323da47eb820b0d1e0cac1a688e1064e03c446c4f698516316c0a081cf039a16b440a88e10426085402285f111b226a40d2854d19e5316e2d680010062013c0258fbf1f8e23fc46c87cd0a5634f45a18bd7020e147c291859d091e1c7438a87090bba244c48b891909de310a40ac3f50af2368221cc6270e3a0a4c2f78c5b15a6229444d8bd71812205478484390b393c460e18f9c8fa3189c0e881cd048a1f443ed8c09114e37a425e864a9e1307440e78267099209a2783c6f50cad3ace407844e9d571c541a681991b4d1b2636486a29c171f643e88bd7181220542ca4da98986206a6afc5451ed132661498ad3097a37a2635c5450e521ac22cfc1990b3d316e7f785ef185730ac3e74bdd8c4e07440e68bdc980706047554bdd8c1a09143e887db1812229c6f484bd0c992f463278bd11bd1224e6418102903332643e7481583a2073c26284c704d519060e881cf0f9a1f145eb8c0904d612f426385968c4b357c08444518bea3e62217c3651b510e2e4098448826b0dec4d441138b8e1bc2056c20718d501b63828bf480d313bc1688934809304d402f81d1039e16b4000891100d223ec024832b00da0134027801b003e007402588e511fe23641a9833b068e26a447988ef1d921a34737832511c2314c63583e5082a37fc0c088f711d6) (ReplayFast.packedGroup 6 0x12041b2836711b224542a985eb17f230742928663020603242884ba5816216b40008913120a1344054808b009a0ad46268173041211341f2823b0c42171c31a864f045624642f583f313520d9c479443981520ad405885ad000210e44894b9b834a1fe25b7c54d0cea1442058c0b109de02a4598804d09663f72597c42704f91e360e881cd052e317a058c0a9057a13bc02481d1039a16b400088e5011618c4104827904fa0f9405888fb0f1a31340608d1502e612cc03a88e915de237414b86f5075e2cbc120478d81520af4318808b041209e413e80b111f613bc2d680010062013c0258fbf11fe23643c68b6f02e632ac7b9478d81520af4318808b041209e413e80b111f601240e881cd0b5a000430386190c36245c47483b1052e09243c68fc696df073c0e685ad00022bbc32d86f50bba17d410c89150f9a1f3c29e8d3d188e041c49ec6a11277149448740b18152022c15e84ef0b5a3d0c20688d9016208d23e8c5431f511f0e57088c68c8330c443644f58e3e1ae436941c78bd62f9a09bc1cf039a3f8a05cc2d11d3902ce384903a815707440e68c8c815316b400088eb026e23ec0e380b31c5a245405584cd09de13b42748913122223fc2f58717015206ac47089050106189c5e840a98b5a000409b88fb016638b448a80ab09de244c27689110e2e13a447f85eb0596013462684cd009a009c01180a90f8502ae2d68001026e23ec0598e2d122a0b2c101804903a2073405c8d631ab22dc404489051276238449e807500ee23fc5ca891311ba23a42688f090bd6189c3ef80ab16c21bd41208399076a11b41b588ee817316b4000813711f602cc716891502e6070c0de81b70356244446c88dd11c22f5405c85dd0bf217fc48988ff0e2e136c7f8886f182a410432740b9859601340e781d30b5a00047118b5106560dac47988ef01c6100c0668bb2816704dc47d85ad000202e448984ef05a205144888bd51dca24d448288dd122e155c05981730356190447085dd184e246420486fb1e123d1458940b38b5a000409b88fb11ca02cc05c8913028a244477288dd09de0b4449a89170aae24145ea804903a207346548ee3018a3c7447484af004e24541dd84f50e1a090447f8c991c1519062d68001026e23ec47280b30172244c0a289111dca237427782d1126a245c2ab890517aa05cc0de81ab11b223843f3857d0f9a19045eb8b6e828b13bc78a40b991ca02cc2d680010172244427687dd0fa2051447f84d11209051605984ed0fba04dc47d81c3039e07342d6800108fe150c0a28497122a2e6c10a87e706560cf446c8617023d2e6e3e28c09174a330a3eec5ad000217bc2f687dc8fa304dc47d81c309da01242d68001194e241422f88e911b21f4430689170e7a15942d585290a8640923f3c1cf039a16b40008217042a01141a987dd91fe0efc4d440b98172239230bc0f311e511666628312826b106c37840b9816616b40008905026a26a405c88ff08fe13a40a240b98b5a00044828135135213545ea813711f63cc405c88d9086b06f41bd8d10877f11fc0a241358c4e135405981cf039a16b42f687170c9e227c44d8b03181208541958353026a236205cc5ad000204dc47d82c511d2241426a8bd5016601240e881cd0bde3cc43e888d90c0e183448b80b90732116412087dd026902e609b88fb037a16b400089050c4e135405981cf039a02e410a832b026a1f9c453864f0dea1c5c4d4856b1f8104d609b88fb037a37a404180fb11c102e631384d50f8a1f3c60488a71e12193c1f286f50e2e04d423440b3826e23ec02481d1039e07342d680010062013c47f83bf05a20b1405c80b3122623a42f782170f8e2d8412286070c1a245c4828f1109a240645ea8910877f16b402588d90002013c47f8031039e07341df89130bde085c3e687c51686302448284d11b5237a21dfc13711f610d461389190b5a00041df891117aa13bc02588d9003a00c40e781cd120a3b9449a862911ba245c0c685570df61904589821310de0cac1a9833b0fc626a44798f0907ca39ba21ac5ad0002013c47f83bf122232645ea803103a2073c0e685dd042e1f343e28b431812123c48284c3098209aa1dfc4ef026e3c5447d42f78dee245a0e3c0010b5a23ac09b88fb050210d40e388e505060a3c474891309de3d0c46c80b1877e329c00e801f0b5a00040e180b11222328c195834706a60cec47789a911e60f3c3a0868d1cde17d435583251bfe0bdc12b43bf89de01dc06041c7850204dc47d85ad000201341018e2d122a071c1f28b9b11c22e5420484030802038448c88f311ee1a3c5a8835f01e6304462985f90bfe243c46c81f111de244c47f853d0c2e0efc232846702e6070c0db86f5122223742bc84db019a224a5cdc13711f601341408b9a838f04dc47d804d0502071c4708b9b8356313230bc5ad00020cac1a58c6d03d623ba0e3c04d0406185c01780e1050204dc47d81d1039e16b40008c4d038e24f448281731222244c041857d0c4e057c5ed826e8c2f16b4000813711f638b448a804d0502172c23f8e2316a223fc482890f065623cc62681c7127a160c340817312222fe44894435800216b4475813711f607440e7807b01120094011890511c2071c488857d086a23a403b8b9b1dc6329c48984cd09d20a3c31388ff11ca2e5413786170fc9))) (q (q (ReplayFast.packedGroup 6 0x29274ec4c916f539ae0d081529c9714c438c8b4e9c4706a407d4e1581ce3502706c3f715fd2f4e5b7862717a5382e23d857519ab189c66a4db780922f5c2ce8575013136a67ae87e496f301fc2be8b789b0706147534cc5854e073c0e685ef1989358e2a58e829abb065c01f80a499df073c0e685f1198b010c10b4cc38c52247a659c7091951189631282ee9193073c0e681d305320edc4644ca98af61672651c1cf03a61bd439d872f1f46246433384050cfe36dc34e4c8d859a13ac7514c578d02315c0b14c858df2191a62fc74306f61aca054c2ad0151312e62a8318984f01fc0524bf58092136404c4be781ea39725edc0d911b92f566e188e0878b0f141714bb38c1a0edc1214ba58e522ef25b7c0811bd1232617688c904252a760c78ff891a707440e68065077609023f3c371060d1f7602180a68f1b158c28847738aae166a21cc57b0e02167218fc1d1039a0ebc6c1427b83a2073403283b50481093e38586670d45058e0e781d31e7d03de34083188177153409040b18bda0d3c82240a9881a09ea024c0a911f603dc47280b10b5a00044898049009e23fc7df8fef0f9a2d0c2f7804b11b200c405d4141862604de073890e81530734024803101ee239405885ad0002244c02788ff0bde073c0548209003a012c46c80ab04321f345a180bb920a134405bc773103502ae2d6800106560cec1a988f31c9626a2024c0f711ca02c42d68001122602a4104808b0282012447d82b9120e2464055891117aa02dc26684e911fe17bc4828c9f1e6e15ec0b988d90b3a011443788290ee6123a05bc04911f602a415c808b018a06ac470817301ee239405885ad0002244c3ee80ab12222f5410489071232050468a890511d2049c26a829b19de01b2055c163015101260a080f711ca02a402485ad000202ac48884ed063e05cc0dc81bf11ba23641a68d150f1a23a2055c0f711ca02c42d68001122602a405b87dd063e05cc5d280b7063e05cc07b88e5016216b400089130fba2f540558919054a050482287e7069e23644d481a5077e238447f857f120a32642ce8c171a6502de055891901ee239405885ad0002244c15281cf039a133427488ff0bde02dc10b9045026e01141a089a911b223bc25284a301b62dba05bc5ad00021f3c4538d33120902ae07b88e5016216b40008913054a02a4104808b039e073431a824f09da13a448888ff0bde2a7413e80bb01561f545818217208a04dc0228341087102ae2d680010152022c10486350162244c07b88e5049e13b448884e911fe2a7413e82af11d202dc05d85ef054a01240e881cd0156090446988ef07320ebc0cc84a511ba236406b8152953b0a942d68001085210b447988e1066a2f8458d8fee849f02a431a80f711ca02c42d6800112261f7418f8173049e244454e8ba58f8e2d844698d1511d1234e5ea80f711ca02c42d6800112260a940a0804903a2073412083af11ba24144699034953b1f7415285ad000241143f3832b066a0d3c46c88f3135210a4400c0f31cdd0c7e07b88e5016216b400089130fba0a94054808b018a02fc15788e9063e1f5458190450fce0d041a7843991b223bc5e689a8863f03dc47280b10b5a000448982a5009207440e68241075e01d446e424f81ee239405885ad0002244c152814101520824045804902e606e40df88dd11b20d347f3878d19ee23a440782af190a11320a0c0f711ca02c42d68001122602a402481d1039a1bd412789a9028223ec152871d0e26244448b84ed0a8a34542b28bbf11d23d8c46e83af037e090446c87d5069a2c0c7f34141816216b400089130152082404582b9120e246438281411221093e05885ad0002244c054808b0e321c5c47d891102c70ae40a0c4ed0386031207bc0b10b5a000448980a9011601340b188fb1c5a245407b8717122213b46b240f7816216b4000891300b623fc0b188fb1c5a24542f5814101520ad402681cf03a603dc64e8b5106560ddc47988d9121e1a040738c57063103de07b85ad0002058c47d8e2d122a050405482b5009a082404581cf03a6172c2e3802f04fa09e465f80e107ca104420c840d11c223cc48c824f046a19fc68480bd063a133427681730ffe24445eb8bf481ef058c47d80a9056a0134104808b189631b454e8c110b8e0ddc0178cbf01ed058e0a080a9056a013405885ad0002244c104808b039e074c0b18c4b18da2a742ee85c70bfa0cac017827d122a038418f83e50e3223cc1898801188e2d3c4874163828216b4000805b11fe013405889130152058c37a87190e3a1c4c38389a91222245c48c85450bfa1a2435484ed0ce63f7403b81f0828316b4000805b11fe02a415a804d0116050448884ed018a06fc46c8533121d058e05482b5009a02c42d680011226022c02481d1039a3134482817309a2058c6498fdd11d201d414f88dd075e09043ec87d717ae203c7f8844f08963e044884163816216b40008913120a1344054808b009a0ad46268173041213b425484a50946244481e859d10de21b44348b41182a321c61888b7102610e4487847b174a058c4798bb31c46171c2fe827d122a10a45fc8bd18cfa24620b1c439009a02c42d68001122602a4104808b17a20384074802f02c623825e8c0a90412022c0e781d316b20c4c34183e5123208ee31a823a976716b4000890f1222) (ReplayFast.packedGroup 6 0x63c4708f8911b930d62d6800107ca0fcc1f883ef1232238447580ef0b1206a46dd4c1b888a20345fccc31127910ee5fc843a98330fc44704bf98bfa26a42ff85f90b9617342ee85ad016623641b888d500020144482891311fe245415484d90e322f4c475888d11c22cbc2268813101a229c5a08c310c9e37542628be71222151c7414be78a6e1672446c0ef1dd510ee2d680b311b20dc446a8001040601444828229045607ac14088e9122a10ec59788e101de371446e831f075e01943ec87d7185e203c227888d050223542d680011bba020438e88eb056e244a597c3e50b5a00041fc83f1123223cc34780f3172110ee2d680b311b20dc402889150002080c11481eb11d208ac14088d5087611344078811101a1f5c3f18bd718620c7c7848dd511ba23ac6e280d7056e238408b811d1226243c0da852909b2160c2ce8910887716b405988d906e2014448a828111aa000421d8445101e20343eb87e318620c7c7848dd511ba23ac06b82b7022e244c0da871d122124f60e781d30b5a000449dc31312760c5248ac8d50b5a00040c1819b11c222367118910887716b400083af0762237448b80d7087630d4488443b8ae21bd42d680010e3a1c6c4898e3313510e261618dd6816723547b981950b5a000405985dd0bfa17e42ff8915122623fc29e82a90e32137c13c8b371052029424784c3120909e646a85ad00021e8445d893d1a8102ce10188d51ee606542d6800104f202cc470838911e610ec44685db0c421d2c370891907f240ec22688eb101e18c459b8905122601fc26c80a4911b23540ca85ad0002174423f802711fe241448784d300fe160c07285331a821e843cd8b37174202947e9828105220f9436fc27d11d50e2605988e111aa3dcc0e781d30b5a000407183f106261ffc69e8d41121e0e2429985f388fe23fa21dc0b311c209e410188d51ee606542d6800107ce24643a585db08fe243c47f890501ca14cc269807f0b0635043d0879b166e2e84052843b1fa50f9e2d680010dbd02ce13c820311aa3dcc0ca85ad00020f9c47980b30bb61d2c48c85f30dbf1c2436f89108be71b842d680010be62412370c8d50b5a00041548291122618c447545f38c4216b400085f30dc223aa36fc6f50e0626a41b38e1c8be7188407a820311aa16b40008631011e109c70f891317ce2e44474870709b201541b3835911fe245447785eb0752306a1f6cc19089d02ce2d6800107ce23cc07a8279040623547b9819508f2174423f802711fe2414487853309a602cc48886df07da23ac2138b2f12262e441b389150e3217ca36fc0270ba2080c46a85ad00020aa41488913165e23aa2f9c8d509a603d41018f73032a16b400083ed11d6109c5978e1f1722244c47483590bd623bc24783a910523aca1f6c8d50b5a00040408a89014a244c3c28c091f3a330c1f289190b121cb437840b391aa16b4000890508fe23fc269890f0a66009c2e8847907ce23cc1018f73032a08342ba83ed1a82149405989150e362fe44898b2f11d60a440408b7a816716b40008905004203d410183671cde08ac1f2842708560a0447589190c5202ca1f6c8d5032a16b400087a10f4a20a45a084891036167423a871d0e36207444685f287cf23547b98195041a073c0e985ad0002243c073838908f2174423f802b004e0fb447f89050a2e1a042698d410f421e6c3d287d7105231545a0848910360c4c7b4847507ca0f9c475881d11ee370c4468281055617cc474831f11ba04a40b581a312221c746ca438981ce09e410188d51ee6073c0e985ad0002176c36f838906251d2e46a85ad00023de431789050522244c26c8a888dbf0fbc1f98f3e84f316b4000867b04f223cc48783ed91aa3dcc0e781d30b5a0004073831907131ffc69e8d410a5214cc80788fe84f3173c33d820311aa3dcc0ca85ad00021a343478915121e246429a870307da244c3a58f8111c203942c283f91a821134224879b05020a741488ba115fa23a44758fd302b61b7c03d83891ba609e27c0c5cf040623542d6800101ea3e0410f474b8b5a00041f689130d1a245429a85cf040623547b9880f10221f8c69e8d4101ca23843a58f81852223ac0478b2e8e971a3c48c85cf040623542d680011f022cbc3a54f8599862412597c2b7165d3e0646a85ad0002023c3a5c905198623aa1f6c5ad00021a3448a868f12321c0c29a867b11aa3dcc0ca82a91f023e146a080e511c2087c40688b70d4217ac47f80550e95087e2d680010d1a245434789190e06173c2ea8203089e11341f283ed07ee23dc475808f04fa0aac01788e9043e0ea419082dd11dd3e1646a82a90b5a000434689150d1e246438185d50cf61e946438c47101a1a8422685eb07f20fdc47f88e111d601540478be69f032354154819501c203d46a088e1190e0fe44068fe491ab01242d6800111a93dce01885ad000201043a588fe9ebb0fa41f68f3f9ef224623a5c5ad000224142ff847f032a11dc4818f85121e21fc24c89130a52150c28084fd0a06245426684a705521c6448885750b3a21bc4368b410fc630c44098b6f02c6113c47588f307321d2c47783591d9e0c0447482dd073a23da3a5c399086616b400083ad0736245c47b86d90dae1ae43a54f3189d6310a174c69d05d2113a78ac2a304253c4614a8a889d4f134c2448ea38986)) (q (ReplayFast.packedGroup 6 0x1fea5dcc189117f01940514313800216b413b88eb07fe080c05988fb197a08ac5a889a906ee23cc46c83130f161f8461887fb82c6243a3c5c62111aa16b4000891f12091b7e04089048c272dbc48243138406089c05988fb04560dac0f885ad000223bc1bb88d916a223cc65e89a904ee23ac1ff88d500920c4c4898099121e189c48f87fb02c50c4e2d68001016623ec5a88ca311e509de10180b311f623540e781d30b5a000415986df197e238466788f3197a26a413b89130bf22ee47c68c4906d623640f8817d01c62f5418987ff1a7a243c29a81070082240c47f4277816623ec10182b3197a26a42d68001120a16b400080b311f61b7c66788f30566080c65f88e104c210ec48c82770456089c1bb836b11b207c45ea861284ef235405988fb0566080c36f8cbf11c201fc5fa85ad0002333c47983ff0bfe23fc13b837711b205f407180410a7a1e2c05242778b5a00042ff88ff0bba02cc47d82b30dbe080c65f88e1199e23cc21d8919083209dc46a8bf507fe07340e98223182e2eb40f5824d11ee23bc23386f50e4a1cc448b89110cce0e9429b88be982f16b400088e903e208d41de846508ce05cc37a87250e62245c488860d0afa2b6460b8be6999f0acc101835f16a210442e48b91004609f221dc40708751b7e05988fb056609841ff8203039e074c2d680010c4217442e38f790c6208ac1138b511232244c1bb837906d623cc46c89a903e219fc36f831506322f540708eeb11c11b7e37f88d501662fd402480990b5a00043fe87ff182a2f5c32785eb11fe403c48785290a86160448885d9832e16721ffc203016623ec02481cf03a616b40008281153e1b7c47086e111e6306c1158379135217644758cbf082e023c31085d11ef218c413a802f01322464489823101c2243c37f867f11ee0c642c083ff19a1176605988fb04060a0436f88e1183608ac1bc89a90b5a000437088f311aa01240e881cf03a60a5448985d90c4218bc04c89190102101433f83150ff609ba2ecc5ad0002235414a8913016623ec10182810dbe238460d822b06f226a454f8dd111de1b8447985d911b2328e05988fb0b5a000430d88ed191a328c29d891098370a0410188d50b5a00042e385f9197e244c14a88ea8dc3080c1af8b510b92351a36fc0b311f62a7c140820311aa16b400086e107ca2f54479835f16a23ddc2e485c712262e4414a80230dbd2f562d6800107fa101c20188f7123223ac7bc8bac953f080c46a85ad000223a41508287122623ac2fc8bb918920dac0f846e18b5a176446c88d502fa0a0410180b311f601240e781d30002026403f86e1122617e45dc822716a20dac47981f101c6186c1898c8d0ffe24443da8a9e8dc316b42ec88d90502080c05988fb11aa0004150829511d223ac74289a90c26246421d88f306be2d4420885c90b8e09f401180ac8c2700042d688eb040602cc47d890708323de40118bad11ee184c46a807f02fa073c0e985ad0002038c18987ff0f6a057c0ab857d024a244446e81bb0e6234da2ecc281040602cc47d88d5009216b40008f8d06ee244c115822317ea0a8414a85dd0b92171c2fe85ff11d223ac4d488ff03d632c45d68cbf11de23cc47b88e107fa026421d8919083209dc126846508ce05cc0e086f50e4a244448b857d0a6e2f9c5f8824e8877073c0e986ff0c46161c33f86e3199e0c52217c8d50b5a000414082a91c06244a10fc19d085d02ce21d85ad0166236446a80010406014448288ef183624440cd84d7043e0a04154829d05221b8448988e911d617e46ed8d951ea6399437a83651352139c47988ff0a6e176449e87ff18aa2f5c4048ca9089224641d68721122d17661f283f117a9087e46a85ad0002306c488819b087623bc48280b311b201441018da10bb223ac0408dc51b2a244c38e8de90c4e36ec3f1903b11c2203c1f283ef01de23cc10f8b909b8b23540cd85ad01662364000837d06ca26a447983ef1dda3024404871b089936561148e5903e117666d088d5033616b405988d900a2080c0e780011b2a244c15b8ddb0ede08ac37a83651b7623cc4708dc3084617644874d9591aa066c2d680b311b2014410180010e3a36ec470888d0ba211fc47f890f0a5636545a08813089a113c1f283a91b860aac4744dbb91aa135c0cd85ad01662364000807f0afa2cbc226881117ae1ed42ce815f0a32243a6d0c8d509ae066c2d680b311b2014410180010bba172c2fe85f90bfe26a448988ff0e3614dc5e988eb111a23842be8b2f1b41306e2d68001120a02cc46c8051040623546dd8c1b0bba172c2fe85f91352244c26c871917a623ac44688e1030601fc597844d101e20444068c150f6a22dc32784c502be243c28c8e769b7723542d6800105520a74148891311d223ac2758e64983710ec2d6800111de241405988d911aa36ec60d88e1030601fc5978dc511e6243c2c18c329b8b23842d68001120a014410188d500920d940798e591d9e244c04884d9005e11e46e2890e965f16b40008b2f07e20d944794dc58b06235403f85ad000230cc47983651cb23b3c48988eb0c4e3fec7844c33839e074c074815f18660c4a60dc5ad0166236402888d50002388c1b288f3186a3e2446e818f0756306a6ddc43b0b5a000447780b311b2014410188d511d207c41d4822906ca23cc61a8c1b0306) (ReplayFast.packedGroup 6 0x1e146048cc3123e2464310872f11d909be46a80810b5a000411089130bf2009c02a88ff00a2236405b89110a7200840188203016623ec13788ed0bb61bd43a0872f0e7619ec4d48919122e18a413b8667117a1a72137c8d5010216b40008221122602dc488802700aa23fc02888d9003a00c410180b311f607440e786210b9e18bc48c82770fca09bc5ca840511c2120c47942778af614e446a819709ba34f45eb84cb02121674708847b019a1bec2ae884110c1088646a85ad004e014446c8001016e24440cb805511fe137401880b3009202645b780490166026447d8027006223542d6805111b2000405b8911032e015447f84dd062614e400e801b0406241c48c8705195221b46438107024e173c3f1813711e5049e00d85ad000232fc463827d11c237fc07188f2816f00042d6822111d602cc47d80270036007402888d911aa049c0be88e101f624640c488dd02e6015447f80490132159c26980810c5202dc48984eb0e8a3cbc747890f11d215cc23d828709961f9466140b791aa16b4000802700aa23fc02480b30132134c11088eb11f6006c00e805111b2049c0be88e101f624640108031040618e414a863719861f943f08b43186202dc2d680010bba17ac2ed89a90cf61a3460b88f2844302cc47d8027003600742d6805111b22354093817d11c203ec48c800100aa23fc10182b3197e173c2e386311e26120c489890f135223cc29a85eb0dfe315a093c5ad0002009c02a88ff00a2236400e801b0062080c05988fb11aa012417b83fb12262fd413b89190626206c2ee85c90bfa08844d48099024e0ffc14a8c1b11d62384056843b11e52a266b88106862723542d6800105020acc18988ea903702cc47d8203004e00c400d801d0b5a000402a88ff07f6244c46a8bf504ee246417b80490132049c40d8a8916df3c444754a898042176c33d801b0b5a00044638cbf04fa23841f28dff0b0e1b8c4798bf91199206e05988fb0406009c018801b003a16b4000805511fe0fec48988d517ea09dc17b805111b2173c31b8f13135214f42f5890f18ae23cc3f1c35f01590ffe46a864f114a2d0c6178ea310350fee47d88d5009216b400085f9059a13ac64687450cbe18c431788eb0132246430d808109a623a41438da919850bde47d85ad00021bd41fd89130bf20b34275865f0b9e18bc789891913523b6417b43fb8dea23ec46a85ad00022fd413b89190dfe1be44d489170bfa0de42a286710d6509de2d6800101f6238409a88eb02db0acc483413591aa07440e7829500fa34bc5ca8c2481f706bc2c48e36804f02cc46a85ad00020ffc13b88eb004e17742fe85f90bfe26a448988ff17ea03ec09a88e102da0fea09ac0010b5a09dc47588d50166009c2fc891317ea17f44d485dd07fe04d448887170fc504d600085ad04ee23ac46a80b3004e17e44898bf50bba0ffc09a87e397a6241209ac0010b5a09dc47588d501f602cc01385f912262fd42ff88ff07fe04d41fdc8d900820c4e5448904826b00042d680270bf2244c2fe89a90e16245c37a827711d6235403e80fb016623ec1bb81c1121e33042a3856101e616944798573080630ca07dc0b311f6235409a88e102ee03ec46e413591aa02cc2d68001004e17e448985ff11fe17f44d485c70b92177413b88eb07fe23ec24188f302da236429e819712220c4c37a86ff1232162409a43138b5a000462b890e82db23545fa88fb009216b400083771c46244404c871717a503ee46a85ad000205f40c288d912220ddc7c84027800216b413b88eb07fe080c05988fb11aa0c4c16682bf122623a45fa802711b20ddc11481f101ee238407d8177030a23747c8891081f723545ea80f711c201f461780a300be019446e81b301ae15b45cb40f7834e03ea013c3ff000216b413b88eb016623ec18982cd1226184c3fe80f7040623545b78173032e06240be891111ba23843fd88f3127a305c1fd84050cf623dc48c85db0252009c0b6461391aa16b400087e30c251fee47d82bf04060d7c11487fb03e12dbe1ff80010b5a09dc47580b311f60c4c1668913057e2f5407b88d517ea080c024809916de2a243f08041186223fc23f85db0cf6305c479835f045209ac0f84c17839e074c2d68001026e0c625eec31911e52f5646a85ad00021f9430947fb8b5a000447d82bf11d20b3448988d5009205cc0cb818902fa244446e88e10ac603741e8841302a611a402f86f50e7a245c3efcbdd013109ae3da8c2f0b5a000448788d511f60b344898bf5057e23a4024809901022a245dc80a30082237402f88ff01ba0f442b6900f0a86054c0a889110342048c2ba8b9911c103de2d68001016623ec18982bf04ee23ac1ff820311aa01240e881cf0c42173c2e880f711e60d7c6a3822911c207c403e8c5304d623dc3f284010f6a026476280e101e62364487817d202103de2e788d5016616b400088fb06260b344898bf504ee23ac1ff80490f161f943f087df185e30c45b080990c6e03dc4d483791e261cac4888be30a9a152446c88ff032e010454440f7800216b413b88eb11aa012405988fb06260afc47482cd12260ffc04c808117ea080c0e881cd0ff623641bb822903e203dc46e806511a60904051891707320e9c0b9872511ee103c23440f7839e074c2d680010366035c08b890f01c203da3fdc0010b5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236400e80310406235400083e709061f8c13488e111d617e40be891317ea04d21f3c15d04e623ec0b285ad00020884474805111b2009c19588d500920f9c0b9818902fa065c46e88e112220f44209856308d211945bf86f50e8a1cf414082b300be244c48b87df11d50f9e34789190b9e16b4000815d00aa23fc02888d904e623ec0b2822111d2007400d80310406009c19588d507ce0c8416e8eb711d60a1c217878518123e12217c8d5050e16b400086df073b23542d6800107390f9e34789190b5a000448788d503a2073c1f284130822238447580e50b0a0a1c03e8c2302bd09a613988fb0b5a000411088e900aa23fc02888d9004200740188203004e0cac46a81d1039e176c2418b910fc6188447083e511d605f4143826900fa1f94617839d814a0d562698904863f09cc47d81650b5a000411088e900aa23fc02888d9004200740188203004e0cac46a81d1039e17f4764868d1cde049c47085db0fc60f94488817d0c4223ac26e828704d201f46d442738b5a000411088e900a22364010801d0062080c013832b11aa07440e681d306a2065419b8343053a26a447988ef0bfa1a341008e6f05ba176c1f288f70e960e7448c86bf07ce112c407880b0fae201418f8243071a237430386b7122e19cc2b8826f87be1b5a110c5ad0002014446c8021003a00c410180270656235411088fb06a2065419b8343135223cc47785fd0d1a39bc0f585db044a09cc3a582c30c6d08862d6805111b200740188203004e0cac46a8001086605940f58dd11c5217242fe891313522fd419f88f309061f8c47088eb02fa04d20b2c5ad00a2236400e8027065600044778331069623cc65689a882bb080c013832b0b5a00040ae88fb02ca23cc11082bf07f608ac65e88ef0b9226a41a588d901e632ba110c5ad00020594479815d11f6080c013832b044223bc0f8822918da304c2e489a906962364079811708aa2e42110c15d11f62a7c2d6800111d2059447988d5004e0cac7bb891317ea0834172826f135209ac46c835501e6200c08e81170a9605cc0e081b3034e23fc48888dd11c21c5c03282210ecd09ae47d8a9f11aa16b4000826b02fa23843708483056617243fd88ea84d723542d68001004e0cac47d8f7712262fd41018049013209ac47f804106263c4411588eb05ef171c667426b91f62a7c2d68001004e0cac7bb8913040617fc1158c9d04d623aa137c15d11f62a7c2d6800102ca23cc46a802706563ddc48982030bfa3b2465e826f193a238446c88eb02fa09ae1358bd482cb23540ae85ad0002009c19588fb1eee244c5fa820302ca236419f8331135223bc2fe8cbd024e24440cb831300820bda0b2c8d502ba16b40008027065623ec7bb891317ea01240b2811d022e152c2a68173038206cc0d388ff1352244446e88e106661c5c47783fb11d22a7c0328099044301fc2be80a3162a2f9a0b2c15d11f6009c19585ad0002008c077890f11c205944d4833311de08841fdc2bf03d631b2110c3fb0b8e16b4000802706563ddc4898203153e088447582b315c2344a110c1cf03a608821fdc5ad0002009c1958f771226080c0e781d30456327414088eb0443184c20187fd1da505960ae88fb0406009c19585fd197a153405d8f7f045105761018027065623540e781d30b5a0004217815d11ba05944d485fd045208844798337065a2364477854d03d6047447480e101de0c7c47087d50cea2cbc61886af0cf60c72110c0270656080c0b289a90bfa08a446a815d11ba063c21785ad00021a3413788d90686088447786f503d623a418f83af0fae203c22583e51cde0c8c01582dd0bb63d7447b426f804e0cac2a68fd082cb23540ae88dd031e10cc013832b0b5a00041a8833911b223cc079811d022e14a42a588ff120a134c13781a912221c6c2d68001004e0d4446c81a912220ce447980f3065605942ea8b91121e0f942158427123223ac33e862915fd05962d68001035224440798203004e0cac017888d02ca23ac5c8867b0d1e243c48c86291c1909be02485470391087e7a2826682bb16b4000815d04de1bd410f82f791fe11fc1df84a310fd09be2fe8027065616b4000822111b215346fc86b311e619d419688ee844317f4013832b0b5a000419b834311e623bc34686750d55087e0ae85fd0b5a00044828027065610bc46a821f11b2065419b834311e623bc34682211222151463e422191aa01042698027065616b4000853916f2238407a8e6f0856109c48c88eb19523d14661421f91aa16b4000890509a60574013832b0a9a02ec4878cd7023a06d447080e1122201fc59785830a56318a0aec5ad00022414013832b085e23544d483510672236447980f3122a087c08e811711c214a42a581b500fe2cbc47f891119321c6c2be859d10de21a45a08b371742204c051815d0896017c09183990ada0542093c027065615143a18f7c816f1bb4378840f0d7902ce1bc8f70804f02cc47d88d50b5a000410180270062006c028805511b223fc05b8911032e14e41108913059a09bc4758631118e09f409383e51bfe041c479879b18aa24f2137c5ad000209bc48242778b5a0004347868911e626a448780e71512058a137c5ad0002088448985f911aa009c02888d9016e24440cb805511fe13740188203016623ec040826f11de37444748287014a) (ReplayFast.packedGroup 6 0x198c1764269839e074c1f98683062909162d680010baa1a24346802f123223cc1f98dd4848717ec1214127804e23942d6800111de02bc47d8341039e073446a82a3007e084c3e28c55026a1f346178d3d032a243c73480c9019a2374093824311fe0e74299807b1a82038407380e5005e23cc470856d0ba224145c0808100be23ac213832904fe0b841ca838f02a1049e0e781cd004e239446a82a3007e084c3e68c2f1a7a06542d680010b9617ec47f839d0a6601ec6478d40815f16b400088ef004e239446a81cf03a610cc09385dd0b9217d42fd891311fe2fd40218cc50f9a1f1c3e287cf1a7a2d0c5c98c55114e087c12288d9068e243c299848f0a42148c18c810711e605f405742458a9a0dec35686710cc60dec2a685ad000223bc01388e5039a074c48b8f9f0a1e237408e83b901e61dd4176421f804e239446a82a708662fd42d680010dea1cac327821f1231049e21985ad000223bc01388e511aa049c46c854d06f6091471e82430d621abc48988ff0dea1d0c2878bf5198a244405d87cd121e05cc2958db6848b0dec2a68433004e239446a81cf039a074c2d680010cf61a3448788f31f3e0cbc46e824518be1acc48886f50e821cdc0c88913122e2fd41dc85571be221b43f88c3105d60c640648c7a848b009c472832f0a9a073c0e681d30b5a0004331850f0ce2047448b80e107720c6466d82ec826f16b4000802711ca04dc46a4127804e239446a85ad0002049c09bc281054e0a3448988eb0e823762093c5ad000223bc01388e5068e235401f8127039e07340e982130f8e1f145c98c55026a04dc0b9818902fa065c46e88e112220f542a287430d52198c33882ed05de245c06483a50a0e237c47b41378b5a0004477802711ca0d1c0e781cd11aa00fc109824311fe1f3469e8127047204dc488874302ba0d8c479890f01ce348209bc02711ca235401f81cf039a0d1c10987cd185e0e7403d84dd026e029a121c47f04430efc2a481658946126a09bcb431a7a009c472834711aa00fc2d680010a72041c08480e1019a00bc23c848908ea01c43bf881e824f10cc01388e511aa073c0e685ad000223a414c816506560dec1b188d911e600fc10987cd0f8e1f1469e8b6118aa049c09a8221122e19c435485290a8a24440cb8137020d08860e781cd004e239446a8299007e084c3e28c55026a1f1c5b087cd17ae01240e885ad00020edc46482430cc61b0c36586a9013214a42a28911032e2c4a0b2c8d5004e23942d6800111d20a6421981650dea1d0439b872b024e244c48b89190fb62fd430688a70c9a087e311890482cb235401388e5053216b4000815d11b215346fc86b10d6623cc2ea86630ce2142c19789170936232402188fe82bb009c47288d5039e073401f834704261f1462a8f71026b073c0e985ad000219ec346890f1e3e23ca093c8d5004e239414c81d1039a16b400087410e6e244c5d98916804f009c195820302ba23ec10f89a90bfa049c0b28b631979049e2d68001044223cc10f89a90bfa057447d826911d604d4064820311aa049c6e8891111d2091446c819704d600c402a88ff085e14e43c48c87026e0402135c8d50b5a000410f89a902ba23ec2fe81271222091446c8197026a080c013832b1eee32f44898bf50626010447f847f0a1a21fa122c0db0269088610f89a902ba23ec09a82030b5a0c7c6098cbd057e07c413582f511b203cc100421f82ba23ec00085ad04d223ac09a8203004e0cac46a81d1039e243c281827111e60884477816506963ddc46c891301e633045fa829517fa05cc0d3891111c214b438b857900fa2e5410f859c844316b4000827111e604d4284850f02ba23ec13488eb11aa07440e680db01ba236446e818904e600c402a822111fe23a4217828700ca1e1c6178b6117aa091446989130c0e2ca448b427382ba23ec013832b07f609aa138c135004e16b4000856682bb00042d68135004e05744d48351068a11520aec135004e0cac2d680010bfa09c4479868d0a1e0572138c027026a16b40008337065a1152134c1350406009c19585ad000209a447d827307ce0aac138822903e20bec47983370ae10bee30989a9026a009c195820304d223ec139827104520f9c15581f105f61a340ae4613826a009c195820304d223ec139827104520f9c15581f10b5a0d442b8c0db11b109c613488fb07ce09cc1018027065616b400085cb0b9217f44d483510672236447980f304e22e421f3c273026a080c013832b0b5a00041158c6d0b9217f44d48351068a0ce446c88ef11e603cc17a832484d30acc09a8203004e16b4000826907ce333c65e88f31352159e19f833308ab236406d88ee87cf0acc1018221087509a615981350406009c19585ad0002173c2e3822b04d208b4028816511e60bec46c833f1352057628186ae826b080c013832b11aa01242d6800102ba00c400d805100aa236447f822111d209cc47d8165026a23cc19f89a90bfa049c48884dd032e14e41f388eb0566241c48c843b0c62026448982a10e0a2de465488e110de105c59b8275014e08d403283bd1d36237221dc01b0f850f9e46a85ad02ba014446c800104e623ec0b28027026a23cc19f89a90bfa049c4888197044223a402a88ff00620a1c2178785185e30245ea878b12261d04476413582ba09cc47d85ad00a2)) (q (ReplayFast.packedGroup 6 0xc6438082688217073401388e50692073c01885ad0002014c47f85f104321f3c62387c518aa1f345a181d30216243c26684eb0a62123c48985210a461a8418c87190dfe09a647988fb07ce2462085c1cd004e23941a481cf006216b4000805311fe17c410c87c71726074c08585630ac2237448b866707720bb2085c02711ca0d242d6800100a623fc487831508de14c42a381cd039e00c42f882190f9e311c13486630cce144448b810b063e16aa0b5c025004216b400088ef0062009c4728049039e073446c805d068e05ac2a184e505f626a418985dd0bee124c10c89130f9a1f3c69e8c47121e14d41278917063e15842d581730212041c064852512190c4e27284770fa105062f6814112250bee272890882d716b400088ef004e239446c83470092009402e8021006224440b589a905d323540cb802711ca073c0e685ad0002243c297827b12260a9c27082130f9a34f45eb810711ce039c28f88e111e61674764871d11f509ee273890882d723542d688d90002009c024802500ba008400f801b11ca1a4c0b582a7122617dc0a0416b8b5a000446a8911032e23bc487853b004e23941a380250062073c0e682130f9a1f143e78cf71a7a3154623880f0212041c4738163019a149447088f311ba05ac47d871b05d105ae012801d003e006c20981a102de05ac09482e106521a3c2c54141804e239446a85ad00020a04151828d11f623ac318890704fa176c2088690804b009c47285ad000200944d488ef062624440a085dd0be217b447f891308fe23d20a0c02711ca0d2446a81cf039a16b4000827b0432085401f8043054e236447f891308fe17dc0a0427b8f9e311c3e28c550f8e2d8401388e5069216b4000890f0a5a0e0c489840b0dea1c6c386870111f6245c48c82fb11b20f9c47986810d3e198c01388e511aa16b400086191e6a249c46e88e9053209ea1f3c20b0d1e03cc1f342fb8c5e14b401388e5069223542d68001007e0bec0b1819711fe23cc13b847f0bee372a205c5ad0002243c29687cf188e1f3469e802711ca235435085250816236401f8197020d102e2d68001121e14b462386a10d0223cc105867d123219ec1c1891311aa03cc1f388fb03363f7c2668c9911fe11fc202c5f71d990f9e1b08c06870716b4000890f0a5a311c46a84e10e2e3f7c3508173033606140c881970d0223ec47088dd11b223cc07780d918090c4e01388e5004a26a42d6800111de0d2446a81cf039a0c4c48b8667121e0e3c1c18913054e1c2c10a87cf188e093c1cac5170d350e0e01289a9071e16b400088ef0626245c333802711ca0d2446a81cf039a074c2758395119223a410c87c717260bb41cc83b9075a0e9446e88fb11ee158c3a281bb058e16ac235846d0a8e102c1c1438f804e23942d680010be217cc1c7439589d6009c47288d50b5a000401f804311b223fc2a3847f16450e3e01388e50b5a00042ee85f111fe150c272849c862700944d485ad000223bc189802711ca0d242d68001121e0c5447f837f88ee09c218fc6f50e462f443504315804e239446a81cf039a16b400085f1008614c410c87cd16862dd44824313804e23941a488d5039e07340e985ad000211bc13888ff0be20bec021821911b21f1c5c985610a8e243c13486630a22032406c82eb11ba0e641d583b511f623a439e8fca84d314c40e6802711ca073c46a80430be208643e78c470f9a2d0c2d680010d3e148413442fb804e23941a485ad000209ce122890e84e311fc2a1815c848b14d401388e511aa00fc0e781cd0b5a00042f882190f9a2d0c122826986aa123a122c5ad000208420b2c5470a21057627284968283152c273849c815f009c47288d5039e07341518d9104d100b601388e511aa073c0e681d305460fc422c8212804b16b400088ef015e00a4012820b0412175c2e688f311d600b447d814111b215341bd8270828323ec01388e511aa0a341978049039e07342d68001007e084c3e68c2f0282100c20288e1123203ec48880990102135c6ae4141839e073401388e5065e2354146803f04261f1462a81d30b5a00040a0402d804e239446a80010b5a02bc10488eb051a23bc10588f3065e173401681cf039a10cc1f7816511b20dfc0ca803f02ba084c37a8b1c82cb0fbc01388e511aa0a340e781cd03a616b4000812711fe010c10987c518aa24ea093c54d02ca0efa057c5ad000223bc01388e511aa02bc47d812711b20914021824311fd091601388e511aa0a8c1a081cf039a16b400082130f8a3154122827311e6243c17ac1cf03a6146428b831884e7009c4728341039e073446a82a304261f1462a826b19ee203c2a68369023a39bc48a83e5088a0eac5ed4245804e23941a081cf039a235415182130f8a315413585ad0002090c47f87cd185e09cc4798369122a09141ce85cb1ebd09ce01388e50682073c0e688d50546084c3e28c5503a616b4000893b11aa16b40008c3507de0fc448888eb11c2066c44685cb048909ae2d6800101e603bc6ea8c1911e5091601388e50682073c0e688d50546084c3e28c550f9a30bc2d68001048623fc1ce807b048a153413588f306d203cc138c6af0a1e0472135c1cf039a009c472834111aa0a8c10987cd185e0e743e28c550f8e2e4c5eb854d03a616b4000893d186a241448884c709a6167437a84370d52) (ReplayFast.packedGroup 6 0x36c33a830106060f3c0f641278b5a02ac46c802711ca0cf44d4854d066a23ec19588d5000202c447f80251c7a244c66285ef0f9e229c10f86750d5903ee2c98155041216b405588d90656009401388e501e603ec47d834f135215343468e6f08522464093802102821abc35885db0ce618c43a44141804e239446a82a30b5a000405888ff0086073c0e685dd0bea085c48987cd0f9e2f5c453806d1a6614ac48041278b5a02ac46c802711ca23ec1a789a90a9a0cac0128049023e325c08e40fb8412009c47288d50b5a000405888ff008632c41f3868d1232243c4d487010b0a14b42f88455120a21bc23d88ca815716b400080b111fe009401388e511aa0d4c1a6833b135223ec479820b1d921a3462988e111ee05f40b5891109ba049c47580ab004603ea093c02711ca23542d68001016223fc02181d1039e0a3403e8401184a3d0207dc8d50b5a000405888ff09ba082c01388e5008609842088eb70c423de43188919120a244c38282a70bde0ffa058c12709ca02c44d4847f121102c607d82e90b5a02c40a088d9004e2394000840b1226049c029838f208a1f1462a826b004a358c487835b05ea23ca0a0c5ad000214d448740b1824e150c23f85ad000202c44898477118102c607d82e9004a009c47285ad000217b438c80b10f8a1f3c62a8c4702822364029826b121e358c5a7835b11e5050601388e5016233dc38c85ed11aa00fc13c40fb863a0bb400f801b004e239446a85ad11f609c446c803f05d21a4c23f81cf039a0004487853501f6238407281070f4233dc10c82130bba050207dc5ad11f609c446c8001121e14d4176801d00360ba4093854308fe03ec0d789190cfa0dfc48988c10a0a13c21bfc02711ca23540e781cd054e17b437f8b6d04290c76176801d003616b447d827111b20ba4093854309ca009c47288d5039e0734000817d0312238446e80fb1232243c087867d0dea1d1448982a70bda08543e78c470a6a1a82176c37f024d09c60938543004a014c1b681c104e2143409042e9824e150c01388e50b5a00041a9834f067a236447d88f300a62782093c5ad0002049c488416387a239aa093c47f004a009c47288d5039e07342d68001121e049c287850d01b6140c46c803f032e14bc17489a906a6058c21b831c824f16b4000890f08fe009401388e511aa073c0e681270cc619d4280850b135214b41df88d9007e0d4c0b182ed063b086448985dd09ce1252093c5ad0002243c23f831d0a5a14bc4d488d90bf6014c093431d8b5a0004487802711ca23540e781cd063a26a41df88d9007e065c1a984371226139c2fb816304260a0414c828d11d23fdc4754163804e23941a988d5032e00fc01285ad00021f343e28d3d17ae315408388e702c6038428f88e111e6082c22a871b0e0223ec48c841306ae09dc193445591aa16b4000859d09ae241221bc02711ca23540e781cd0bda0a9c2708717042a3f7c3e743bf804e23942d6800100a6152c2058913077e0cac19e86170239102e2a5805308fe139c59143bf804e239446a81cf039a17b415387170816085218ec025039e074c2d680010bf6152417488d900a62f341ba83bf02e6047435784cd09ce038407980ef0cf61a2448988f311c22464203806d0c820c72174c5490bf611fc012802711ca23542d68001007e10dc47d836f0d5e1a34174833b11e510de01388e511aa00fc23f834d05d110be292810686d30f3c163846c862b2fc434c42ed804e239446a81cf039a17b415387171032085a0b5c025026f19d41b78b870a8a1d0c22d40b78c5e02da088c743021f158c0dd85aa82171a243544025804a00c401388e5039e07342d6800111de00740b5810b1352153421783151222115410c87c719ee2e4c40781370b9217d4489843711f60bb41b489170ac21cd43568111021e3d8c251851086d3009c47288d5054e15340e681d30b5a00041d6871305d6113c22380c902e630d408d836911e50bb60e681d30b5a0004331867105da0eb448b443786f607043a1811b0a1e1ab209bc4550b5a000418a8911085e05ac01288ef021626a42a6805311fe008400e801f006204dc18f88fb06f6317c0e0850f02350c7e0e6802711ca073c10c87cf114e1f1462a85ad0002243c2a688d5086e244c26f831f0b5a000431085cf0c9e1bd438986a90ce2245a21bc54d0b5a000439f8df9086d11562d68001062a2444217816b004a23bc08589a90a9a014c47f8031004e23940e781cd0bba17bc09b8913042613ac39f87c50f9637e462a88fb086f23cc61a893c862b0c54217c0250b5a0004477816b021626a400e801f004e2394195832f068223cc47d83838d1a0c667568e6e862b16b4000890f004a23bc0b5810b1352014c47f8021003e00c401388e511aa073c0e683150bba17bc489813704261f345eb831911f6066c3b7831f8bb61a243468919015e23ca18cc5ad0002243c295854d11aa0dec71e8f9f0e821a2446e86b31232064433885771c22155c48b4137804a16b400088ef02d6042c4d4802711ca2354151813711f50c562d68001004a05ac02988ff0a56235426e8031004e23940e781cd04d308643e68b430422123a085c5ad0002014c47f8031004e239446a81cf039a074c1a485f104321f343e287cf16863154623810b1222137429b848f121e148429186a11b56))) (q (q (ReplayFast.packedGroup 6 0x2ae000896e80bb000450340498002254a016c52d1b55009e2c18fd2804b15d42678836800301744d4804901c202ac01388e511aa16b400080b111fe010c48780250a6614ac46c891101e603bc0b588f311c200b447d402580ba26a402480e101f602ac01388e511aa16b400080b111fe010c0e781cd004a23640578127020e17743d0879b19ee31541098135054607440a088fb0e862442057c05d135223542d68001032e0654488816b11f500962d68001121e01744d4804901c202ac01388e511aa02c447f8043004a073c0e681d30a9a0dd407980af11e6086406b87c50a42312a02ec04901c202ac01388e511aa16b400080b111fe010c0e781cd03a617c410c87c518aa243c122853111b2035c079852117b901262d68001016223fc024805d135214c4487405d809202ec055802711ca23542d68001016223fc0218025039e073448786750a6614ac46c891106ea036c622816b015e047408d891311f6086400f8021036a0a9c18f8cf711ba172440786ad0dea1cd454e8916809300942d6804911b201744d483750176000405888ff121e02bc10880d6815f009433a85ad0002243c055802711ca235405888ff008617742f786b30d5e244c393868d0e82246447980af11f5035e07d80ab004e239446a85ad000202c447f8043039e07346d6821880bb16b407d80ab004e239446a8001016223fc02181cf039a17c411e8218809302ac46a85ad000202c447f8049032e065448888fb02d6035a024c5ad0002241401388e5016223fc07d81270bde244c2f889a90bba012407c805d017602ac46a8043004a19d410f89110e7e13ac2af86a90b4216ac2ea85d704ee16440b3802e843f16b400080b111fe243c23d802711ca03ec09385f1135202ac0e885750cf604d434687ff11e6039c42b41d18b5a000401388e5016223fc07d81270bde244c2f889a90bba050410f8727123103ee2d68001016223fc1aa88d4817702ec47085290156009c47288d50b5a000405888ff0086073c0e6890f01f623642a68547135224442f884dd04d103ee2d68001121e14a4055802711ca235405888ff008605f40728107048a1e6c4d48c550a8a074409a821f122102ee29480ab004e239446a85ad000202c447f80430176236407d85451222065c0e8890f043e04d434687ff11e634f4130c0e7020d087e2d68001121e15dc01388e5016223fc46a84dd032e049c2f789130bba02ac02181cf039a087c0a0859d0e8221bc47d8cf71e29087e01285ad00021bd437d8709122e23ec339836f0d5507462d68001004e239405888ff0a5223542a2891109ba065c09385ef1226177448c86890e4e0506055802711ca23542d68001016223fc0218025039e073448786750d560dbc1ae88fb11e60a8c0738d430425049e055802711ca23542d68001016223fc02181cf039a08643e68d3d1686041c2478523121d03ee05880bb0b5a2364055800111fe035e13989a8817714a4055802711ca23542d68001016223fc0218025039e07342a68547135224442f884dd04321f345a1848f01761bd438d870d0e0223ec48b8919034e0f4c20d836d08d102ee0e6802711ca02ac0e788d50b5a000405888ff008617c410c87cf188e1a84290890e8157009c47288d50b5a000405888ff0156236407d88eb051a02ec2a689a9069e0cf467788fb11e61f141f38c091f0a246205dc5ad0156236405d88e101de0cac012802711ca000406b88dd028205cc0d388fb066a0d3c47989a91cde1a341f2842b083e246447b839f024d0506012832b0b5a02ac46c80bb11c203bc0a040d781ae067408d40bb804e239446a80010b5a03ec475828d0156236419580b111fe010c012807d017607441ce8173030a05dc48888dd01ae09e20e8c0bb000216b407d88eb11aa01f401388e5051a0cac05888ff03a2073c3c2878918122c0c1338cef07ca100c4d48e6f11e502ee00085ad01f623ac46a807d004e239414680ab11b20cac05888ff008600940e881cf003a03cc47980db067a100c4d4826701761f940b9826081f716b405588d90656009401388e511aa000413588e101f605cc0c1817711f6237410f80d711e60cf44d4854d0176007471d426b84e209ac47d42798a8e046a138c5ad01562364077832b004e23940008335069e23cc4d484271cdd09ae2d680ab11b203bc1958025004e239400081a7043e23cc19e89a90a9a050606d811a81f716b400080b111fe23540a0891109ba03ea0a0c5ad0156236401388e50002050447d81c1043e23cc19e816b13510986617839c843f08242d680ab11b20cac0798cb10822173c10f8eb7003633020a0c5ad015623641958025004e23940008335069e23cc4d480f30a9a1a3473783e50852107448c88f7024e0e8448b867319f9049e01388e511aa0a8c01281d103a616b400081270ce6245c35b86fd071a399c2254127804e239446a82a30b5a000405888ff0086073c0e686af0d5a177437a82171636112a07dc2090b5a02ac46c832b004a009c472800101f6049c47d833511e603cc16e841d0641049e07d8209004a009c47285ad00020ef4206821f11e60cf409389a90b9e05045d681ec843f16b405588d90656009407982dd064105062d680ab11b20cac01280db177503ee2d680ab11b20cac012802711ca000407d88f305c60cf419a89a911f6) (ReplayFast.packedGroup 6 0x2a360678343032a39fa545c0cf15130d0c0ca8e6894d3078c5344a878562196a542c52f1fa92a0e031829d17012a065c0879f1cd129f60cd857518b929ee0cd84d70aea14b438d8f330b3929de61780a094eb167457a8d2a94e7033c1a18d611cd129c63448a6f835a1642536c2cf0cb529ae40484c918fd29a61d4824a94cf07a41a082a50bc61944683889f00162d5a532c1050a4a3552531c5e70d3d298645d88290919297e596844e94bb19a443b879d116a296e6c7810494b30d24334887714af14c441288b5091a148434f4a55819e0cc4073810494a730fc7c342ef800e00241774a51843a2d142454a4f8be21a7a526c18d149700e429c84cf1ce63c12524c4d10bde36fa18cc0f30d1a082c18c4a478a5636fa1cac6690bce0d241ca8d86948b0c9421082e0945f1bec0c383f9198e28ba1c5c0e907e214b40c388590715290e045823a94830b040f84a3f875603441784a3d9e02124251dc03b099e21d251cc2cf1c9128de0cc85390e3a21d251acbf10b3928ce29c85e108e235d2518c3f5004d28be1d68715089128b641487a111cd28ae1d68713089d28a62ba84d710a1289e1588df4944b066c296871b16f515ee380857b0dc5288e104888c94430b447a14a1f8086086a50ec681067a2d2a50dc8290a4d285e5b4869e8d631c9c3584a1583f6022c026802e942719f43818b4a82b330840ac4a118f421e6c4148b590972123a507c1970b2d2836215832693d719a44f54a0b836e3952504c8311135281e27787211dad280e0d582cb1899280634d85170d4527f633d832493f718bc2fc85da93f3361c0ef8f22917f0a8445f4115864e045401749f7854e27724fac4d7051a02046ae49f384be096c11883e293e30a3c56849ef8832119a4f6c753108527ae0ef82ee82e3056c263815682df066c2ce412d82de05c40d0812c93d3082465f49e589a6010c24749e3808214f4247423b840e10a411d49df8bc6182c32549dd9b36193a4edc0331a8111763a285f50a8a276c35885450e8a157c7f485a108ba06bc7e4859093b715143a285cf0d12195c2588fb31fd1276631186ff0c9d275e38386231b3634ca4eac1ab058a03124e9c18119d9274638483f918c518ce39386331bad273e38583b306a2062c5f5884e916317246eb484f86a222c2000c001109d212e000884a9093000442445af800216ba3aac0010ea91d4e00087528e9f00043a7474d80021d32001c00100052136000884c8ea300043a848538002214a4e6c001144d272e0008a24939300044e749b7800226da4dcc0011371271e0008a3c938b00045144973800225ca4bac00112e9262e000898a938300044e449bf800228da4dec001158126ee0008a4c936b000451949b380022a3a4d8c001152926be0008a6c92ff00044bf49ad80022a924d5c001148d26a60008a30934f000455949838002260a4d2c0011469268e00089f493430004505499f800227f24cec0011405266e00089b4933300044f94997800226fa4bdc00112f526560008a7c9327000450a4991800226c24c7c001135d263600089929313000451d4987800226224c2c001156d26060008aa092fb000454149478002251a4a7c001129d2516000894492a300044a8494b8002252a4b1c00112c5257e000895e92cb00044b2495d8002257216dc00105b525e60008a7092ef000453a4971800229aa4b7c00114dd25b6000899c92d700044fc4969800225e24aac00112a9259e0008a7292c300044f14949800225224acc0011321255e00089d292a700044ed494d800227ba4a1c00113c924f600089d4927700044b6491f8002275a48cc0011365245e00089d8922b00044ee4913800227aa488c00113d9243e00089e8921b000455c49098002299a482c001154523fe0008aca91f7000455748f780022b1a47ac00114c923ce0008a0891df000456748eb80022952474c00114d12396000896691c3000455848df80022b3246ec001150d23560008ac291a7000451f48cb80022632464c001159123060008abc906f0004530481b8002261240cc0011355202e0008a629007000456247ff80022ad23fec00112c11fee0008a528fcb00044cc47e1800228423efc00114811f460008a488f97000452847c58002293a3e1c00114351e2e00089f08eeb00044ca476f800225c23a5c00114251bb60008a0e8dbf00044a646cb8002288a361c001143d1af60008a208d6f00044e24673800226ea320c00113a118de00089c68c2f00044c74613800226f22f9c00112d516b600089cc8ae300044e545678002266a2b1c001132d141e00089ac8a0b00044d344f18002268a24ec001133d124e000896888b7000452d4459800228e222ac0011455112e0008a2c886f00044c343ff800225da1dfc00112850ef60008a5c873f00044c0439d800226921c7c00115510dfe0008aac86ab0004555431f8002285a18ec00115210bd600089a085db000454542e98002291213cc001152509de0008a9684e700044e0427180022962135c00113bd09a6000897c84cf00044ac4245800228ba11ec00114ed087e0008a8c8423000455341d38002292a0e8c0011575073e0008a1c839b000452f416b80022a120b3c001148505060008a7a826b00044ab4127800227ea07dc00114ad035e0008a808177000450640b180022802057c00113ed)) (q (ReplayFast.packedGroup 6 0x12fc6d44f5f9e221e827aec039110f07844434f5b8d1202ca13fc41904fd3d4e0318a2e8bb315d42ec4f4d867e3632217c42f1b153d162ba852f032e3d0e2ce8f419e2221ba79fc18900c23b2a61cc4d9052a189c04080a5187227726a6c53501ce0cfc6a68d8c9e7b015c7844f1189b22cdc60a8f1119c13cce437886d182a22dc5ca8b669e3f1f5c125450b8a16125278ac72917c53c4626489dc9e130ad4115487d8a6615d40cc84cf10fa167200bc0171bdd3c1e07085a50ae6149a780c081107113de27b8d6c9de315242fd86b29ddb1a2c39386aa847f2e4c43b875b047e0bc2775c7451e5d3b7e3e68d3d170d3b5e31a85da9dab178c1538e408f5306343d44a118a662842769c28f0f9a07e410c41d783ae3fca508ca1102091e566ab869e81ab03543a987949d9f17b43d087a519ee2214623821d0c861a8a766c58116b1298e3328a629d8b01d40d881529d77179c6344b5d80c22d747314eb381020a446704ead8bce2dca751cb9515b13a6e69487cc9bab13044ee49eb9baa27aa330c61b05861804275873f0cc13a36276861b059237da745c2a5089e3a1e61a880e8137026c10e4e85837e2e1273fc21d002639a2639c56b18e539de06e83db1c2539ce03080cb150139c659b8cf71702003c5b94e6b8b722802733c7cf114e311c732cb670b72213a53ec4d714f9398e030818f17011d762f381e108f614c4238803d0eb93966264864a98ff19f463f4e5196d2121a721c18b164938ee0ca8fea9253134c4944e3798522b62573c4d108f600ec2998dbf15ce2952719c533149138a62af84ed1ad9388e0ec889f113a2c0c5b0821d000a092a710c53318b9387e0338f3c9a4b17a46924e0f80ce3b2a706c6f51ca13806307887696332c642234df3853a060c2224deb8b62092a6f4c4d71845376601c85351c4137563f78d869ba7181c1254a8589ae2a126e6c52f0aea11ec2678a3b0076167400a887c8f53019c2ab80cb0f5235f26e5c7ef147d37162a38e509b4311ec267852b1b4136ee33b8fbc9b6f018c5404da995ce34aa6d0c03d18b9366e23b854b0a2136562a985109b23134c6ef4d718072032c7204d6f8bf2310a6b6c1bf0a8e16aa540c033150135a63188f069ac70dd43594d6181ba05426aec7350d651f9e0f587e69aab19ac43b4d43875e297a694c52f1a7a2f5c6944d3790da22dc6c54d298332167428f810699870b146614d218bea390a67fc045203933f609f82f099e31cdc338892699df1c447434cdb8a8a157c2884cd1837a0482663c15302a206840974cc59ac20422661ce931b6932b60ef83a495d70f5c57543a5874a32b265cc04320392c3e2b28b0e996319945004caf8516113a656c66b05e1328e38c85eb0d412a763878a9c993314ac26d859c992f18bc32d4bdf8e662f7a647ced50b39323638e82a90b3a31ee26380a498db0a146b747dd85321f720fec1fd0566317e2fe8379044931762f48d231a552b162698ac494bb14d452e438b8e360e2a5eac5e917a92b862f68ae0956b0d2455a4a33807628ca52cc5e514b120560c3881498af11c46e64c4b8bc63bc2624c73f1f9130fe01b8e8c979b14dc7384b2d8a322f324fcc34913f12ade0cb8b2c9523077c55b4a2f80762a42508c47b142115fe2bf8a2e951b00cc5464a3789b628da08ac0f302292de626b8b78890b14b42424c358bc634a2619c52d1fbd30c62968cb8925300cc4944c25807a3ffa611c0331dbd308601e8e8a9837062c6b44bbb85362eea560c03b15812b2601d8ac894fb1c6c53e49d18afe274260cc0411ee90f060d183c0862f0cb418b4bb386be2eca4f5c34913d5305e1a48d5493bf0a6c4ef48b18b9e22c24e9c52f13a5009623d80248877007c21d41c789b6071a609c1b32019300e2978c02924f18744934c098a8e3f3a505c075141530160778f4c97f313b47ad4bf581e6398a1fdc36b07f52e6e02b8b9a84c706bc1314bf18a8e402a5f5c05119e12f961028cb097bb081c5edc63504fd2f56246901d096e11f25e9caf316861e243e680a504362f4604081f8965f07ec5974bcd8a3e148c53a40f18d1e10ac078832706520d6c170445d89d611725ddc5e303b6277c67f82169767105439282bf08cd2e562d885b918392e360268c88970f06345924b6f834211b41ea83d103e12db60538b5f0f1e16d45f24b638bfa0de415f80511c012cd61b68df2965f0aac1134ac18a7a2b02596c4e115a12c8e03f8b34963b03bc0e44b1b806e37aa589cc2f17012bd62f0848a95c30e5401a8349054e34a445d4ad18e2e21d2567c2a90066137c2f58928959b07fc6574a97858e2a5a565c5e5071d2b26067853902112b1e0288f52958b00dc0ee834105462b0c66c821d00221f345a18c2f0916130c6704ac38bd20e3a560c4710bca35b47c34abd810220c255dc05103fe0d941154ab982e6169a55bc6691c1d2ad60ee85f11e46293a559c5351f0d2ac65c68ce0955f11ec5c74a6b889a29ac556c44d101e202459b8afd19c212ec3714aab889e203c4068b370fe20bc40038aa9801a2e02553c41d05c12a965f384bf098e1224008809e947714e451d4aa38772018c0688aa190f21fcc17840b78e5e02da43ac53b10e92a7e5c98786952f186c75d4a95896612c40a54a938a5a3f62548c47103d2033c299875b104a34aa547c2bb0c65) (ReplayFast.packedGroup 6 0x15d4019852f18de2e0288eccf1063d31862ba852b18c12bee03a81b701ba2bea6d9c52b0aea133c6d98a46a2370c7c8628244952b3f3403a80dd03722a547098ef322330f1c0974f85819606247c24a11867e039c508439393ca2d147f94169860211a41c98169025d059606d8164a22f43e447c4a8580662a12889c051022d3fde26f80611fed416e06e905a860715140df911283ff0134160830303fe088a88ac8290f42390a889c0db06ea3e6a630c4dd18c22bda888c29f0f15443e06e854d06ea06c47cd4fd186ba036c2a6804b1fa144365d6820485c7104420682e2a217036c2a68f9aa213014406d85471fa116a606d854706e206fc7cd45a78b5213f42d3510781b62eaa81cc3cf2071441606d854706da235a881c0ef04d544062168dc2a1ff012c6d250fd80a6036c2a5835b1fa13f9e2928fbe9d3b00e47f381971d3943ee02784e918b543e62198599013143de1cf829b051e013c27487c31a2a26d287ac4d70ed53f9626b8fe49b2f0d3c38d85f1007a14b426e82a30336365a7f9c03503b23fca68dc52d0f9a1f3c5a18c471a36291a879c4cf13011ea61dd87a8a1e300b461288baa1df15ac59450ed87a2037418350eb86a63762874c2dd0601439e14c839ea1cb160c6d84fe7832e3f9a6e0c8bd1a7a3702871c5351bb21a8400988bd21c334f47344bf38a5a135c1a98bf30bb1437e2488b69109d1a6e29b803709c21c5c2f590d721b5003e2f684d9006a0a9c34d88bb166e33dc60a821d0c9e003c86ec4c9014120b61a9853d10593dce01a82a70c9e229444f8c2f16063dca86dc4d519f2193c25f8a9aa1b3065c01a82a709aa17bc29c8fe721af13042648ddf00222c2a552c4cf0a6e1c6c0cd8037154937f615c8dfc9e7b07ec79e50d5865e0872869c4d1106535d626d81991ae943460bf8918a19f12f425c815e991b066c64650cd85520a844c950cb84621afa864c49d0552124a1e2c70511950c0e18183c5060d431e154829f05260efc36f894f218b0134861c4ed1a2943060b98c9ea17f1b2c68a8988a17b2f5c6178fe4a1771dd468a85629f6b13b40268fb4a173012c68a4fe583363f9285bcb73133940360d481b5122a40344cb50b5a162267c01c82f4a1670f0c11a50b1807a00ec4c650af8bd636fa856c037191d103e20782e2a15701fc4894fe789aa0a9c7f3864e97f70a045fd50a98072124a853c4cf15ed42965f280488f5f1ebc34f4f798f121e3c5798f78a14700dc4c34f1b89de0b2478d50a1852e0a2c84fc31f1a2a091284ec9a51a2a073a84dc08b057a0312136c26d19e942661ba8d5ea12f06240308d769dcf02047734bd183b2018c14c8217043a028419e8bd0a12b00dc01e80aaa127065c0cd849c8fbb018c3ee42058822081475b50918dea1aaa847c2c30459423603f80eca1171c0434c50898d720c12843c2cd06d608b2842c5390bde3e22841c429064d42060c3859ca0ff1e94084507d8afa165a83dc3e11341086e38b821a811b06ac04650778a7a41da55cc05f09522ae45c1432385c20c8a6abc53d0bd613446ab884ea0f31c4c0c58ff8a0ef285c4f1507585361b2a839c7170a0941c64148488a0df13443278cf9114a144c265506d8732097a835c173020d41a60cb8994a0cf06ec23650658e1a1a8a729c4151ca5418e4b982830edd41866148698a0bf061404f505d866603ea82dc3db060d416638e897c990337fc640505782ea040282ac56f0a210fb61f68650a0a70d3c34d505189b614ac67c4c4f8322377a5b5cb6b140108561da8c4f0429413e1598e2a97670f5c5d9504d8e0a39d2825c6f111bd4126395846a8d171c7c34586aaa08f0ebc227504586a20d3c4c6504382ee027a647c4d9191d41060da8d4a9ce300e41a782a3032a3c1473887a0a07f01fc585503d8f1e229c56c503b83ce018c30588ac9ce70624739503983860b142364e31832a38c281bc18b1c1d3d7e0ca8f5e9b5f36bc721503583be0d1c71050338c121c2c56c4e21808a38826aec6711ab940c661a88baa05f0d3c3ae502989923382813c6f5204b198c50050198c122d9a80bc341043938ee1518533069a38ea806c06100fe2e0a805c08310613ffe45d86989ff7019c00c4ff78312377a7f8c4d518f6166c45290329fdf01845b64dc780fe0fc46e34feb8bd23a227f4c60b03ce341a7f3c8a517ae30bc7f2c59d098e33827f1c41917f5334e03f83f919a529d62ba847b0a5629d2440c1e111013f7e33a8c2c9fbb0184068875a96db2db42dd8b5e9fb301fc04f420f830a2f9a0e3ca01041e071a358c6890d613f5e38f8be29fab199458c4fcf982a2b627e4c1e31f8f018c3ad4f7996823de42444f89808a3e227e2c62f11d93efe2ce886d190e041c00388929f7b1d042fa86aa965319dc5944c838a5e320c7344fb3988e28027d1c1f9042d3e7661a886e9eff065c7bf4b558e2e14bc065818d1526224c436852516a93d7e01982a91ebe04227ccc1e11b413e26267848e9f0f070c165846c98f72f5c6178c7b0b353e1603081489f030a8403181e316bd3dfe01982a11efb018c6bb4c8f852a02040524c2b89ae15f403f8c8e843730ac10d4f79897e16727bac5e1099e00dc15484911e222bcc4378789191938c61548f111c612c165828b729ee72dcc00780a69ed318243118ec29477133c01d8a3b0212)))) (q (q (q (ReplayFast.packedGroup 6 0x6343ad87cd0eee26844cd8f4f024d1dde7448219051e0a6c0fc806f0eee1eea918c285117148be077811e9eab17f47aa522d9b522b22915c7331f8148a61ce8033073d462e414918aa44f1ce42b084f6a44b1cfc2a286a8911721244454fad830e064c7d652238d122352910c1f5048933360738ccca43f26342f488d8946b28d46c5521d9b9617ca563c20300a217e41be8ac723e9486e3848e74a4330df490bc5fd148148561998c1ea0cb199c832521381e63aba908c8cb07ce0ffa907c1dd03d22812633c20b18cd483629780e715d13e3e0d98f8ea417033c01981971f01440e8818cc0a4130ddc02880f6a0ff1c5c83f51f180a647c2903c1731f3548160798cc0a4071c5c5704b638bfa080c0288b6323e948061ff8ec9127547fe1b18382a3fb0dec2a6891ca3f747cc41b51f9a3e623d28fbc1bd198147d60f88228841f15e410751f3809606f40798361198147c62ff837704063dea8aec1dd22b947be0728916a3db0d241a38506a3d717ac4d951e9806e0a9c6a251e783ba0a9c01a8f50a3cb0d2452e51e38692220a83fc52d0066065c067834b186641fa8f0c03503d2033c1a38ed4a3bf00dc6f751dd86563e6a7d6c9571f5a266a8ecc1dd068247628edc1dd23b300d466c51d785520a9405551d5806614d40ca842ea3a703640d881209a3b1c4c68e4827904e291a520c04d04062902838d0710f4147460ee9016948308a4520822a959306641a18ac8a02f0a9480b51cf8a8a19c42b0861f0a2206e406f47d38fa629a28e6c53306862ba601d80cf15d237ba441c1e911052ebe5d78b16a39705cc55951c98cfa3702441c6691106280286fc5eb007614f486f51c7816647163448276a38714c46c551c1833e04ba6a2c5e103c2351474451bf83da43b28dec03906a608727f3c52f0a3a3f9a8ddc0370076124a8dcd115133546de2f185e7100546d619a88f48b1f153488585f506ea1ac40d2858ea367079c14b8fea9bb31c544d847a39bb21f3429287a2a327178c8c9442f86a21c6421751b18306250a62bc53118ad32061b581eb079e0afc12b82fd190211928d6c6a90d1202ea82acbad120e081405d91ad015d103e06e90548603103c1804d198bd214cc68c510b86ea442a8d7c67b0bb546b637f8d4c8a17140428550558cee41527cbc35d1f2d46ae37a891c9a8b20945798877113e3512652c01b194946a616381eca34f006c88651a58e0239d28d1c8bd1b1546862be8a349b8337046c54efb89b63bea894c4db054a17bc29c834d007a44a28cfc71713e13ede0f0803d1f6d46762388bd4a337179c0f0803d08e2449429b8e8882b3056408151998f4220a451e519797f215c2218c32708620c928cac3b31b3110c616e8430a3270d347ae5023882e408a8c8c7391341463e026804b1319463641288290eb6462e3d0805f23133a248c3cf05050205cc5b850598e2e41628c2c7751b6a185a8c1c29b1fd146061528e88a2ff264420a856695db1874576517d94fe066446c517b83c23a228bcc8d50e2a310c4de517780c60a8462b5175853e3fa263ac1eb18e945ce38b8fe89f8f079c7e3516d89222d0c7954fa38c6210ea3b9c7110ee513ee420912108e20784421882109f61f0401a853922da2f547448b4306761f347d15171a2de13242618cfaa2df11c46708b0b0f1e130445389dca2db210489084711086208401a8539032e2f5457987891dce24028b5cbdf131545a675387a0a2cf01847c25165836a15c28b1c19709ae2ac28b0cd470acd2a1e3188a86a2bf0d4c29d913ca2bb0a9c7444f1789d63c5a8adcf2f0d9545663178990a2af1bd4577515593b2235223ec2a7006a137c238848b13ba130423e4dc78306371a8a9c4f909694546029811ca0bf01fc82f514f88761bb23edc4d10fb21f6c5a188a71d3e36fa8a6c03b16b628f2255c4ad09561b426b9c4d3006e35ca8a5c6f510f94526238803b0a6613442f08bc4939f19944e74e6d8c160a2465041ff81b60dc40f582c103fe088c2808e6ca06f032c81b514795e645163c48a8285ff14bc38885d885fb0bfc28782fca2873aac52f881121c30034870514188e211ec299848ca27311c423d9138950b135c2ba8a85001a320a554cd3d185e2aa47344e9d8a5e1c4474e513f866a3362741c54d06ea3a0a89ec035043a1f3469e84d7032e33640068f0497e7065c26b85750a6a0d4c7f38bf2a27706fc6ac8ba89f0b00643ab8d7b0f12122c26180a09e3f1c3c658460186e6180484747ad83b23e1414c8f1f0f5944e62998b5b09193a6629787a110de3a62833c3d120cd2bb60f5807705822bb2847c1eb211d44de167843ca26b0ad40458d129ce314b4523882310522d6443780e117ce05cc6604e458b123912582c03905460654738800d00262c145c04cd181b6152c1b68cd0a2671d1432c5131854e39ca3c6c0dd0f1944be1a885eb0332121254ac4ed152944b60798116a2570aa40cd869a99531bec6545115a22a1242894cd7500263a22893c5f1054624a2871c34f0e0619f487147c9807a1f2200bc03d19ee20a400b821c94231a045085125899e1daa73fc03d1bde20a45a187a10f9a39fa891cb691bdd4486269876a9c33066c29584dd007a0d347348d41001a00542918e1911453a9e0cd84dd054600f459b882911461dac0088ea6a23f065426c871d18df) (ReplayFast.packedGroup 6 0xf8c15291d11c821f343e387cf00be2d0c5c988a71af22f0c7678ad90b7218241788a3f13620e64139856b01b23b12767c6f50e3a3a1410f4d798a9a012c6f784cd09a2136c75e81bf0abe2e142d18bc99fc22f221f1c8db1c1e0f8c8ff823d09aa47cc79b843504e209141628c958c4e07d45dd831e87c7012c23d84d115ea20945a1875b0f9a017c10e825b85020a3c14d84350896264c684804b011631340d88173086a153427684a3094e265412d825f04620f8c53a8a4f8ce231cc37a810d821a2472444c6690bc614c452c8ab5149e1914891477790de3262356c6ad09260b940f7920f015625fc1cf881b068e178c3bb89870a6a19a48f28ecf0c0e182c082876f0a4a305c45d88b519ee21e45c991bd00be0bc4140906c8eef206c2f183470eee09a423b847f0a9217ec44c890b0952260c297888912f6325410e87cd1a7a29544e99200992b178c147829b12e61dbc74a8cf112d2262c304866b1af232b23bbc81b0bc60d1c17285331da61344573897b15d2303c1ff46ad85ca07bc3568777131a13c446c839d0a0e178c334884b05ea11dc274847f009e125c27e85430a0a135438b918323c61dd43038c94909719a41a485e303ba295c52c875d0eb608fc3048281054a017c3ba898f15d612723bbd20f0eee11dc274847f009e126424b85dd0a5213f4281854310962404058838f10820dfc10883470ef219a438b84d51d9e1a8c8c18b87117601bc43c484ba41e212c1a1920d11c623cc4ce8719033213542ba8c82a41b222491d89a69097483c707884b140a23cc4ce834b14ba13542ba860716aa3f344cd484b868e483455f89a70e2e13542ba884b16aa3d444e0923d8c0e3f32906d23b09aa483291dc98523ca181c30584b500ee073a906c3470aea212c720821d00be1f343e784b51a7a229c3038b8719de479447f897d1d97282c2d6484b85020a3c14d80c700be01dc03a8ecb031a26da063c0c7018205cc0458ad113111dde425877712020e3c176837f09a2463633490de8eef1ddc4d98279133e178c29a871923170a944fc47778686483c76988e30eee2812769c2a50bde087475087cc9097483c17281ef1c1e462c1c789b3109628142f7853309a21eec1a38ae71d123a84769518ba31602c4420884305da0dfc56183470ef2208426886690a7a2b045ea916d229a04ee412806f172604ec178518b8eee08f413c899f0bce4794304860b13620c7c8c0c0770efb0b1457547778bc214cc2689141105222ec3bb88f30cd20d2c34f852515d11dde2f083470eee1df44164e0f8b3223e2416c533231a37ba3bec3470a6613342768ae9130a1494334882c8eef17841a38ea10f9a14cc26d920d1bde28cc412818d0eee1d6a356c92b05ca07bc907877d09e223641ce898d05ea11ec26885e315ea20945798b4317261d6c44f87cd00be474424e89370a0a14ac707832b065e159c105868d230233bc4c78cf10ce21cdc3ba86ad00ce140c5058616a3030a3c14d85630eea3a5420883229c1f017c2f18c21051e0a6c2b187751d2a33c44b683a5131d1df6907877d0686383c8c5838f1366214c50285ef0a66434c8c0518b8686462c48080b110820bb42688ac3054a464c3bc8fb70f9a1f1c3e78b431726229c57a84c113be192c03785b9147d462e1a1918b1786267c2f182a523261f343e78d3d114e39a40b98199043e2e1430f86f51362182456c518b868617842998d751d421f3445291d111c6267423d84d10a8a36bc4cd8bf9177e0a043948d3301753a862998ea09c1f483c26684ed1e16383c4d98a052252269a785c0b105da44a41084e0f9c1e267c10f85e30a5e2222707c3430bc2473429985231aea28bc4ce82a518411df6907877d1c1e0e3c4d98853140a378c29985ef21a60d1c8a6918b1479383e9078e0f23fe48e41a38f0b028224dc1085239824e24dc4ce51ff847a24dc10f4f0b8a6617848ff81271e1623e28ffc5e10a6624dc2cc899d1e17134489c918b2281383e9078e0f120202c417684d515860d1c29c8a33229a3a240b9805f1e15383e29791ff068e0cc44cf88e3024e02bc2f08ec91c1e45028ffd20f23fe08f45e1899f09aa15d42f192370f4233dc43c821d00be0a0414d8b71063e05cc6788c830e2226c291bc52f14aa239c1388ec904d547fe297920f0bc2136c9068ae91bde148c0728829145e1e8402f9189024e02bc76489568efb0b9426684ed0efa084410f89a7133a265475e85330bc20d1c5738ae9039a303e070820b23fd1df6266920f181e0e3c4d98853140a378c29785ef0efa0d1c23d8e89229a48dc5254c0f899a483c6078901016221041768ac3068e1de429c8a33229a3a2491bc18d053601ba607c4cd241e0b940f7852f181e0d1c198899f024e02bc2f08def1d92383e41489570f4203940c08100981f383c29784cd246e08f45e1899f0aea178c6078273170e06343d08c8319ee2214321821c981f178c25484a7099a3d3c4d886090e22339c8c18281181e0c7a7a7c6711e9d48de29785e11bde4834519916d104a2d0c0c6875b10ee1f343048777024e48d64d08cf10f15383e25386630cd616cc7078347133e238c09389a122723d3c678899b2467019c3c54e0f8cd6198c29784a7246608f44d88f4f19e209cc18f818d1c1d48ce2d9866b0cc614bc25384cd1bde483451988251686)) (q (ReplayFast.packedGroup 6 0xd1c29a8a648647087c4d8831f04e61cf472a850f124d096e086920f04b6032400680cf11b226341ce84f10bc60a9c26c8323093a0d048e891d907c61f340cd898f16861414338814f16fa0bd2191c0cf09e2136415388d90bc6034430b800d01920c8c19782e70ace3b244ac807f01421e1c43b86070c123d3c4c7432389e2136415383e31ffa263c0b98f4f0966395212dc10d241e096c058898d11c6281426c8323024e0aa40ca8a890f422cdc60a8f1119c2323c4eb86f50e3a01fc4cc80bb133a255c31a842d0d1216243784323821a238c26c8a0501620c8c2ee85e1133e11dc23f85491216126c4ce801d2416065c2ba878b19e226843888c8318720cac1988999204202ba191c10d11c6136450280b1241e0b940f7867906560cc40578ec904161a344ab858300fe03940be8f810f1633c44d086090cd622b42e2805f0f1e1edc647815f13320f9474a83228cf3043447184d9016219e44cf84770a9217ec485899d2416065c2ba8c830f161c4467889a08cf30b942998ae715d2303c057425b854e096c480838f073a13642f1834723c2087403180610f9e1f0c35b88a70ada0f8c47d8cf10c3a0f840a08fc11a661c7c47043e38bc633a212dc2a704b60f8c6f188d9136613641a3847708fe15242fd8e731132242c4e084a7134e065c2ba8c830e3a1c4453f8f4f13790f8e12d82a70bc60f8c33c847708fe15242fd88991216133450584f1093a14141a091d103361c743e6876113ba30bc8144a0b868e08743e68d3d1cd22a24834467985ea08f48e88ae515110f8e12d82e507c611dc23f85490bf62264485849b094e007c00e86790a0a282c195832f168b0e0c2b34a0b812610cc04c84d90bc60a9c76a821d00c61f3c3ba88a719e233bc4c74679812610cc04c85e3054e0d1c898821d0f9a34f473481970c6e3d3c674890c87c7178c15382f5068e4784031831f19e233a44d8425b854e17bc26f8def104a2d0c7e487cd23a208741a388d90eea127467883e3131d0436086801301a2033c06482e504b6124c055839f103617cc2f1856d12fe282c4c3920d04d211dc2a5847f00a6366c24b8cd70cf2139425483cd130606cc2968717231625ea505c97f1036178c6ea8f9f04d225ec444cd550efb2d148e8425b85ca07bc50588db04b602c44cf88e3140a266c2f08d550ada3b1441288291686203c3be88f30cd221dc795860920f61e2a3bec56d1d8a0e64604899d00ea238c025854d1f3e474c66b81270656255c9008e85030e113a12dc8db20da096c86a888912020e3c42086b705da0dfc268877d181219a40a08bcd0421096e46d804b0a9a35446d0825b12020e3c35b814109a230242b68ec519ae0d04108839912c21c746bc4da18a9a354402589b3178609cc11e8c090ada3b1466b83411d9e087c1cc826b09aa35e60c38e8a84b7236c83682e51af22d0c3e691d104b629fa6bccd791aaa01d449f425b8a9a012c7078997181201d48e9899504b60cac6d04d51837a0dec7cd4a0b931a185c46c839d0ada01d42f184f11416141c1a4920d05ea11dc274847f009e12d424b86070a8641cc4414a0b89e223642f1856d12560bd42688d5515e62d0c44f87cd23a212740db8a0b126e3e944c785050eea1ab614d8cee821b1ab417281ef241e0434055897f073e206c2f18d51130e19a4906826908ee152c23f8053092e133427284a70952260c296871723c627e48c1860905020a943b7898b04be0f5c4bd520d8692178c6aa8a590eba20a432191e591760e526a8c81b0bc637541348d55104a2d0c3e691d112f63e7c6a885f29bab11dc2a84d5589a237ba6a8c75b00ce1dbc678898b07c718246aa410d8d5a483c46d810d120202c41c7884105da1344836877907c60dfc1a486690efa050415291d10e3239043e38fe9172628fc037477d9e6e117c4da8211051e466a1f1c83d10b6134407c869307c605041a082a523a2390461087cd0f9e15045a188a70e3a375457a43e3a3e63cdc21a83bd136a0b1431381f517761f0a086c8db241e0b940f783e3133e238c50285e109a237bc412882915e61d6c45d889f00be043447986690a6245b443b878b0c1226843be8127055f1c646a8410d80be236c4cf84d1140a1784025854d23ca049c9008d3301763a1456c8ad30c12182c4cc89a10f160abc0458d090ad619c438f8c4d094604342884e858dea1c74742899ca4031344140829f05261e2c4cc808b1a1231342768173133a47e638e8a74a3cb3e7c21a899b058a48ca1f1c8db20da0f8c44490d586820cbc1a491f912f9222646d906d1112214c55f89b321a614c474482a5051e29fc79b89be9113222413c821b047a474438c87cf188e0e5210dcbc323e63cdc22f8271048a087c313828f03ea135410d4889911247443e687cf1686311c6f784d113021c641ca48899c1e13446f78829168622ec3e6821d051e22244be8a590c860e52444d1f31e6e262422a8681111141b62f785e313650f8e46d83e310a626cc8698def16861f348e88a7f23e610d441b828121a90f8e46d82e507c60cac1a0832f1c1e41b411e91f304e141b6025854d23a613446f7882515e62d0c3ad889f0f9a017c12d821703e641b407d80f30d1a0c94193811d05c2143c20e891d08961bd44f8506da3e610d430982c500ce1d2a12dc4d10096096a1f1c8db05ca) (ReplayFast.packedGroup 6 0x39b20ffc05703fd330e29691a498430aec7d14c138a6a3d32607c5df20650f0639883c080b30164668408d882e0232358c5f50d612ff62a28d5c8a9f153c8204bdd88522f722b7c56f1b752c3e2758b0e974b2e9439e8f34880f19fc2038d0a974b243427c8f20972f12b42538898963701840c48d5295cb0a94147829b089634544c94a91851e0a6c4dc86ed14cb01d46614a0b895212bc44c44b185020a3c14d89730ede01e41ea8e9504be12c466343e387c2384a086d20f021a096c12b83e30162281447988e309b22994064800d01a2266c505899f08ee152c23f8053092e335c2728957133a061438b852d1855282e47185df0cd23554298882922da22ec505878a94cb0434907825b04ae0f8c47184d9140a23cc2ef8669016240ec3c58a65133e11dc2a5847f00a6125c272899d0aea2a444cd88ad024e0d1453d4a9180c206443ad886b152529964718d550a6220a46b988bb00c2266c505c8ad0ad3049c29fc3450e3228021f1c2a70a7e032400680d107c60e3c4298abf138220cc1a485ed09b208743e68b43185e212c05089b300fe152c0298cd713cd0f8e29f80d1001a0324153856912020dfc35b84d906922a442b68ffd07c6182c0b988fb0f861df61f08e608ad3178c06882a70ad22b84505821d0f9a2d0c4258bc3047a09e426c8a648ad303441538093086602643be84770a9611fc02985690952125a3bec0d10efa0d249068a9107c6222630583ca8efb178c06885ad04f222b46aa86cb16861f3479582e7043914fe153853f071e2afc1a485ed1c82087403180610f9a1f3c36189c11686311c2b680d9115a212c53f89b30e3240946cd453f854e03e42f1888915c23b5410e83e300be018c03087cd0f9e1df447d87c316862f5c4538c4712022104421883d06fe1adc0a0856b07c22184410885b0e3203640a9855d08fa361c0b98ff10a7d1df60308a0b0ef92b861a0834912f9282e2f182a708ee152c23f8053092e13342728a0b15c247443e68c2f14ca16b44c280d90336335c85580a495c325f490189949417024c04c8a6513011df62f18a0b09b21df411e827914cb1c64570477d8bc648346aa877d12f9282e1538093013226045e1834109be14c461048898bc6024c2198099141622241bf86b70cd215b406c81b31f4a40ec3e14a0b89b2178c15380611daa3e146a9832f0692064447a8279130a03cc2a5805317f922260498433013213642f182a711123b547c2832b065e0d2447a85ad04f203cc06c854b22a1222604984330132017c0318569111222b42d6920d04e522b62b68c1291130c7c90686ca8ad3024c219809909b211dc2a5847f00a6125c27284a5083a16b49018636883b03640d98cd7172d0f2e4d88273063e15ac609425784b60434907854d04ae032400680d1079602c4502899b1baa15b47cf88e3133e049c26c85e11aaa0e441548af3133a1e2444f8b1b13ae060c05d8ba512ad0f2e1e5838f10a627044198dd51f3e41b44d9888914fd0f2e153869301f2178c6ea83cb083a0504480883d05da0d0456284d910b60b5220ec5e3054e1534049841d06560d047cd8099047a05cc6aa8b09170110762f182a7043a0f8c3e68b43185e212c5e189b104e608f426c8b8118e6228c0b984a319be087a1e5c54d01260b942198f9f06f60c6404c8f9b0c2613640b9832f1ff9095e12d854d021a483c12b80b1140a3754471899f09b217846aa882515e63f243ad889f0f16017c030899b0ada03647cf81270552275c05d8391133a06d4394815302962ef41e5812e872313640cd91f884af1a4c12d80f9021a483c1538257071e240441e8dd50bc6136442d82ed1f0a018435b8f9f02820d0456282d59d12066c2a04257821a0a9c12d920f04ae214c4198dd509b241b44d98d551f0a2d0c03087cd138247447cf8a7e84af0434153825b0126483c17281ef0c72178c6ea856906560d04197809909b222b411e80fb1f0a082c079868d00be018c0308325064e264c4cb82e1072210741e582d504ad22b67cf831904e2459c30945698bc60a9c0498ed5043a0f8c03180610f9a1f3c5a188a70ad2212c5e189b1063e09cc11e84d90ad618741f089d71f821c7c13b484b89be37ba2b4c4331f3e02646aa827284b70434907825b0646003406788d9131a0e7427885070bc60a9c26c8349241a2b8466c82f50dea1c5c0b98ee10a090c8e90782e503de0c8c058898d11c6281447984d90a6a19a42ef834b14ba41fc81d8609133a1e2c4d08569024e1d8e38c8f5e8ad3157c30388e30e7a0f5c36c850f0ad239cc4cd86d580f240522b4c6070502190c12f8a0100be1d8a191c2a7064624041c7839d06fe13642f191e1068e457c54891bd00be018c03083e30422181c3e787c30d6e23ec2af88a707c2276447087230db21b5428785010d7215a45de812e86470a9c19188d909e2141c2f184d90692212c5708e4105ea1bd438c871700c2127428286170cf306ec7704323864619e46f18abf14fe14d42f68b048cf30d1c15385e3043a1f343e78d3d188e2a242e2897c86470d1c15380930866026426c913106462afc4e085350bda457c8de915d134e1f3c4d981bb1dc2311c39e824f13790c8e1a380930866026489882a70bc647841f1821d00be018c3e687cf1a7a3a846238e6902e6065c19185c5130a3b8439e88fe8b8b))) (q (q (ReplayFast.packedGroup 6 0x1154249898b019e14cc5738d7507fe260c64ac36717f91156238810d040617f42f082e5009a2904113836703e211542b190bb011613b4626850502e61c7453a4455819e14cc5738d7508aa430c0e64c4f89e225fc75a89a9019e14cc6ba804d1a2a13b475e441f84060b9424e88f90a662b9c26880fb15d21a341b380e101ca0c9c1008915083e0b825b5c471021a080c2fe85e103d20b941408c5f21f20de40f88d55148233c44148b430f422d144c7898b019e44e404b8e68968b182433588548c8b11c42ef8a5710ee190c322912314012b962fe820306fa3daa52ec34b0bbe19a406781e908e23a8452e88bd0c862802545c9870b5a398c4be424f89b214b438b8575049e16742ca8a67832215724b4c6f51c5120ce26d8a46903b14ac62745c5854e43da2a8cb410aba283a220c0931202026454584f0843711ec71940c79f4216ba054ce8b0152214c40e84730152031c55f85ed0692214c41982e5041a07bc0ee838f08f614c45248829168622ec3e6824f202e08744de8a7f054e0a6c40d91810d85031e05480c711b23a2c23782d90aa2086a16cc2e506560d041978a7f063220da10dc0a91366214c4198e8b071e11ec836821b1036136415380c711b200440ee821d23b61f343e78173168630bc4538a470142269c264807f0abe193c4f386f51c0a162446a87070df229fc4de867123f9086e745846f1e4202a406388d910a620cc0ee906d13660e3c10d82d9202e087453f832f23f50b6623d84d10f9a1f3c5a188a7148e269c22f84ed0abe35b453f872919a5086e14082a5086a29fa063c0a910a6207474580c7090211ca063c347015216bc3ac88531066077483689b3071e2b9c23d853314922d0c3e68219043a0a3c0fc40a99d1611bc17285e30b7611c42df80a9018e0b64220847f0a96014c54c84970b9a1724266821b06560d24570832f242623d2220c27917860d2426c821a85b3031c05482e51d1616fc23885bb0bc637545e184d904360cac1a0832f047a0c6413840c781520a9c74585bf0b76178c00a81dd018e47b410e87cd0f9e34f4623821b09b21712063c0a905ca3a2c2df84710b76178c008846f018e11fc2a485fb1132126c266801d003e086c195834706820cbc5a2849c84370a9c0498011002a077410e91db23ce1f343e387cf185e2e4c45380a105e2192c22084c90131031e15381dd05ea2f0c1a384d9043a1f343e78c2f114e396405040a99d1616fc23885bb0bc6005423781dd192a02a4063839f04d2261c23f854b00a60d244bf8497099a129425484e5130614b438b85751402299c45e88b512f62f5c5c9841d15261654178813f0be5031e0548c951d1616fc23885e321aa236c1768279043608f48e8871916d502a664a8e8b08e2178c00a846f03ba47b40638493073e09a44c3853508fe3b5410c91bd202e07cc4bd8ae5130613942a18fa9092e171c00d8281051e0a6c4b9876f0152241c4b4820511960ffc37f82d913d52b9664a80c712fe124c4c38e8b073e14d48f685bf0b76178c00a871709aa15d450089f9190622ec140828f030230544b9893b1dd218844f440c7a3da0b9474585bf0b76178c00a846f041a07bc0ee8d0b08fe13a402784970a52150c2818e93018e2b9410e87cd0f9e34f44538c470b8a416456c45c5920226042e284f09d2747b42f181dd042214144c28f4f15230a3c14d909c818f166426a80c7043a3d443e687170e2234f428388ff170e3b2a063c59905020a3c14d90bb15221e9462380c70d961f0c38b8a00818f135403b8d15018e15d44da4a91970e04248608a909a173a2c00a85e308e216fc8f685bb03ba0bb417a82791a163a4c10f84ed0386329c18f829b1e9f087476ac7cd0f9e34f462385c49d273a2c23882e505da14d45e185e3002a08340f784d50aea1c5c5688b5513f205cc1398281053601d45b88e93063d325674584711daa32546ea8268992b3a2c23885bb0bc6236c5e18c95047a474476787cf114e2d9a64acbc3086647cc21a8f3723fe09c4162824509aa325276ace8b08e211bc76a834705ea3c842494ed59d1611c42dd85e308de077476a8f4f04d225ec23f85490bf62264152890b099a260c38e8f509e9f3a2c2df84710b7600542378f211a17178c0ee82ed05ea08f45e18d0b0f9a1f1c3e78d3d1726229c73482f108822d9a76ace8b0b7e11c42dd85e3002a11bc0ee84331daa08743e687c70f9e34f45c988a705e20e647a7826908fe15242fd8899172e026448584cd094a2b644c18cef0dea3f044c54f4f9e4210cc17682f5246e47fa76ac2e51d1616fc238801508de08340f781dd05020a3c14d8ed509260e7c134876f08fe15242fd8b971416242c12f898307320f542978cc51e9b06342f94ed59daa3c8623f84e911313b5621982ed05ea47fc18f8245246e33c403b879d13623a545c983a5135d3a2e106810c99a734cc46a4a3b8a7228ea2c3c58719a50e2e340838a9cdb178c8c147ad80c61eb2720c4cf1ef13686154911e9af3135c85e4761806a1d8263dc4d718f52ad601e8ab49467136c5194a5983be2962503c2cf140d083e26e820e9abb00ec8a04d518bd23eda685c5e31eb9176629785d899d314e47c44a75899e29d2615c185185527e62f389f896f306145bc44858bd6121260dc34318352ebe02a8bae99bf135c82f4cd18bc2) (ReplayFast.packedGroup 6 0x95e11282e50502095c31e87ed123624bc6b689398a96403a497c05104060a048f890f906ee0bdc13482230456136414a81f10b96171c12288ad175a288c13989af04d601841fe85831745246e028828111b60e9413c8bc3047a19a42ef829f0e320a4c1a2831f048a280403b8b9b0116345445e826b189a13342768bd70b0605cc549821e8fdb02a44cf88e311e604342a5805311b611fc23b8011092e02ac2728295133a266429687171856288c4ab463d85020b94112825708e204341018051123618f466987ed06560d14199822b12f603ec2e4829501e62fd42258aa7064918f6112828105ca095c238810d1236014410185e103d243e41bb84d108f63554111822b104a208c41481f10b9622ec456892d0cd214c43f688770666190c31e86990a3a20c403d802f01de03cc4a9807f07fd24b64c38fdd0b59246e2f0847103d20a041d2891b1aaa2094414886f124a19a43f6887706560d143218d1102e606fc53a8994924b0144140897d053e0a4c365898900ee2e6c0458d1512263134276858302e6261438e8c98923723e46858980874b0ddc0de8d1084af02a46ea8ae5133e11c412b4225850202a41128a0511b2080c06783a513660154807847f0bfe2ebc491805b0456150c266832b0c7f378c55f881b1ad6269a1d2c22511b2033c0548a050a66246c268847b074a2afc1a585eb215e2b9c4118829106e1e8445d8ab3020a05cc07080e50a4a147c4f386a10c7e1c5c37f8831134e235403d8e089237033c14090f914fe0aa414f82930686246c496892f009a34542768939146e15dc2bc8941124a1da631a9100874b089446c8533019e02a45028de308f60e9453f82a9053e0a4c1a1881b0d8626fc0268d1509da269c2ba8a36874b08946f180a905ca28142fe820311b20a041bc8a410456206c00e801b052a26fc48388d50b020e0c41b80e714aa1a0c5a44225844a0e943b48a5d18be334c2ef8d6d201e11fc2ff8baf0a86133486480cf06963814154907f132938164bd897f130615d40cc8ad09adb09a4154823c99a725f4154898698bf2974140804d00b60bd413c823d0cd2177c29a8293109e091445e808b1a7a472c6264a5d850202a44cf812711c623cc4c6847f05520d142ef80cf14ba02aa3b4c3a5044a0a0487c8769040632ac62f849305ea141c26c82a100aa403c2ff86690bbe1dd4294854309fa140c1158505065615d438b86a3117a2f5c549817303223e9430b4c5fa1f20b9414080cf19a619a42ef834b189e317c17b900f08fe17fc5d7854316a213340e683ff1ad715d40cb8ad085ef0a041348271052a2d4417b824498bf080c02a801d003609a4138829505420d7c1228c5f063d334e10190f9050209e44c38055201e17fc26c82a10a86140411586cb130a0cac2ba8b6b0dea1c4449388fe9957016c13c86690bbe0bd4172805b009a080c87c80cf0696313c1388b5106be304437085c91d5e07c413580230b06324c62684cd09da05cc568821e989f0d2c29a86811ad629523b4d0f9050202a44cf88f3131a11fc23b86690bbe14d4067834b14ba02ac26c8295054241fc4cc878b133a082427285431f52125c2e3801b197e09f4483910d12ae0f9405d80af00fe03940be86ff0ed2295252ec47709d2013c24b8543133a13542ba8ad116aa05cc655899a874b089423885e1021a0e946278d5510521e846b68a5d12fa0aa44c3804d19a535b624e85071a170d143f64cd394ba25f414f829315921b2c4c490c31309313e2788a5d13010e96238810d0406089417290f9189e0074026801b074a124c283829505421fb419985630eea0cac2b38c5fa21a173c75743a585ca29741d2898706be3abc14a82a10b9e262488686ca989f07a42f0847121f235545a18b45105222ec412810d040608941728281189e0cac11582230b8e07c462f898f0a0e19a4298833310ee159c3218bb30d3219f44c84c5f8bc211c46aa882308f613441408a5d074a1b8466789131312160c313900a989f1344238810d0bc20a043f685070a660e9457486e101ca244a3f6c1e90cd219121d2c5e114ba2b9c47a422585ca0a040548225074a1fb42fe892305ea08f40678293048a313c1548268989f2f0c101804d1482089c19581f10116345462684cd09da05cc10f85750e3a320a491c549201d1fb64cf812708ee17ec2a48fa9055213a405543a5844a0b9414090f9124617f41018c5f06f207c41158a4119e2015400e801b13620bd413484d9052a091448382770c46160437c83a506620e0c13843a5920e09dc06785fd03d22dac10f8f130cf6173c13e8bad07ca26bc37187ed07492dae0cb8c829247089417282810152267c0f7898d04b611fc23b85fb0a923ea45058b970b7616fc24d890b099a13a400f801b133a02ac0cb8295054226643c5890719e2097c05d89a107320f5437c86cf0fc7155c4cd422585ca0a04238810d0bfa080c5b5832b04560894520801d03e21f8c627892305520d0c249492383d211c42f08d5516862d14414886f0f4213444bd849d02d60a54067853322722b9c3388bfd0896025c07d899502021a34726868b209a03944914c4f89e20d0c47c47e388e204342f081e921f233c46aa8b43168a262c4c7829515ce271c484868d0fc52dae238810d0bfa17840f4828116d6107c154829f0526313c6aa8b43168a)) (q (ReplayFast.packedGroup 6 0x33c1728379040617f47bd801d070629041348271066239cc139856d07fa087c2a28f150e862ff40dd8111123a09dc4d884a90cc6143c31186f902a627741cc8f6d113d0ff6138833104d2033c2c985750a5e2dac4a0871119e226c21ecc0cf05ca0de410185fd1ef600741c18a411366206c41b847b0a660cc40738a550f421e9459b88290912004454080a1032e131c4d388590cf63c4a1e0c87507fa0f6460883c11566236424e82f50cd21c641a2847108f613442988a0116d21222559cc110a6a0d2c55b84cd09a213644d9823d04d219a4427804d117a34f45598e4302fe09cc62d826a956f0d2c29a80cf182204ec55b866915d208f410f87191ebe213c13488bb009a13b460a8ad915a6182c84f4ab78a6a304453f89b30e322b3c23d8a1119f2206c41b86230c4e290e46a8a43137d0f0643a83d9182204ec55b83c111b20bd40f4866908e211ec298848922da20a45798b430eea22ec44f8b4513b2263c4c88bb3242a159a55bc87509a213644d98269059632aa1e0c3d9069614d4067887518220ff409d82e5156e30f43348c4f15d2087c13482711ce60d7c13981bb07821bd437f870b04ee394c4d843c19ce609cc50088bb182a3c444ec89dd02fa09dc31083c0987b14d46088203136611ec50890af106e20a4579835f0f42227c08289d901c223543478eae9823177c8f54ab785960f641a58535019e0ff443a82e5156e19a46558ae988e23a8457488bd1b1d2ade0268203134e26cc0e184ed1422329c41b81f118210f661fe8875157e141c4c2827903d2033c23885e108f613442998489229a20944148b4300be1e845a288ff07b225f41a191cd151239a4072898702e6244c02684ed1b250f6602f855f0e7a18fc4c3892d00c606ec1ec8e550d96143c7e5463f809a30f21fec87509aa0ff431f8ab711b2127417a86690bbe0d142388bcc956f1c5c067834b14a608f47198a7e8c7f0ff429687170aea135443a82030276381431f88d909260bd42ef8b7908f633e470589590c42188c2b18991011e413a31fc7170b26033c1a58ab70c7e09a4719c6690bbe11c45008ea111793816296871709aa21d409d804d0596381446c82f50bbe29d423d8cf902e6189c64f85629c0b14b438b857509aa04ec067834b15a205cc0c08c9f189a02244f3891f04d6177c313847b19f10ff626a887502760b9455f850704f207a4067852f08e2178423d848915ce20a45a188f50f4221bc5a28ac911fe25f41fe898718be065c7c087050d962ecc46f43fd840601341658c110dc207c44898bb303020ff243ac47f0bfe2ebc43a84f11c0a248c6854e0589ca3af2685cde30bfe11fc5d784cd00b62604685897e90eb17fc23f8baf099a403c491805b09ca14a443a8d6b1c0a269c28289851306033c1a187629c0b35ac09d871d18be0d14702819b1909381624980cf1c0935ae53f849d12fa26544bd8d0b8bbe41fa43ad00f0a0217fc23f8baf09ca129c02d892300aa080c09d82e51ef60cac1af8d0b10ea1bd438b87110a0e261c47f8e731e6a16b2685c9a70a0a26140e686690bbe313a43ac2e5040601542ff8f7b0656403c281852908fe2ebc254805b1246133409d857518be21d409d8c8502e6065c0c888d90c2e19a42ef8e551402263c45d8c1519dd32162ba8a850b3a3d0446c4875a01e140c2ff847f175e129402d84cd00aa080c172881b092619a42ef80cf0696313c5aa887507fe17cc0b9835f1f4a47d262fcabf0a0e3d144c34c558a721c740cc90da97971dbc306898a973710a45fa4b2f9f4e09ca534cea116c200445344aa7809a13b403a81b9177e3bcc5e54a5389aa15d438e8a5294bb018c6374a538332320a51bc5830aea250a3f6c07f0fd90f161e289828ef709a410f877b048925e62978533043d2506067826904e2087c18f84d906623dfa1e0c3c104d524be1ff8ae704d11fb6040891e8ef702042ba91628c7b13642ba871703222f9a18dd0cd12f60a7c3b742ff863e0a84134422589b20bfa0fbc055165d04ee09d81f7071d04ee0fb813b044a0a045728051040624040f4837f127219a42ef82ed08e2134418d839f052a0a8415489b50f8605041bb88ad04561adc2e580d100c2288c3ad89610f0e01fc821431b920213440288281074a050414f8293068a2f343e189b521860842112c1f7044904ee0fb828102760c6a1fec06d11bd0c6e1128203073a0bb402a85ff201e248c02d822b0a52150c1bf839f0656084433485df0e2e065c52986a2844b02a4058413b83ee2404112813a84af0d0c1a5897c827713442f0847103d20dfc1ce88430cd214f41a58ac1019e1dec8a68a3d22da025c09d422583ee11c408685fd1202134410185e108e207a414082e5073a033c112839f052a0a8415489b50f8605041bc8cf1045623ec00d86090cd6241c43b88e1113a188c64242258bfa080c140804d1482089c195837903e2050414989b50116345462684ed02e628cc10841f78152089412b8a05127226cc2d78759050228145728abf1bc6214c028820321a611ec29890af1046315411d881b052a0a8415489bf03ee1b0c53f83770456172c2e485c714462f945d689e7106e25e407483330d020ff418d423b90a6434c1408ae5157e14c46f1847b215e20a445d85eb074a29fc38c8293068a2d3c35089bf106e19f4045823b11a9) (ReplayFast.packedGroup 6 0x28fc62681b10b59219637a871d1c522612173c24f074a134423d80df127204ec55f8a7f182214c41a28719215e33e441486230c4e22ec46a89bf169e1a8441b867b1735093e1d284d108f6037c028820302760b941bb81111ef617742e585c92426093c0f4847115ea20945798b430f12219443a88950192003417380a117023cac03d84c900fe05cc2d2802f19f6048419980ef0e2e151c490489590ea11c40f48f851f8e01842d283330e9622b43094875930e0ccc1ff4865874a037c028837702220b941018f7b0bba1724909824f08e211ec2688af515e6227c3c488291176172c09d84a110ca032400680d101422e0403d84c900fe05cc017864b024203bc30584fd127a3e9448c4865874a037c08882e5040601441bb8f7b0bba1724909824f08e211ec2688af5105222ec250882503d204ec7c28fc700c21694334853114021a7c38b8681039a3e4430945a5925a22b436544a1930e0ffc3348531183d093e268847b10a62afc40d883710ca14c41998681215e20a443788bb049e1a844d386f50a8e157c0e08f0719810e9606f893900a2080c09d82e5136607a41d2827915ca48641be85fd0a9a3d5413483d91ef607c411e82ab048a189c04084a10ec609cc06c85a518ee0cb407982708ec703445ae44a18b6a12822d2c54d06fa014406c8f9119ae31dc10f826b01e61c746e38270894300442dd8455a00e02821d2c0df127226cc0f4813b182219a41d2823d068a1c645008257117622d4304860b172626c418f8a3f0ad609cc06c807907c23b140a9826902e63c421d2c0df127226cc3348c1103d20144101813b05ca0ddc7bd85c90b8e044413483d9242609c419983a508aa034413988ad1f220c7c8b9821e88ab40ec18f88ad04e601845af817302ee440a1d2c93902220f64134837700a2080c00885bb04ae1bd438b86ff0e16087c13b89b10a8e157c0e08f9107ce098c6528f9b0b561694139827104d6413c28784a70ae6091436c840307862e8c4d742579c6e2802088c2cb0749037e06f890101be0e7412b81110bfa037c22a838f0276134423881e907821784067814111f60d0c33884a10422151439a86a90d1218b434688e1073e0ef438383f31c6118b639a84ed170a29bc75844a18a7235d222ac11101be107e49182ec84af037c1ce82e5022217f41bc8a4104063dec02a83d901be04ec0678257071e07a423885e107820e7c47d8f8519e2018c3e143c18bc218243358b4510ee2d0c44e8e9f0915095e1728379040617f47bd805505d9044606f839d0222095c26880df071e11c41bf918d0281044606f839d04ae037c08883c10bc211c40f480cf09a2120409d863906fe0e7c334853d158235cc58d903b092205cc0cb805f0d6e1f0c4128b430ada3e9443b8b450a1a143c3038ba511f50f0606f83c106960dfa1e0c2cb009a095c08885e108e207a406780df07820dfc108853d0c7e017c8a643c1946605cc0c08c4d0112258212bc0df05da037c1ce80df083e016c12b900f0a860e3c0678529078226544c2876313050f061e0838e883f016c17280df00aa17fc1018f7b06560444807854304220f06067900f0a5204ec1cf81971cae07f6788871706fd04461c780df827621d406f8de30ed620d425084f103d21fac3bf8895019e2f0c29984710bc207f42fe90f911f20d0c0888d751d42133426f8b451d7a24144bf85450abe1cd45c286710d520bae53885a083fb378c5e185e108e214cc06790f911f20d0c75088bd130219a44274111819e0d0c2f084711d421fd43ec853303d237bc8e69115104a20a4073875b0f422a24037860b07522f1c5e282eb0e0e18b456b82da81bf21d409d83c10bfa044406f88d9093a0bd40f484710bc211ec2688af510522bcc5a1886f0f12227c5a289d7131e264433886890e3e1aac354832b0a5215142828c8d0e3a124c56c8ad30c161154160877481bf04441e085fd10ea0b9406781fd099a134426a84b9097a0f644d9823d043e013452081e9068615142af8367154e09c406f82730756062c5398e690cc61e6c66d8ba1095e22847f0826a83fb033c08883c10bfa21d40fe847b0a662a040f484710bc234ac4148b430f4221bc5a28ae915ce24bc5448995083e05ac1958bfc925f260c4978c9513152b9e57385fd1592107c07d816b12f60cac346867121221762574ca8110ea0f0408881fd0bc211c40f4853308f634ac5a18b4510521e8457385fd05ca29041958367083e36bc4848ac90c2615ac0e68ab78a8a2a9a540c875078204440fe853308f6033c09d8a7f0686294c4d38a8110362ace5468a89002241c2540c55f0a8a0d0c09d82e5154e13b44e0818b1c861e846438829101a1224515846f239e26f20fec0cf027626cc11e834314a6087c2a2855f03fa09a40ca8a891ce61e841398b37182a3c4467089d70dea01fc13b8bbd04d507f6067834314a6087c2af8545136607a409d8aa709da09cc1d5818b1cd229cc3d085b90b6616fc60a88790c96017c313901f048904461e085fd10ea0b941bc8a4107b2044446c82f5092607a423885e110962bcc5a1889f168a263c67881f10eea07f44a0ccd10ac50f6626884d904d104461728379040617f47bd801d0706290409d83d903d2044423885e108f614cc5178489125e2b9c0318b430e962d141feccf11211044609d83d903d2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a45798b4310ee21bc45d889f1e561f4c1958345125e264c14086431582344434c899502e632da3e9c23b0582177c1eb84d10a6201bc005847b090e2bcc44f8829117619a4004882510ee2e4c15781111402190c44a43d784760b042ef8669055e044402d8bc3047a246c1a2871904ae1df41dac6090c1609cc4d8831f0ada03641f08ec4858308ec157811100b601bc002898104f225f4432847b0bc20b04419898515821b2c305829f0fa62b6a160c23b00b609e42f0898109a20abc088882510522bcc5c9886f1176227c492892f112908ee157805b13662afc608811114fe1c64298806f001608ec6f184d108f6121c4148af31176227c5a78ad313b2290c41b42af876a0e741da805b00de0024005850709e20bd446c86690bbe134423d85311b7e20a45a1886f11762d14795898f0eea0b04157849c85830b0403b853109a20f5c31f85050e2e15d45f386a30d3205cc19583330cfa45fc23243b580b601bc01d82ed00de00ec02d800b13662f0c13c86690bbe0d2c29a83b5047a1c64427877d110622f4139860b17ae0c7c1608bf9043e13542ba8d9e876b177c334806f00760024002800b00620b2c4e9821f09da35940e18bf9194e022c139831f048a182c14483b51171274e29a834b00de00ec5e18007001200c438b86790d4609cc45e81b71a7a31344e9808904d52a7e26a85750e3a14bc0cc8a9b15a52a064798345024d294e479803d04f1285e01982689243428c13c482f831233623f7c5e30e2640623bfc62703ea100c041826c8efb07a433485df0e3228fc3f78a008cf313542ba87170a5a1a8c45e88b517ae2e4c5498cfd0b29180e02a86031ef510b602682cb00ea06dc61d8c4d094a37b21e0c3ab031e2e9c73143238c123472156c6891dad096e7318a9f147d093e21683d503420ab4824413b83763e92086c56d156d037e49189b2815324e44d9406f8782037c054806f133e3754054806f01be17ec2a484771f5213a4055890b133a133405888e302760b944c680cf0a5e065c086812704b611fc008849b1aee007400f832b06620e0c057410d8686294a06fc06f01be02a4127899e81bf0c8c029854b00de02a447180df01561364479813b08ee02c4502920f021a11fc33485df002a00442dd849709ca267438b852d16f22db412b895702e60cac91743e39cc6266a191c06f0152238c06f80ab09b223cc4c680cf069602c429a8323133e17ac23d90af10521e84082852520ee19a45024323815201bc471813b131a037c05588f3069602c4739899b019e136450283230cd2177c00885bb20fe2a3412b899d024e1bd433c40df81be0f0603780a9049f04342388a0481bf02a403788f301be236c4cf40df80de02a4471813b131a033c1a580df0162267c23d853109a217ac8578a1110522bcc05787a11176227c734810513b205cc07080e50a4a02ec4ab86a101121c5c704899c81bf02a403784e9009e26341a588e3027611dc0588a0504b611fc33485df0b76125c12b85430e2e2672037c2e50406037c028824f12720f0447c806f13022b9490c8f5503e2094c12a82ab178625fc6f185e108e220bc421884b15e61e245e1897f09be18e428489a912b6060c697406f849e0f0447c8de301be24e45e185e108e220bc3348719068a01bc4bf884314022da4425406f849e2404049824f078223e41a287191bc619a406f89391786178423888350efe07a44418a0114ae182430588bb172620a451f8def00de136c3ad80c9120a3ad449f83e31d790f0612790f8874b14c46f78681142d093e06f8051040604ec31c82e5049e0e94572921906fa17f47aa841f073e3dec1c7814103aa07c4128825304aa120426884710ec60aac28483c10d6e26d44b088fb0ada060c7e086f518710e96540813b124213441d281e908e20f042f0824f01be0dfc0a088fb0cd20d1438c856b179a3fa410887c315820e7c3b186b701b206d43be4ac189da06fc03b82c116e12a0606f8377074a24842f0847109a207a41278051027604441bf839f0cd229c435b88ad1f1e1f0c294916c94e303448b34921849e037c28ec93905d90e961c7824f81be0144101813b0c720b9449c83a508f613441278ae524320df42fe854d1eaa3dec0ea81f104a6095415585090a3a11c42f08af50782208c5798789113e24844eb8a6f0fda2c2c73181730306048406c891894df262c7eb88ca924325ec22589150fda189c2c188308a3b29fc40d89bf0c4e02044f3858303062ac2284c54d06fa01440778c771982143428481a922a50b9e37a870717c62352127c3a509a211ec06f820302760b9412782e708e2178457a8af3113e1474195892f124227641a2833301f62374079868f14dd24be195805104060b9452085cb0b9224bc4ec8345066603ec46e80f314df29145c8492f92fa21941968d9d11ea30344c4451d874a0b9c238847b09a22bd4579889f105222ec4128b93104617840f4824f01be04ec44a89210cd214c44ec8a0110ee1a7c38c863b0cf61a0428e80fb11ba25ec41880f306ca2e440408429089524861d282e708e211ec2688af515e6227c412813b03d20f0412780df130e23fc496897d072215ac06c89d7130a237c2a381b517561c8c2d584a90799225644a866914021bd438c87171c52265244ac1e900a225f44328d9d15b226242dc82b50116) (ReplayFast.packedGroup 6 0x1424122826b0fda189c2c1818307ea028c55887850a462e84808432380de08ec10a8093006600dc01a8dd5062f246c491898c842b08ec0378009001600c431c82e5062e153410a897f1baa0e7c40d826907b211ec01e85e1015617f41be8ae504063dec1408f5512f60c8c0f8825514de094c155862313ae14244b988a5200624ea10ac23b00de002400582e50c76486410a803d0bc2238c05884d10efa267491c84ed037e38a4742861f0e52268405d86090cd6188c628477d84760b9490c806f007a238c23d85e10a9a002400580310aea20cc4148b4310de2d144d083cd024e3a147d68c98879b19c439b91fc842b08ec31d8dd505ca48642a6806f00620bb45e1899f0bc6085411e82a51d9e0f3410f855f09da06fc71485a30c3e33cc3948573136209c413b86090c461a0c321c3f3179d0f3611d8dd5042a08f476782e52432267c15283410bc62f0c2a6806f0012002c01884d5064626c42b5864304e6036403a81b119ae0f32321c06f00120eac0c983ed089e16e440687f1147d085611d8dd505ca48644cf85e300de002400284351e6e3e7c8f98281058a09141398271063e07d4197860b042918ee11d806f0c763754321463b84760b9490c4317847601bc18b82ef2376248c48d4317847601bc18b892b21690c5e037823b0cf20024005803105ca17f402d8a4106560de418b839d09e20bd424e85e109a211ec25585050a8a157c2768aa70c2e18b451f87f310523054442877d1b7e182c31d85130eea20ec03d8c928efb13c48ba8ad3217518b62a286630cd618b44c744ab89e211ec26885e10aea1c74419882915e621bc44f8c991b3a05cc0c981870ac6185c4ac80750ff10c5e11d82e500de17f4520837906ce0cac02d8679000e0024018803b05da09c411e80e70efa15142af84ed154e09cc0c583ab1106306c51f85170fe20c5c40689af112a1bd43898707136209dc33891cf0d7212aa44ac4ed089e112414083f1087a09aa441c54500b617f4331866b136218b6316871f02151df65e1821f12f213542ba871d0332224a33cc8d9058200ec06f43e1831e0eac55542efa15202aa11dc23b00de001c004803107c20bbc01a80390bc600f44c3897f073e124c1348669069211fc2a58477092e133425284a909ca260c38b85750cf20e542f988bd01b2335c20e8bd7127625ec0c38a9285df08ec037889505de0e7c05880370a390bbe1f0823b00de00c417282ef015623cc01b86690bbe267c23f854b08ee2a6424b85cd0b92129425484e5133a1df419583450666049c90980ae8efb01bc01b899f0a96238c0038009006219e453d899b083a049a177c23b00de24e4177897f006e2f0a177c06f04760f8449c8921040600c417282ef006e1df41958345066608f413888759ef603cc2e48acc8efb01bc01b893907b2177c3348009001600c443a821f0abe151c4418d6d047a1c643be832322ea09cc4d8831f01b206d466b8f8a910724e4037803710ea087c2a385df0cd20024005803106ee03dc0e08f9104d63e6c139807f02ee143c444887711061e1c37a870b117e26c4493831e9113182430589b1063e1cf4493487580de00dc2ef8669000e002400587170cf229ec441823d0c122222177c3e1047624e41ec806f1242177c005803104d211ec2988487104a20a45c9886f117624944c1854705de0d1443a89e112f50bbe298866904060bbc250869f05ae03cc1b289fc924b0f842ef8669047601bc01887170aea326450081730656481443a4895847601bc9148895015600cc4c6489580de08ec8dd891b201e150c45c88951a1613c248dca1705e922561f0820300de08ec43285df0cd200c417285ff201e11fc23b8b170a8613f428184cd095222e444a832b068a3dec6b548b98a0a00cc4c1489580de001c00487170aea19e450088bd116a2f5c5c98a9305e205cc1cc81530c2e00cc2f948658a0e00cc4c343e1847601bc1f0803510350f8603783b5140a206c01b80a8876b2364019881a847701bc1f083b5047600f42b4c8db05d908ee11d83b5016109b60fa840304d90ed61f0823b00de002c43288db14a6177c2b48349007a225411e87190efa0ed4441489591b601bc01e8bc30692177c33480070012002c79b845f048a087c147871709aa19e46838fe90c120f2a2b4c5df0cd20b940f7806f0012002c471899f09a211ec298848710522d0c45d8b451e5626843c591810ad121961f0823b00de236c321ca05007a26ca1f0c23b07c20e74037803901610f86037823b001600c416083d70bbe1f4c85a84e908ee11fc32184970a860f8401c849d0e321df4441923d0c2d0f861f088e28fa747b41a5898c8c8713a423b806f006211fc24b854321f20b042ef8669000e002400583e10072141438b84d50cf239b48c243e18bbe19a403780070012002c4ce87170cf2220c91e899a87af141c01c88f28583236401c8a04855f061c8d0423b80b60abc11d82c107ae0444176890109a2177c334806f0012002c0a083450e32210443091750f862b041088537183a22ec45e88b5105222145eb8b93215e182451f84bf0aba16521ebc23b06fd0b061c7823b855e01bc005823b0582177c1eb8e0f068a1c643be8883127e1824305856d01b23b1448283e11d690f5e16083d70a6208ec2ef8669055e044403780090016134423d8487104a)) (q (ReplayFast.packedGroup 6 0xe6c24e82390a0e118424991bb0a4e1dd430d82c30cc214140cd8a750dea1c248ac86588a4f13c4269847b08e207a4037881907520a7403187630c2e15b4293848923be14a429585b10a0a2d940b98d4a8a4f01bc40c84f1104a2bcc5b0878903c62a0c30781730336263c28284eb1ec511862fc84f1040608348c784ef059e2904113836703e2159c746861b19261414620807b011214ac267872712b2264407489d084732364238806f103217e40f484f105ca14c433485e5068a08e424991bb16ea29ec52b88290a0a21dc45d84eb0c0e3c7c351898f0e062cec4c842398bf213c4101820d231e13bc167822703e208e430d8c932176310453680890dea18843178959140226442c183f518fe22ca1cdc8d900de206448182f508e217e40f484f105ca0b3457885070a6219a42f2839b092646ec2698b75104a20a443b88bb0c0e1184701801d0a4e0ccc2b3866d0cf6173c34c86f50cb1149e29883a50d3e159c33d866c88c30cac1af83a50acd0e6e46c866900de206416685f903d20834172918f14823b940348b510656185c4c7856701a20ee434087ae821b0434481839b15e21184293809912fe00cc0678a890f4a2d043d088290f3a06541a18de317861d9c0f484710a66217479f8fc91d6a198475e84dd1a56148c28d88931c221c542ae4527821a240c1cd8af108c217e4067820d08ca186c161866112f2149c3f5803b08f628c44f0877d130528c623d803b0bf225ec4ca84d30aea065c6958a7515e61bd46ed86590896188478047eb819e09a411e891b043e0d0c18b86f50e1219642bfc62f04ed149e34980cf00de26cc40d867914fe222c23d84d31bc22a22232c0cf08ca07a4293803b08e214cc23d857f0efa27841a187ea93c311ec29984d31b522a223f5c76f13060ea481b873f0a8a157c27585f30b42322c0b981a314e61644331868924491df601d84cf245915fe23d897b1326134c7a94527819e09a411e831f0686065414e8db688cb033c4d9881b14fe1df436144618bf2080c17284ef059e0134520822706560d9c0f88e8d0c363c6c6498c4114da05cc04486f50e4e1ccc31084651c1e256c4d6890508b6118475e4465946e25e4232803b08f637344ca81d1128607343418db088cb08f4138821f04d609dc4d884618d0615fa1eac9b31b9a269a1cdc903019e11841ea853506961194293809912fe06540198de303d219a45e1876b14e618942f287eb0736313c16d41e380c6078a293c5f90a4e28c433481e9019e1e7c134823d151206543d28a7316820ea41d68a7d063e26c410f861b05861ce42758e488a4f0d2c29a80cf1366206c53f83b508f6134c5448c230f421e943618b3710522d0430d8aa50912269c00884eb151a2a1c14889be88cb240c1ea84610bf20b34232852713c228c601d891a93c3186c4fe90f90696033c3cf826913c20c5c10f452792060f5423083b50a4d27f6275900093c31bd47978dd709d618bc10f870104ed149e48184650c3643e4166834b0a6a17e406782e51366206c23d84d30b0a2784310862f0c62173c46a89bf0cfa0204418883b0f36149c52a80e10cda20da4f0c65922661bd418b89a690cb14d4073868116b116162b985750b06269c4f3855f035e3a3a232d0f9059a14d42fc820305ca07c4113822d006230841af84650f3e09c42c2879d14a91e7e067847113f9161633480cf063e09a41388fc70b6a313a232c9b3103626fc361883709a60204143806314aa1e7c05043d588c217e406782e513022afc4c3886503d209e426984710a6611ec6958a2f104a20a402f8063125a1e8443786cb14aa2a2430d82c311ea25f41af8b5107aa007412e8acd1bfe173c347846708ca44cc46f86f502e639d44c244618bf2033c10182e509de0b3c0268a41044e0cac0f8861b1e3634546498c4114da05cc230807b01121bd431785851cd200ec13c826b0a6a33b22c2c7a10f361e944148ba1188e27842c285351461161670789a912b626b41fb85851fa528c650b8a311b1619a433e8a010bca09da518c9e7146226fa50bc23d14fe17946ae49e1930226244be891311be0fdc01349038bf2240a086c0cf040601bc1728eb91182278418e803b08e214cc23d89fd100617f4086843709a6122441487a114aa2a2440580d706ce0e0c00e8f7a821b01bc75c80cf1182278418e803b08e227f440185fd08f614cc0f482e514820d9c1bc880b01ae039c52a87a11052357469585b3099e306c3ff810d0ae127f629986690696179451e8ea1105222f43d08a5a93c301bc75c88c103d2033c2ff847f201e248c02d8baf0a52150c27e8501100610dc25387ff0cd20d2c0198197062e331437a870d07321b6447b49d38dea28ea497c063076e2a82492c2a31565225629a847b142227945a187cd237a086414680c6910714d43d785251afd078e0f183a9053a092a3fcc269043e267c4d88197062e39a437d87a104ee2cdc5478ee704891f4e0cc8a4a8efb14cc269834318451ba636886d90dd23ee2336c35f159918ee8f687d311e50c8e0c48b24862f15d426b8b6a847719b451f42158a5e13542ba871d03322a6c6ce40a3889a203c4088c150f6a433c4ee406f80de085401a80370066024c11d8005006218e4172831706460bb44cf8bc30bfa0df4572820309b20a047aa8f7b03e2095411e82530556) (ReplayFast.packedGroup 6 0x2e4c139821d0ada16cc1788399075a48ac4d8436384f617d422e8979043e065c26b83a3223a1fe218bc27b0bea033c134853308e217a423d8d5d1d4220a43e687a1043a2954082828107fe039449d8ec908ca25ec30d877d1c7e260a16bc0cf11c602ac4cf847b13c2134c2998471024e28bc79f806313362a5c3c5425985b6033c90783630072096416b84710bd23a843e6821d062e0264151897e862f00e406780970f3e261a16bc039019e483c17281ef04f22f0c13485350cd2179c76a8883160a3fcc10e8399047a0c7c140861b152e097c4fe843f095224d212cc36305b6483c23f84770bee139c24c8fa90a52150c27e839b04b202644bf89810cd2220212cc01f003a00e4067920f05ca07bc12c8387076e19a42f38ed51106313c10e828108a6186c577865b0dea173c4f5831705ae0c941ff445388a62dcc7f9899288a71dbc1d4897a876f261c4be82a31bd239cc3658edd0b590e6e01c80cf130a260c2f38ed51fe608740e7828d0c362a1c4d24259803e007401c80cf072e19a42f38ed51106313c10e8399050224d41cd861b1e5e096432d86f50b9e27ac18b82d707fe37fc194439b98420e6c7f9828d0dd90e6e4c583b70edd0e5e01c8987032e135c18b83a30dea456a1b1c2db019e23cc47180ab00661e7c4cf84770bee139c7d48543133a0c5c386870113423bdc05d4233804a043416d920f05ca07bc1608a05068e033c6f1881b04662afc13d89b30a66134c23d8363124a29fa1b1cde304f626cc26985330b0a11744d381971cd20e8c3d286c3168233c454b8a0f137a155c4e0427b88fe09ea119c849102e378c29a8233136617c444a4233890211dc27384731f563cfc2a184fd1382269c76e819709ae0e8c3614025821a0b6c5bb839b0bea118485a802506560d1c1a18331024e02bc095c7410d1a3dc2012c2db0bea13bc04980cf241e01bc012823308e20d8c4718e0f0ece17a4422882d1d42138c3e68ac9043a04ac1458eb50d9226a21b1c4710a6613bc067920f08f60d8c2f491391aba3a8402f88290f9a1e848c3821c86c711c490781270efa267439f85451d1a2efc3c59037133508ce01282db0bea2ddc90782e503de08f44cf823305bf05cc0cc8f29043d08ce27780cf1cd2321c406812b063e186c03b82c904be2a1c5778399048a1bd4657412b8f3a2e4c3d08cf7052e3374680402585b617d42778b77019e0b9487c89371dca3c740348d210e8202e44bc81730356186c310862f0c62173c734812b0d7608cc7b887a10f3a1e941b1845310522e4c16f83970f7a357469685e9004a26723dec99f136232b44d74461821a0b6c1cd920f058228141a384608d93186c543446188c229fc5bb89b30a6617d427780cf0c4a269c39f85450abe3a3479485a10d8605cc0d6859107521a244338cc48c4b378c0cc8dcd0e1245e2230cb77136617d427790f9126e3c7403480b9134e05cc4de862f1b9a1bec46a439b85b62ddc067920f05ca07bc1cd90b50c76118431288e31302383c5e1876b0bd23b5433487bd189e46f410c828b03f1189606786110cd21e7c11e899f0bce3b5444191bd07320ea4140831f0c362b7a308c8f304f225f42f4853308e211ec3e98ea11b5e26143e685ad0aa30874293c28117f1118690790f91dca01a40a2843f92f2033c21f847b0f3e261447985ad031a17a4525443f819e09e413989b1043e19a41dc818d19890e6e16d8b77019e483c16089b3140a2afc2f88347073629fc1a385f10a6613bc0678de3109a11ec3e98891134e157c21f86c30c3601dc16484b517f211bc6d789c0887f0d1c2f880cf00de0ea414b8883237a199c3e687c70c2229a21cdd0f91dca051423d89c1149a269a16dc0cf241e0b940f7806f1d7201744608039068e0b6c401839b086e025c18e847f08ee15242fd843f172e226448580d7099a12943ff82a3032a14bc18b909707461bd438a85710d7a3e5447b4097807214cc23d85e908e2134c6b98c5d1a56025c7b0443f868e01bc75c88c1019e11fc23b85490bf6282c44c890b099a1ffc29781971e0a1e843ce8b37172627d422c83a30d7a33c474a88f7195a259a1d1c03905323df21cdc347007201bc75c88c1019e24ac18e853308f617a42388ea11aba44e43e6882900be08743d0828114aa3c14082880b02e603945b8890f09da3b243ff87d301ad0b6e1a3803900de3ae446080cf0a6a179c76a86690f3e313c441821d04320c7440581f308fe11dc1cd84371fe62c1414686bd01ae11640fc87bb10be1fa416d87ff0a86139448584970b8e469a16dc3470072033c2f386691106313c29a8575032e135c5f98f050c4a1c343d282db16820e8c2ae8596873711fc03788c10cd2179c1a380cf009e13a424b84990a86171c3ff839b01ae31a421f89c311790e6e037823f230236d447b83b90ae108fe14086bd050611640458ae2821b04341ce810d00de0d5448182ed0076033c2fc890104060b941c7884103d211c4430889104720dfc5788141068608fc1cf819509a60e6c3e18661042214e4564877d14763cfc3d284bf0e2a15421cdc29d00c6354a11fc901059e013411381f10c36198478d8c41042205cc4e9423988e207a401d80cf00de0d2c29e86690bca28f44128829172608fc43b88bb05e21b2430a410d80de0b9408684f111b220642fc890305ea))) (q (q (ReplayFast.packedGroup 6 0x25f452988f30bd2097c7cc821d130a1f1c9138c09172623fc2d6866b147d097e14b828b217d09564d9899f04f208f433485e704aa087c9138c09136209cc6e58f1e84ab13bc025852d0e3631a445a8b93147e09cc2b680d903623b1403a8ef31e96426c1cc826b050209141fa8b18821b094c277804b05ca2ddc10185f91b9e0b3c7a48365044e07540f88ac10c362a1c78d8c9314da2bbc0b981a500f6188431786f504aa097c0868e0f127e116c75e89a912b60eac1f780e90af22e72086c531146e11ec136810d0cd20b842f286a285c311ec45d88b510762e4c2678a3f0c6d04364d389c1106e04344f3426d94fe03ec48a88dd0cd21794203425f978608f4122827304e209ac51b83ab07de03a45ce4255930209e44be89850b5a262447a8a370a56133c1f78c3684a713bc5bb90f9028a3e3479b81bd05a247cc5108ca71dc601ec04484b3146e2bbc37a872f04a2094c23d853104aa00f42f8825f08e229841ca425f906e279c0748a1c84ab281405d8999015e255c33485e50c52101a129c9b3133e0914138831f04d609dc2f382830c5209b2128cabf04f2261447989890d960a0c7cc40bd804a01bc75c88c103d2097c4018dd5063a11c417080d7017a10dc01b84d302c201742f4809b8546026a0b0c2e500de3ae46ea831d086e134c01b88c108e215340f4820300a217f4572837d04520a040f882550ec6094c15582510ae2142422c856d01b23e440a8890f0fda28dc63b812303060fd407081611712338205ec06f004a0b9412f880305c2035c4608dd5063a11c42a681e90096486402e803d017a1ffc2af81bf1c52302427687350e5215c42d188f701a20eac2c8866b05e23f847a387f2817b0b940378eb904be200c6ea831d2432017401e81ef00960b8406b854d11823e64140829705161af422c80770116345405e84a3094e05cc0d88a75149e27ca170c06f1182375418e847103d23e7c1e6857111ee034433583b905e21fcc3fa8cf705c210dc01b875e85c3044421a805d050217a401e821c84bf01bc75c88c10cd20b8402e85e704be035c18b843714f60a8c3ff875d0a8e0c740aec05308fe11dc0ae431780de097c06b88c105c201742f3866903d2236c18e8471062d097e0378eb911820b8402e85e70cd20ca421b803504be0c74238875d0a62134c5ba828d074a20a422c880b11762f9433d8c1684bf0b9403782e100ba23043348329086e00d42f381ef03d2014c23f854b08ee2a6424b85cd0b92171c26684a50952129c272841d0ffe15c42968061032233641408299051a1af422c8aeb175a097c5f288f712ce0e64405870d1b010ca675c88c10bce236c22f91f3063a1ffc4058471007a133c1d242e180de3ae4460866903d224e4028831d08e2179417080d7062e10dc01b84d314f6295c1d287ff1726202c51f83651f2215c218bc53100de0c5c60e86a312d21ffa18bc06f1d7211ec45d88b510522e4c2438a3f099e15c460487fe85c301bc1728eb9118224e418e85e508e20144101866902220ddc7bd84370b9200dc2699213074a202a16dc2db065a0d1447a42dba0ba25f211cc05d065e202a119cd9712fd04361d5838a819f0a0414b80c100ee1af205cc927047d0096037802506aa2404086838f073a02c40678039068e08cc1bf827b05da2b0c23880b9073e08e4108873f0a8a157c275845d0b5605040b98ac4847314e40cb8d5b147902e6012810d016201bc1aa823306fe09ec1768ac30bea0e741a3803910862084067920f071e13bc05c8141025608746a887cd1a7a2d0c564919d042214a439f8e8d177e1f0c03386b682570a5c145812a817313bc13d82ed0bea0e3c480845d1e3a01a405c821102e623ec3178a3b0df62382119c025073a0434058834710822244067920f071e01bc1aa89010bce08e417684770bee139c5bb8fa9073e14a42a18211032e135c89e83a303af0a34095c7c30d9226d2012c10d00de00944c6881903ae0cac19783410c76159c095849c83af00940378819021a263446c84f1241e075c28385f504f60bd485a921f08e211ec119849309a6122c5a187cd043a3fcc140828d05461dd42b1849d0c3618c43a086588467009446c806f103204340eb850704f60bd4238921f216a17d44c684f1241e13bc119849d05ae3e6410e85050f8e1cfc2a2862d17262efc51f861685af0a5c14587750d92158a119c27b05ea13c449b8ee51e3a01a4282861702e6263c2958575099e155c57b41d780de20644c688d909e20b9433485e70466124c01a81d705ea11c426985310eba32e41d2828d05320a8c41485670ac61dd424e88bb041618c45d68411182e4434170867b00460ca20ebc03511b2179c334806f103213c423f84770bee139c24c8fa90a52150c28284d7110212740eb861b1e5e2a1c37a8563051a27e20ebc03500de2064278877518420a640eb80630ac609663e6808114ed08ce4c688d90bce01bc40c84f116ee13bc17a90b508e211ec298875d14b21234140860710522bbc45d86f51b0d009608682db004a0cac1a38343066218ec09380af025717d409540258466009408682db241e0b940f7825904f642d416b8317013225fc2208bc3054634943d04317821a0b940f7920f05b60094119825904f642d416b85f5019e0c5c04b8363047a119454482a30c361e843ce8e7319ee) (ReplayFast.packedGroup 6 0xca41b1821f0a9e096c1394363978617d40cd8363136218642b586710e663f0435483990d122aac384827686c7066c38a83ad15550ca61728ac70816267c151803513662f0c907854d0cc616fc194876309462cba0a4c40b13660b94563920f1f3e0f3422e82731362087c068819100c20ee433585570f560522178c2e5158e483c2a685f50816012c27781e303620e1c1b1826d071611c41cd83a50746238c49f8905007a17a406883ab032619ac2ab82f11c3e1fcc75a8cf700ee342410e828b13510e9623884ef133a18dc486803d0bd203441d5866b05e21fcc67b8879043a017c14587a713490e8e2958575099e0e8c1d2803d133626840c98a3f0e2a21c43fa43a5899e14ac23d84711a5620945c98a3f13363e648d9828b136e34544dc43a3899e14ac23d84710cd616cc4d089c91b7e00f47cc80d1104a46cc145875b1396271c02f8d088737383c4ca8127132e05ac23d852b099e00f406883b90cd61db4695438b940a378c4268a7f1382269c4de803d08f6449406883ab0a5615d41c5426d8c3219c4136438b83261c542ab859d10de21ac4148b01091200440a4436389de483c2fa823d133e0ca48508273075628fc3f8880d043e064c1b1844f0c3237621c3c73f1c510d8e0c9844f0dea1c242bf86568363012c06c81b100ea340a194c9b30bea198c33589b10c3209b639986a904a7173c32b41e3837a3c72086c025017a102c086825303c609b490783610a620d8c33484710bca0ca447c88e312fe00f41518b73156a1f34290882a8653483c1b185e508e219a4298832909d60e1c01b8b7509a6295c41488771176181c50086f51b8a2bbc140875d14e2266a1c3d20f06c617942388531015625ec817803d14b20a0451e860715de20a437a91e4865311ec2f284710cd214c41c38b7516861f341c58329216d0e2e29884710bca2dd45a187cd105222ec334803714ae21dc26983a500de26540938f9920ca08647f9828d0c2a07e43dc888e870f260c194897a86c714c4502881b1bc629fc01e85f108f6134c6d68b7286c3260455f892112fa23cc4c3847b09a611c415185e914a109b60f1825305ca080c2fc826d06c207a433484710bca0e041b18f93070e00dc52b8b9307160e94269833111f10e2e07d8a3f0c250e1e0f484a1243a25ea1b1c3631d7a25fc22d84dd006e0e921b1c3631306073401b84d307490e060288365157608a416181f086c711ec29884cf148e0ca4414897b117600dc34f83a50cf619f407d8bf511ba03cc1b28a4486c3094c0f1826d0bf2206c6f1884d14fe00dc2698861049a164c7c984eb13820eac0c7806106c2029c1e087870e1e2c042ac8ea486c30a7414883478d861b244df424d9bc611ec269803714fe14c42fc80510406269c53e819b0e3621bc4368b37105222dc54184890d86004430d82c31702337c04f8abb044e0a444f3807b106e26fc3408b311bb618c4689869d094a440412682310cc61d1c170c6bf0dad09b62fc840b13022afc490897d130e07a42388255130a3e4c275892d0b5a1e1c068818f16ba2a0c14886cb0d92262212ac98109a611ec55f85f90a56066c6958a7515e61bd438a87090f1223fc46f8a830c3218bc46186ca83c7094c2058bc3047a26cc13c826903d219a40f1899f006a0a8c2f3821d14f61f343e7821f185e311c2a38e63072a383413941e3881626cc33481e9178617e412a821f1f2613ac1398a3f0fe61fdc3eb8c4704da16c40f1831f0c360b0c5438e49048a1bd414883e084db3c7c500825993621c0c6b7827684ab19a42058bc30a5a29f438d8a7b10de21b42d887d7116e078c6c6831f04e20b0c55d425385ca102c03790f917e23e34907825308f6095429882590cd211c42f2826d007a1d7452c8a3d10522d0c45d87cd072a305c10c86810cfa0b8414c828d03f21ee444786150e1a07341f381d085c312841f388ca84db14c487c80ab006e134c5ba83a5105202bc45d820b01e60d8478c8eae84b3483c17281ef21f2281440d85af134e00f42f889e509a61d644148af3168622ec3c487cd20ca2f4410e89bd0d860a0449a84a915d5095690790f9157e24844798987130a11c42f48f990a562dd414c85a51049094e1728f8d241e07bc5f890f9081626cc4cf827904d2087c2f3803509ae094c4d88255095209641368cd900c601841e5426d85020a64575831e84b305cc0c8827301b2395212ac73b006a43e449a8f2f05020aec18f821d048a018c12c4253a1f2135c2ba852d006a179c386906513f222f414c8bd7063e1674456819104e5043605e82e5004a2ddc02584ef04a60434907825504da14c417092270abe151c0df8e2918123c6c2d1872d0b2203bc044843d1fc22ea408f828100be03241c0820b005e11e41a383630cd211c42f28d5113421bbc3c54363a41e28144de89c10be2309433387f3147d0d1e53f8d51024d0b86298920f09de012c1708e0f1bc63af447186690bca1c6c60e803d13f222d41408b931e960cc651f893e85c314c490784ef08f60b8418b86690bca0ca44ce902f052e0a2c84e4329899e39ec60e43178a62281442685af134e00f42f891250eb21c6c2478d1b1052087410c88bb05162d340fc42e1a41e29fc4ca81270cd211c42f2875d007a295c43b8b330502181c4148aef11761bd4500426da41e13bc0258981157e)) (q (ReplayFast.packedGroup 6 0xb6601289bb0bbe26ac02d804d05d23574579889f05b2074c31f81c300ee327c3f08cd113890b6601289bb0bbe26ac02d82e91aba20a445d886f09a2013416587170aea2a4c60981810fbe1b8448b42d581ce286a157c5831a0908e60268a0283d3013489b41dd8b16389a0d9c0530809058634487271ede1ac20a4c0ab1332135c759410d94fe11744d340d1903600dc4d940bd8e36133c1578c1c813708f401b897a80df29fc0a289a6804b02f404d802505ca0434058806f065e0d0419583bd06320502037c09b1202043405880bd004a3754176803d03ba1a4c07c883d071e2b0c42d847102920504037839f05462b1426982d480df026c0a48141021a02c405e80251baa0bb4561838f007a01bc1aa85f503ba153427781b104da04ac35b88fb043a03441d5866b1a19052604d80bd004a3754176838f08e20434058803d00de0d542fa81dd0a9a3e7c1e68e3d0e82078c35b88fb0b9e0e7c068866b125e375c16387c2821b02f404d802500de0b945638354817b026c012806f05ca0dfc05e834506920ccc1aa80b10bf23e341018381126502f604d837f00de0d5405e810d004a026c1088bf109d6151c2af840b05da2404420838f1596483c058814110c211c4334803d02920e7c1518ac516e61d8c0b987c70f9e33dc2ad8b0f0b562314623880f11f61bd43969053075a1b3422386dd11c105265f88141181206fc91386b71e3623ec3e1829700ce1bba086c0bd01360094037835508160bb448084cf071e2b2c058810d08e219a401e8bcd0281043604d8901004a01bc1aa840b05da133c29b80bd10820e3c565920f016222448cd84710cd200f480e8825105221dc45d906511f6185403490e6817b01bc04d8355017a00947c685f90406102c176890105ca0e3c0a08acb042207a4238866909d63e4c35b80d1147e1fcc4428607166226d4086839f006e0a445ae410d80a20b3c5608f0c817b026c480802508160bb426785371f1a0e3c0a08acb03d211c43348c1d179a22d401b8b93073e28fc7a486b68137026c1958025017a37542a6810d029205842fa81b305b20cbc1a080fb11f208f43468df9007a1abc37a873f0a1e26547cd817314e906ce195810d029205842fa854d1baa28144cf88e3024e0cb4057868d01e637e4357873f0a1e267408e804b06c50586037805d0682035a0a4c32b021a0b942a68dd521f20f3418c81490bea1ac471e874108ba078c2e791fd1bae143c14082bb1f3605cc0d38161065e09c41ff81cd121223a44a9803d0a561bec5bc4161933e268405d899d01561bec29580370fda2dea0a4c06f04710436172806f2432080c02885fd158e3dec0b080d6817b026c0128149021a02f487c410d95c22a0205ec025013605240868bf1017a26141a4899c817b164c012809b02920434205806f017a07a4195823b05b60cbc1a488f504f2294c4c380f307ce11ec238852b099e34ac2c5882515e61694496878900c606cc66f8ca51c4e244a16dc2e50656043411d8149081601bc05e899f11e602ac29884710bca0ccc3348b75015e20a410583e7242622ec05d867b211508ee02584ef23ee008c510414985ca043410185f91f1a0e0416d410d865601bc1728803068a0d2419980d700ba202c101805110e902f64608abf068a0d2453f8f8d1409026e05e82e5004a043456385f50a9a483c17881490652026c47c8de311c625fc238803d0bd20a8c10e87cd0f8e2d0c5c991df099a13741368ebd120a153c33583308137009405e810d06520b941788149158e483c23d823b071611c41cd803d0bd20e8c1d284d301350e9601282e5017a04341788149065211ec11d838b08e20e6c2f4803d158e483c2a685f513061cfc2af84eb0b56168413681a913161644335862f1892195c1408f2c874700f4238899512f6153c2698997029e03440308b5a87370b940128ac7241e153409380ab133a00dc39f855f09d6153c2d585a1133606a43b18591050231221c5c14905ca2b1c907854d0bea01bc502881b109a29fc4d3803d09a6225c151873f0abe13ac2a78df90b56168413689c1106e05cc0d48573137a0eac1e08d9913ce1bf43158d1684770ca417282f102922b1c907854d0bea1a4c2958575099e08ec238838b06c600f42f48f99203a0a044128829172621dc437860707360a8c8d9828b147e1dbc4b985f30c6237d4543856d01b2375c46584a30a2232cc353920687370a0456381ef0a9a17d44bd839b05320a343608993089618c46fa8a871bae237425184a9195227cc0b980d91f4e1a9c7cd4363899e14ac23d8127015600dc0cd8d2b14ea20a438a886f134219c41b1438b8d2614ac2ba84cf047611ec2fa86630cd616cc523882910de0d8c7cc828107360a8c145898b12e61864399838a87370a044bd816b051a1864399844b071718c432c43638bea049c05589a103361ccc65991ac8477483c502881b109a212453f819b10c23a9c45487f310de16742cb871504761572194c2e505e20524563920f0a9a17d41bd8f9f21f20f3471e874108ba1ac435985cf0cc6143c6eb8f9b05020b1c0d38329133a269c4c18637007a17a423884d314e10ca6907852b04b611c47cc80ab133626843c580371545096e502881b138226f446a89e7007a018437d8c2a82930b94563920f0a9a102c5e18269133e00d40a4823d0546) (ReplayFast.packedGroup 6 0x1f8216cc4ef00ea067c5b841f5804a1f943e587d1004a26ac0d9824f137611c42f2803b147a20a445d87a1104a01b40db897503ea074c16c816706a224a478f82910ff6271439c8dda85b301b427581b3004a26ec2f28471059a27f43a28ed91e5e181c3fd87e10cca079c43b41f5836600944d5824f137611c42f2803b147a20a43d081b712ea134c437806d032e176453e8cc30dea059c7e288ea836f0094101806d0bf206cc127803b09de01341678a41044e0cac0f88f1b192605cc04491ef020d06ce036802505d209ec01282e9004a06dc4ba87cb08fe01b427381b30fca17dc4dd89ab08ee2ebc3e88fa9134614d42a181e106a6179c58281d3227a059c5f982990dea3cbc3f041b796ee01b601282db004a06dc174831912ea00dc3e2806d02ce0aa40fa87e5137611c42f089ab09a20b641be80510fa2477c1c88af303a61e247c88e630ce50c6601281f50fca0b6490c82db934600940db82e9007a1f140368167054a26ec0f081f50fca11c42f089ab09a20b642a687d11aaa2bcc5a1889f0f9a1fbc699821d0ff623ac19586710e3e24720fac025137606dc17484710f8a17844d584d100da059c16c803b049e12444148af316861e844378789113e1f348c989a303ea25d41548195191a34cc5c081d311d600342a288ab1e29093e01285330fa107d601282d9242e0d9c3ef832b036e0ba401d89bb08e21f142f089ab09a201b40b387d10a6635740739115105219cc3d0856d020e066455b81d2836f0094036816705b21f144dd89ab08fe15242fd8dd5201e1f944d191930bc600e415287cd0f9e30bc453892b12ea13640ca8d33191e23ac4e2868904123b5a036c2d9004a1f144dd89ab00da375417484d10bc206dc4ba81f513460a9c01289bb03ea268c0f08dd505d200dc238837b135615347cf87d10ce611ec8ef8061104a20743ad81d30192235a0fac37b16c506de01289ab0f8a0b640368dd505d213441bd83190fbe26ec02592191e6e06f44d189c5194a313401e862703ea0b145dd87e080db00943f287d1004a26ec1c589a303c21f1416d82e90bc226ac26882d908f63574579878900da25d41538e2106761f7c764891700fe379a036c0250f8a26ec16d82e90bc226ac6ae882910de1e84411847b0a660e2c4d1803b09a20b64349893703a615d40db832b06761f7c1058ec90706245c0708181180601b45ac8a7502021a1438880cb115e217c2ae41b7804a0b6449b81d30f8a26ec16d82e90bc226ac6ae8b430f9a20a43d085330716268c0f081ef007608745c388e7051e0a6c3398917138a1f8453281b7049e00742c58dbc871700943e8802505b20de410185fd1ef600741c187df242e25d43e289bb05b60ba42f089ab09a214cc23d8d5d01ce208c414886f0716074c2a28f131e2a19ec76688ea87170b6401287c5135615d411285d916b21fec37a867b0ce21aaa16dc0250fa200944dd87c505b2152480789a30bc607842fd847f135611dc495849b121625d400e801f03a60a9c297913d06560cec1c187de85b300943e287d105b200944dd87cb0bbe26ac16d89a303c20e2c0b3834f0e320a943ae82e900a6236c23f854b08ee25d424b84d916e613943e781d3033630ca1c5c02505b6268c16c89bb0f96177c4d5838b05d2134423d853114922bcc44f83a312ea0a9c3ae89d9067a23ac1f387de874700944d5838b05d211ec16d89a30f9614c45248af3113e134416c89bb0bbe117c79b81d3233e27121c5c02505b6268c16c87cb137626ac02988db08fe152c23b8975092e136415384a50952139420e81d30ce61c5c2ba819106533d0454942db85b200944dd87cb0bbe26ac49c82e909a211ec2988dbf104620a457988bb113e0b6c0b3871915a62d3c1cd89c50fbe23ac178c4290d1e2fd216dc02512720ba429889ab08f6014410183771ef603dc2e489172426160c3ef868113fd0b6601287cb0fa200943f289bb0bbe26ac29a82d903de268c16d81670e32399c8c942db80720d4c01289bb03c226ac16d82e90eba0a6c15386450fc225d433291810ff50b6e1a98025137607842ef89ab05b625d426c82a7226246f48af86730f9e074c0dd88a71dc2276439888ea85b711dc012847f1376177c4d5804f09d2125c2a184fd0a06074c26a857516aa3f0c33942d9804a1f9429a89bb0bbe26ac16c816706a21c6416d82e908e211ec01d8d5d1aae2b3c8978daf15e616e44ba81d30ce6227c2938ad885b700943f289ab08fe11dc2ff805b05ca2c5c4ba81d3099a00cc154819519090b6629a80251376177c4d582d912ea00cc16d81d305ca0ba42388d5d10522bcc5a188bb113e0bc43ef832907161c2c37f86970ff623ac7958bb30fc10e2e01289ab08f613644dd85df073623ac347838b090627143f682950c4e41ba1cdc5df0c4619f46c4438b8566080c3478907004619b2194c02505b225d416d81d305ca0ba417887df1376177c4d58d5d105222ec3d0847b09b214d41948d8b055e1bfc48b88eb06631a3c24143298066009433d85250906041c0be891685e300944dd85df1356357441488bb0f42208c23d855f09b200cc29a833f01ce28446098865020e032406586f50e1615cc26381730ce61fec55c8e5485cb150c80742db804a0b644ba8033040626ec4d58717032e353453a87df05d20d7c2ff80551ef5)))) (q (q (q (ReplayFast.packedGroup 6 0xdac2ff83fb04561b0c1408a5c80b343e4036816701720db402581bd23e6016479b811101ee3444138831d04f2267c122826b05020cf42f1877e8173059c0368afb21f206cc05c84cd09aa12e425b83551032200c18e857100ba00e429783530bce013c0e9818d03c22e1c2e685c90b8e1e843cd8cf7174221948de880b047e0d5c6298d151a8e259c22c890f024a1004072815a8173059c0368afb036e02e41aa837f05da1adc1ce85c50e2e0d4c29d8039186a1e845c340b982ce06dc8db806d15f643e42ba80b90a0e206417a86170a5a1c5c02784e903a617342e485c70576093c0b98c9f194e158c3ba828f13e2182c4528e2317ae04fc2ca424f8e2e14b42ba8a9317ee21bc340867d182a093c2b342bb8e2e14b42ba832b067a159c6a3895902f62a4c437886d182a22dc1cd824f93e226442b184151bf902e60b391b70072059c0f0806d15f602e40b9818d030215c413985ad12321c5c02784e906a602244ea8c4d136e0a040f7c60b1ea102e629790f90aea01b457d859301720cac1a9833b100609e42d688f503a6032c10585c90b8e314c6a389771226163409280e502021e6c3d28ba1168205c42ce904d07ca1bd482540b98a5e43e42ba816703c201b457d81ef08fe11dc02784e903a6125c2e685c70a02093c05c85710e2e0ac67f38bf6817314bc87c857501962e1c5aa8c830f421bd43868cf711ee02e48de424f8a5e43e42ba88030b5a032c5c38c830f421bd43888cf711fe0874493907483df0c7413c8b5504e5074e23f8477009e13a424c41b78366059c0368afb21f2164c02e898d133623cc058899f0e2e14d40c685df0aea11fc23b804f09d22a4c5aa849910de21b4195833f0b9a17242e38c15116e02bc1cd8c531a8e02ec2c684150de506ce0b3806d15f643e4101804d05960dac02d83fb04560bb418e827905ea09cc18f85dd0b8e15d438b84d5031a182c5aa8a93067e21bc1388c15199e191c313824482cf01b457d90f9071e230455f89b3138215d426a805900b623641608a05019606341a98ad080db01b40f785f5036600944dd89ab036e1f94563854d134607842f4803d049e074c39f84eb08ba153c1c3855f1bf216ac0b3867312ea1f7c0b9806109a60a8c89f424f836600944dd81ef00da06dc3f28ac7134617a44d587d108f617d4267852b148e20a4579886f0f12093c0b382bb12ea066c3ee8ee719661f844e288eb056218ca15dc025049e059c0d981ef00da06dc3f28ac7134600f42a687d10bea26ec4d584ef04da06c43fd86730e2a064c53a424f804a26ac0d984cf0fa211ec4dd81ef00da06dc3f28ac7134617a4523882910de14ac2a681e31f3e0f341bd89750ce61fec3588191195223aa0dbc025135606cc3e8847b00da07bc2fa89bb0076093c0db897509a634ac57987890576074c39f854509d611742af85ab02ce05cc54187e10c36198454389a31dce271215dc025137606cc4d587d108f6093c01d81b712ea134c6958af30f1220a443787a100da07bc2fa85d9032e1bd415d81671c321c2454189a311d61f843178388857701b40f785f5004a26ac57889a313ea27140fac6310576375a0dbc1b3049e00ec01287d103de26ec238806d09de06dc0e9873f0a8a1174794855f1d1a2efc2d08167035a1f84339859103ce40dc19586b0836f06cc127803b004a26ac23d89bb08e201b42678d2b10521e840db89a30bd207d40b38199069a36bc73f88e70ce60a0416c891683eb00944d581b308f607bc03680691dca3c743fd867302e6155c6d941ef804a07bc0e981f5036626ec3e585e508e201b44d587d117e214c40b382db12ea2dd45a187cd05d23c9c4d142e9804a26ec0d984710fa226ac3e585310bca0b6c4ba8b7515e61e2441488bb006e07d40f781d300da2fc40b385f904063e4c1c086730fbe398c5a782910dea376c4e242db804a07d40f781d300da2fc40b384eb036626ec3e585e508e2012c60481bf244e19cc78d909b0ff61f844e286650766079c3078067246107be01289bb05b6268c0f081b30f9617944d584cf0a6e11c401e901d16861f34174897516e6059c414886f03de164c0fa87d108f615d418c832b067a1f7c10580f307ce484c475858b0cf61c0421c8e71041e05cc00d8e27122d0c6601289bb03c206cc2f289ab099e14dc238803d203a2d0c3e68b7302ce2bcc3c4806d0eba08647f98281051a07cc3f089c5152e18c43398cbf00c2337c48b42e98366009416d89a3007a1f2c29b89ab099e26ec238806d0fa20ba40b3871b069e29d48d981731e361f82174c0250fa226ac0d984cf13761f2c29b847105b6268c01e901d105222ec0fa806d047601a48f9832b0ff61f7c3868d8c85b700944d581b303ea1f2c03689bb1f1a059c38d82db12ea00dc0cd8a750fa10b6e01281f500da3e340b387cb0bf2080c1c087df06721c6c0d985371356133c4dd85e51e921f4433985750d02064c5fb41f5804a1f2c3f281f503de268c17481d305b61f42174c025137607844d581b3049e11c42f2803b147a2d0c3e691bd05020d4c41487a100da13ac1748975224e3fcc0b38eeb0fc10ba60d9824f007601b4012814517f2059c721867285b700944dd81e1135606cc12784710bca00ec51e8b430f9a46f4140835310521e840368b8711ce19cc48b82d912ea449c7f98167152e) (ReplayFast.packedGroup 6 0x36fc4148af316861e8443788bb113e1f340db81e1038a206421b8353012e239c5c38ff30192243c2b890090d79071687c857500da1c5c54981ef169a0e6c24989910ace061410583570d1e351c4ac41b7836e230209fc1b3017204fc1bf41b38172016487c806d15f606cc0e2838f06aa0e7435b871706a6032c0c68a3a838b17c429b806d15f600f487c84cf0aea11ec6df882915e62d0c3d0886f1176227c3e681c5057620642b88353170d0aee0f090f90aea01b457d871715262d344f8839b057626442b38563083218d41058dfc857701b41a9818d03021a8410c8613123219ec0f98236838b23041748a928367016405c803d21f201b455f837f0a0e16b40f091b708e214ac2ba80cb031a44e48538a7500ce155c37a86cb056223fa05cd0f900b2133c03680b923760aec29b81c5071e0d541ce80b1073e2b2c23887170406065c599869b187220a414082a1136a21bc3e1843907f606cc47041c58a6e01b48dd90f9099e164c2ba847b0712230440c805d086e11c42f28d2b1832080c1b581971046155453a88650dea1c04386880b119223dc34784151a8e314c1e986770db211a409784b31ac207121c4d0f908f615d429b84cf0e2e17ac857882310522bcc43788bb113e2a4c182839b0706124c4c689911c16083c2b1895905661da21c1d0f90aea21942ec818107fe02ac4658381866224ea182c81b032e236215dc06d00b202e48dd90f9099e2afc401837f0a0e23cc4c384710bc20dac0cb8def14ea2bcc38887050f1223fc46f90ad13120acc7f140b980b243e40368afb05760c141c7839d01622b2c35b84710076080c02682cb06d6032c59983fb044635ec05c87c2860b14dc0368afb21f2133c23d83051182206402e857108e2179401d8203009a0b2c1b580cb090e0fec1118d7b01721af2182d0f908f615d429b806d15f6133c8578823105221bc5498305131a06344cd430582e601b457d90f9009a0b2c64f8c4d00f620c43138563031a26e2174c8d9031a270215dc06d15f643e402c84cf157e200c1bf850711e616b423885e10a5611ec01d8203009a0b2c1b580cb090e0fec1118d7b0d9602e60ea8ffa80b343e4036805902ce02e41b680db05760ba4182838f06aa0bb41cf80530a9643f40908f8f077a05cc35b8329867a01847fe430585d20aec03680b901b60db487c805902ce15d4296830511820c748db847f08ee014c2a590fd092e048440584a502e60cf43408d9b17ee19dc38688f6860b14b4106806d01b60db487c8717060a0c5413482a7047e05cc0c88f9b04e6140418cc8ad237d0c562f687170a5a15d403680db00a6152c87e812102e62a4c43688b7169a0ffc153823e860b01b41b690f91366206c0298035054e03dc5bc89e685d30aec03680b901b60db487c805902ce2afc4018279130e46dc23f847700a6152c15380f7092e048448984a502e601fc6cd8ce10cee1e3c47f88a719dd0aee05c90f900b2059c12782db0576147405842db863a24e402e42bb8a5a43e42ba806d0152036c1b687170bbe0aec4cf847f08ee014c2a590fd092e048405784a502e61a046cd8a930cc60c5215dc06d06da43e449c805104d20fec07b82ff04d6061411f40a981522812127c279127223ca05cc05921f202e4127838f06aa0dfc176839d0b8a0e7c0f091b722bd093e05c90f900b2059c036813f049e230440c843703c246dc5f9915f0dea1c3414c88f70d7a0ac633b8926849f14b410690f900da1c5c2f681b703c207bc17a849308fe00d41538b7912b208fc0b981910c2e03742b683d102a6053480484a902521dd40f6860b060a3d44285832b067a17342e49160847f1c5c2ba832883df07842f6871721f215d4106806d00720d4c5f98b5502b617cc0b980dd0ada3e940f6876f096207ba0dbc5ed0e2e206c5f988d8827f083487c81670b2601b455f88030a0e261c0f091b70a5e0a9c62f913d1d3a1bd4382832b067623fc46f88f507a619dc493820b0d1e10540f68d4708d243b40e240b9a1f201640b380b9027d059e26a84d7086d04fe02c90f900da0e3c1aa837f05da0e74058839f24521c5c1b585ff00aa065c64e8c39136902e602c90f900da15d405c813f02ce206417a898d09261c5c2ef847f04060dac2ff900f00aa2ebc6e884fd0a0608ac64e84a90eea0a042b1860b00c619444528bd7185e2a4c6c1819112b2058c30b4167a1f201b40b3831d00ba10dc23f820306d617fc8078055032e2ebc6e884fd0a0208ac25386bd0502018c63786f50e1a2fb447b41678a5a43e438b81671236267c1348203032e30e42ec8d4d048a21bc43682b3182a3c4445b839b05ee09dc0d9c01b120d059e036847f08ee06cc0cb818d02cd06ce2ef81b3067e0cac38b852d21f215d40368a9310de21b460a88b7073606dc2e685ff0b92171c05580af0176314c0198c39082a266419380231d6d06de23f90f9036e02ac05780bb006630e4105868f1dae26620dbcc1521f2080c02a8c9d04560a04788864f0c4e25ca0d9c06d08ee11fc38b90f90aea2d540ad819702cf060405585f3127617fc58b80dd0ada12a40b1415b8a5a0ac209fc05921f201b4401827911e611fc23b900f00aa080c1b585ff162e13f4280822b094e0a0462f86f50e222fb447f40b980b243e403688c1157e26cc40d88d9140a1c5c02a81970406)) (q (ReplayFast.packedGroup 6 0x135438b806d01b607dc1a782a503fa064c0c3819b03fe0aec2ca8555049e09a42f9893b00a6152c66b424f80da036c46d82731d8a0f6c1ef831f1362182c332825683ff26cc46d881a83fb0d3c2ba852d0bda135438b806d0b3a2fdc15d8681136643f441b41f78a5a02a42f684d50e2e01b453f823d11b643f44bd831501f600d4153832b20622d32054c4d50e2e01b406d80a9071e02c40a085df0a3a44ac29b8471073e07fc3e181e70c160a7c7f487db178e199400288fb049615ac1cc83af1d8a1ada054c4d50e2e01b406d852d0aea02a423d85eb1b7e20a443788bb152605cc09f912b169e064c0c3815b038a02bc055899b06b643fa0e2c3712225056e07780f312a504fe03680db024e0dc402881171ce203cc34080fa815315d429684d50e2e04fc0548a9314fa064c0c3815b04d224e4055415b80da012c46d899f04e609ac1b880ef1b4902a603680a90bbe21bc4368c15116e0e6c5698b4f02b624e487e80ae82b7267c13b824505e209c209fc127127208f2067c06d012e036c02c8abf100626041bf897d0e3a033c10682a5027e09e45298f99072229d41958335130e05cc47a804b225904fe06782a50e3a01b44c084d5157e11fc46d847700a643f44c38a9911ea00d40cd8c390b9a0cd46e38989111a244a067c71d00da260426a837f0aea2afc06d824f11e611ec2f0852b06e201446df882910de16740b98187022e03bc489409780b2025c09f80cf12020e3c1aa839d028213542ef81e10e2e0d4c29d803923260a943e78f51188e2e52067c13f012e0164067803d02b63ae4460881901ae11ec23881f682b707f426d87170be200f4296857508f6071453a8dbf03c2424c4148af3168605b445d889f0f9a2d344f8839b02b612740d9c2a5205d056e2f8803d06a644bc8de821901f6112c46e828103e6022c21488fc819f025c296813f00b206cc75c88c110320c7406b857503c246dc1a980390e362c140cc815b086e133402780cf0f4646f2067c28b019e08fe0458458836714b40d988f91bc613c40cc919300721f343e78d3d188e10ba0d9c5ed0e2e14b4106857509aa06cc0e2823f093a411415d8a930326061c30b895921f629f40b642bb8bda1c5c799423f89aa15d42f6871706a62fcc0ad8b5502da06640c08997009e13a462d8914838b13542ba85ed0e2e23648be835302b504fe04b8059027e14dc0e28901071e21041aa839d1596050426a847110c21c5c01d835121be44542dc86651d8615742628efa838b071475c88c11032035c23d8471007607de38d887c838b07dc0e281fd91f244bc27841f7824e44bc4c641c58e2e14dc26d85eb08f636fc41488bb15e6227c2ba886f152645f41cd909302da208c02681c5095612720e2c06d04060664432818111ba03ec48a868f06b203d4506413f812e016409f8901071e0d54176839d016205042ef871700b6066429d85ff00aa0d441cf81ef03fa35e445d88a51d4504fe296813f1d72230440c831d00ba035c2ba819900b61c6c1a881671fce28d209fc52d0e2e04fc47c8de309e2238c5e183510bbe06642ff847f175e13340ad8fe70a3e370209fc71700da15d426a813f038a177c0d9816d212608fc154831b052a049c0f5844b0bfe07da0f7c06d04060a0465d831a82db124c0b6897a838b135438b852d076a206c46c830514fe0aa41a88c84827f13542ba8717027e177c0d9805b024e05b44c641b3847a0bd40b6c3510332056a09fc9b300b6281204bc059157e200c4c0837f12fa141c26a85750e3a0664297859d10de33dc8c988f3012e016c13c847108f600ec43e409792fa1c744c084d506fe334c62f405980da43e402c84cf012e02e40d98537027e00f42f8816d071e210441f8355073e11c480e88af0e2e47a4153882915e616e48cd88bb113e1a6419e89d90d0d05b609f820d00da036c0b681c50dea1c3447b8677166a249c0f641c580da02e409f816d086e230487c84cf0a6e17c423d8dbf105222ec437803d06da164c53a8b4d041e05cc405890f194a03cc1f381dc82db43e426785370be211ec6df8b430f9a2bcc44f8829117621bc2ba803d0e2e2d344f8859502da11c40f0839b038a47a431e82a70c12085c2ae81f90f7e218a0e2c06d017248420b6c06d017243e440d8837054e0f9c8aa413f8a6e01b405c836d21f204fc1aa80b1073e1c5c028803707f603dc3e1896105422de209fc53700da02e41b690f9099e11ec0e284710bca121c579878902da017421b8051006e0fec07b86bd027e243a0b6c5370bca43e4267847b08e2121c579889f105222ec437857500da036c1b6871715260e6c0b98f9b194a14040f7863d1c16083c0b68319133505b6036836d0406014407b894d02da247a0f7d0f908f615d403680b906da133c05588cb00a20f9c738868107fd071687c847b0aea01b405c836d099e230440d8a050e2e17ac0288e0b1ce226fc33d868117ca20da0d9c06d012e02e406d90f900b2133c2408abf10060dfc4c3892108e217846aa852b15e61e2444f81b311e60a9c67788ff0cee2cd40f688ad1d7e16b20d9c06d0172261c1b690f900a20fec07b86cb122604fe0318cde8173036c1b681bd23e604446888f9b058a14040f68c2c812f016405c81b3027e17c404b838f06aa0e741cf81b7854e13ea04bc5f10a6e00f487c84cf08f6) (ReplayFast.packedGroup 6 0x24345d981d085b700ec036821106d6080c87c8afb0596013431b83fb0446032c0e781d500ce44e2056c5eb21f21344036838f11b2269c29a847b0076157c6df882915e61e843c482db103602b40be818913ce270406e900902c6033c361805f137e0a8450c40ad80da0e3c29a803b21f213442f5847b1b7e20a43d082db10362bcc3c4855f06d6080c85689bf019e27040658ff714220404150883701c21b0c05685c91ba10b6e036838f15f60b2c02684ed138210f406589e7040b039482b4129a1f201b4094898d140a02c44ce899f0bbe14d423f84770a86139424b804f015608140b9817d03123b844ab899b0dea1cf439880dd20121e344d080bb0f16198c304867d0542418456c420580da139423b847f0a86125c02780ab003600c448585c70b9217342af80b121f20b6c10286f50e161bfc7708e390b42268405d81af133615cc1e9867712ae249c36980e500fe1e2c35c8b8b12d5081603680b1140a43e461c8d4d133202bc629820485b702c45028281052a0a844cc90550f1504a606185df02520bc4172891b05ea01b4172826921f20f642af85df05ee05cc0be818904d609cc06e8fa502c60c7c17f805f0c16033c16d8244819f0dac15980ce85ef01b417282690abe43e417b86f50e161bfc4d8827707a619dc36c892711121b4c259831f05fe1ae40f38063170226bc3c38b6104960e9c13980dd20290bde03682e504d243e41ec82ed0abe177c1b58c391a9a091415980cf04e6018417b81fd170216f481e42f780da09c41b5820305fe0bdc6e8801d0b9202b2178c0c300da0dac10190f9043e260c45c85ff00aa13646e8822b193a073c14089a50c16018c16dc62701021152094c0c30bbe01b41b5820321f22bec165804d00b609cc115822307f60bb417a821f019617240ea831f0a6a13b40e1860b00ce031421e8d59193e01ec135824501ca160c0ba8627051204a43d087b30206057c19f83e5172209c2094c7d7182a092c32483990dea3e1a061c9b305ca269a04bc05900da2afc401898106fe141c4c2809711e60f5c8db80c312fa464c15287cd0f9e2d0c61788a704361fbc13c88ff08fe11dc2a184e5092e103c0278a8a818701b455f809711e607842af837f130204a413c847b09a211c429980c3130e0a9c7fb8feb0b5a0cac06e81bb07a23e940f686cb060e093e331916c81870dfc04b88f3130204a413c821b15e6227c55f81e109da070c0618ca71312334436540c380da0dfc4c08abf15f613b40e1808b057216b4061823f8196017c89c4129957e025c47981e1130211fc23b854309ca242c24b85cd0b92013c4c384d9054e08fc37a873d025223fc0be860912263d44195833b1a8e23d211fc4e508ee11fc2a18497009e261c00e890b0b92173404b88f30abe0dfc4c08ee11c7216840d785ad0b2244c4195833b180e23d2094c06d012e23cc272847708fe150c24b804f130e0a9c4c084d90036242c2e385cd157e07842af8c39131207f42d680dd037633241e88fa50b461cc40a6843b0b2204a422b8eb683fb032c7f74097812e25f40fe8195031605fc4c385ad1f6a244a0fec06d012e25f44c082e504f213441bf8533157e178423d8dbf15e61e2401d81fd0dea1c4c47f823f130e334c5418a8b0d9618742b7423f80da1c1c46f871311fe2604268837f0a662afc2f0847b1b7e2bcc44f820315da1b2c305829f19a245244c48621056a022c89a827d084a08d20fec97d13020b9413c84d1157e17841bf847b1b7e2bcc44f84711b3a26246b386cb218a261c66990d719f5025e036898105ca09e4268837f0a662afc2f0847b1b7e2bcc3c4803b0abe025c4c381fd02e606240be85ad122603747d281630d96017c30582a103ff0284264914883fb01b455f82e504f2178404b898706d62604268837f0a6611ec6df8af30f1220a43d0803b0406157c85689890566033c2d68ff7019601841508101013e1b2c073807b1ba223d42e3910c819f03740dd83d11c36053420b840d025d02a626885330bc211ec6df8af30f1211c401d80cb00c244e404f85bd09923b0a04bc06d06d60b9413c803b04060dfc4c08abf15f60b2c026863f0b5a088c02f80cb03aa44e202cc059012e033c0548eb906aa230406b871b03fa46dc0ff831d007a365c8178a75086e0a041458173009608fc62641ff8e3607f41a78eb900da0d542ba852d11b643f40b384371016066c75441fd9d7201b41aa85750a5a230406d805d05b60dc4028847b099e17946df8e7110521a04437880b0b3a03cc08ac173038902a6054890111f2378c29685df022a238c1a782a503c207f44bf88db178600f426d84711fd507f61a7871709c2066c5b981f798661f3a08ac06d01b604540b98187038a03bc4ad411592722f0c26d89010a5a121419c845b01e60454549904d0af226b44ad868f08562fd208acde308e2136c2ef89010a5a1c5c437886d1052305445b8a4723be11e4290897f142a1a644d485b905261942054c71709aa02a42f68115071e21040a081e1069e0a948cd8569073e00d40cd8f7316e6132459e4115815217b426a87170a5a15d40fb847b1b7e20a45798b4310de22ec44f87cd15262d344f88173022a0d3c1528cf5205e031a08ac06d01b629fc07d844b0736082c079835b11ba046c6528cc108521a3c010811483ef15d429680a90bda))) (q (q (ReplayFast.packedGroup 6 0x243457681ce815b084429a89950e323af4054805b0bfe01544c188b903de065478887a1117610ba054cde3071e236453f89a70a6a1c641a880a9140a0b042f68b05054a206c27989b309a211ec10d801719f22d0c45d86270f9a2d3c0638cf481530d4438c838f0a6a269c6f180c309a217ac23d803b159e36fc40d882915e613b43d0889f1c862b4c4e089bf00ea407a00cc06d21f202a42f680ad007a1344094847100320e7428285311aaa157c4148af31176227c17889910e6204ec3ba83cf1eae124c15391e9181e181c763898e827711c401e860b0536351200cc1e108e243e4268803d0bda01b429e835319fe3fac4148af3168635ec140828f05360a9c3d088bb113e1f3410c81f3049e157c00c82f70ede17cc06e813a85ef01b457d8f57136d006601e80cb164a041400c817501c2017c18a839f12e624ec17b85cf197d0c5601e84ed2311093e87c8211134a260c178808b120e0742094d0f9015a13442f6838f11b2269c29a847b04360d4c4118b430f9a04a43618f5710360a9c50f8c3f098e020443280c6825317b40ec829b237902b603680ad0252141417a847f08ee150c2728497009e124c127805f00c2185c06e83d12029093e272847708fe150c24b804f09260a9c87c84d9003a00c424a85c90b9a07842f6824f131e18243858c0f1ea22294195833d185e159c05083270822351c3f6424fa1f201b4272847708fe150c24b804f0926136400e84950b9217342af83d30cee1cf477085a10da605cc0d78ffd0b220cac19e86eb064e159a094c1e10bda43e40368353007204a42af824f09b20a9c8de87cd0f9e30bc4538c0f13b20b6c17e831501ba06ec7d2831f139619dc5be431580da19044e489b70e620ac217ec2a709b2018c86e89de85b700e4030882e849f01b42af83530bda083487c82bf049e0b6c13485f308ee150c06e81bb1992103c3c68fa50dea2f2c33181ed0962095a16dc06d15f613b44038272857f0bb4279839e849f00e41a981e10bda43e429a824f057e09a43b7847f08ee150c2728495092e17342e485c7003a006c17b87a10f360b6c67b84b9096e46f4432828f07fe44344b942f7819601b4592810502ea039c49d8bb707fd0b6e29a81e10bda43e43d087a519ee305462391bd05e20a0414788cb120e25ca15fc4ed0386329c403831e849f14d4065803906a607842f6829b00ce46f46b887cd0f9e16fc0ffcd3d188e296a094c35303c217b410690f900da084410f85350252260c26c82a7226246f431b87cf01ba15b41e888a7188e303c178890d03a219dc39289270da607b4844412980da11fc108853500720d4c2f68afb009e074c27486370b9a2a4406591bd0f9a34f4782810502ea038459c8942815b17b487c806d071e26cc46c89a708fe11dc2a184e506a6157c24b804f10360a9c89889c101ba06ec664840f0f1a3e9437a89bd0cc61b0c3068256815343e4036812909a217ac054898d140a02c4858899d0a7a35742af882915e622ec3c4889f05e202ec05680ab03fe1e2c1e7824f133603746a7424fa1f228140588d5d10521e8429e80cb031228445928101015e0cac070820b0d1e301a056c06d140a11c487c8afb09da070c4cd8ca701961e2c0f38067229902a62f590f909a201b41b580ad049e02a41ce853108f636fc4148af311761e2444f82f113221cc416d91bb09260b8c3ba82bf079e419c23684670c2e05cc0d7841900c21fb404f42e388e2134430582a100c643745e242db86d601340e19039193e25043ba40a980da157c23885eb21f200ec29e8a3d15e6227c054817305b6062417186b701ba033c7d289b519a21f0a171c0a905b606240be817321f214f423885eb007628f4579889f0f1220a445d806d0abe134423d82f103fe0b8c06e83d102a60bf402f829514310b8e036855f21f20b8c48c89b70c8202042c48c810e622ae20ffc03b09a2182c150806303fd0b6e05481730bd614f416d90f908e200ec51e8af3113e20a445d806d0abe13441cf82f111960bdc2f980dd06290bde1cf803b21f2032c0ba8a1112760cc41ff40a9a1f214f423885eb007628f4579878910521e8426882f7215a45dc17e80a9107e1adc3cb80cb00c22c94080809f067e4232054d0f90a7a11c42f5803b147a2bcc3c482f7215a13448bb82fd113e20a445d82f101520b8a17ec06d0abe03740dd80cf1f4a1bb2171c06d06d626e44db864105660f3c39889ee815343e423d8471007628f45798789215a01b41b5820309a2032c03080a91fee35cc04f86f505020754111822d0b8e453c1e7846d08ce0bf40d782e30fd90bde2f5853d05b643e4238803b147a2bcc44f882911761e84036855f09a20e7c17888cb05ee032406585f303760c560678fa512e633443b742f7873e14f401d90f9142204041ff80e507010bc637f839a85b743e4238803b147a2bcc44f806d06d6080c57d82cb009a070c31f83fb0446327c02f81d5229a032c4db8cd11371093e05684710bd643e4268848100da1414108855312f200ec16d898305e205cc0c4863701ba15b41e881531f4a12bc0e7824f0a210bc603685eb05b6260c87c82111aba2bcc3c4848112f2134485689a505e218dc06e856d07a245dc0e781eb00f23a5466342f18bd60b6c4c190f904223574412803b08e2032c0548a111f8e1c2c37f81cd039e) (ReplayFast.packedGroup 6 0xa94014826907b22dcc01a8f510f9e16e47d940298abe06fc714804b09da04642d18029005603bc2c886e70dca176a02cc06d220a151c0ae823d0e322f0c17680db06e201445d585a9023a3e6c1358d6d04d203cc0b9858300fe09c419c8b9e801f025c00c805900da1ffc75e89a70422177c05489950e32003c10f84d10a6211ec6df882915e622ec44f839b169e2b4c0e881cd134a082c079835b0d1e420a007c0a9132a1c6403682111d7a036c23f88db08ee014c2a5893921fa260c24b899d039a12941a786811b36198c00740a980da269c2ef82111d7a02e44c184d90152087c2388531006e477c4148af311761e2444f82e305e2073c0e883e7039a02b44ce82a7067a1d72056c05107f502a675e806d0172260c26c836d134e036c029854b127243f47c78f9b133a073431b81730651025e036801901b6016455f880313020dfc4c28547220a25f40ae82790bc211c4268809711e6294c0f082a51aaa2bcc5a18789113e1f343f789d7043a23fc46f832b0e463e6c71481b51515025e036837f1302151c0ae827908f6134455f84710bc2441406d8371175616a47cd8913130e334c4908173207d006602c809700323ae41aa88c110321ffc29a80a900ba46dc1a98039015a035c582843709e60c74238847b205e36bc1409196815b01b446080a900ba078401c835306aa14d475c80ad063a35743ae882905021e84067843705320c8c35e80c70ae1033e03688c106aa3ae457d84ed038615c411f8b70815b01b446080a900ba07841a983550a6a3ae423b854309e610dc05691bd1ce61f3c2b88c471c72409c3c640ad89ca01b423b847f0a86125c00d890b0b8e1734279843706aa3ae41408299051a1af422c80c7120e2eb465f85711192259c48780cb0312160409280e500fe0562054c06d0abe0d5429a88c11d720b9418e85e5007611c423d8d5d10522bcc3d088bb0f1202a406b83511b5e3c7c2b888f701ba19dc1ef8e13086e06544ed8a830a4a1af48e186f51f9502a603683551d722304172831d0bca35745798789104a11c401d855f015210dc26981230d7a018c7e380ad019602842b88081019e1162091c06d05ca0c7475c88c10bca02a421b84d306aa11ec01d82030a6a37442e480c70ae2032c030818914222e0c405807f0906243a063c3cf01ba1b52056c06d11820b9418e84710076157c7e38287019611640678570815301b4172831d007623041aa8eb915f618fc7ab857100be1af406581e72271006600c80a90bbe02b4278839d093a141438c80c7131a41140f082a50eba0bd423f84770a8613942798497092600c426c8c351ea222ec73540c78e3201b41ce84f10bbe080c17282f509a214c423d8dbf10522bcc45d889f169e0bc46b38ad30ace26443ba856306b210a434781eb0556088c00e8326815b02a40568353018e048c0a588f9028204ec153875c829714f423881e100720d4c2ef871923260a943e687cf1d122d0c62384d1091a1a8429089008277048c23881e100720d4c2ef88f9028225ec268875d09da20b414080cb17f2265a091c1e100720d4c2ef814b043a1f343e78d3d188e048c48088f917864754279897e8247177c0f083530072052c10e87cf114e1f343da8c2f1a7a303c09d84d905fa276416d81230e32065468741238abe050411e816b132623744cb853509ca1c8c72281228277177c0f083530072052c10e87cf188e229c15f853502761c64732414b854a0a9c09dc23d09e625ea063c5df1d7a26541088719232614d473340ad8152177c03680ad0abe031c240803b0a7a04ec56784df11f205040938a1708f6208c4148af317421e8445d8789113e0b8c178899311ba048c0a58ff7132e03741ed80791c5d052e14082950ed2112a091c06d028223e4094891507b601e42c1807f1ac2048c5cc413b818e120409d814b12fe25ec1ec824e8297031c036855f0bbe13b4102890111f2238c38c804d05ee24fc06e81b900ea384c0a58fe122310bde1a8853d08e200ec0c58daf0583148c2908dc0840b031c29e84710076177c2688a3d15e6227c4ec8c0f049e049c1028140849f14f4238803b0bbe1c6486f85b9178d0816238803b147a2bcc44f88290f42134403688dd02d62bb44c9860b19a2192c2258621056a44045fc8128827704ec47c88e312fe0a7c149804d09da3ad468a89a882770a04063853d08e200ec2ef84d1027605041cf8351222a2fe435b413b818e11c429e803b0bbe28f441488bb0f421344036855f027625ec18d8351222a10bc2f9817301ba0f6c730413b8502031c2768bf9027606b421e8b71009a01dc8888126827711c429e803b0bbe28f441488bb0f4213440948351222a43442174129932e24540658204818f031c09481ef049e04ec47182e51785093e05882e505d907be09382e5047904ee38c81951e221e8445d91d48253024c6b682a905ca049a063c2bf018e02ac1728268818f14d42ef806d09e62f0c11e899f0e32030c09d831f03ce182c6b38129113a00145b0824b07320ebc06382728277030c03684f30bbe2bb473b89b1139e09ca094c3510e3201b42798bc30a6a177c0f3860b04ae16fc3329037136209cc1ef80c781ba384a061c4f3053e0a4c88d40ad8152177c0368ebd132a08444ce8719015a087c23d803b159e35746ab898315e616e4332889f15b6)) (q (ReplayFast.packedGroup 6 0x3554579889f105221bc6bd84d100da14ac0d9898d093a078415287ef0e3a275c09c8bc7131e264430b86070e3e15ba0d9c52b0bc211c46aa88290f4201b433a81b30e3a1c44382812702d623742b5820101ba01d41ef8d6102a613d48e04201932e04a4065818d170e0404195833b01c203ec2158e6e836715d429585e108e23554579889f105221bc23d84d100da21f453a8595024e05cc0c68555132e037403a815307b60f7c4c986ad02d505c61c788d914fe269c502871d03320d341ea4159a376206c4bd898309260e7c238871d08f621f2076c06d040617f41b9804d04560a0415a80ed0bc205641ce8141042226d401d862718a90566076806d0bfa0dcc101804d04560ad41408cb502b214140e789a50c16189c8a4415988f61784268883315e6227c08989dd0c4e3614376411380da17f41b986750dea1c7438286ab0d122372076c06d0bfa0dcc101804d04560ad41408229196a13442408675071e236453f89a70cf21b0c4df847b0a5e1c740cc887d0aea189c1ea8c99002a0cdc437886d106e30546438f970c9a040427e86070c1a03844de82010d160bcc16e82e0819f0164036867506de033c85880ed1036260c249839f015611c42f081e1022617cc06e856d21da07b46788fa5131605cc3888a748227086c414886f0f4215d429584d1031a2e1c3b9833b040903b685884d100da2bec08c84710bc205640f08113108620fc1ce82110d6e20843cb8539019606345ea914d146620a4033833b0f4221bc3e1810119e203b447d857d0ee5044e0368afb023213442f0815903c211c4858836f0cea3554579889f0226141431b85330196453403381cf19e20f3c162890d0c1205c437a86f9123a119c0e88503082a0c020b8c4d113e23b0c4d286210c4608240458e2b03a1044e0368afb0232178423890b11aaa20a44378d7b09a205640f0836f0cea044c30b81390dea1c4448e898f027b140c1e98cf103da2fa209cc5750a5611c453a8595027a04e2089c52b0bc211c46aa882910de1e840f0806d15f60dbc268867502e20cec0d98a75209a1bd438882050c2619044e4868d1d921a2c20a858d02250816065914d0202019c07282051d920ff43a54205927a33c448841b3831a06043098ec9123105c629585e108e2355441487a100da2bec7cc8b8711ce0a04147829b137224644db81ab20450566858806d06de19d44c6899d0162266c6ae80cb031a20a474c8a750aae1bd44d0891d07a633c4281813b83da0c1a08cd0b109020e3c46c89a7140a270423d897904360ba42f780cb149a20a419d87a1106e040476480e513cd033e036836f00b213442fe82031ba2006440d898309260e7c3b785e11aba11ec3058af3113e33444b982b3193a006c21d89070c420f14413405980b22f0c495897e80b3033c02c8097023204ec23f8477125622644bd898309260e7c17784cd0e3a052e8c9834d1d3504ee17a821f047a0bb485a834d09aa1c7474d91928233016404b80cf00da19d41b781191306124c1cf826905de13542ba847f0bf611dc2a48ef111323e5c37a84a507fe144419d80c901ba3d34641411983c2178c036892b15f60bd410f82ed216a09cc29784d50aea032c0c6811902460cec138820b0d1a3b24629826b0b1a26bc072812502021e6c3d28ba1168205c42ce904d07ca100437a82771d220912091cedf04390466036892b15f609cc0c680cb09aa0bb42f18281051e0a6c122831f0412022c6788907136209dc30487110aae188c77c8e98819f26cc495881a80b301b41b985fd0406248c20f80df00b20bd410f823d04d208540268f090489025e4cf892b01550166036836f0bfa080c491826900330b2c026822a801f01b400c8097001e151c882815d00b23ae41aa88c101ae0c740638437019e0174151902e819f01b400c800f0a8e057402c831d012e0d542988eb9118211c42f280c7086e2dd4579878909a600dc06d837100a22eac7cd8f91121e05cc5918570818f057406d85a90c0a00a202cc06d0032003c2a3815d220a025c6088059018e00dc26f80cf054e046448088f91bc614c41a7847122f50466067806d0a8e057460891050232078409188430282208438c8b730f9a1f3c5a188a708f9048e03691050a8e057460880cf023211c415380db0eba0cac7cd8173035206d409d4119854e137c01b838f14fe14c423d8719069e33e42648c3e819f01b42a3815d1822441406d80cf120223e46f188e30a620aa4238837100a23e6c7c881731bca24fa067c4df006e01b42a3815d1822441406d80cf140a02c409384710a6211ec6aa8719055220a45e38cf9117616e486b8a0102e64772067c4df012601b42a3815d1822441406d837100a22eac08e8f9b1f2203cc0b9811908e2048c09d814112c20ef438c80ce8277137c01b853108f63794585807f1231048e03682030502324418d411994fe279c41b87190552033e19c8dc6818f01640368019001e151c0ae9105012e036c0638605019e00a44bf881b12f606cc1cf40c780da16a4063897e819f01b400c800f0a8e057406d8605005202aa063c4d100da151c0ae8c11220a036c1b880510b5204744bd839f01e61c64298847b07fe36fc056cb69169d02a640d85a91409016604b806d0032003c2a3815d1822441406d89b3047a0bb45e1871900b218144cf81e1069e) (ReplayFast.packedGroup 6 0x1b4000854d0cea0dd448e86f5221605cc06d8dd5043e26cc1768bc309aa15d4019823d00b20aa478887b310de16742cd85190a2a155428884af095a028c4cf85e319aa091408985c9023209cc0ce826b00fe22840af827107ca200208cc209012608f45e1821f09aa26cc0b9813100c207247fe80ef066a3934138411380da37544d985e305522f0c885817306ea153433a8f970d5e09c4344833504ee1d8469940a3812601b40078dd517860bb488581730a9a19d42fe85091f2e09ac138809780fe228202cc06d1baa2f0c17689b30a9a19d41ba891d0dea442c0b982691fa20694138826b01d20fc402c82450226025c1528335014613245cf41138bfa3cf202ccd9d18b24042019c06d1baa0bb45e1857509aa26cc2a6867506ea247437a910b02e602e47cf83cd08c609a413989b115ca1dcc4cf886f054e3c42000c06d001e19d40008eb906aa230440c87ff0a5e00cc06b819900b20c7423d84710076133c53a86f50e121c5446488f70d1215ac076805d069a17a48d98daf0d7a04f42b840ed86e617f4355405980da0d5475c800f0cea11fc2fd892308ee24ac2a4849500ba10dc25282a3069a144473980dd0ae100ce03683550a5e230475c800f0cea0dbc0198059063a11ec01d84cf1a5620a457987a110de1e24067857115f643b421b81970bb2040437a800d1702337c1408b6f121d033e065818d02010166019800f00da0dbc1aa852f1d7215d433a85fb124624ac2a48ef100ba10dc0b38f970dea065c405833b1f7d00ce1aa800f01ca039c4878ec9101500060078059012600cc240803709f2000408c811300b200cc08c80ed09be033c23885e123be2d0c3e6820508e2424c0a588f92252238a0a5c53309be178423891df105221bc8268af30f121e8401b806d0cea11ec2ec8391044a0b8c6d986f5024e23740b589930aaa080409ec3db1f950466480838f073a050410884710a721c740cc8f7481db0164019803701da044e27888d90a0a0e4424e40ed80da0dcc02c803309be00dc33a8533019e11c42f091df15e61e240768ebd132a0b8c1548e63039e18dc0f5905a81db178426f847123be2bcc3c4882910de1e8429980370226424c2ec8b2d11f204041548e80819f00dc6f18a7f134e11ec38e8da1002221f2000c03300b2033c000838f073a02c41088ac3036d000606790f900b200cc26f803700022364282898d243e11c429582a7029e2bcc3c4889f05c633bc3ba8cf1131d000601990f908f6033c02c84df006e01b4299800108e217846958af316861e243e682e301da26740e782a703c23a241e78ff7042e0cec31b81f3039a03742b6900900f21a34629812f1ac103b687c85e10a6600dc23d84df1a562bcc3c482e3105221bc036836f0cea15d40cb85d9044a283c37a8555123a13fc91a82a71702435c02f8c712291000606790f900b200cc01b80930002269c502811910c60c1486c82a70bde04c47f68c60819f43e402c803309be00dc03685fd04063744067838f073a08443e184710bc214e40cb860b0542435c5e240cf80da080c2fe8dd121f2016401984df006e033c46c85050eea11c42f0852b05c62c248ef40cf806643e423d806d040617f46e8805909be00dc29980cf0bc234ac4148af310de1e2417181cf032e41342ec89cd0dea3d6a067c06d040617f46e890f900b200cc26f8093134e1b0c18282a100c631bc37a8705244602ca019c0590126033c09e803312020e3c420839d0162050410882ed2452171426c88610bc607848c9834d0e3a06643e682db0ec203b463d4033827a033c02c815911f2378c2788ebd11c61c7401984e10295056609e80cf00b201b433a84d902b2236428282f5131a1274849847f0bf611dc2a484951f2e12942b38511066a03747fe80610c2d056626c803302b205c44ce899523260d340ca87cd21c23ff20b8c06d0cea05c437a871d0e0a08f446e85fb0a92042a0acc03314fe269c502871d03320aa41a68a84827b033c02c80931246107c06f82f5043e2f0c1ec8979047a35b40ca857502263d0a067c059012601b433a90f906de1364067813d071e0e74058821105da48a42e281e1032e11fc2fd84770a923bc424a86f5094a07f428880dd0d6d04f6067805921f21364036836f0cea04f446c850505ea26342ba847f0bf611dc2a48ef1054e178c24a8737094a263c2888cef01ba229430b8bd703221dca09ec0cf00b243e426c806d06de19d40198159027a087c4ce85fb0a923bc415385e303c23e5c37a8737039a243419d8fb0827b01b41b790f90cea05c437a87111de2247409e89b082e314bc0cb803309b201b433a85d910de21b47888c87054e267c23f85fb08ee152424a8f97094a02bc28880e711e1056602c8033019e01b41b790f9012619d44d389b3140a0c142fd85491de20a9c7cb86f5106e0cec54240cf80b243e426c809300da17f41018923083e374417a821f063e0bfc0cb806318de1bd438291c680b301b402c80cf21f2240447c87671bc613c475e897f0e3a066442e84710bc214bc01d84db165a37bc894882915e6238c3d0886f113e0dcc2fe8203009a04042cf822b01960a04076ccef0ab9033e02c8481019e0564076817108e206cc1ce8f0b028106ce24080ed02e2178423890b11aaa2d0c3e681b30a0a08164ce9193132906ce2f090b108e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd448e86f5221606a40b9830300b204dc53f809b12f624542f0811280670004007806d0a8a19d400b8375123a1ca439a86f5221606d40d481730606016409b89b3178608f41348d6d04d609cc4d882771e220fe41d98f66802f01b40078001026e00cc00b890111f2378c27884710bc200ec29980c311c607848c9834d054a3b4c3e38e89019200340658b6109be24fc4bf8e131cee0e6475a860b0495030e0198017120201b427885330076378c238800f000204dc47c855f0a8a19d41b985fd04063e5c22d83370186137c4bf804d154e32d4114893f1d6a037e0ea9036818701b400b84f1001e000409b88f90a8a19d42fe8f9708b60cdc6f1837317fa2414304891d0dea00cc4808533007617842388bc7222a0a0407f8bf9127d005e019806d001e000409b855f0cea134400b847101be42c4061839d016205048c987cd0f9e2d0c4538af50fde130447d89df0e6a1f0c1ee8fca818700cc06f90b1002e178423884d1001e01b400085450cea35544148b430f421f3406186f5123a0cac1ae8119110e263409e8bbf02e10466007806d0002151433a80c30dea24741958033002e11c42f080df2162355441487a108f6134409b849d024e14cc0f08e2102320a9c4bd40c38066005c23885e101be42c46aa8b430f9a2bcc44f88290f421344007806d0002151433a80c302ce24740ac832b06ba052c0b8c533232602ac70a80ae82cf030c019801708e2178406f90b11aaa2bcc44f8001001e1cd43948167131a1fbc4c7416788e217846aa8b430f9a1344299919313423da405d4159818600cc00b84710bc2037c8588d5516861f34579889f09a2003c03680010a8a19d448e8bbf065604f40a5c98d054a312a09ec5e108e214cc8c991b8818700cc00b84710bc2037c8588d5510521e8423d84d100da003c00081370a8a19d424e81270a660784061891d02320cac4bd82a71c41030e00b803300da003c00081370e6a1ca4061411980da003c00081370a8a2e145df81ad0251037e01980170bc211c4268806d001e000409b85450cea0dcc2fe891d1e2a2ff47cb86af0dea19ec06f839d0282238447d83bd0076188c1f986090c8e229444d8b4315fa2bd425f86e281bf003c03680010a8a19d41b9891d0dea17f45fe8f150066005c2f0847109a204dc06180df23763554579889f01fe275c56c860911dd03fe0368281063607ac11640df80da003c00081370066005c2a283731e2a17f45fe8675123a1bd4061847b0406178423884d10abe0134553822b045232d414082b503aa037c67d89dd000a00ec44e898f0c2e1dd45b08609164d037e311862711a5030e2f0847109a2127446e816b007614cc7b4401780661344036800f000204dc2a2838f11b229fc33c847b0a66030c502834d0bde086c15280171c762bcc3d0881b113e390c69989c111aa1ca45df40c380da003c000813714fe0e3c2a2867506e617f41738f151f2e1abc46a88370cf6188c2c083f3199900ce036800f0002016409b85450cea0bd44d982ed178608f4019899f216a464c1a687cd0f9e34f445387ef13621cd448e835d04e2039c06f80ff0186032c1ec8bbf04e5037e036800f000204dc02c823d02e606545c28268818701b4007800100b20bb42a28675178626cc09b823d23261f3c45387ef13621cd448e835d04e2039c3e68d3d069a03fc00680cb1ffa09cc5df826880b311fc17d403380da003c00081370abe151433a820d06e617f4491841f01be07bc48e8f1517fa3e5c35782f50dea09dc4d882710cf6188c2c0833707e61b8c4678afd182a202401989d720f20f645538272806701b40078001026e08340f78923018635b2000c06d001e19d40008dd50a9a442c1ba8173123a1bd40198eb906aa23043ff831d14ea133c018803d1d06017407085fd014619ec79c4033801e01b4000854d0cea0dd448e86f5221600cc02c8ebd134e084426884710bc204f44ce803d029e2bcc44f8119132a0a943f78d33121a1c7c0e84119807a01b44d385e11d7a13440b980b9034e260c08c8942827b01b410889a71d7a153433a8375123a1bd488585fd04062b940288f551e723e5c14084631d0607ac33d8689039a265407781cf03a20fcc51b860b0c462f3a02cc033001e01b4000854d0cea0dd448e86f5221605cc26d8059027a240447c8de30a5611c42f0814b11c600f4152814f178e20a4304886f120a39d438f89ac829700cc09e8de30bc211c43b5887300da003c000805911f2136c2a6867506ea247437a8693004a17f410180511eaa3ce40f586891d6a1d248ba86c10cdd04f600780010066016426d806d0a9a19d41ba891d0dea442c0b9813d02960e3c0588141158611c401e82a502b245c41cf4159854a01b41c7854d0cea0dd448e86f522163f440d283bd12c20cd47438be08297136c295857508f616744378829106629242f08a04827b003c000803300b2136c036854d0cea0dd448e86f5221605cc06d8693004a17f410180511eaa3ce474181eb0cf61a2407087490d8231cc23780a3071e20f40a087c30bc222a43379174814714ac2ba847b10a1016626d806d0a9a19d41ba891d0dea442c0b990f901723e7c1e681a70e56118c5728059006e028c1c780b11586258408cc2a7022701fc8b740a380b200dc53a852b04b5016640d839f015600f453a4033801e) (ReplayFast.packedGroup 6 0x3ab413c400f800201b4007840b047a005c4d880338c3243ba00bc06d0066035c000800f081609e4176823d220a087c296801704d2267c01a870d01fe0a0414c828d063e091445682090c6209cc65f8061185609aa07fc00100da003c205823d220a087c01980d704f21c344d9866505da14b44cf85e7002e09a401a81e106da3c945bc833d04d609c40ad81a707ce32940ee40df86da0c62007c0330002003c01890b508fe139c2fb8bb0801f00cc06b8001001e037c2fb831281bf01b42af800109d6035c00b89b305da08f4134899f05ea09e43a2811903c2179c29a83531e5e26c418f86650532183c7f98ce70f9a1f3c00a81fe81af0004036867504f617d411e80c38e820dbc7de891d0b9e1a342818dd723523f7a007c033002e0004007838f06fe0e74058821105da0e7c0f085e709ce17dc8af829903ad003e0198017000201b4061800f0226035c4c3849304d2260c055853506a611fc27385f708ee07842f3850b092a048c27e85030be604641e88edd01be04ea06bc0170066030c0078113000201b406b8279130a141c479847f09ce17dc23b850b092a13f4281811901fe23fc09686f51e5e07b436590ed060e183c2d683990aae1eb2096c4d7032e14bc0368b7918de244c02f806102c616b206bc0170066030c0078113000201b406b898d133a267c29a819709ae11fc27385f708ee125427e8503023226843868b7918de255c02f806102c6266a06bc0170066030c0078113000201b40f085e701ae141417a852d08fe139c2fb8477092a126427e801d003e006c08c80ff131e19943868b7912b23c9419e85671a8e104c34783210b160b7409640d78186179c0f080170066003c089800100da0d4c8af80d7043e18dc23f84e70bee11dc2b68edd0a1607b487680ff02331864594411392fa26544bd8127093a07842f3915e81ff0cac00780c30066005c000806d01be03fc13c898512fa141c47984e70a5e065c26b839706ae003447a80e7160d03fe19580ff131a26744d081970e1a2a1207fc32b03c2179c10e87cf188e03fc282898f0cca1c3450040ff8bce0784195806d0a6a457c4ca890d06ae298c34081cc81bf01b44c38493130625ec055898b0bce0d5c0f0870d07fe1a0487540d780c239cc2838505131a179c26b81912025003e061803300020a0400780d705320a3406f82f50eea158c27385f70d91037e00080df12fa265411e89930896179c5f984e70bee186c6b440df800201b406f821f04f20c7c12285e717e6186c31886f50e1a19744d884a51651037e000847f09ce17dc23b849901be186c7978a87131226942f386f517e5037e0008c210dd9035e01980c3001e0a04000806d11e626344ce899f024e14d42ba819709ae11fc27385f708ee142c49a8495134213f438685d91a9a21bc0578b3706ae035c4cd8edd237d035e26b8197000201843d4809f0f16020430d8a871331003e14080170002261c2498269130625ec055853508fe139c2fb8477126a125424c898b09fa003c2f98edd1842418a061c033002e000455f88d9134e26cc40d8a0506a60c1427385f700ba2a14380870d11aa3bdc4de405d85320a341a34033802e000403685f90406240c11e82691f1a0b341b590871ba20bd448d8e0303aa0c7c6108063048a0a1c019821f0e8a3b644fe90671362181c13983bb0496062458987d8806701b400089030bf2080c6e8831f059a0dac7018c21048a0a1c0408f8d05ea0bb457882790a6a065c5bd86f50e0215fc4764017800201b45bb84ef13660bb411e814501722bec03482d1043e0bd413989b10a5e3bbc4cf90b5001e09e433a85f50e820dbc7ed865e801f179c1a986650e1a391c5c3400180da003c000813700b2005c75c835511820c7406b847b08e200cc02e803d0bd2030c21b84d30546477c71d8af310321e248858e6322c9030e03680171182003c0008059063a00cc02e85e903c200f42388eb906aa11ec09b80d706062064299834d1aba36bc5a185710f9a1542019c06d001e000402c8017063a3ae41aa847b026e035c2a2867506e617f478a8f970d5e2324405867b0b0200cc21b84d3006e02a440c80db22162b940288bab02e60a04741890f01c2161a054c533066e039c5a489da8067005c036800f0002151433a85fd1f2e202c101837300b20c744608471026e035c1aa855f0b5201345538819196a08a42b8803b0a660cdc06f86bc802f01b40078001026e157c2a28675002e442c1ba830302ca05cc0d481b5123a11bc37a87350e5200cc054890111f2378c4bf895b127e24144d685e109be0aa48ef83f9076620a47b340a980660004007806d0a8a19d400b8375123a1ca437a855f02ca11bc88581730606016405480c301fe475c84a811281ff13441c780d110362354502847b0552188c2f78cfa818702a4007806d0002005c1818137024e25ec15380c2815300cc2688001001e01b42a28675002e0dd448e87290e6a1bd42af816508de442c0b98303026e08342fe820300a23d5479c8f9701fe3a0c0f5867b01c2030c05485e1022600dc1cf88cb07fe2f2c31185810c85044e2f084d1022633ec23d84c322de0e7a089c5e109a21324311916f119502a6000800f00da151433a8375123a1ca488581a902e60c0c02c80a901a2279c2c388d4818700cc268800f00da00042a28675002e)) (q (ReplayFast.packedGroup 6 0x4894256825280e7001403680091236003c17a834d1366078413482a305da065455487cd042607cc000803504f217d433a80e101ca039c291826b04e20d743468eed1abe393413b82450c521dea01ac5350017179c582400980da001417a800f000213bc0058039133e42d41a680351362186407f800904f217d403940ff80da15ac33b80010c3213bc140829705164284577831f048a1c841ee8631118e432c36b40359366000401c899f03c20d3427782ed006a09e4387813d0bce0a0414b828b21423c7c18f8245003e006c45b8f1b0c62231c13e880d02e608c41f289af0742112201ac06d000200e44cf84ef05da26cc33a85f5006a357c10f811301fe0c7c16480770cb6173c35784ff205503fe38a81e1069a0ec430780fe82271c541a682ed13660004303861b063e079c1d880ff852e450a01cc2031719002e00084ef00da001417a89b3001e002c13c85f506e60d744cf90b504e2078401a80390c3612cc30c831f13620ec407f8d99048a082431887a71bae008435285da8073003c036800505ea002c13c803513660dcc4cf81e106ba09c485a80010bea13bc03989b101fe37dc32d80390c6209cc8ca824481ff26cc0f08001057a0b24122831f07623662039c6750ad61ccc595403980da0bb400282f5001609e41ae827101ce0cac007803506e642d44bc81070f362e8410f8575133e00e40008bdf033e26c4135871507e2009c25e8fbe807300d403689b303c20bb40008f291e36087c4bc831f020e0a5c3d08c8719ee203410e8eab0b6a26c481b8bdf04e500d616f800080170cac00084ef00da001417a82ed1366003c29a800b133e0b3c1ac82710d02039c01a8aef0dea37040b9818b1db609ca01ac2ed0a6a26cc00084b30c323b444d881730e1e370200bc04d09de2cc425987a68017001417a82ed0a6a1a4c195800109de26cc0078433041a0e14105800905020a5c14590a1063e091400d861b1e3618c413e8aef02e6109c21486f504d609dc07291c8801301b44d985e7007207841768535000246f409e87cd136234f430c856b1c8609cc06e807507be15bc0a9872102e6438c13b4005801e0004036840b13660bb400489b1002e09a4277804b1dfa267c0f090a100e600d41ad837504e209e438786650bce04f4500800b000a22ec3778cf7063e33d468a922080e701b4000840b1dfa267c0918112806b01b4000840b002e09a402584ef001e3bf44cf90a11366078400489b105da00d413c870f0cca179c09e8a010016001445b86ef101a0c7c78d82c900e605cc7fc8272806b01b4000840b002e09a402584ef001e3bf44cf90a1001226c417686750a9a442c358891d0606443c2c78e8302e6069413b86f5043e09cc07f80e104d628dc1d98557089a2e7440884bd1c69005e000806d081600d44cf8371002d00d6096800100da102c00489b105da26cc00781e1006a0a8c09e82790bea1534885837502e604ea09ec70f0cca179c7918a00827701b4176800f000219d43588f97123a1abc13b82710dea19ec2c083f314d504b6000806d0816003c1958017133e0d3c089c33504f209c433a85f50a9a3e5a00bc00f025a0004036840b001226c417689b301b617e410180511c0608a48478281056e075418f824500c60ec4307808104961f6461787b51bba087c2a38bab023a09ac07083f520210026036800108160bb406d800f01ae09e400b8031000a00241958339069e048c138899f04d203cc701811d05020adc2a38245043e020453e8b151bb9002600b803100da000420580d704f215ac33b8619001e00241348035133e17e41b88e0305020adc122812d02261bd438d8b2b09d6087a089c08105da003c08982770b0219f41fb8aac825b01b406d8001081605cc0cd8f9b0a8e087a089c06d0ad619dc000861905da003c6b7872109d61b6410f8399033614b46bc8f828013005c004800500da000420580d704f215ac33b861905da26cc00784ef244e087c38d852d022618bc50387210cba267c2b786d905020b24139839916220c7c0c9880d14be22dc5ca411380da000420580d704f20bb4913821f0a5a003c38d857509de005c01889b30b1609dc33e8d8b117a22cc5eb8afd01fe15ec25d86290b3a09140b9909a81ff0004205812c802f01b4000840b01ae09e42b5861905da26cc007801704d213bc913821f0e3614b408984ff1f9a12d4139807703260c7c07f83af0e42162c13b867d0246362c45b880d089204b61f283f9180a09aa091c00108160cac1a78dcf133d044e000806d0816005c1349227043e0bb406b82790a5a003c38d8575009613bc2b586771366036c28881b1095e09cc3d38193048a03fc39082770cfa0fdc31486e315fe234446684b710ae22dc0708d8b0656047207fc00109de01b42b586770c3226cc51c8b2b15de1b644cf85dd05020b241cc81e1069e0c7c79280670b72297a06bc6770a9a03fa00bc06d0cee000420582ed002e087c06b85290a5a09e407fc3750e66247200bc06d0ad619dc00086190816003c2a384eb0e722c3c59586d902e606a42fa85f907320f241ee801704d609e44cf89af063e203c1a783eb1be5035e036800108160bb400784d70336005c4378a7d196609e413b854d06ea1ac200bc06d0ad619dc000840b1366036c0078b3719ee2a0c18f83dd0fce3f2c4cf873303c2) (ReplayFast.packedGroup 6 0x3af200ac00508e2002c299803b000218e40368d5d092212343b3897f0a461484422803909c60dcc0cc89810e363702004c00508e2002c299803b000218e40f085e9069a005400482811fd608743e68b431aba12343b38523108a34640cc84e2802b0d3400285e903c2002c01d897f0ede357414b8d22801300541a680050bd20784238853300760004277807517f20b645b88173014e0a5c00440a7800a00ec75a81cf127a28b46ae4015869a00142f484710a6600ec00a8eb5136e11ec6d74015869a00142f481e108e214cc01d8297206e087449f87cd16863572007c00508e2002c299803b000201b447180ab0f16079c00784cf133a00545fc899b206e0cac1a88035988a23ca00ac8e3000a003c267899d03ce002c05584710a6600ec14080151336032c1d780670eae44e43ea8dea802b01b400082bd13320a0400280dd0372384c7948399078e0f7c479896b13420d442f283e90e1e3f52007c1e7000a01b4471847b001602ac238853300760004695882510522d843d0886f001e062c0cc899b133a03745fc8e13057a0f1c1ef899912d626843078ad6801f01b400580ab000a14cc01d8001001e40dc73481071336032400680e50ada01d44ab82d9033e0a0415e815313320e641e38241045e25aa007c06d11c600041958351066e23cc05786750bea3bb46af80bb19662672005c0050a6600ec0ca800f08f6134c01a80a7002a002c69591470f1500560028a050d860d3400a40a7814e00d40028533000201b430d80a9109a2afc50286750bea044c4d391691c3102a6000861b014e00d4002800f09a611ec0ca80930a6600ec036800b1a5623cc4148af30cea17d4089886f0f1226746598149144e02ea053c035000a003c269847b0a6600ec000912706a2281400a81231a5617943c5899d105224a430d84eb11760a045778f1f232100d6002800f09a611ec299803b000200d41a880a7002a1b0c0918d2b0bca073c414892909d622ec1488f1f0dda272c30c8b30802b134c0ca803b1506308c3c480151c2d029e01a806d000217e4002800f08f6186c84782c306b2029c41b8681015215d42c089a711aa13ac64b40a786a2001400784d308f614cc01d800100da11c40918d2b0bca36bc41487a11176350478f80e71212073430980878e7215ba01ac06d000217e4002800f09a611ec0ca8533007600d455f8d2b10522bcc3d0878915061b2c847832b06b23504039c0e711e900d6002800f09a611ec0ca85330076000403686750c020174039848f10522bcc437878915061b0c0e78471006901ce036800100ba180433a820d000a003c269847b032a14cc01d8639111616d4695882915e621bc3c48a83039e00d643e8cb30dea273434480ec801f0654002803b000201b46f184710016238c00785e50b6216dc4c0860100ba3ad475e829d00c613745af8b6501960ec449f8bdf1209003e0368001000a378c00588e30bf211c4299803b00e6003c01a88bd053a0a4475a89a90c02423c6ed898106b21bd45a7845a80e701b400080051bc6002c47185f908e20654299803b06560d4419b898108b619d402e868d1dda3af407689ad09ba1bd42bb8af8806b01b40028de30016238c23885330076000400788bd006a276c3d088290922123426684dd0a423af402e89810d423c7c38189051ade26b202ec67506e6357a01ac0050076378c238800f102201b4000800b11c617e441a8783032a14cc07080e501ce148c4ad845b091a36bc1ac8af3127e423c3c4856d1d6a018c053809d099a137403d80871d7a068c70489ad07ee113437a87030b5615144c0400f8a6634f45a18e7d1a81002e23881950a6600ec0f085e9069a0a8c004cd19043a148c5a340058002001487c890111f2378c5e1847f09ce17dc23b8b77120609ec205849912fe238c4c084f1006206540f0834d0546179c871813d135a3bdc48240058002003c2198005001211fc27385f708ee2ddc481827b092a12642a1803100162364283839d0926263416b8505208a07842f3821d09ae424c38d81f6801700042fb847708fe139c24a852904f6240c5bb8035071e0dfc058800b073d00d600085f709ce11fc23b8499006212542a1827b12062ddc01a881b0156261c4c181e1069a179c0cc805d027a438c4c58ef711950176000829705161dbc3648972806b00042fb84e708fe11dc24c8031092a150c13d890300e603fc01a8351032a00040918a8500ba281207fc19511e626141a682a3150901ce00085f708ee11fc27384950a8609ec4818073130a1c2438a88df1dee23fa039c71b006b269c01a899c80130014007800113660bb417a800904d2246c039899f01fe09e4091821f09d604b43878258825b01b400282f505da03fc13c8535001e0d440008073133e17e40048269032a246c4d98d4d04e20d64847831f053a2a0c5548789117a321c6c585251a81048e29a8351032a135c38d8d291fce468a07fc06d00e6267c007800505ea0024134819505da000433a83730c02357c18f821f053a018c26b8c6f0dea1c248e280ec80e7003c036800505ea0024134819512360bb44d98001069a0a8c739827301ba15b401a82790cea17d45ef89b100e603fc4ed87a10f4a2cdc5a08a83063e186c089821f0e2a3f92089c4eb0e7e094c91240ff80da00042fa86750a5225e428884eb0e7e))) (q (q (ReplayFast.packedGroup 6 0x8743e68b4317aa00341088529185e00241ce80db120203cc1ad811d0236012c039c1b5073e398c35b401580da002c0588009073a0004195834f066a0dfc22883bc8027002c0588009073a0004151829705160e7c3e189b509de42e2006c06d071e001400580b10bd2078401e8009073a0004294853706fe19d42fa910b06ea1ac448e8f9702e6238437a83bd07e60cd458f82a3025613bc1cf400b80da00241ce80db107a1e44002838f08e224042198001004a17e4101805106e23bf4847822904560e7c3e181d505020adc01b84d300c626d404080a10f0e1e245b08fc715e6034c09883af0482092c11786070b62183c4b78a3d11f60f2429486770ad61b647cd811d0e722c72004c005000201b401d800912020e3c238800b06560d4419b834d06fe0ef405886750bea357c300868d00723e5c10887c301da0e7c29481990dea3904541400b80da00241c7800500020034005821109d6157c00985290a7a16ac1bf81730cea17d402e922504da044c058868911f6181c256861b03c204ac470878d0f861bf435b80671a85004e036800900160844006838f000a00ec000800f10521e8445d8e430d6e0054058805d00260dfc2f286a30cca23ec30c856e802b0024002803b0016084400788290f42390c35b8b430f9a0e3c0f085e9043a0a041518bf9073d004e00084eb00da01741bf87030e1e23846b788fa801f01b44218821000a0e3c238890100022f5451e80b10bca01741bf400b801a00140368009071e11c4480803b0002133c29c800b0e361c2438a837f11c223ec33a868917be03b435b80b10bd24452005c199000a14e40048901099e164c006806d071e11c401d80f90902000451d8e410016032406587c30d6e2a0c8d9856d073e02c427782cf0bf2080c02680391472089c1b982f9095a3652006c009001a08440cc800500da002400682110a72240426786f5071e11c401d80011476390400580cb0f861adc54191b3073e02c416782d9007225841ac857d077a038c7df400d8dea00141c78471120200ec00087390e7e23ec1bf86650a7a17943518b691479002e0028009120201b4005839f09a6000430d838f08e200ec29c8a3b1c82003406588a30d6e21ec058400b8002186c002806d00120e3c238890100760b2403b800b0422133c29c8a3b0192004c06586b70ada0f6c16c8b3f04ba054409780b104623fac14589b4801700140368009071e11c4480803b00023a3473b837f0d6e14f42f291991c850026002803b0902000403685330016002430d801500e6378c40d8a0508f613bc0078f1b059201dc0b98aef0dea0f542af8e8d1cee12d455f89c108de17c46d74073802a0004004861b0016001401d806d00e619d42fa81130152021c1a688e30156267427782c922ae29d2043c06d0002002430d80730cea17d408980a9010e037427782c915dd037603680010012186c03986750bea044c0548087000a11c400a800b0a6600ec4bf80ab130611ec2f48a751b6636bc38a85550be62f044c540a98012002c000817303323c6c4c140878dea01b400080090c3601cc33a85f50226002c002803b010e2a1c277897f014f29d44c14087800201cc39386f5002a001401d808711c626b44d481e10bd22c82043c06d0002002430d80730cea17d40898015000a00ec53a899d134a07842f4828b1a463572039c073002a0004004861b0016001401d8433090223cc4c3898103c20d342778f1b05921844577817301961bd453a80a880e7001423880010012186c299803b06a2179403984ef1e360b2457781730dea01e441482c1091901e629987a11176041c29291c280e700142f2835108e2005400080090c36002c299803b00da25fc055847b1aba40bc6d7882905020a2c2f988bb12e615b403c83db1e3e09744c582310cee15bc36b87210d7d0056004800b000a000403685f9040618048478c750656013440d89870bca0052004c00b000a14cc01d800100da00246f1881b08f613bc00780730bf200e4312837306b2269c55f883703d21a0487289e680e70004005806d0012206c27780051bc611ec3618533140a076403989a70abe021c55f86750bea3ca439f92250a8a0baa043c29703b201b4000800f09de001401d85f1237a30943e687c70f422d0c5b08e43091a2704237801101ba384c7e683991ba501ce000800b1036003c27780051bc611ec2c98625062e17d455f400f86560d3401c8a048013002c002803b000201b42388009001e01cc1958351066e00e41ff897f130e1a3423d867500ba03b48a5898280e70024007800508e214cc01d800100da00542f285b7010e0b3c01c837306b22604365847b206e02a42678da900e5021e004800f002a16dc00285e508e2002c299803b000201b44bf876f130e11ec81b805d0be6260c5ef887d0e2a262a00ac00508e2002c299803b000201b400a88290f4222ec72180a712fe17cc23d8087130621f438d871522d6261a043c00100da01744c38f1f1316186404340a7800a00ec299801510521e8472188bb00da080c00085f908e213bc167804d0072089c1b9835905f2029c03980a91e3e03fc31b89c90abe3bfa07fc06d000200e41ac82cf000a14cc01d8edb17f205cc13081cc815316b45fc898480e7001423d85330076066443e81070e3601ca053c93f1302116c5fc8681005a) (ReplayFast.packedGroup 6 0x3fc4898abf130e11ec03f84710bd22c32069c073002a000403680d3069e044c41b80d7157d044e039801501a60d3c07f832b001a05cc005800500da044c0e688f514ea19d48d54113802a00142f4800b00e6034c1a780ff08f60cac036802501b600340b9800101e6047402580d7130a261c267852b14ea36cc6ef86f50e2a155403088ff0b5a18646dd40ff800201b422d80d71301034e039806d004a036c00a800d02e6002c00280d308e207842f4821d0f9a2d0c0a780ff08b63af4079835b09ba0474025897e81ff002c002800100da3e6481781cd130a035e33a85f51f2d034e03680db001600146f18837134e03cc1ad84cf0a560474025881b00fa1f2404e85dd015319d47cb4073804a0054006817300160014000806d066a01cc009809d0cea0dd4358891d0dea02a46f189a711aa133c29585750b3a0fcc5ec40a980da002c00a833500e6004c04e8675004a0dd448e86f500021ac40068173000a11c40f085e9043a2c7c3e683f3168607444d684cf029d0276002898513023e6455f4073802a0cd4012800d02e60014000806d0abe06fc0d4802b00e617c403e8de312fe256c0f0808707e22dcc30c86770e721b6467b83991c9d01f600285f1001614c4817881b09a61f22039c20d001610cc0028481157e07841b0402b8cea4262012c015041a00340b9800b00120014000806d09e2236490f81e1205e141c33a85f51f2e159c19a8073043a13ac912811319ee09b4344861b101e263c4c887750dfa369a00ac00d001201b400a898d004a00ac2828035824603fc1ac856680570014005806d001213c423d88d902e6000402e81a3035a141c30b84930a6217940308d90804b00244c6806d09e2002c4ac858300560d642b380e9004900ae03680010bf2002446c84f102e6002c21980050072423c24981cb0eea134c02e806318ae141a012c00500da002446c8471001613c423d898d0002048c02e85070a6217943408a1b09190056006817300160024002800100da009406d80150bf2080c02883711dfa31d4114822b023a075415b80e101de03cc015876b1bc6116c4bf8eb51352256c3c9847100c6100c03e809d0f0a1e1c3c48ba116c23f1c57988a102ae034c28d8513026637ac246402b80da036c1b88051023a03cc077802b01c200042fc820304560adc63a8efd001a05cc005800508f6035c2388035036a017409680a911ea0ffc2f284d30fda2c2a096c00508e2002c219878510462a2c29885e5147902a62af800109d60014238800b08f62e8409685310bca1a040548c0b16b104b64c489130806404206bc00b106e206c36189bf13ce0fc45418b89202100d60058a37000a11ec101800108e200d405685310bca12344118b590cf61a0433e89fb11d102b600580050002261412a8986806b00340b9800b000a000403686750d62247437a8a75130607444a184d30b0d00560b9800b000a00040368a0511c6005401a899d14ea1c6c38a88f301ae268201ac06d11c628140b98005000206fc0da80ab1336134c0308c5700690056002800b00da238c23d8a0508e20d6c1ba80af11e614c42f2848d01522bcc38d8789133a06fc0da83e301550036005800500da003405680150246036c8858f9b06e2281447188f3133a11c429885e50e3602a2091c00b0012001403684f111b22634282847b099e14ac6958829117603fc19583730a0e1c6c6c640ff80da002446c8005001613c423d852b099e34ac5798789000217e401c908f09261dd40cd8a82802b002c0048433000a000403680ff002a11c42f28531024628f4414886f025a26342b3850506b2133c2ba871b14fa00e40b6412d80da036c7cd812b86b60dc4057412391c6116c5f584f0815b00340058009000a01b4056834f002603fc039902f01b63e6c1ad845a802700142f8834f001614c4340812303c240bc009871b1d79048e00285f1069e002c2988de3134e11ec87840ad801a00240368015066a02b446c910b157d02b6005800500da11c40f085e9043a1f345a18def00e6442c879898480e7002c004800509e23e642824015800201b400a86750bea442c7cb8566802b01b428380ad11e90036004800100da13ac2af85a30b562c3c37a873f0e5a164400a8073041a03fc0f080870a0e003406d91dc81ff01b446c8837015b036c1ad8f9a810f0d3c0058005205e078409e890480e701b42af800109d6168c2d5872d0b221cfc37a8b0f001600240028073010e02b429884710bca28f441488bb01ba036c7cd910701c70d6c05740dd931e34ec4c8401580160024002806d002a01cc04380ad0a62179423880a8815b23648838a04815302b451e408780da141c88388f280e701b4471910709e100560058005066a00540f08de3157e11ec29885f1184a22ec5a74015866a08340058005001a14c42f88013843a1f3c6238b4c801b002c0048433000a1204036850706c2036c077804b1751002e004800500020e3c421883d08e2208442d800b016200f40f085e90026005410e87cd0f9e2d0c6238bd50a520034108854109d6157c04383bd00e616ac58786f50e5a23ec47086650cfe414a039c00b0162210c4108005007a0e3c238801303c217a400a821d0f9a2d0c5ea800d042230bc004839d120206fc039408780da002c05888431042001401e838f08e2004c0f085e9002a)) (q (ReplayFast.packedGroup 6 0x266430d8091133a029e275802b150e2bbc47985dd0dea1ce4396853116ea268405d80a39052199433e8ffe812301b4000800d0502020c03180ab11c600a40058005005a034c479406380da000400682810106238c502802901b6002c00284ef1e9644ec4cd899d032600b453a871b11e500a603680db001a0a040058005000200c401e803700c6020c05584ef22762674016802900e5020e1b88e028053020c00285e5001614c401e803700c611ec018806d01b6133c2ba871b148e20a443788bb17ce2d3c0b9818702b6021c0e280e2801b002c002800100da0034018803d006e0054031847b0052133c2958575005a01cc38d80830bca291c414886f11762f9c0c38087169e04aa043c005148e20a44378be702e639c4340815b1981020e002803d0902000403680d11dfa2812039c005090200040368a531dfa2482016c4cf0cea17d42a6910b06ea3a0c0b986af123a038433d86f5014500a6002800d007a00dc00a8063000201b4016802b0051018e000806d12fe3bf4471402d800201b44ce8efd130500a6002800b08f601b4006801501b600dc018800100520dc477e8e0313060adc2a38bab12e60474090893b01c203cc0b9858307ea40441ff87b7130e1a042988858805301b4006801501b6001401b803d0062000405580af09de151c2af8025837e13dc5d480290caa356200ac03100160024002800100da46ec27888d9216213bc23d85f904060b3c00b803918ea158c195837306b21dd428385670a62179434080130a0a2fe421e861712b20ebc2c1817901d231b442c8812802714c423d84cf1cf600b2006c00b00120014240800100da0034294801309e2236423d80150926134c695882915e621bc3c48e630c2e009428285531fca2f7c38a898e804b004c00484f1002a124c46c8005001611ec006852909a634ac57987891cc6185c27f80010a8a3c5c2838775205e2a0c031898d030602844ac807b0102158c31882b71b86344c2118234802b001403680090026236423884f1001a13fc294800b000213bc00a85050a8a141c2f2902f147a26348c78823002e00e40f48a951742158c1ac89590c2e020c2b3858302f2228200ac00109de00140058009002613c423d88d9001a14a42408593099e154c69585f5105221bc00a8a7519661c544c88c43131d0056036800900262364002800b09e211ec0068529099e34ac4128b61000213bc28184fd09fe05cc0c381931e36256430b877505b201d40a98fcd078e079c15e83990c0e25b456a8562802701b400685030a52002c00280010a9a151c012804b1dfa021c23d80af099e01cc00a8a05157e17c4009834f091e20dc61880f306b605cc08b4015801a0094036854d0a8e000477e8087015e01cc00284cf001611ec02584ef0a5212046958829117629d40b9818703263c6c84d809106560d6c1288d8d00290246025800109de329466080bf01de01d448c407380da000477e804b09de151c2a6850309fa13fc00586f50e361c5447988ff013a18641958073096a2bbc07980b5022d021e0368001004a3bf402584ef001a151c2a6850309fa13fc0028de31d7a260447185e50e36004c0f08087069e116c30c821d01e60d6c7e684b519ee045c49f8077101e05cc8238eb4804b01b400685470a9a002c0028001004a378c75e898112fe02440cd84dd0bf20dc48478c5700c63ad2012c02501de01b400685470a9a140c294800b000a000423d80a709a602b44d380af1a5617e41b881c5211e2bcc0b99145039d02b600280a709a6002c23d806d001a153428084fd0a5200040cd80ad01a623cc55f85e914ea377c37a871500c223fc72f85ac81a7066c38d8d9714ea2812056c0a7033601b400685470a9a002c00280010bf2080c0288371015a08ac512871b056e020453a89be814f0094077806d001a151c2a685030016001440d8983130e40bc38d80ab022a01f2012c00d0a8e15340058005004a024405780a7103602ac8178986815f002c00289a7133a40bc4c240a7800a134c005847b0336029c4798913157e17a403f84711615029e0058005144a365c03f89568123002c00288e31d7a08cc4c0402580da00941ad80f3041600342a3854d0a0613f40058433000a00042fc8051015a2aec0e28229056e05cc0e480911cba17542e88bf508620c9421082f3025e358402f84a90966195c37a80a71bc63af44bf84dd18ad029e005800500fa134c3f68c57144a269a03ec005014e206a012c06d001a151c2a685290016001400080250bf2080c0288371015a08ac15b807d067202bc75e897f12b626a438d84dd102902be036800d0a9a151c01280ad00fa0ce400083710bf2080c028822b056e14a40058005015e260c4b9893b099e1c6c40a40af800a002c23d800100da0dc42fc820300a208ac15b800d0a8e153421984d3049a1fb423885e5161628948d8407d801a14a422d81cd07fe254c38d8b78804b00342a6802500e60d3c19c80ae80e746d44794025801a151c2a6800b004a02744794025804a005441b4025800a004c4ce80ab12ae238c267871b1b8d00560058005015e40bc22d400d801610cc000806d001a05cc00a820d004a036c03980d309d6157c0df81a9005603fc1a7807d1bc6021c30c86770e721b6457785a107920f741698591046a116c079835b023a006c5ee40ff800a) (ReplayFast.packedGroup 6 0x6341ff8afb0c25028e002803b0016005429b806f099e0cfc04e838f11f62b2c238870d0cca3d9204ec33f007614dc267847b0aea039c432879b10463fd408240838016001400a853700de133c46c839d131e159c2f2847b0e1a19943408d27148d00560058009000201b4041849d002a141a009c0130b9e07b41638dd681070024000806d0106186433b856b006625f42fa809d0e663f0407d86d107920d7477686be8107001429c803b00de133c004800100da020c53f814102d625f4238847b0aea19d42fa8489105221bc04e80fb06ba035c776868d0d5613fc46e86f5195217646be818112f6265c48a84ef1f9a194c16c409d800a00ec03784cf001201b40a0847b0a7229fc2388489104600042fa86750aea039c5ac867b0d06237431787271bae03b43558281024e0cac7cc4083800a14e401d806f099e01b4041832b06de0d5c1bf8abf11ea11ec69580e710521e845c381070b5a065c57d89868107001429c803b00de133c000806d010602441bf8abf11fe11ec2ba8d2b105221bc04e868f11be1bec2ec8d7d130e2bec2d6409d80de0014267806d0002020c048837f08f614e401d8abf1a5620a443788ff0416164c6a3858d122602dc0c08ca911bd024633a901a8107164c000806d0106024433a8fbc812301bc00284cf0a7202442c9808300760004036837f157e23d423d85751a56039c411882916b21e8434180cf11be16b405b83d10b1a068479d4091800a00ec03780010e5e1d0446f837f157e23d42c0868308f6021e16a8d2a81070004041872f0e821a42041c06d0b9e172400088ed1bae0a0416381ed00260dfc47a88f306760272009c6751fbe140c359400b80120004036800b132a14140198013130a005633a85f515e2030a009c00500da084429989a700de17946ae88291176003c5a187cd007600244ca8001121a004c37b81d10c5e23b44ce81e106a6298c10c867b0d0207cc05b81cd046e1632009c9a7121a1994002821100de17946ae8829117614cc00489950002304c69c8a01039a19ec33e832b0416351c0e8858d016d003e4d380050bca0844004899500021bd4397873b03a234ec486400b80de002400284810002002c00786f50e8a1cfc39c872d14fe05040b5897d11ba179429980a3142d003e00780150025003e036855f000213ac0378009000a003c30c8b29006a2bbc53f81410bf200a6140802880df002488b40138026260200ac005007601b42af800109d6002433a85f5026e15147cb8d5f00ba043491281410b5603ec1958127116205cc07381e105023462009c005007601b42af800109d600241bf897d157e14cc23d81451e5e11c44c386cb09a6079c69588251f8e032406585ad07a2043c0dd814d16fe140471284b302d22bbc7ac832b05023884479400f800a00ec00084eb001214f4009838f028223ec565800f08e23cbc41287c303ce0032009c0050a7a0004275800900da11ec0098a7f00de1614797881b0d86134c00a8a050be20d4c1c9401589d63cbc36182cd06d6376c00a9067137e1e144e08081050e2ee200ac8ed1bb6188455e89be8027001423d853d00760004275800908e2179451e882510462d0c3e68083002a079c009800d02d605144c5408380120014000861b1e5e2bbc14082c30053049c1a9875c802b0024000806d1326272c332801503aa07843c585f9210d00560048993000a1794238800110ee181c5778f59050246f43c54013800a1794238803b00da157c00084eb0012079c7e380c9019600340b589c907a2043c0dd814d0a0238942b9816910ca0d5c484400d8cca3802005c06d0abe00042758009000a127427888d9073a051422e8745023211ec23884932376141c797898f09a614c42f287750cca34ac0f3860f19c9002600280010012002c0068281002613c446c801508e200a415182970bd2124c3ba84ef0c363c6c16b8aef02e617d437a850714ea14c42828a3d0e721cb441488bb01b900a6002806d0012004c46c8471002a13c40068281001600044c685f90052141402e85070a62179451e8829117600d44c7870f01ba018e317872d1bad00d62af84eb0c3219dc78140298012004c4c6801500da164c01a4013801610cc00280010052004c025805100c6281447180ab0106267406988f30a9a0d8a041c001002601440368063001a012c055829d0f16186c1488999000a281423888e30502029c00540638026012c014800d000201b4151897f0106004c00f800d050201b400082a300960a2c4b98631003609f4002881b0bd211c44bf80290016164c2958a3d00c6261c33a85f50a9a442c1ba86b302e61bd403e4063905222ec00682a312fe0014267800b0a56206c2f4828b12e61c6c1a78c31169e061c1ff84271275004e014800d0502002c002800100da018c15182970516024429580af08f6133c2ba802d015a1c6c2f8834f091e004c6188681030e064c043835b07fe184c2778f4a815f00044bf8eb51c0e26a2056c00d054600044c384ef04bd0246006806305160a5c151802905020004036809112fe020e4c180830056261a048c06d01b60004277913b2139020e1a780050be2002c298800d052e0a8c140800110361dbc4c184710c3613ac51e8aef10521ce445d8f1f1315018e0368001001a0a04041800b000a2814471847100c602ac14e82910f16)))) (q (q (q (ReplayFast.packedGroup 6 0x1d442a280251baa157c13385e908f601cc1df9121008601f40b981a90382252409a807f0b060a8c0528b8f16161e143c485c317422bcc58188a113ca085c28c806703f101f6000855f0a8a442c69a803d12a21bd43a187350ffa077c09a8965054a0d047d8407389da06fc2d1406f8002041c080834301a90016000800506560d0c6af867512a100160008d410212039407389490092068c0028947019a254201dc52d007501b62968d371985019e132815e80c30d4c29684d50aea066415d8a92807b13ac39f85aa80772d046238e96806f19a429f40338e320a9400840298b723d42012c0011d81004e26a89f08023178c3518f25117616f47e7400d8b2a34e4533400b86de19d43a080910bea004c7de40098f9a1f3c69e8c471cf1001e1b98038800b151406b400180da0004002800900de002c06d8007001a26542a3800f12f6134c0028481001a002403680010016036c00389950a8e003c04d897b14fe00ac4be85e5028214c4037847b08e2121c41488bb002205cc806401180da00240068a7f000a00040058007132a00ac4be85e50abe13ac2a3814101b616ac5878f9b0dea05ac1958cb0801f157c275804b00490036003800b00de0014000806d01723e34882836d006600444c1899d0422269c4868985006e134c0f085e908f611c42988489104a20a4579800d11761e240e7800f115a0da431b8173034e01847ec8942800f002c0378009000a000403684cf000e0e3c421883f028211c441088af01723e340198011073e02c447d837f006e2b0c0f0870d0cca14dc5ea88251052003443788bb0f8634e435188ad067a1adc3438015832232a2003c06f000a133c036800b01b61204000847b0aea001c05c8f8d002a00a401d85af01a2206c50287590be2291c4148af3168621bc3c487cd17ce083c5e8819113ce1b0c80489c0807700a400a806d0002001c019800b06da3e340378575000a14ac23d84cf01b61794523882910de2f9c2ca81731f36140406f803b0fc6268201dc06d001600040038f8d06da036c014801500de15d400284cf08f61794523882910de2f9c0b98f9b0a02037c45d8d7b006614ac01e81e1169a04e430989c907ce34e433e8640805300540368001000e00cc0058f8d017201bc2ba80050a5611ec26787010e1a23bc4de898b134218bc1f38471197224244118681067a2d643ae80e905020a3448889e9138d005603680010016001c00880331f1a0014295806f08f6133c47f88f300e6005455f81e10bd234ac53a8db308e22d0c36286c710a90056036800b01720004008898706da3e3406d819102e616b47cd850101bd004633a874123f9001e005806f00120014000806d14fe001c008897d221600b40b9803114e9004600a800700da002453f806f0aea0014295847b099e164c00580db00021a4c2f28a47105235ec43788bb17ce16540b98555027e00f40f08b4d027203ec4cb80f306b6045c08d804b0a0225ec1078915007600443a386bf0c3209ba00ac00700da002453f806f0aea0014295847b099e002c06d8001002a25f42f28a47105235ec43788bb17ce16540b98555027e00f40f08b4d027203ec4cb80f306b6045c08d804b0a0225ec1078915005200ee1e390e8805301b40048a7f000a0004005801512fa179400888dd0d7e19f469c8ceb02d5001e0058009000201b437a800712fa005633a85f50a9a358a003c6f500da002453f806f0aea0014295847b099e00042f287010e1a291c46e816b104a208c4148af30c3219dc2b586d10db22c045b0880511761e242b786b50d720e641ee899712e208d44c981e700ce00a448a812502f6051c0038cdf12f613bc5778281057a00541204029801225c4000862f14fe00142f286f50016004407d80290d0203f40048a7f03ce002c000824b04920a041178dd70896172c4638a2280531bd4002806f08f60024000869516b20cf4185830d024e0e346ed8015845e112a008c20b01e1002e0378009000a1204000806d0016005429b80110282127450b809d007620a407d87a1041600a437a87010e1a23740b5868f0c3215bc4cb8129170e03d4215832b064d00a600a800900221274002848100de050450b882910de00ec005857514fe1794267800114ea17640b9818d030205b44cb89151db600a416c40118016001400a853700de133c2c9800100da00cc041820b06ae004446c839d131e179423d870d148e20a445d80dd0e5e02aa008c06d01060d5c1058309000200cc0058005002a14dc03784cf007600441c7883f11f62b2c23888af0e1a1244414886f117634e433d86871a8e32a40c089608023001401d806d01060d5c00080330016005429b806f099e164c240847b0aea028c4de870d014e0f545f3835310de281459b88290bf23bbc8478f77091201f46108011137e020404f40a7860a2bec17440a3800a01bc23d803b00da020c1ab820b000200cc00580150a6e133c2c98d2b105221bc05180a70dea1c0447780ab8d1e37246a3858c814f001401d806d000200cc03784cf14ea17640c6898b15f62722051c06f000a002c267847b002a14dc01d8d2b105222ec43788230bca15d4036808306ae082c38686651a7229d46be86a30cf619f40c083531a8e0e0c57d8918810701b40008033002a002c0378005010600ec05183bd121220dc3868a75032e) (ReplayFast.packedGroup 6 0x15d42ce8cc30dea3f14472409f80023b040a2874509d60efc7978ddb0082278c36f894f15e602041438ef4806f00042f28ec108f614f4268809f006e257445d8829182a278c24783bf00623d5c0e186df193e33444a740378002027c4ae8ec109a2179423d8531006e04d405589e3091e0efc01884ed05963d5c0e18c9f1aca10f436f894f00f625243138cd10b062822055c001006e04d404f895d1d8213442f2853110522bcc3d08789113e0bc4472873101521c2c4b280ab12a20d2c6a48001020e040c02080c9019a0efc2168946815700042af8ec109a20dac1e986771f0e1b647e583bf0c0e1b7c02082a11cb20292054c0010a623b0426882f111ca080c2f28c1300920d7c34784151722008c00e80a914020d2c4a883fb18a61b7c11a8cd117ba253a054c0010cca19a42dc896512a22fec56c40378002027c4ae8ec109a2179423d853106a21c644278f1f006e00cc2df896512a2121c5768af30dbe227c6b3409f80023b0426885e508f614c42ba8717015202ac53a8be7008a21bc436894b105222dc04f8487026a16fc42740ab80023b0438b80a9014e0efc2f2847b0a6206340cc8947026a2bec04f89511296361c5b48ce88153000476084d10bca11ec298874d0ee2251405681730152252c04f81350336061c0c980471292251c69580ef01b220a40e288bb006e2542054c0011d8202b44a287170aea13442f285310ea2218405583bf015204d41a78193057616542ae8f1f18521fba056c0010e2e15d426885e508f614c43a6877114ea2f9c437886d1052305445b8487015a16ec2df81c7008d027e00084810e2e02bc76085750bca11ec29880b7128a2ed41bb8051077e3e3c07b8cd5013e251c4a4894f0322327451485c901d2429205bc0010e2e3b042ba84d10a62029c1df804d059602dc2ce8173030231340448948816f00047608717014e0efc165804d0aea13442f2847b0a6221bc4348829182a219424380490b762d4432385c70c4e333c4a740a7832e029a051c00104ce403c02d82e512060efc4ae87fd0e2e028a019c0010a6a0d4476083bf016e252c01f82a30172179c03e82670a8611dc7d587fd0e3200cc26c80298b8200a205cc00112bd02de00083bf12be01e6000853506a23b04172826708f61794269804113c620a43d088bb00f210bc78f87030ffa259447285f91e6102d6000817302fe062c0ca8949128e0efc044807509da02fa059c08b1a2a0ae457140af80023b043a988430aea164c294869304ce154c26780f901520efc055894b06ee014407b8949041e21bc4368829116e02b42f2895e815b00043a988430006207c5ba84750b7e027c34c40ab800211ec2ba87530f3217c44f28823105221bc45d820f169a03ac04f8b58815300047608753108611ec0888f3723e6252c4a780490be22d3450e88bb01d230544a489f101121ff42778a20814703e4000895f0b261a4c2a980ad00021d4c4218ec112be00ec195809f014604d41a78351129624e44a2409f800200ec340809f0091028e0008ec109ae1d4c42185750a5a02a42ce886d116e21bc60a8d390d32259433485b90ad6254408c87fd15b2191c15384c10146252a054c001032e06144a2894900a603da01dc00112be15d426b80a904ce02cc4b1852d015604d4056803b17ee065c0c28191128a25247d78946815b00042ef85e70ffa240c4a540ab800202a413380b312c614b423f895f14fa21bc4368c15116e36346c58b95009219ec33e820b11ca02ac2ee85df0bb618bc3fe40ab8002257c78f89651dee2b743fe40a98002257c26b852b0152258c2f280ab026a066c53d8c310b7e2dd2055c0010156252c4af80a912c61794295857509ae00ec5fb8197030a25149048948815700044af80a912c61794295847b0086279453a8829033622ec09a803b238502a6000895f0152252c0218a75032e066c0c88945015a04d2054c00108f6257c2ba85fd015204d41bc8af10ffa178466a894f056632745728031128a065c53a40a9800202a4295847b12be15d426b819b0b3a214453a8b4101c200c40208813128a2b942a6837d1d060a0408e8951089e03641d58946815300042fe852b12be15d426b867b015204d40cd859d14ea2d040208813128a2b942a682811e72113c338867512ca0eb44a840a98002257c01d8af10bc21ff201dc00109ae00ec13380a9015e258c4a58379015500ee00085170a4a14844af857509ae02cc4b1867d0d02239402483e7128a065c01d87a5020e00fc4a5835f014502ce000847f12be135c2fd827b1246375411087fd1296251401882a7016330d443785d8815f00044af84d7008602a453a8963032e06444a280ad9f3e251a055c0010a4219ec2ba84d70146099c05489630bfa2bc405987fd0e563354472894f0d063274024801d204102a600085210cfa1a04472804907ce25140cb8c3113c5027e000867d11ca1494290867b12be14b42ba832b013e25141a88353026a252c051819704ce029e0208a74814700042ff8055120632743fe8cd5129d027e000820b09ae03cc1f38327026a0f94215894900fe318a04ec3370686012405489508137000433e868312c60d9c02440918b0213442f08cf90a2e2f3a041c37d23a501f6000834d008a14cc23d87550f821d4489089e5054620a468f8bd280cf00044af87550f82)) (q (ReplayFast.packedGroup 6 0x37406a828101ea11ec81a4109804a00dc4818ac700a200b406e406d8cfa01b207bc681021102a607b80a882a707a40544151847202a2046c08d0151053e4f480a8829b2234054414b9c1202a20a4cef30151051e13180a8828332fc054413f9fc202a209ecd47015104ee0d780a8827310ac054413582aa1632077c0ef0151023e04780a8826706ac0544089811202a2098cbab015104be0d180a8825b106c054412b8af24202094c1930ab9049e1a08d30815717e405540738abe012c714807309da01dc5e440078bea080c16780071e19049621e80a8824713bc03b8c78823b15e40c08a92823737bc2f080da822f1a0419e85310bce2d346518c170e2e034406a910501ad045637a87410e5e1cec06980011a76038a089ccd70151043e30487110c8d04360d680a88213179433483330f290416344872b1ee1040e3448c6a820306a405440ff8b1202a2000c00111c903f6000895481f700044a540f580022512078c001129d03b600086de81d700044a340e380022592024c0010091037e00083be81bb000413340db80021ff206bc00112b90356000895081a700044b140d1800204d2067c0010ea9032e0008752818f00043a740c380021d32001c001000502ee000875080d7000403540b7800211d2023c001008d01c6000807081570adc64d40a980022522041c54d01050066000874d0ee2000c40f8001182a20a4295871d09b63b0423d8487091e11d42dd8ad916ce0aa4023400580020efc495826713da252c2fe8203003204d4026895f0e9a1dc43a880470a660014760895d08f644940cc857501521ff42f08a9f0e3a32644a7886f10d20ad44148c15174208ac24383670b76012432386210992188c45088e522022522054c0011d8200144ae85750bfa080c00c8135009a0b3c00b8c89000e13bc113894f06ce07c40248c930c36039c1f7807b011228e44a486f518c500661bc801881470d9c3468c7d242d027e00081070a6627b2048c001054e1e2444f80a50142277c0bb8070810f14c42688e510d41003e06380db001d01be1bd8743038247f42878f9a807719d40b2403380020d3c760803312ba1c6c01d403380023b0401989450a8e01bc0ae826680df0004151834f0ea214c489080430be211ec4f2882915e62d0c45d889f0f9a01e403787fd0e32312c4af40798e062d4a037c00105461d444728ec10816099c2989121008617c423d89e510522bcc437878914fa257439685470abe13ac2d085ab0b1205cc6138948806f00044f64033812606540194005800200dc09a8091000a1ff201bc0010406257c3a98ec1006e258c22e83790a8a1d0c2fe8f150ffa3874807801911ca19ec3468267077e210c024847b0a6613440208581010d00de00089ed0002257c0518037000a1ff403783bf09da013431f82cb00ea10f44a38175129101be00080a31d8213442af85e508f600dc29a89e3031205f44148af3128e252445d889f05e202a447286f50e16098c72289650a02129c79a400580023b043a9884305ca099c23d895f0bf213ac002813515e20514166874512c60efc32f8ddb0bca134c310862f129e278c472808110461604418400580021d4c42182e504ce14cc760847b12be157c0378039077e01e42698041032a258c6958545007a20a43d0800480df000404a84eb0bf21d4c42182e504ce14cc760847b12be01bc4a8805d06b200d44b1804912ca179403c868101ce1c3c1df8b4b03d2160c4a4406f8002025427585f90ea6210c17282670a66080c4af855f0ea21de404f89630a8a1cfc330803d04da0d9c6ed86df02e62594024894f0752079463682850c1e19ac073880f1022306c3eb8d3d00de092c020806a813f000427585f90cd201e41df804d03d20b3c4a48bf9044e03944a381d5183501e60ca8078812f160c04b409d80ba2b1a04ac001016a258c02e895106862b1c4a240918002257c00080ab065602d44b185fd17fa25942a2809f0ea6210c760820305ca099c23d85e109a23c5447285810c461c1c4eb8609114a22742658b61013a251457280511eaa075404a809107f20fdc1f98949129e0124077868d1c990276000809c812b0004018874d0ee208344a280471f22335404a8947129e0ecc155824b0dbd02d6000832b068a0ce41a88951009244244a240ab8002027c3a988431d8202ac38c80b90bbe0b94133853108f61344057c0ad090e16ec2df8256815b177c4148af31176227c63240ab8002258c4af80010bfa151404f875310863b043a88781201e099c23d85e109a202ac28985170a6625141be805117fa3e4478a8965128e239438986090766188c4eb8bcf07da22941fc83f7031e021426540ab80023b042a2900f04ce13442f08753108611ec2fe809f0e9a1dc410680ab128a0df40288bfd1f223c544b2894711ca1c4c30483b30c460fb467c818f008d02ae0008ec109a217842fe85450ea6210c05588e50e521a2478a86a906e619c44a889650e2618241d683ed02e606545c283be8157000476084d10bc211ec3a887810b02188c38389d719f2229460a80310082132c40780b5089a0fe41fb8084813f000486340378002257c0008ec1006e1ff404f84cf09a625740a283be813f000401b87fd059a17e42f28ec108f614f404f895d0aea02ac437886910522194247804900622d42055c0011d82) (ReplayFast.packedGroup 6 0x1c07d85e7004a00ac23d85310066134c021886d13ca034441488bb022a005407a8353002e035c2758f2f01da0a640ed8c5c802f02ec43080250aea002c0a78000802b2fc400a80d6800f009410185f9006e240c06e802b08f61ec4406886d000e037c269801701a61794298802d0072034453e80d7012a008407a809d1f2622ec0758829090e170c2df805d1c0608a414082c3153a07c401a80e280bb063c1b283710092035434083ab0f5e032404b8130804314c42f2802509a600ac436847b13c62da40104039805a00dc012890301ba005c0698531000e037c269847b1f1a3ddc1af836b01ea012406a804101ed00b601b80251206037400b80d30a62179400380df09a600ac436847b0bf200c4028848f01ea20a445d802101a204540fa88ed01e2188431780810002160441c4021804a0d4453e8f1f00f2035c0718f310001005e01280371206037400380df09a611ec01585f915e2034400b802702c20084000803100a203d42998195028634ac06b88290abe151402e80950f4200f406a8e69025e03340754027804a134c23d832b06fa0d9c07a80490a6601040ca80e71b7234aa010c5f9004a0584055800101e2160404086291071005e012803715e2034448180dd000e037c269802b0f6211ec2fc858300fe060c41c88a10c4201241b38c6702c2008400080ab0c5203c2003c025006e240c06e802b0f6213bc0268039002e034c1be8af1000e0d9c07a80d11926012403d808907e2009a00bc0390656009401b890301ba0424167804d09de17e42f28017000218bc5038dd70cb6038c397872d0966199406880d7018202f40444017804a00dc48180dd0bca013410185f9059e089c00b80f1021200e4277802b119a11ec2c08629013600b40f8861b1926310404486f508121b8a016c32b06d60dc41ac80d101ea01240738a12805700dc012847b0056037c45b8af309de042401680f500c6030c06882d1028a045406b8f2f099e33a469580fb00623bbc101893080c700b407a802b01be0424012847b15e617942f480d301f600140318d2b099e035a061c02d01ea00ac06f8109004a11ec45b8af3018603ec01c832b00c6035c2678d2b090e00142df8c1d01a5018e16785f9007213bc01281530b060394423809b00c60002061c02d01ea00ac06f8109004a11ec5818af319d201141a680d7147a157c023c46f0b86048c10e829701d900b601580df0212030c3b884ef004a11ec45b8af301f2012c09380d7099e34ac02385e9090e16fc2dd813901a23aec06985f50a9a00b413681b101aa038c07583b90e2a155c0c986ce827313bc16881bd022a2bbc2598b70824f00ac06f88b7070e05142a3922701a6003c06880e30bca03541a28f1e821314cc295853101ea035c1c380d280572c0c01b815901a20424299852b0a6203d406b80d302b600ac07d80d5008617a41518126821305640688025006e11ec26988b715e634ac020804301ea03ec10185f9013a035c0cd810901a6179438d8a7d090e2d3c43485bf00922e8434c80f315760d9433d85250cfa0c9c15b800107ca04e480880f0813b00dc275809d012a034c2f280791e3e00046b780e282b714ac29880d7013a034a0accaf3004a00dc23d84d302b234ac020804301ea3e3407d41598a6614ac07a8bf101ad04662c08623107101b601b81350002050c06881570232034c06a8701069601b20a1c0370a5e03e4384921b014e21b406e88b704f6240c06980fb208a179c33e8daa826b00dc297800b1dee034406e847b0082029c695871b1052034c07ec0b9004a02ec43080370a5e065c26b85750f4221bc2ce85970dea019406d85f504f60584005862f01ba0cac0688dd708f6010438a82811cd234ac2ae81431995019605c8025006e15d4297819709ae165c2aa859d0dea1a2405d88610b261c7411280d101c615743388cf101da0a84305815909ea03f411a806501e218d420c815b0de204d40474065874e0194040822f048e2ee20adc2090c6a09fa0acc0b9004a03b426b83c307a608d406a81e517de01ec03f8081025a03c41048bda82af009401b852f032e135c2ba86db02ae21bc73a8ca90b2e413437a80e30aaa036c33886191f763f020abc0b9004a00dc29784d7105230540ab870501b609ec57880dd01f611ec0218d2a82af02e401284d7006e029c06e854904f6403c06d80fb0c4627da0aac155033606440cb80d101d63e7c07a41558172009426b8043006e11ec2958d2b15e61e24414886f14ea32cc654904d0dea034407180db079a17d407a89f503ea03c200ac0b9004a002c00080bb10c2135c01b857508163e3406e80fb08f6010c2f4852b1a5620a443788bb029e034c1e68f9f01c60054075414f998619f4380800c801702e401284d70b2600dc397862f11da03ec00580d30bce14b40a7815501ea102c1f380dd009211ec0218681067a1e542e08c5c82ab164c0a780b9004a1cbc31788ed01f6135c00580d30bce00dc1a9815502ae17dc23d80dc829f1cbc31788ed01f60a041468dd701e2172420c814f026a1bc20abc0b9004a1cbc31788ed01f6135c00580d306a600fc0cb85e7018e1eec01b857502aa17dc06e8ce9104621945e941558172009447680fb007e375c0fa82c701e203b478789f4801702e4317872f004a03ec01b85f502c209ec0058dd706f6))) (q (q (ReplayFast.packedGroup 6 0x13bc04980b9000e00ac0a280fb0faa2034068801701ea012c2a381bf161e3c6c84d80e301da03c414b8022808f02ac06d4021808a03ea00bc0370012037c0128017000e035c07d855f069a13cc06e805f0a6602b423d8047117601ac0b980211e52038c78f80d2808f33dc4148047091901ae00480df002e035c27980dd015a00dc299805f000e03ec1a687a11176041c07080e701ca012408680891e52052c06980790001016626c8024801302cc06d82a9006e065405c802509b2002403580d301f60d3401f85e300fa037402c80d70e3a02c2059c037032a02e40128007002a03ec069827b01ba01f4056c0070bd203ea004c02506a200dc29a80c70f76065405680db05521c6405c85df00d603ec01f8d4d187200240fc8a78815b00dc00a80b880d700dc05c8025000e036c154802701a614d41a885df0e3202b403580d705ca0374020847b091d01ae38c85df06a20aa42ec8a7b10de16e43b2402381be005c06b814501a202ec3bc800701f6008c07a834d016605cc0c58f1b00d603b40ed860f1a7d02ce0a280d1016603b47468f1b01a604343878bfe81671b041d88da718da111437a86fd00920fd400080ff1b91008e06f801701ae051406880bb0ef213bc00380fb0096151c0df8f1b004603b202fc0df002e035c0a280d101761de4277800701f600ac40687d50062011407a8547037e426c78d8b0f01e203b4071828b0047076c30783b10496017c035813f017e05e41fa8023205a1112053c0b30dea1c6c38e87090e2a034c01b80db0002038c05385f501ea19c42a6810a816700dc053819b0172009401a803714ea15d4021859d01f621bc00380db0bc20062053c0a70e2a038c38480010e3a036c05c81350049029e05c80a70049020e38e80190eed015e05580db1c5a034402b80830e3a02ec892852b0b3a15d401240838126083443788290139015e0cc808300ae03d2055c0170171020e0cc819301ea020c075409d804a037c49580dd006a133c01b847b017200146954027800e036c2fe8025124600dc06e85e1004e02ac0008689020602747b880d710de1bd405380188157009401b892301ba009c23d800701b60aa42fe86230e0e275c2c088a5113630542658bd715fa203c03f80ab01ae15145fe80e301661abc33d868d0dc60fcc02440b38552143c33a813101aa03d41a18195145502ae01a819b2435027601b868902063dc406b86f50aea00d40b74091804a189c32789f11b3a191c14a828901f603442dc80df01da01341fd8f5701aa044406b80f50122037401a8e2d01a60d2c3518097916e0072048c09701a6177c01286270122193c4f8829501f6016c06f409188ee009404b80d30bbe026c068862708fe02ec3bc87170dfe035c00084f30abe0b942728543028e037c07d815d092e01fc14a80f50062192c1a980910b7a2d5a04dc71915a5025e01286270a9224ac6ea900f01be03d407d82950bc6277c32580ed00b2182401b80d701c6085467880d0812b229404b80d30a92009426a862701720254807871101f6038c4ef8cf101d9025e38b80250172025631384d5117a229401689dd052a037a03dc8a5006202e403d80f1011a090c06e408d804a189c26a85e119a203b4678810f01c501ee018820900da037403a80fb056632f203ac043008a037c79b80f480db00c423f806d01a617ec110406d817222f401680df004a11dc23f88a50062082426a87170bbe14b41cd80010c6a01d407d85ff235e01b203ac03f169a03d41f3804880db0acc43f85ff01a608ac38b832b1b1501a60128575041213540a68dd5030a017654980d2803b009406b80370aea13544368a9302e61c5c29685950bbe227c02e80df00c603ec4f880f104123cdc64f808b05720072031c025006e15d426a8a9302e6044401c80f5023a022202ec0bb10c2009426a8191032e03ac2ae80f5115a33bc15080ec80730b2c0268c4c805f009410380370aea1354549817301160ae48f98c9f003b241c07a801d0b160474046402d802e036c012892b01a6177c38b84e9009e135402d80fb11b6074c01b80f50b92171c2e6852d072a304c1a980b301aa01246c580f106ae14840098627027a400c45240218e7205cc275861919c615942a380f509fe062c0ca84b501d601d406f4017804a13bc00b80d30bea24ac06e802b099e21b401a802101c601a439986191886034432b80010ba617446598199030e03d4044804b01de00ba010c025002e034c49580dd006a00ac43684cf09de00840688715005a03ac03a80370aea04ac2ce81490332012c07a40358a5600da016c715099e064c2ab8df1006d0086012801701a624ac06e802b10da133c77281e31e3a03ac07a81730266155c29c907c802f00dc05d8861004a15d42968b7701ba00ac267886d002e038c03480d10e3616740948594802f005c41488bb0a5a001c07d85e70cca1c3463486a301a20d4c09c80f4802f00945bb80dd005621b440684cf08f614b42ba800701f6179c695848719d200c423780f50042038c00b832b069e08ec068402189de01a430c80d11f9a1c6c07581930b39005e277870d0b3a16540b985571e36426c07580ed01e201d47728283029230040684015800e03ec2f380bb004a005406e840b08ee03d47d5853506a6150c27e80d721ea065c03680e30cca1c346fd85d8802b) (ReplayFast.packedGroup 6 0x38a40398c090c3e034467980d50dea1ca407680eb01c601241d58001053e18341f9832d1b45004600280f50a9a00dc06780170076012c01280330aea03440418193030e03ac06c8112800b0014068802101ae00ac01680f0800b005c06780050bba00ec0e980dc800b00fc06b8035007e035c01b8017004a033c29984d108f6004400280d3007203c404d88a5113e2d0c45b803c807300fc06b8011000a034c1a880170e3203ec026802509a213b406782b5218a2fe409280ed01d605fc14f83af07da182c4294011804a005c26880370a66033c022834d054a00e406987190022214a01fc037002e00940158a9f01e1001601b80fb00ae035c2af8545154e03ac0c585fd01260014051803f066e012201fc03700ae035c276804d004a11ec00b84d10a66123c41487a1020e39a407080e501ce0324066813f009203542578e5b19b500e6012802101a200dc23d801709a214cc2f78045069a0a94247882915e61e8444f8d3300021ca45c28173021a039404f40218196210c010803589e60372010c93701a614d400b802508f600d401080f0806b005c49b80d30bd60094268855f1eae03b40e184ed01160ae464f803916e200c421d80fb0966188414d8cf90dea1c2c2d585a701c61404374402b806a00ac0684035804a005c26a8093019e1c740cc80370a5e15d42ce886f10da20a460a88b7006a037423d803d01a6421404e403d8bd6121c42785bf10a500d600b8025019e013c2748477006a345424f80ed0bba359c4294035806e24ac0698017004a033c2a1854b01ae03d401a80f110a600ac02d80d100c203ea01ac54301ae152c07a802d819e214c01b8017004a085401680d0805f037c01780d7006a037401b854309ca11dc7d485ff0bf603ec01180d2806b037c00480cf013200d401dc5e110a500d601b802f01ae157c23d80810c4e14cc020800901a2016414a80bb0ef2123c67c882315e61bd44188789113e04642c18c8f0142328400081890c0e051c07580710a02183479a80e2805f0024068819700b20a5401b80250c4e02042ba802f01ba11dc04a8bd7185e132c4fa8c8f08f203ec018887f00b900be0208aae804302e40128627006e00b406b8f57126e13cc07680d301ba33442ef853509a211ec4529003168602240a88021091d00b601b80250b26135401980d30e2e177c00e809115e622dc452802d17ae0374031847b19d203ea015c0b90066034c01580db0b3213542c982090572022c79b890701ea000429d8035009200740178037116e21bc60a82f0806b022c15c8209120e000401980d31e6e03d429d802b01b602e438b8593067e19fc04b8d8a8067024c065884301be24ac06e805701f6166423d80350056036c26a80bb0f02033c429803310522bcc437889f011a03c410482b901163cdc48380f50002413408c8181010900ce01580db0bde11ec01a84d51a5633a4018807500f603d4078837b200a02a2015c02b008e03ea015c639002e002a014c5ef0086009401b847b054e0164015802901ae00340539051006a1c4438280d301a22794071800110520f3407e80f4805700dc05c85ef004a11ec31180010056034c0118531006603d44f280d110520f9c45d8117009100ae0158173004a188c00084c50992189c01b80b90bde010c23d82a700b2031c3dd80bb0ef200ec4f2882315e62d0c3c487cd014200f40ed81df00e203540c4910b01e900f662e821703f20c441878b58807700dc294852b0a66035c07a806700de03fc0c180d0805700942648627017217bc021803708f60a9c02c80c70f762c2c052846f0b861e245798b0313ca087410b852b0a6614c40fc80d701ea034c197855f00760352014c037017217bc021802508f60a9c02c80c70f7600ac32580290b7616f4585884b01022d0c3e6821d042e07e419d833d066a03d406980d10a8e01ba015c0370abe02e42f78043004a11ec15380590c72031c3dd88a5113e2d0c581811b13ca11bc2e185290a2614cc298821d042e132c07a80d3010201bc01d81f901a20cb406a40298bde010c1538059006e192c32789df0b7616f430486f501da212c0718b430f9a087422180d119e2249c069867706920352011c0b90012034429a8353007e024c00680d70046036c2f682a700b2009400886f50e16038c015821d00521f343e785bb0b7234f46238feb0d3e0374292906b1dc100ae0ed81df01da0ac406a4029804a024c00680d70046036c02c82a7007e0d4c29a80110dea17b410e87cd0f9e30bc453864b0982132471080a501ba05cc77040118bda00a4008400d8176009487a8575001a065c01f83530172005406d82a70e2e3e74549400d81ea14b40128575017643d443080b9002a179c06d82a70e2e00ac26085210c9e229444f8bd7116e0034549402b8172005406d87170bce14b40128575017643d42c98cd501e200ac06e80a713ca0344579801c8057082405c801501b61c5c15385e70a5a0094029847f00d20534437886d17ae2de460a88b700da2b64068834f1729002e06f802301ae02ec87a803701720054069827b01ba029c0aa80d100160002011c0df006e02ec012855f0046034400480f50a8e102c06e9121008e03ec1518043017200ac00a878901a600f40b98c270201011e00380b88047037c01b80b9002a1174069401781b6011c06b8b7701ba)) (q (ReplayFast.packedGroup 5 0x4406b800701a2003c06983790bfa011c06d820d000a000c06f8037002603d4028854d193a403c0788105079a037470580010df6038a009c00301be00dc00880d7000e034400780d306f217f402380db00b20834002802f0a5e065c0788c9d0062015406e847b091e20a4437904d00ca0002008c00701a2003c06983790bfa000c06f804701b601641068005006e3c4c2a2867b0bae173c03780f5026e0094017860301e20374159814108f60aba007c0070006026400180df006e011c06d800f0e2e035c38580e30ac21bfc00086f5000e034402c820d000a0b9406e847b0a62004c0a3858300fe004407a805106ee07047c8811f17d6048407580e10092143c0bb8681124e2d640768785117d004e00180df006e011c06d800f0e2e035c17280dd0e16038c37f80010dea001c0688059041a00142808547124e03d4017801101e204ec096808f056607ec13a90b308d5004623d804113c605f415780e510521a543d0809e801f001c068804701b6000c01b80b9001e037449c82e500aa17fc07a801d005e22dc0788c1305662d44024400f8172009400380d1008e036c10680050006037c01b847b0a62003c07a805106ee02a42c18cd501e232742e48be500921a040748b4b108e0ccc00e910501a9003e00180df006e14c405c802508f6080c00380d1008e036c02c820d000a00bc4f180f110522bcc15988bb113e304c1788049000218d4483801b199d001e02380db001e034c38c8006801f033c429800301be011c06d8059004d001e00180df001203d402380db055201641068005006e001c05c80251272037423d8531015d001e00180df001203d402380db00b202d41a2833901ae035402480a721fa0372002c0fb019e001406988530bbe001c06d400581f6033c429800701b6248c01d80dc8007000c06e800511b603d2001c00501ea012c00b80250176218406784d1007600dc00880d30a62000c06b87170aea003c0688083003205cc0c9818710de22ec0778595198215741958f1f10a5003e00880d3002e000c06b8717006e14c4067803b000a03d40128f3723e60444078804901f6004c6148b4c8007001407a804b002e13b422f81bf01a2003c00182810526031404580f0801f001407a85470022003a001c00501ea38a437a845f01a206fc2af84ed0a8e00440698037019e005c01d804b004a000c40f80d5068a00840248beb01e603ec5d4850d0056181c25a807701da182c05c402b868a14c423d84d116ce095c4528669168602dc243402188f6392c34088bb010e305405b85bb15b10046067801700760094268800501ea012c2a6801101ae13b422f81bf0606) (q (ReplayFast.packedGroup 2 0xc06f80370002034c00280db002a214a002c00101a6001407d800301be00dc0038023001a03d406b854b02b9000600180df001617ec2a4827b01b611dc48580d71baa11fc07a8221005e002400f80f101a2055c15680008017001407d8003000e002c06d400781ba001407d80030052037a002c0bb0ed6) (ReplayFast.packedGroup 0 0x19e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok59396 : (runProg 6 (evenMask 217) (s59396,get4 s59396 0) p59396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3994 := (m.outerC [1, 7, 49] (by decide))
  have Z4011 := (m.outerC [1, 11, 38] (by decide))
  have Z4015 := (m.outerC [1, 11, 49] (by decide))
  have Z4031 := (m.outerC [1, 13, 38] (by decide))
  have Z4035 := (m.outerC [1, 13, 49] (by decide))
  have Z4050 := (m.outerC [1, 14, 38] (by decide))
  have Z4054 := (m.outerC [1, 14, 49] (by decide))
  have Z4068 := (m.outerC [1, 19, 38] (by decide))
  have Z4072 := (m.outerC [1, 19, 49] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4089 := (m.outerC [1, 21, 49] (by decide))
  have Z4105 := (m.outerC [1, 22, 49] (by decide))
  have Z4116 := (m.outerC [1, 25, 38] (by decide))
  have Z4120 := (m.outerC [1, 25, 49] (by decide))
  have Z4130 := (m.outerC [1, 26, 38] (by decide))
  have Z4134 := (m.outerC [1, 26, 49] (by decide))
  have Z4143 := (m.outerC [1, 28, 38] (by decide))
  have Z4147 := (m.outerC [1, 28, 49] (by decide))
  have Z4155 := (m.outerC [1, 31, 38] (by decide))
  have Z4159 := (m.outerC [1, 31, 49] (by decide))
  have Z4166 := (m.outerC [1, 35, 38] (by decide))
  have Z4170 := (m.outerC [1, 35, 49] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4189 := (m.outerC [1, 38, 49] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4192 := (m.outerC [1, 38, 59] (by decide))
  have Z4193 := (m.outerC [1, 38, 61] (by decide))
  have Z4194 := (m.outerC [1, 38, 62] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4210 := (m.outerC [1, 47, 49] (by decide))
  have Z4217 := (m.outerC [1, 49, 55] (by decide))
  have Z4218 := (m.outerC [1, 49, 59] (by decide))
  have Z4219 := (m.outerC [1, 49, 61] (by decide))
  have Z4220 := (m.outerC [1, 49, 62] (by decide))
  have Z4673 := (m.outerC [7, 38, 49] (by decide))
  have Z4934 := (m.outerC [13, 14, 38] (by decide))
  have Z5073 := (m.outerC [13, 38, 49] (by decide))
  have Z5188 := (m.outerC [14, 26, 47] (by decide))
  have Z5219 := (m.outerC [14, 31, 62] (by decide))
  have Z5244 := (m.outerC [14, 38, 49] (by decide))
  have Z5374 := (m.outerC [19, 35, 38] (by decide))
  have Z5397 := (m.outerC [19, 38, 49] (by decide))
  have Z5445 := (m.outerC [21, 22, 38] (by decide))
  have Z5533 := (m.outerC [21, 38, 49] (by decide))
  have Z5653 := (m.outerC [22, 38, 49] (by decide))
  have Z5758 := (m.outerC [25, 38, 49] (by decide))
  have Z5817 := (m.outerC [26, 31, 42] (by decide))
  have Z5849 := (m.outerC [26, 38, 49] (by decide))
  have Z6048 := (m.outerC [35, 38, 49] (by decide))
  have Z6150 := (m.outerC [38, 47, 49] (by decide))
  have Z6157 := (m.outerC [38, 49, 55] (by decide))
  have Z6158 := (m.outerC [38, 49, 59] (by decide))
  have Z6159 := (m.outerC [38, 49, 61] (by decide))
  have Z6160 := (m.outerC [38, 49, 62] (by decide))
  have Z6256 := (m.outerC [1, 7] (by decide))
  have Z6257 := (m.outerC [1, 11] (by decide))
  have Z6258 := (m.outerC [1, 13] (by decide))
  have Z6259 := (m.outerC [1, 14] (by decide))
  have Z6260 := (m.outerC [1, 19] (by decide))
  have Z6261 := (m.outerC [1, 21] (by decide))
  have Z6262 := (m.outerC [1, 22] (by decide))
  have Z6263 := (m.outerC [1, 25] (by decide))
  have Z6264 := (m.outerC [1, 26] (by decide))
  have Z6265 := (m.outerC [1, 28] (by decide))
  have Z6266 := (m.outerC [1, 31] (by decide))
  have Z6267 := (m.outerC [1, 35] (by decide))
  have Z6269 := (m.outerC [1, 38] (by decide))
  have Z6272 := (m.outerC [1, 47] (by decide))
  have Z6273 := (m.outerC [1, 49] (by decide))
  have Z6275 := (m.outerC [1, 55] (by decide))
  have Z6276 := (m.outerC [1, 59] (by decide))
  have Z6277 := (m.outerC [1, 61] (by decide))
  have Z6278 := (m.outerC [1, 62] (by decide))
  have Z6302 := (m.outerC [7, 11] (by decide))
  have Z6303 := (m.outerC [7, 13] (by decide))
  have Z6304 := (m.outerC [7, 14] (by decide))
  have Z6305 := (m.outerC [7, 19] (by decide))
  have Z6306 := (m.outerC [7, 21] (by decide))
  have Z6307 := (m.outerC [7, 22] (by decide))
  have Z6308 := (m.outerC [7, 25] (by decide))
  have Z6309 := (m.outerC [7, 26] (by decide))
  have Z6310 := (m.outerC [7, 28] (by decide))
  have Z6311 := (m.outerC [7, 31] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6314 := (m.outerC [7, 38] (by decide))
  have Z6316 := (m.outerC [7, 42] (by decide))
  have Z6317 := (m.outerC [7, 47] (by decide))
  have Z6318 := (m.outerC [7, 49] (by decide))
  have Z6320 := (m.outerC [7, 55] (by decide))
  have Z6321 := (m.outerC [7, 59] (by decide))
  have Z6322 := (m.outerC [7, 61] (by decide))
  have Z6323 := (m.outerC [7, 62] (by decide))
  have Z6324 := (m.outerC [11, 13] (by decide))
  have Z6325 := (m.outerC [11, 14] (by decide))
  have Z6326 := (m.outerC [11, 19] (by decide))
  have Z6327 := (m.outerC [11, 21] (by decide))
  have Z6328 := (m.outerC [11, 22] (by decide))
  have Z6329 := (m.outerC [11, 25] (by decide))
  have Z6330 := (m.outerC [11, 26] (by decide))
  have Z6331 := (m.outerC [11, 28] (by decide))
  have Z6332 := (m.outerC [11, 31] (by decide))
  have Z6333 := (m.outerC [11, 35] (by decide))
  have Z6335 := (m.outerC [11, 38] (by decide))
  have Z6337 := (m.outerC [11, 42] (by decide))
  have Z6338 := (m.outerC [11, 47] (by decide))
  have Z6339 := (m.outerC [11, 49] (by decide))
  have Z6341 := (m.outerC [11, 55] (by decide))
  have Z6342 := (m.outerC [11, 59] (by decide))
  have Z6343 := (m.outerC [11, 61] (by decide))
  have Z6344 := (m.outerC [11, 62] (by decide))
  have Z6345 := (m.outerC [13, 14] (by decide))
  have Z6346 := (m.outerC [13, 19] (by decide))
  have Z6347 := (m.outerC [13, 21] (by decide))
  have Z6348 := (m.outerC [13, 22] (by decide))
  have Z6349 := (m.outerC [13, 25] (by decide))
  have Z6350 := (m.outerC [13, 26] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6357 := (m.outerC [13, 42] (by decide))
  have Z6358 := (m.outerC [13, 47] (by decide))
  have Z6359 := (m.outerC [13, 49] (by decide))
  have Z6361 := (m.outerC [13, 55] (by decide))
  have Z6362 := (m.outerC [13, 59] (by decide))
  have Z6363 := (m.outerC [13, 61] (by decide))
  have Z6364 := (m.outerC [13, 62] (by decide))
  have Z6365 := (m.outerC [14, 19] (by decide))
  have Z6366 := (m.outerC [14, 21] (by decide))
  have Z6367 := (m.outerC [14, 22] (by decide))
  have Z6368 := (m.outerC [14, 25] (by decide))
  have Z6369 := (m.outerC [14, 26] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6374 := (m.outerC [14, 38] (by decide))
  have Z6376 := (m.outerC [14, 42] (by decide))
  have Z6377 := (m.outerC [14, 47] (by decide))
  have Z6378 := (m.outerC [14, 49] (by decide))
  have Z6380 := (m.outerC [14, 55] (by decide))
  have Z6381 := (m.outerC [14, 59] (by decide))
  have Z6382 := (m.outerC [14, 61] (by decide))
  have Z6383 := (m.outerC [14, 62] (by decide))
  have Z6384 := (m.outerC [19, 21] (by decide))
  have Z6385 := (m.outerC [19, 22] (by decide))
  have Z6386 := (m.outerC [19, 25] (by decide))
  have Z6387 := (m.outerC [19, 26] (by decide))
  have Z6388 := (m.outerC [19, 28] (by decide))
  have Z6389 := (m.outerC [19, 31] (by decide))
  have Z6390 := (m.outerC [19, 35] (by decide))
  have Z6392 := (m.outerC [19, 38] (by decide))
  have Z6394 := (m.outerC [19, 42] (by decide))
  have Z6395 := (m.outerC [19, 47] (by decide))
  have Z6396 := (m.outerC [19, 49] (by decide))
  have Z6398 := (m.outerC [19, 55] (by decide))
  have Z6399 := (m.outerC [19, 59] (by decide))
  have Z6400 := (m.outerC [19, 61] (by decide))
  have Z6401 := (m.outerC [19, 62] (by decide))
  have Z6402 := (m.outerC [21, 22] (by decide))
  have Z6403 := (m.outerC [21, 25] (by decide))
  have Z6404 := (m.outerC [21, 26] (by decide))
  have Z6406 := (m.outerC [21, 31] (by decide))
  have Z6407 := (m.outerC [21, 35] (by decide))
  have Z6409 := (m.outerC [21, 38] (by decide))
  have Z6411 := (m.outerC [21, 42] (by decide))
  have Z6412 := (m.outerC [21, 47] (by decide))
  have Z6413 := (m.outerC [21, 49] (by decide))
  have Z6415 := (m.outerC [21, 55] (by decide))
  have Z6416 := (m.outerC [21, 59] (by decide))
  have Z6417 := (m.outerC [21, 61] (by decide))
  have Z6418 := (m.outerC [21, 62] (by decide))
  have Z6419 := (m.outerC [22, 25] (by decide))
  have Z6420 := (m.outerC [22, 26] (by decide))
  have Z6422 := (m.outerC [22, 31] (by decide))
  have Z6423 := (m.outerC [22, 35] (by decide))
  have Z6425 := (m.outerC [22, 38] (by decide))
  have Z6427 := (m.outerC [22, 42] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6429 := (m.outerC [22, 49] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6433 := (m.outerC [22, 61] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6437 := (m.outerC [25, 31] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6440 := (m.outerC [25, 38] (by decide))
  have Z6442 := (m.outerC [25, 42] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6444 := (m.outerC [25, 49] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6456 := (m.outerC [26, 42] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6458 := (m.outerC [26, 49] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6469 := (m.outerC [28, 42] (by decide))
  have Z6471 := (m.outerC [28, 49] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6483 := (m.outerC [31, 49] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6494 := (m.outerC [35, 49] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6511 := (m.outerC [38, 42] (by decide))
  have Z6512 := (m.outerC [38, 47] (by decide))
  have Z6513 := (m.outerC [38, 49] (by decide))
  have Z6515 := (m.outerC [38, 55] (by decide))
  have Z6516 := (m.outerC [38, 59] (by decide))
  have Z6517 := (m.outerC [38, 61] (by decide))
  have Z6518 := (m.outerC [38, 62] (by decide))
  have Z6527 := (m.outerC [42, 47] (by decide))
  have Z6528 := (m.outerC [42, 49] (by decide))
  have Z6530 := (m.outerC [42, 55] (by decide))
  have Z6531 := (m.outerC [42, 59] (by decide))
  have Z6532 := (m.outerC [42, 61] (by decide))
  have Z6533 := (m.outerC [42, 62] (by decide))
  have Z6534 := (m.outerC [47, 49] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6537 := (m.outerC [47, 59] (by decide))
  have Z6538 := (m.outerC [47, 61] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6541 := (m.outerC [49, 55] (by decide))
  have Z6542 := (m.outerC [49, 59] (by decide))
  have Z6543 := (m.outerC [49, 61] (by decide))
  have Z6544 := (m.outerC [49, 62] (by decide))
  have Z6549 := (m.outerC [55, 59] (by decide))
  have Z6550 := (m.outerC [55, 61] (by decide))
  have Z6551 := (m.outerC [55, 62] (by decide))
  have Z6552 := (m.outerC [59, 61] (by decide))
  have Z6553 := (m.outerC [59, 62] (by decide))
  have Z6554 := (m.outerC [61, 62] (by decide))
  intro h3 h5 h9 h45 h53 h57 h67 h69 h73 h81 h103 h106 h109 h114 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u107 := (R u106 (R u105 Z2101 105) 106)
  have u42 := (R u106 Z2117 106)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u102 := (R (R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1924 102)
  have u115 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117) u121 121)
  have u51 := (R u115 Z2575 115)
  have good : Claims4 f s59396 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u115 Z971 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6394 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u115 Z971 115),(R u115 Z971 115)⟩,Z1586,Z2672⟩,⟨⟨Z310,Z3774,Z310,Z310⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1837,Z3009⟩,⟨⟨Z587,(R (R (R Z4187 u66 66) u103 103) u107 107),Z587,Z587⟩,Z1356,(R u106 (R u105 Z2146 105) 106),Z3270⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1461,Z2399,Z3385⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3647,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1035,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1035,Z1035⟩,Z1611,Z2787⟩,⟨⟨Z376,Z3829,Z376,Z376⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1217,Z1217⟩,(R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u38 38) u45 45) u53 53),Z3077⟩,⟨⟨Z617,Z5188,Z617,Z617⟩,Z1407,(R u41 Z2184 41),Z3292⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1523,Z2482,Z3436⟩⟩,⟨⟨⟨Z159,Z3686,Z159,Z159⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1641,Z2851⟩,⟨⟨Z402,Z3866,Z402,Z402⟩,⟨Z1239,(R (R (R (R (R (R (R (R (R (R (R (R Z6543 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1239,Z1239⟩,(R u37 Z1989 37),Z3158⟩,⟨⟨Z688,(R (R Z6160 u103 103) u114 114),Z688,Z688⟩,Z1424,(R Z2246 u42 42),Z3308⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1548,(R u49 Z2531 49),Z3505⟩⟩,⟨⟨⟨Z258,Z3745,Z258,Z258⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R (R Z6458 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1148,Z1148⟩,Z1670,Z2892⟩,⟨⟨Z512,(R (R Z4054 u66 66) u114 114),Z512,Z512⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2050,Z3235⟩,⟨⟨Z750,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z750,Z750⟩,Z1445,(R u106 Z2367 106),Z3333⟩,⟨⟨Z899,(R (R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z899,Z899⟩,Z1565,Z2640,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u115 (R u67 Z981 67) 115),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z981 67) 115),(R u115 (R u67 Z981 67) 115)⟩,Z1592,Z2745⟩,⟨⟨(R u67 Z331 67),Z3783,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1205,Z1205⟩,Z1859,(R u115 Z3030 115)⟩,⟨⟨Z591,(R (R Z4192 u66 66) u103 103),Z591,Z591⟩,Z1360,(R u106 (R u105 Z2150 105) 106),Z3274⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1476,Z2418,Z3394⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3656,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1616,Z2807⟩,⟨⟨Z383,Z3842,Z383,Z383⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6528 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u114 114) u117 117) u121 121),Z1221,Z1221⟩,(R u102 (R u101 Z1954 101) 102),Z3099⟩,⟨⟨Z647,(R (R Z5397 u103 103) u114 114),Z647,Z647⟩,Z1412,Z2223,Z3296⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (R Z6339 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z810,Z810⟩,Z1530,Z2486,Z3452⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3699,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R (R Z6442 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1120,Z1120⟩,Z1648,Z2862⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1243,Z1243⟩,(R u37 Z1993 37),Z3173⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1428,(R u106 Z2263 106),Z3314⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R (R Z6359 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z827,Z827⟩,Z1552,(R u115 (R u113 Z2603 113) 115),Z3510⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3758,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1674,Z2961⟩,⟨⟨Z531,(R (R Z4089 u66 66) u114 114),Z531,Z531⟩,Z1326,(R u102 Z2069 102),Z3251⟩,⟨⟨Z766,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z766,Z766⟩,Z1449,Z2371,Z3337⟩,⟨⟨Z903,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z903,Z903⟩,Z1574,Z2644,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1007,Z1007⟩,Z1603,(R (R Z2755 u38 38) u53 53)⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3813,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,Z1863,(R (R Z3048 u107 107) u121 121)⟩,⟨⟨Z608,(R (R Z4210 u66 66) u114 114),Z608,Z608⟩,Z1369,(R u106 Z2169 106),Z3278⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1503,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3412⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1622,(R u115 Z2820 115)⟩,⟨⟨Z390,Z3854,Z390,Z390⟩,⟨Z1231,(R (R (R (R (R (R (R (R (R (R (R (R Z6533 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1231,Z1231⟩,(R u102 (R u101 Z1958 101) 102),Z3103⟩,⟨⟨Z671,(R (R Z5758 u103 103) u114 114),Z671,Z671⟩,Z1416,Z2231,Z3300⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1534,(R u49 Z2523 49),Z3463⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3716,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1654,Z2866⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,Z1247,Z2036,Z3205⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1432,Z2269,Z3321⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1557,(R u115 (R u113 Z2613 113) 115),Z3527⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3762,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1182,(R (R (R (R (R (R (R (R (R (R (R (R Z6471 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1182,Z1182⟩,Z1747,(R u106 Z2984 106)⟩,⟨⟨Z544,(R (R Z4130 u66 66) u103 103),Z544,Z544⟩,Z1333,Z2073,Z3262⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1453,(R u102 Z2375 102),Z3351⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z1578,Z2648,Z3566⟩⟩⟩,⟨⟨⟨⟨Z61,Z3635,Z61,Z61⟩,⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1013,Z1013⟩,Z1607,(R u102 Z2774 102)⟩,⟨⟨Z368,Z3823,Z368,Z368⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6511 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u107 107) u109 109) u117 117) u121 121),Z1213,Z1213⟩,Z1886,Z3073⟩,⟨⟨Z613,(R (R Z4220 u66 66) u114 114),Z613,Z613⟩,Z1384,(R u41 Z2174 41),Z3282⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1519,Z2458,Z3427⟩⟩,⟨⟨⟨Z155,Z3670,Z155,Z155⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1631,Z2840⟩,⟨⟨Z398,Z3861,Z398,Z398⟩,⟨Z1235,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1235,Z1235⟩,(R u37 Z1979 37),Z3135⟩,⟨⟨Z684,(R (R Z6150 u103 103) u114 114),Z684,Z684⟩,Z1420,Z2241,Z3304⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1538,(R u49 Z2527 49),Z3498⟩⟩,⟨⟨⟨Z185,Z3724,Z185,Z185⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1662,Z2888⟩,⟨⟨(R u106 Z498 106),(R (R Z4015 u66 66) u114 114),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1255,Z2040,Z3210⟩,⟨⟨Z746,(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z746,Z746⟩,Z1441,(R (R (R Z2350 u38 38) u42 42) u45 45),Z3328⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,Z1561,(R u115 (R u113 Z2617 113) 115),Z3533⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3767,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1784,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z565,(R (R Z4155 u66 66) u103 103),Z565,Z565⟩,Z1348,(R Z2081 u103 103),Z3266⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1457,Z2389,Z3375⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1582,(R u115 Z2661 115),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3581,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u115 (R u67 Z972 67) 115),(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z972 67) 115),(R u115 (R u67 Z972 67) 115)⟩,Z1589,Z2674⟩,⟨⟨Z320,Z3776,Z320,Z320⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,Z1848,Z3018⟩,⟨⟨Z588,(R (R Z4188 u66 66) u103 103),Z588,Z588⟩,Z1357,(R u106 (R u105 Z2147 105) 106),Z3271⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1463,Z2400,Z3390⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3652,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1612,Z2795⟩,⟨⟨Z377,Z3830,Z377,Z377⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1218,Z1218⟩,(R u102 (R u101 Z1951 101) 102),Z3078⟩,⟨⟨Z618,Z5219,Z618,Z618⟩,Z1408,(R u41 Z2185 41),Z3293⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1525,Z2483,Z3437⟩⟩,⟨⟨⟨Z160,Z3688,Z160,Z160⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1644,Z2855⟩,⟨⟨Z403,Z3868,Z403,Z403⟩,⟨Z1240,(R (R (R (R (R (R (R (R (R (R (R (R Z6544 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1240,Z1240⟩,(R u37 Z1990 37),Z3169⟩,⟨⟨Z689,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z689,Z689⟩,Z1425,(R u106 Z2260 106),Z3309⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1549,(R u49 Z2532 49),Z3506⟩⟩,⟨⟨⟨Z259,Z3746,Z259,Z259⟩,⟨Z1164,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1164,Z1164⟩,Z1671,Z2946⟩,⟨⟨Z518,(R (R Z4068 u66 66) u103 103),Z518,Z518⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z2054 u38 38),Z3236⟩,⟨⟨Z756,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z756,Z756⟩,Z1446,(R u106 Z2368 106),Z3334⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R (R Z6376 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1568,Z2641,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u115 (R u67 Z982 67) 115),(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z982 67) 115),(R u115 (R u67 Z982 67) 115)⟩,Z1599,Z2747⟩,⟨⟨(R u67 Z332 67),Z3793,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1206,Z1206⟩,Z1860,Z3032⟩,⟨⟨Z602,(R (R Z4193 u66 66) u103 103),Z602,Z602⟩,Z1363,(R u106 (R u105 Z2151 105) 106),Z3275⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1487,(R (R (R Z2429 u103 103) u107 107) u109 109),Z3395⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3658,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1617,(R (R Z2809 u51 51) u53 53)⟩,⟨⟨Z387,Z3845,Z387,Z387⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1228,Z1228⟩,(R u102 (R u101 Z1955 101) 102),Z3100⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R Z5445 u103 103),(R (R (R Z666 u69 69) u73 73) u109 109),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,Z1413,Z2228,Z3297⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1531,Z2487,Z3454⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3701,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1649,Z2863⟩,⟨⟨Z470,Z3881,Z470,Z470⟩,⟨Z1244,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1244,Z1244⟩,Z2002,Z3175⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1429,(R u106 Z2264 106),Z3315⟩,⟨⟨Z828,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z828,Z828⟩,Z1553,(R u115 (R u113 Z2604 113) 115),Z3512⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z3759,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1675,Z2964⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z4105 u66 66) u114 114),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1328,(R u102 Z2070 102),Z3253⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1450,(R u106 (R u102 Z2372 102) 106),Z3338⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1575,Z2645,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1604,(R (R Z2757 u38 38) u53 53)⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1210,Z1210⟩,Z1879,Z3052⟩,⟨⟨Z610,(R (R Z4217 u66 66) u114 114),Z610,Z610⟩,Z1381,(R u41 Z2171 41),Z3279⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1504,Z2435,Z3415⟩⟩,⟨⟨⟨Z152,Z3665,Z152,Z152⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6427 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1625,Z2822⟩,⟨⟨Z391,Z3858,Z391,Z391⟩,⟨Z1232,(R (R (R (R (R (R (R (R (R (R (R (R Z6534 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1232,Z1232⟩,(R u102 (R u101 Z1960 101) 102),Z3104⟩,⟨⟨Z677,(R Z5817 u107 107),Z677,Z677⟩,Z1417,Z2232,Z3301⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1535,(R u49 Z2524 49),Z3464⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3719,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1133,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1133,Z1133⟩,Z1657,Z2881⟩,⟨⟨(R (R Z482 u9 9) u42 42),Z3886,(R (R Z482 u9 9) u42 42),(R (R Z482 u9 9) u42 42)⟩,Z1248,Z2037,Z3207⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1433,(R Z2274 u107 107),Z3323⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1558,(R u115 (R u113 Z2614 113) 115),Z3528⟩⟩,⟨⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z1183,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1183,Z1183⟩,(R (R (R Z1752 u33 33) u38 38) u42 42),Z2985⟩,⟨⟨(R u67 Z546 67),(R (R Z4134 u66 66) u114 114),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1338,Z2074,Z3263⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1454,Z2382,Z3353⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1579,(R Z2650 u51 51),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3637,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R (R Z6411 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1608,(R u102 Z2776 102)⟩,⟨⟨Z373,Z3826,Z373,Z373⟩,⟨Z1214,(R (R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1214,Z1214⟩,Z1887,Z3074⟩,⟨⟨Z614,(R (R Z4673 u103 103) u114 114),Z614,Z614⟩,Z1385,(R u41 Z2181 41),Z3283⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1520,Z2459,Z3432⟩⟩,⟨⟨⟨Z156,Z3680,Z156,Z156⟩,⟨Z1109,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1109,Z1109⟩,Z1634,Z2842⟩,⟨⟨Z399,Z3862,Z399,Z399⟩,⟨Z1236,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1236,Z1236⟩,(R u37 Z1980 37),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨⟨Z685,(R (R Z6157 u103 103) u114 114),Z685,Z685⟩,Z1421,Z2242,Z3305⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1539,(R u49 Z2528 49),Z3500⟩⟩,⟨⟨⟨Z186,Z3725,Z186,Z186⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1664,Z2889⟩,⟨⟨(R u106 Z501 106),(R (R Z4031 u66 66) u103 103),(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1280 u9 9) u57 57),Z2047,Z3211⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1442,(R (R (R Z2351 u38 38) u42 42) u45 45),Z3330⟩,⟨⟨Z896,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z896,Z896⟩,Z1562,(R u115 Z2626 115),Z3534⟩⟩,⟨⟨⟨Z300,Z3769,Z300,Z300⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1198,Z1198⟩,Z1789,Z2999⟩,⟨⟨Z582,(R (R Z4159 u66 66) u114 114),Z582,Z582⟩,Z1353,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u42 42) u45 45) u57 57),Z3267⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1458,Z2390,Z3376⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1583,(R u115 Z2662 115),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6396 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1590,(R Z2680 u114 114)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3780,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1203,Z1203⟩,Z1854,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z589,(R (R (R Z4189 u66 66) u103 103) u114 114),Z589,Z589⟩,Z1358,(R u106 (R u105 Z2148 105) 106),Z3272⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (R Z6318 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z786,Z786⟩,Z1464,Z2401,Z3392⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3653,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1613,Z2796⟩,⟨⟨Z378,Z3831,Z378,Z378⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1219,Z1219⟩,(R u102 (R u101 Z1952 101) 102),Z3085⟩,⟨⟨Z621,(R (R Z5244 u103 103) u114 114),Z621,Z621⟩,Z1410,(R u41 Z2186 41),Z3294⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R (R Z6337 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1526,Z2484,Z3439⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1118,Z1118⟩,Z1646,Z2856⟩,⟨⟨Z404,Z3874,Z404,Z404⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1241,Z1241⟩,(R u37 Z1991 37),Z3170⟩,⟨⟨Z691,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z691,Z691⟩,Z1426,(R u106 Z2261 106),Z3310⟩,⟨⟨Z825,(R (R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z825,Z825⟩,Z1550,Z2548,Z3508⟩⟩,⟨⟨⟨Z261,Z3747,Z261,Z261⟩,⟨Z1166,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1166,Z1166⟩,Z1672,Z2957⟩,⟨⟨Z519,(R (R Z4072 u66 66) u114 114),Z519,Z519⟩,Z1307,(R u102 Z2067 102),Z3243⟩,⟨⟨Z758,(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z758,Z758⟩,Z1447,(R u102 Z2369 102),Z3335⟩,⟨⟨Z901,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z901,Z901⟩,Z1572,Z2642,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1600,Z2749⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,Z1861,(R u115 Z3034 115)⟩,⟨⟨Z603,(R (R Z4194 u66 66) u103 103),Z603,Z603⟩,Z1366,(R u106 (R u105 Z2152 105) 106),Z3276⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1488,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3397⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3660,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1618,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨Z388,Z3850,Z388,Z388⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R (R Z6531 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1229,Z1229⟩,(R u102 (R u101 Z1956 101) 102),Z3101⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R Z5533 u103 103) u114 114),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1414,Z2229,Z3298⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1532,(R u49 Z2494 49),Z3455⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3703,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1126,(R (R (R (R (R (R (R (R (R (R (R (R Z6444 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1126,Z1126⟩,Z1650,Z2864⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,⟨Z1245,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1245,Z1245⟩,Z2030,Z3181⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1430,(R u106 Z2265 106),Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1555,(R u115 (R u113 Z2605 113) 115),Z3514⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z3760,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1173,Z1173⟩,Z1677,(R (R Z2967 u42 42) u57 57)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z4116 u66 66) u103 103),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1329,(R u102 Z2071 102),Z3258⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1451,(R u106 (R u102 Z2373 102) 106),Z3339⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1576,Z2646,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1011,Z1011⟩,Z1605,(R (R Z2758 u38 38) u53 53)⟩,⟨⟨Z354,Z3820,Z354,Z354⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1211,Z1211⟩,Z1884,Z3059⟩,⟨⟨Z611,(R (R Z4218 u66 66) u114 114),Z611,Z611⟩,Z1382,(R u41 Z2172 41),Z3280⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1509,Z2456,Z3417⟩⟩,⟨⟨⟨Z153,Z3666,Z153,Z153⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1626,(R u115 Z2831 115)⟩,⟨⟨Z393,Z3859,Z393,Z393⟩,⟨Z1233,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1233,Z1233⟩,(R u102 Z1976 102),Z3105⟩,⟨⟨Z679,(R (R Z5849 u103 103) u114 114),Z679,Z679⟩,Z1418,Z2233,Z3302⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1536,(R u49 Z2525 49),Z3465⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3721,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1134,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1134,Z1134⟩,Z1659,Z2884⟩,⟨⟨(R (R Z484 u9 9) u42 42),(R (R Z3994 u66 66) u114 114),(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,Z1252,Z2038,Z3208⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (R Z6265 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1434,Z2329,Z3325⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1559,(R u115 (R u113 Z2615 113) 115),Z3530⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3764,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1195,Z1195⟩,(R (R (R Z1756 u33 33) u38 38) u42 42),(R u106 Z2988 106)⟩,⟨⟨(R u67 Z555 67),(R (R Z4143 u66 66) u103 103),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1341,Z2075,Z3264⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1455,Z2387,Z3372⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1580,(R u115 Z2659 115),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3639,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1609,(R u102 Z2780 102)⟩,⟨⟨Z374,Z3827,Z374,Z374⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6513 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u114 114) u117 117) u121 121),Z1215,Z1215⟩,Z1888,Z3075⟩,⟨⟨Z615,(R Z4934 u103 103),Z615,Z615⟩,Z1386,(R u41 Z2182 41),Z3284⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1521,Z2460,Z3433⟩⟩,⟨⟨⟨Z157,Z3683,Z157,Z157⟩,⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1111,Z1111⟩,Z1637,Z2844⟩,⟨⟨Z400,Z3863,Z400,Z400⟩,⟨Z1237,(R (R (R (R (R (R (R (R (R (R (R (R Z6541 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1237,Z1237⟩,(R u37 Z1981 37),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z686,(R (R Z6158 u103 103) u114 114),Z686,Z686⟩,Z1422,Z2243,Z3306⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1546,(R u49 Z2529 49),Z3501⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3742,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1668,Z2890⟩,⟨⟨(R u106 Z504 106),(R (R Z4035 u66 66) u114 114),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1281,Z2048,Z3224⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,Z1443,(R (R (R Z2354 u38 38) u42 42) u45 45),Z3331⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,Z1563,Z2628,Z3536⟩⟩,⟨⟨⟨Z308,Z3771,Z308,Z308⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,(R (R (R Z1810 u3 3) u33 33) u51 51),Z3005⟩,⟨⟨Z584,(R (R Z4166 u66 66) u103 103),Z584,Z584⟩,Z1354,(R u106 (R u105 Z2144 105) 106),Z3268⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1459,Z2391,Z3378⟩,⟨⟨(R u115 Z969 115),(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z969 115),(R u115 Z969 115)⟩,Z1584,(R u115 Z2663 115),Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u115 Z980 115),(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z980 115),(R u115 Z980 115)⟩,Z1591,Z2734⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3782,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1204,Z1204⟩,Z1858,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z590,(R (R Z4191 u66 66) u103 103),Z590,Z590⟩,Z1359,(R u106 (R u105 Z2149 105) 106),Z3273⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1465,Z2402,Z3393⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3654,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1615,Z2797⟩,⟨⟨Z379,Z3832,Z379,Z379⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1220,Z1220⟩,(R u102 (R u101 Z1953 101) 102),Z3091⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R Z5374 u103 103),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1411,Z2195,Z3295⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1527,Z2485,Z3441⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3697,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1119,(R (R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1119,Z1119⟩,Z1647,Z2861⟩,⟨⟨Z405,Z3875,Z405,Z405⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1242,Z1242⟩,(R u37 Z1992 37),Z3172⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1427,(R u106 Z2262 106),Z3313⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1551,(R u115 (R u113 Z2602 113) 115),Z3509⟩⟩,⟨⟨⟨Z264,Z3756,Z264,Z264⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1673,Z2959⟩,⟨⟨Z522,(R (R Z4085 u66 66) u103 103),Z522,Z522⟩,Z1323,(R u102 Z2068 102),Z3245⟩,⟨⟨Z759,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z759,Z759⟩,Z1448,(R u102 Z2370 102),Z3336⟩,⟨⟨Z902,(R (R (R (R (R (R (R (R (R (R (R (R Z6378 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z902,Z902⟩,Z1573,Z2643,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1006,Z1006⟩,Z1602,Z2752⟩,⟨⟨(R u67 Z343 67),Z3810,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R (R Z6494 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1208,Z1208⟩,Z1862,(R u115 Z3043 115)⟩,⟨⟨Z605,(R (R (R Z4204 u66 66) u107 107) u114 114),Z605,Z605⟩,Z1368,(R u106 (R u105 Z2153 105) 106),Z3277⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1497,(R (R Z2431 u107 107) u109 109),Z3399⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3661,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1621,(R u115 Z2818 115)⟩,⟨⟨Z389,Z3852,Z389,Z389⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R (R Z6532 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1230,Z1230⟩,(R u102 (R u101 Z1957 101) 102),Z3102⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R Z5653 u103 103) u114 114),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1415,Z2230,Z3299⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1533,(R (R (R (R u49 (R Z2505 u33 33) 49) u51 51) u53 53) u57 57),Z3460⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3704,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1127,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1127,Z1127⟩,Z1651,Z2865⟩,⟨⟨Z473,Z3884,Z473,Z473⟩,⟨Z1246,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1246,Z1246⟩,Z2035,Z3184⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1431,Z2268,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1556,(R u115 (R u113 Z2612 113) 115),Z3515⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z3761,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R (R Z6469 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1174,Z1174⟩,Z1731,(R (R Z2969 u42 42) u57 57)⟩,⟨⟨(R u67 Z543 67),(R (R Z4120 u66 66) u114 114),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1331,(R u102 Z2072 102),Z3261⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1452,(R u106 Z2374 106),Z3341⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1577,Z2647,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1606,(R (R Z2759 u38 38) u53 53)⟩,⟨⟨Z367,Z3821,Z367,Z367⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,Z1885,Z3065⟩,⟨⟨Z612,(R (R Z4219 u66 66) u114 114),Z612,Z612⟩,Z1383,(R u41 Z2173 41),Z3281⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1518,Z2457,Z3424⟩⟩,⟨⟨⟨Z154,Z3668,Z154,Z154⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6429 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1629,(R (R Z2837 u103 103) u117 117)⟩,⟨⟨Z395,Z3860,Z395,Z395⟩,⟨Z1234,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1234,Z1234⟩,(R u37 Z1978 37),Z3109⟩,⟨⟨Z680,(R (R Z6048 u103 103) u114 114),Z680,Z680⟩,Z1419,Z2240,Z3303⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1537,(R u49 Z2526 49),Z3467⟩⟩,⟨⟨⟨Z184,Z3722,Z184,Z184⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,Z1660,Z2887⟩,⟨⟨Z497,(R (R Z4011 u66 66) u103 103),Z497,Z497⟩,Z1254,Z2039,Z3209⟩,⟨⟨Z745,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z745,Z745⟩,Z1440,Z2345,Z3327⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1560,(R u115 (R u113 Z2616 113) 115),Z3531⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3765,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1196,Z1196⟩,(R u106 (R u102 Z1768 102) 106),(R u106 Z2991 106)⟩,⟨⟨(R (R Z561 u73 73) u107 107),(R (R Z4147 u66 66) u114 114),(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1342,Z2076,Z3265⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1456,Z2388,Z3373⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z1581,(R u115 Z2660 115),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3641,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1032,(R (R (R (R (R (R (R (R (R (R (R (R Z6413 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1032,Z1032⟩,Z1610,(R (R Z2782 u114 114) u117 117)⟩,⟨⟨Z375,Z3828,Z375,Z375⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1216,Z1216⟩,Z1889,Z3076⟩,⟨⟨Z616,(R (R Z5073 u103 103) u114 114),Z616,Z616⟩,Z1392,(R u41 Z2183 41),Z3291⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1522,Z2461,Z3434⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,Z1639,Z2849⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,⟨Z1238,(R (R (R (R (R (R (R (R (R (R (R (R Z6542 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1238,Z1238⟩,(R u37 Z1988 37),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z687,(R (R Z6159 u103 103) u114 114),Z687,Z687⟩,Z1423,(R Z2245 u42 42),Z3307⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1547,(R u49 Z2530 49),Z3503⟩⟩,⟨⟨⟨Z247,Z3743,Z247,Z247⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1669,Z2891⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z4050 u66 66) u103 103),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2049,Z3234⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6273 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z749,Z749⟩,Z1444,(R u106 (R u102 Z2366 102) 106),Z3332⟩,⟨⟨Z898,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z898,Z898⟩,Z1564,Z2639,Z3538⟩⟩,⟨⟨⟨Z309,Z3773,Z309,Z309⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R (R Z6483 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1200,Z1200⟩,(R u115 (R u67 Z1820 67) 115),Z3006⟩,⟨⟨Z586,(R (R Z4170 u66 66) u114 114),Z586,Z586⟩,Z1355,(R u106 (R u105 Z2145 105) 106),Z3269⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1460,Z2392,Z3380⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1585,(R u115 Z2664 115),Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p59396 ok59396)
