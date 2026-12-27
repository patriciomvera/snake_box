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
private def s57570 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359023) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 900812289282998306) (lf 26940786663461) (lf 26940786663461)) (lf 1564735) (lf 136905372803241)) (node (node (lf 94568470151309) (lf 3342675) (lf 94568470151309) (lf 94568470151309)) (node (lf 35737416622125) (lf 105558888153122) (lf 35737416622125) (lf 35737416622125)) (lf 21743861829) (lf 69827109511255)) (node (node (lf 84628054144109948558278664) (lf 3359103) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9002839869819446395028) (lf 2007257) (lf 141304358953183)) (node (node (lf 35736342749201) (lf 864770297587580944) (lf 35736342749201) (lf 35736342749201)) (lf 9150449853405433594008) (lf 69825364353055) (lf 3391749))) (node (node (node (lf 1630345) (lf 3391797) (lf 1630345) (lf 1630345)) (node (lf 8560118009301034123428) (lf 1008900880973791266) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216607263) (lf 16980484269)) (node (node (lf 82208726765350394861289480) (lf 3514795) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62126769446953) (lf 123151745400866) (lf 62126769446953) (lf 62126769446953)) (lf 1044953874766045382) (lf 70926621122649)) (node (node (lf 32437673631771) (lf 105558351282180) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925142) (lf 1777753) (lf 70927023841401)) (node (node (lf 106113677910173) (lf 819738698689298456) (lf 106113677910173) (lf 106113677910173)) (lf 105015911276715) (lf 123710025113761) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421184014633310388236) (lf 1135002771930857506) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 140200551768223) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 3342697) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318390276241) (lf 1144037459110920226) (lf 97318390276241) (lf 97318390276241)) (lf 5436465167) (lf 9445854496202495295672)) (node (node (lf 88521223397525) (lf 94564845731884) (lf 88521223397525) (lf 88521223397525)) (lf 35737953542169) (lf 16711885001) (lf 70926621089857)) (node (node (lf 123708011454617) (lf 810733698323595292) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 2007205) (lf 3473689))) (node (node (node (lf 110512261177481) (lf 3490121) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743823) (lf 1008906378532012066) (lf 34637770743823) (lf 34637770743823)) (lf 141300197744817) (lf 68727597867061)) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 53331750363153) (lf 68726792364093)) (node (node (lf 86441664369572614550798350) (lf 5234769924) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136902151184567) (lf 15101304989) (lf 141304224686305)) (node (node (lf 12148088997) (lf 819741997224181790) (lf 12148088997) (lf 12148088997)) (lf 139100906021045) (lf 62129454243881) (lf 3326247)))) (node (node (node (node (lf 2483101701) (lf 3506479) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 92365822165026) (lf 57728186064937) (lf 57728186064937)) (lf 69823350956091) (lf 1941613)) (node (node (lf 43433863553039) (lf 3490135) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189333009) (lf 1116998268757737506) (lf 26941189333009) (lf 26941189333009)) (lf 56630151028807) (lf 66528440148023)) (node (node (lf 84628054252200188107194376) (lf 79171682435076) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772698647) (lf 134155184308372) (lf 141304358756543)) (node (node (lf 35736342732825) (lf 1008885487810920464) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115739) (lf 17047478430) (lf 3482023))) (node (node (node (lf 1368215) (lf 3522869) (lf 1368215) (lf 1368215)) (node (lf 8560118009301034107016) (lf 1135001672419213346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372719) (lf 62129856897071)) (node (node (lf 82209907429036952849072136) (lf 3228003) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 91882494649641645491191824) (lf 138546787237922) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1044953874766045320) (lf 113643749955258445950812216)) (node (node (lf 12483543195) (lf 123151745400836) (lf 12483543195) (lf 12483543195)) (lf 1515577) (lf 66526426882121) (lf 70927023808609)) (node (node (lf 123705863954585) (lf 83568118480920) (lf 123705863954585) (lf 123705863954585)) (lf 9224227824150620029098) (lf 8302034753247350751392) (lf 3326223))) (node (node (node (lf 9740205143287027277828) (lf 3522881) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 97318390292621) (lf 98961281417250) (lf 97318390292621) (lf 97318390292621)) (lf 35738222010401) (lf 111225898279995991998988336)) (node (node (lf 7674638256168252850312) (lf 3260781) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 132503030833297) (lf 139646433280034) (lf 132503030833297) (lf 132503030833297)) (lf 7449862223) (lf 17047716091)) (node (node (lf 103914654638221) (lf 139646433280078) (lf 103914654638221) (lf 103914654638221)) (lf 66524279119897) (lf 123709622395033) (lf 141304359002353)) (node (node (lf 8265006124671624773776) (lf 85767141736476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311917) (lf 7047274567) (lf 3293467))) (node (node (node (lf 15944059559941) (lf 3293515) (lf 15944059559941) (lf 15944059559941)) (node (lf 91277957880799342247591950) (lf 1135007169977434146) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 141300197728441) (lf 16980582645)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 15101206729) (lf 9445872513900345131196)) (node (node (lf 8191075032088930599054) (lf 136347495186436) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115288703145) (lf 16980353181) (lf 141303956250817)) (node (node (lf 30239724216359) (lf 86867190235166) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 66528037642313) (lf 3457321)))) (node (node (node (node (lf 4630618117) (lf 3260721) (lf 4630618117) (lf 4630618117)) (node (lf 89464347826474012186542088) (lf 1144006672784883746) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356146207) (lf 16980517101)) (node (node (lf 10671497359) (lf 3244381) (lf 10671497359) (lf 10671497359)) (node (lf 62125695688721) (lf 109956934729762) (lf 62125695688721) (lf 62125695688721)) (lf 1646665) (lf 13798732086666477617206)) (node (node (lf 119309428072601) (lf 92364211552260) (lf 119309428072601) (lf 119309428072601)) (lf 93696104730989123407855654) (lf 5973401623) (lf 140204578824383)) (node (node (lf 53330676293661) (lf 1134986279256342544) (lf 53330676293661) (lf 53330676293661)) (lf 94905178124558541550665770) (lf 70925010280481) (lf 3547567))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 864786790262095906) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117039) (lf 69826438291535)) (node (node (lf 114909770817679) (lf 3359079) (lf 114909770817679) (lf 114909770817679)) (node (lf 132503030849709) (lf 131948912230434) (lf 132503030849709) (lf 132503030849709)) (lf 1712269) (lf 141303956299993)) (node (node (lf 51131384602653) (lf 123152148201476) (lf 51131384602653) (lf 51131384602653)) (lf 66524279136309) (lf 53332287234073) (lf 70927023611969)) (node (node (lf 88521223381137) (lf 1080947480969101336) (lf 88521223381137) (lf 88521223381137)) (lf 35738222026797) (lf 9445746396616225063072) (lf 3457297))) (node (node (node (lf 10268844169) (lf 3227973) (lf 10268844169) (lf 10268844169)) (node (lf 8707709976289488486564) (lf 1080962874132037666) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 96718788228421268288241712) (lf 141303419117745)) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 1135043453861691426) (lf 132504104607889) (lf 132504104607889)) (lf 1712209) (lf 70926889558125)) (node (node (lf 8117414157133615939724) (lf 86863700541444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 66524279021593) (lf 1810525) (lf 141304358969569)) (node (node (lf 417827) (lf 1080949679992356892) (lf 417827) (lf 417827)) (lf 68723570810909) (lf 7449927719) (lf 3490077))) (node (node (node (lf 1206980094371930116) (lf 3457359) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7010555477762724118670) (lf 102259816349730) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 141300197695649) (lf 16712114357)) (node (node (lf 12282175639) (lf 3449251) (lf 12282175639) (lf 12282175639)) (lf 93091568025196665124454420) (lf 15101206673) (lf 2089087)) (node (node (lf 1318945) (lf 702640708988928016) (lf 1318945) (lf 1318945)) (lf 136901614280873) (lf 69825498701911) (lf 9482761497348356702400)) (node (node (lf 10846928735012546469922) (lf 1116979577059819550) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 139101174472861) (lf 13282196226605860044840) (lf 3244331)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3277107) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 97318121808009) (lf 864785690750451746) (lf 97318121808009) (lf 97318121808009)) (lf 34638576082975) (lf 16175177901)) (node (node (lf 95668115996815) (lf 3408225) (lf 95668115996815) (lf 95668115996815)) (node (lf 35737416605713) (lf 1117002666804314146) (lf 35737416605713) (lf 35737416605713)) (lf 99135754491495030974873608) (lf 17047675062)) (node (node (lf 7969822186296669536392) (lf 95664357097476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93696104730988573316399126) (lf 7986667591) (lf 140203773386943)) (node (node (lf 53330676293649) (lf 756688302966587416) (lf 53330676293649) (lf 53330676293649)) (lf 103916399648923) (lf 106390194929471084095471648) (lf 3178765))) (node (node (node (lf 22541666164741) (lf 3440955) (lf 22541666164741) (lf 22541666164741)) (node (lf 1417261) (lf 1008901980485435426) (lf 1417261) (lf 1417261)) (lf 140200551866527) (lf 140203907735727)) (node (node (lf 114909770817677) (lf 3506535) (lf 114909770817677) (lf 114909770817677)) (node (lf 106114751783057) (lf 123152148201506) (lf 106114751783057) (lf 106114751783057)) (lf 129757137731724) (lf 9445854497302812360888)) (node (node (lf 85837127663781805736280084) (lf 139646433280004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 12691900403601495359512) (lf 70926889525345)) (node (node (lf 123705863938193) (lf 711654505313452060) (lf 123705863938193) (lf 123705863938193)) (lf 68723570860085) (lf 2007273) (lf 3211543))) (node (node (node (lf 13490135177) (lf 3375433) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 864791188308672546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 96718788228420168508112928) (lf 9445818464107209818288)) (node (node (lf 10537345173) (lf 3506545) (lf 10537345173) (lf 10537345173)) (lf 8855301943827363070096) (lf 62128917192783) (lf 70926889492541)) (node (node (lf 18144022421519) (lf 98959536439300) (lf 18144022421519) (lf 18144022421519)) (lf 101717107974297) (lf 1843421) (lf 141304358772929)) (node (node (lf 29139809902597) (lf 756691601501470750) (lf 29139809902597) (lf 29139809902597)) (lf 106115557187741) (lf 108203214782563847118569510) (lf 3490079))) (node (node (node (lf 95118293082253) (lf 3162451) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 1080966172666970146) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9445602264933595545760) (lf 16980549813)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 132506252353681) (lf 141304358985975)) (node (node (lf 53328528793629) (lf 783705503086952464) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184537) (lf 69825498701855) (lf 3260675)) (node (node (lf 12282306727) (lf 810740295393411106) (lf 12282306727) (lf 12282306727)) (lf 139100905906333) (lf 16175145129) (lf 3440941))))) (node (node (node (node (node (lf 17314365444) (lf 3408175) (lf 17314365444) (lf 17314365444)) (node (lf 31338833174565) (lf 92364211552290) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244535) (lf 132506789159081)) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 1008911876090232866) (lf 26941189365777) (lf 26941189365777)) (lf 21743837188) (lf 69827109511223)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9002857884217955877012) (lf 1777813) (lf 141304358953151)) (node (node (lf 53328528793617) (lf 900799095143415824) (lf 53328528793617) (lf 53328528793617)) (lf 9150449853405433495704) (lf 140202833862815) (lf 3416479))) (node (node (node (lf 1237135) (lf 3424565) (lf 1237135) (lf 1237135)) (node (lf 8560081976655523119240) (lf 94564845453346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405495) (lf 1957999)) (node (node (lf 82209907356971112272592904) (lf 3539297) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62125695639569) (lf 6845743138) (lf 62125695639569) (lf 62125695639569)) (lf 972891882211819656) (lf 70926620893241)) (node (node (lf 155035032076315) (lf 105559961894916) (lf 155035032076315) (lf 155035032076315)) (lf 9076626847213796245654) (lf 53332287348809) (lf 70927023841393)) (node (node (lf 123705863954589) (lf 837753097467215896) (lf 123705863954589) (lf 123705863954589)) (lf 105015911276699) (lf 141302345441441) (lf 3211535))) (node (node (node (lf 40134926016521) (lf 3440961) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238057828838834188) (lf 819754091852234786) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1581121) (lf 111225898279995991999184976)) (node (node (lf 7674566190327676371080) (lf 3178861) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 132503030833321) (lf 131948912361506) (lf 132503030833321) (lf 132503030833321)) (lf 6375989319) (lf 2056315)) (node (node (lf 88521223397517) (lf 819754093462863924) (lf 88521223397517) (lf 88521223397517)) (lf 66524816023605) (lf 14564270233) (lf 70926620958785)) (node (node (lf 123708011454609) (lf 819740897712554012) (lf 123708011454609) (lf 123708011454609)) (lf 35738221977629) (lf 134156258181284) (lf 3490073))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585063) (lf 100062403674146) (lf 61027123585063) (lf 61027123585063)) (lf 141300197744801) (lf 204517485248629)) (node (node (lf 30238650343447) (lf 3309941) (lf 30238650343447) (lf 30238650343447)) (lf 12215287987) (lf 62127843385361) (lf 114852675792889672658288700)) (node (node (lf 86441664369572614550765582) (lf 123151745040388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 101717107875993) (lf 139103322218653) (lf 141304224686273)) (node (node (lf 12148121765) (lf 864777994168975390) (lf 12148121765) (lf 12148121765)) (lf 139100906021037) (lf 66527500755017) (lf 3375401)))) (node (node (node (node (lf 4630585349) (lf 3522863) (lf 4630585349) (lf 4630585349)) (node (lf 89462576903014139050622984) (lf 1080956277062172706) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356211759) (lf 68727060930605)) (node (node (lf 43433863667727) (lf 3539287) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688745) (lf 1135012667535654946) (lf 62125695688745) (lf 62125695688745)) (lf 56630687899719) (lf 69826975162455)) (node (node (lf 101715631349911) (lf 83569729011716) (lf 101715631349911) (lf 101715631349911)) (lf 34638307680295) (lf 6376071255) (lf 140204578889967)) (node (node (lf 53328528777241) (lf 79171682582544) (lf 53328528777241) (lf 53328528777241)) (lf 34638576050203) (lf 1843297) (lf 3490053))) (node (node (node (lf 1630359) (lf 3359031) (lf 1630359) (lf 1630359)) (node (lf 1400875) (lf 1144008871808172066) (lf 1400875) (lf 1400875)) (lf 106115691372703) (lf 69826572574799)) (node (node (lf 82209907429036952849055752) (lf 3260771) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 97318524526761) (lf 139646433083426) (lf 97318524526761) (lf 97318524526761)) (lf 2703438) (lf 113643491687329514818043960)) (node (node (lf 1286173) (lf 6845743108) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 48934106505241) (lf 70927023808577)) (node (node (lf 106113677910161) (lf 83568655351832) (lf 106113677910161) (lf 106113677910161)) (lf 9224227824150620029082) (lf 9445746397716005191840) (lf 3375377))) (node (node (node (lf 9740205152083120300036) (lf 3547567) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103915728511141) (lf 98961818288162) (lf 103915728511141) (lf 103915728511141)) (lf 35737953509409) (lf 111225898279995991730552880)) (node (node (lf 7674638256168252833928) (lf 3309933) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751733905) (lf 1117024657037197346) (lf 106114751733905) (lf 106114751733905)) (lf 6375989263) (lf 16913490106)) (node (node (lf 103914386137229) (lf 79167119032324) (lf 103914386137229) (lf 103914386137229)) (lf 35737953443865) (lf 136904298930329) (lf 141304359002337)) (node (node (lf 303139) (lf 85767678607388) (lf 303139) (lf 303139)) (lf 68723839311901) (lf 7047274535) (lf 3391773))) (node (node (node (lf 24740152582149) (lf 3342667) (lf 24740152582149) (lf 24740152582149)) (node (lf 91277957943850287122137102) (lf 1144014369366392866) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 106115557105825) (lf 16980582645)) (node (node (lf 1252030385236410391) (lf 3375481) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 93089501971846011145191444) (lf 16174948553) (lf 9445872513899808129212)) (node (node (lf 8191210140627843104918) (lf 138546786877444) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703129) (lf 16980353181) (lf 141303956119745)) (node (node (lf 56628003282983) (lf 1008893184392314910) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 66528037642281) (lf 3506473)))) (node (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 783720896249823266) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956079) (lf 1974509)) (node (node (lf 11745239183) (lf 3293533) (lf 11745239183) (lf 11745239183)) (node (lf 35737416605737) (lf 1008916274136809506) (lf 35737416605737) (lf 35737416605737)) (lf 57729796874249) (lf 140204444672183)) (node (node (lf 6789122479188201341064) (lf 92365822164996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730989123407855638) (lf 6376054855) (lf 140204310388959)) (node (node (lf 35736342700049) (lf 1143993478645301264) (lf 35736342700049) (lf 35736342700049)) (lf 94905178115550791936065562) (lf 106390194929471084095537232) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 13745036271621) (lf 13745036271621)) (node (lf 11678351531) (lf 900815587817930786) (lf 11678351531) (lf 11678351531)) (lf 140200686117023) (lf 69826438291503)) (node (node (lf 114910844559503) (lf 3408231) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783081) (lf 136347495612450) (lf 106114751783081) (lf 106114751783081)) (lf 1941725) (lf 141303956185273)) (node (node (lf 51129237020685) (lf 131948912361476) (lf 51129237020685) (lf 51129237020685)) (lf 35737953558569) (lf 66526963769369) (lf 70926889590897)) (node (node (lf 106113677893785) (lf 1116976278524936216) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 843811) (lf 3490065))) (node (node (node (lf 11342585993) (lf 3260741) (lf 11342585993) (lf 11342585993)) (node (lf 8707655931444491223180) (lf 1116991671687872546) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 96718788228421268288241696) (lf 9445818464107210014928)) (node (node (lf 29138736029701) (lf 3441009) (lf 29138736029701) (lf 29138736029701)) (node (lf 7084346957107568115856) (lf 1144050653250650146) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53331750412361) (lf 70926889558109)) (node (node (lf 8117414155484147122316) (lf 92361661366276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94298575369917379513745432) (lf 68725987057693) (lf 141304358969537)) (node (node (lf 1351717) (lf 1116978477548191772) (lf 1351717) (lf 1351717)) (lf 68723570745373) (lf 7986798663) (lf 3522845))) (node (node (node (lf 1206988890464952324) (lf 3490127) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8781505959783715651750) (lf 102260353220642) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141300197630113) (lf 16712114357)) (node (node (lf 12282224791) (lf 3473785) (lf 12282224791) (lf 12282224791)) (lf 93091568025198314593222676) (lf 16174948497) (lf 115457138711704186634747998)) (node (node (lf 18144022470681) (lf 711647908243685392) (lf 18144022470681) (lf 18144022470681)) (lf 136901614280857) (lf 53332690001951) (lf 3162371)) (node (node (lf 10847144912193109418018) (lf 1134993975837736990) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 103915996946589) (lf 13282196226605859799080) (lf 3260715)))) (node (node (node (node (lf 1171593) (lf 3309875) (lf 1171593) (lf 1171593)) (node (lf 128104984289417) (lf 900814488306286626) (lf 128104984289417) (lf 128104984289417)) (lf 34638307647519) (lf 2072813)) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 1135017065582231586) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527523827993837576) (lf 2039929)) (node (node (lf 7969822190145161576584) (lf 98962892029956) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135802505322675) (lf 5839052823) (lf 9445881521099733975230)) (node (node (lf 87046200935750735069642768) (lf 774702701744504856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 138001394393267) (lf 106390194929471083827036192) (lf 3195149))) (node (node (node (lf 40133852209157) (lf 3473723) (lf 40133852209157) (lf 40133852209157)) (node (lf 59927477723149) (lf 95664357097506) (lf 59927477723149) (lf 59927477723149)) (lf 105015642808479) (lf 17047617775)) (node (node (lf 97317584773257) (lf 3539303) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607919) (lf 1080987063388209186) (lf 132504104607919) (lf 132504104607919)) (lf 5436465223) (lf 9445854497302812229816)) (node (node (lf 85837127663781805736280076) (lf 9150666008041444212760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524279136297) (lf 15101272265) (lf 70926889525313)) (node (node (lf 123708011454621) (lf 756690501989842972) (lf 123708011454621) (lf 123708011454621)) (lf 33539064438813) (lf 1908901) (lf 3375385))) (node (node (node (lf 13490266249) (lf 3408201) (lf 13490266249) (lf 13490266249)) (node (lf 1433647) (lf 900819985864507426) (lf 1433647) (lf 1433647)) (lf 141300197744829) (lf 9445818464106941382832)) (node (node (lf 12147957909) (lf 3539313) (lf 12147957909) (lf 12147957909)) (lf 1466419) (lf 53331750412305) (lf 70926889361469)) (node (node (lf 52229017165839) (lf 100059182284804) (lf 52229017165839) (lf 52229017165839)) (lf 136901614297269) (lf 16980386013) (lf 141304224751857)) (node (node (lf 29140078338053) (lf 774706000279388190) (lf 29140078338053) (lf 29140078338053)) (lf 139101174472891) (lf 1908841) (lf 3326241))) (node (node (node (lf 10537279629) (lf 3195219) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 1116994970222805026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9445602264933595480224) (lf 2007221)) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (lf 101716973625493) (lf 1080987069898621072) (lf 141304358985967)) (node (node (lf 18144022437905) (lf 810727101253828624) (lf 18144022437905) (lf 18144022437905)) (lf 136901614182553) (lf 69825364418639) (lf 3293443)) (node (node (lf 12282355879) (lf 819747494782369826) (lf 12282355879) (lf 12282355879)) (lf 7084401006900703232156) (lf 16712016073) (lf 3457325))))) (node (node (node (node (node (lf 872488965) (lf 3440943) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 92364748423202) (lf 31339370061863) (lf 31339370061863)) (lf 35738356244527) (lf 136904835670185)) (node (node (lf 25840603766799) (lf 3424599) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688749) (lf 105559961894946) (lf 62125695688749) (lf 62125695688749)) (lf 1630279) (lf 66528440279127)) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9002857885867424645268) (lf 1810581) (lf 141304358887647)) (node (node (lf 53330676293663) (lf 79170071969808) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 17047486687) (lf 3449251))) (node (node (node (lf 1368207) (lf 3473717) (lf 1368207) (lf 1368207)) (node (lf 8560118005452542083208) (lf 1080958476085461026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691405487) (lf 69826572574823)) (node (node (lf 82209907429028706310520840) (lf 3162467) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446929) (lf 131948912164898) (lf 62126769446929) (lf 62126769446929)) (lf 1044949476249747592) (lf 113643749955258445950943320)) (node (node (lf 102815008792731) (lf 109958008471556) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651826838) (lf 66526963769431) (lf 70927023841377)) (node (node (lf 88521357598865) (lf 864774695634092056) (lf 88521357598865) (lf 88521357598865)) (lf 102816351084699) (lf 141302345375905) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 3473729) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 864790088797028386) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 35738356260921) (lf 111225898279995991999184944)) (node (node (lf 7674638247921714299016) (lf 3195245) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751766673) (lf 136347495743522) (lf 106114751766673) (lf 106114751766673)) (lf 7449731143) (lf 69827377979451)) (node (node (lf 103914386186389) (lf 123152148201550) (lf 103914386186389) (lf 103914386186389)) (lf 31339638497305) (lf 16711884953) (lf 70926084087873)) (node (node (lf 8264866511433774596240) (lf 864776894657347612) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311925) (lf 7449944167) (lf 3522841))) (node (node (node (lf 900812294652559497) (lf 3162443) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 91276186993368266130636814) (lf 1080963973643681826) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 106115557171377) (lf 204517216788532)) (node (node (lf 47830836387863) (lf 3342709) (lf 47830836387863) (lf 47830836387863)) (lf 12483723443) (lf 62128917192721) (lf 114852675792886373586534460)) (node (node (lf 122608365592731) (lf 6845382660) (lf 122608365592731) (lf 122608365592731)) (lf 136901614297257) (lf 2072797) (lf 141304224555201)) (node (node (lf 98967590600869) (lf 900806791724810270) (lf 98967590600869) (lf 98967590600869)) (lf 139100906021021) (lf 66527500754985) (lf 3408169)))) (node (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678582308) (lf 1116985074618007586) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356211743) (lf 200119438671981)) (node (node (lf 1215997190170869775) (lf 3178841) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 35737416622097) (lf 1144019866924613666) (lf 35737416622097) (lf 35737416622097)) (lf 56630687948871) (lf 69826975162423)) (node (node (lf 88520954912905) (lf 85768752300036) (lf 88520954912905) (lf 88520954912905)) (lf 34638307581975) (lf 5973401671) (lf 140204578889951)) (node (node (lf 35736342732817) (lf 1080943082922590224) (lf 35736342732817) (lf 35736342732817)) (lf 32439015923739) (lf 53332689952801) (lf 3514795))) (node (node (node (lf 1630375) (lf 3408183) (lf 1630375) (lf 1630375)) (node (lf 32438747504683) (lf 810743593928343586) (lf 32438747504683) (lf 32438747504683)) (lf 140200686117047) (lf 69826572574767)) (node (node (lf 97316511015053) (lf 3309923) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783085) (lf 123151745466402) (lf 106114751783085) (lf 106114751783085)) (lf 1810641) (lf 113643749955258445145505848)) (node (node (lf 33537051025421) (lf 131948912164868) (lf 33537051025421) (lf 33537051025421)) (lf 31339772813353) (lf 66526426882073) (lf 70927023743073)) (node (node (lf 123705863954577) (lf 1008889885857431576) (lf 123705863954577) (lf 123705863954577)) (lf 1548349) (lf 9445746397716005126304) (lf 3408145))) (node (node (node (lf 9740205152083657170948) (lf 3178821) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318390243469) (lf 1008905279020367906) (lf 97318390243469) (lf 97318390243469)) (lf 70922862534689) (lf 111225898279994892218925104)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 132504104607913) (lf 1135039055815114786) (lf 132504104607913) (lf 132504104607913)) (lf 7449731087) (lf 17047707834)) (node (node (lf 8117288054694580748428) (lf 83565165608964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524816023593) (lf 136903761928345) (lf 141304359002305)) (node (node (lf 319523) (lf 1008892084880687132) (lf 319523) (lf 319523)) (lf 33538661785629) (lf 7986864231) (lf 3440925))) (node (node (node (lf 24740957921293) (lf 3359055) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 864793387331960866) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 106115288670369) (lf 139104933028021)) (node (node (lf 1252047979033116695) (lf 3408249) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 93091568025198314593337380) (lf 14027399313) (lf 9335178535360133824700)) (node (node (lf 8191210140627843072142) (lf 139646432722948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136902151184565) (lf 1826911) (lf 141303419248833)) (node (node (lf 56628540153895) (lf 86868263976990) (lf 56628540153895) (lf 56628540153895)) (lf 106115557073053) (lf 62129453998121) (lf 3522857)))) (node (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826477860678565896) (lf 810742494416699426) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823350956063) (lf 16175177901)) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941055115281) (lf 109958008471586) (lf 26941055115281) (lf 26941055115281)) (lf 99135754527527676485877828) (lf 17047683319)) (node (node (lf 7969714099905612644488) (lf 94563234840580) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104703966975552176150) (lf 7986733143) (lf 140204310388927)) (node (node (lf 53328528744465) (lf 702645107035439128) (lf 53328528744465) (lf 53328528744465)) (lf 138001528627387) (lf 106389051217826615441096736) (lf 3178761))) (node (node (node (lf 22541129293829) (lf 3522871) (lf 22541129293829) (lf 22541129293829)) (node (lf 12483657899) (lf 95662746484770) (lf 12483657899) (lf 12483657899)) (lf 140200551866551) (lf 61029808201775)) (node (node (lf 88520417976457) (lf 3424615) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318524493969) (lf 138546787303458) (lf 97318524493969) (lf 97318524493969)) (lf 1810573) (lf 141303956054201)) (node (node (lf 85835946946058649289785356) (lf 136347495743492) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35737953558553) (lf 66526426767385) (lf 70926889590881)) (node (node (lf 123705863938201) (lf 1134990677302853656) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 23757373474) (lf 3522833))) (node (node (node (lf 13490069641) (lf 3293509) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486540) (lf 1135006070465789986) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 96718788228421268288176160) (lf 9445818464107210014896)) (node (node (lf 29139004465157) (lf 3457393) (lf 29139004465157) (lf 29139004465157)) (node (lf 8855301943827497320616) (lf 1144052852273938466) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 62127843434569) (lf 70926889558077)) (node (node (lf 8117414157133615890572) (lf 94560953057284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288719541) (lf 191323345518685) (lf 141304358904033)) (node (node (lf 29140078370853) (lf 1134992876326109212) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 7986798631) (lf 3359007))) (node (node (node (lf 1206988891270283277) (lf 3539279) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8781442908838841073806) (lf 1008908577555300386) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7121298999747529801888) (lf 2072821)) (node (node (lf 100066162573463) (lf 3506553) (lf 100066162573463) (lf 100066162573463)) (lf 101716973740197) (lf 123709085524113) (lf 115457138711704186097745982)) (node (node (lf 18144022470673) (lf 756683904920076304) (lf 18144022470673) (lf 18144022470673)) (lf 106115288604825) (lf 69825498701903) (lf 3195139)) (node (node (lf 100617059377319) (lf 774711497837576226) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 16712081641) (lf 3375405)))) (node (node (node (node (lf 1237129) (lf 3326259) (lf 1237129) (lf 1237129)) (node (lf 128105521160329) (lf 94563234840610) (lf 128105521160329) (lf 128105521160329)) (lf 69823216672815) (lf 16980484269)) (node (node (lf 26940249612303) (lf 3473761) (lf 26940249612303) (lf 26940249612303)) (node (lf 62125695672337) (lf 1144024264971190306) (lf 62125695672337) (lf 62125695672337)) (lf 99135754527527676485877768) (lf 70926621139033)) (node (node (lf 7969822190145161560200) (lf 100062403674116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7010591510958326464662) (lf 7986667543) (lf 9445881521099197104318)) (node (node (lf 88521357631641) (lf 783709901133463576) (lf 88521357631641) (lf 88521357631641)) (lf 103916399583387) (lf 106390194929469984315408416) (lf 3244301))) (node (node (node (lf 40134925950981) (lf 3350935) (lf 40134925950981) (lf 40134925950981)) (node (lf 90671650296583557193433100) (lf 1080959575597105186) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 140200551833775) (lf 16108085422)) (node (node (lf 114909770817673) (lf 3178857) (lf 114909770817673) (lf 114909770817673)) (node (lf 132503030849681) (lf 1117015860944044066) (lf 132503030849681) (lf 132503030849681)) (lf 6376005711) (lf 9187586568371679461560)) (node (node (lf 85837127663780156267462668) (lf 85768752709660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 66524279136281) (lf 16711950553) (lf 70926889394241)) (node (node (lf 106113677861009) (lf 774704900767760412) (lf 106113677861009) (lf 106113677861009)) (lf 68723570860077) (lf 2007277) (lf 3408153))) (node (node (node (lf 92919001391241) (lf 3424585) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 100060793061410) (lf 26941189316623) (lf 26941189316623)) (lf 106115691389089) (lf 9445818463007429755056)) (node (node (lf 12147990677) (lf 3178869) (lf 12147990677) (lf 12147990677)) (lf 32439284441139) (lf 62127843434513) (lf 68727329366109)) (node (node (lf 17044242358287) (lf 105557411512324) (lf 17044242358287) (lf 17044242358287)) (lf 106115288719529) (lf 15101304989) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 783713199668346910) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 66528037642343) (lf 3162407))) (node (node (node (lf 11611021453) (lf 3227987) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 900825483422728226) (lf 1450033) (lf 1450033)) (lf 9445602264933327044768) (lf 2023543)) (node (node (lf 31338296188951) (lf 3391869) (lf 31338296188951) (lf 31338296188951)) (lf 9002857885867424759972) (lf 2768982) (lf 141304358985951)) (node (node (lf 35736342749209) (lf 819734300642787344) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 52232641437727) (lf 3326211)) (node (node (lf 100067236446375) (lf 837761893560287266) (lf 100067236446375) (lf 100067236446375)) (lf 9298010295745849426076) (lf 16712016041) (lf 3506477))))) (node (node (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 1008898681950502946) (lf 26940786663433) (lf 26940786663433)) (lf 35738356244511) (lf 1117024664621220008)) (node (node (lf 43432789811215) (lf 3473751) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416622121) (lf 1080969471201902626) (lf 35737416622121) (lf 35737416622121)) (lf 47834058006599) (lf 66528440279095)) (node (node (lf 84628054252200188107210760) (lf 3539327) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 2007189) (lf 141304358887615)) (node (node (lf 18143888220177) (lf 79170608840720) (lf 18143888220177) (lf 18143888220177)) (lf 34638576115755) (lf 15034212510) (lf 3457285))) (node (node (node (lf 1630351) (lf 3506485) (lf 1630351) (lf 1630351)) (node (lf 8560118009301034123400) (lf 1116987273641295906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405471) (lf 62129856897103)) (node (node (lf 82209907429036952849072140) (lf 3195235) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 91882494649641645491191848) (lf 136347495546914) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1044953874296258696) (lf 113643749955258445950943288)) (node (node (lf 12483526811) (lf 5772001284) (lf 12483526811) (lf 12483526811)) (lf 9076653868811560468630) (lf 53332287348761) (lf 70927023808625)) (node (node (lf 106113677910169) (lf 900803493189926936) (lf 106113677910169) (lf 106113677910169)) (lf 138001260109979) (lf 9445746397716005191888) (lf 3260687))) (node (node (node (lf 9740061028098951421956) (lf 3506497) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 97318390292645) (lf 900818886352863266) (lf 97318390292645) (lf 97318390292645)) (lf 35738356228129) (lf 111225344864161882050265136)) (node (node (lf 7674638256168252850316) (lf 3244397) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132504104607917) (lf 138546787434530) (lf 132504104607917) (lf 132504104607917)) (lf 5302181903) (lf 140204713140411)) (node (node (lf 88521223348365) (lf 138546787434574) (lf 88521223348365) (lf 88521223348365)) (lf 66524279119913) (lf 136904298930377) (lf 141304359002361)) (node (node (lf 8265006124671624773784) (lf 900805692213182492) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738221912093) (lf 7986815079) (lf 3162395))) (node (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 1116992771199516706) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 106115557171361) (lf 204517485223988)) (node (node (lf 47832447000599) (lf 3211639) (lf 47832447000599) (lf 47832447000599)) (lf 12483739827) (lf 12396716473473078771728) (lf 9445872513900345131228)) (node (node (lf 7010483411371519295630) (lf 131948911804420) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 136901614297241) (lf 1810589) (lf 141303956250849)) (node (node (lf 1368103) (lf 86866653364254) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 57731273269289) (lf 3424553)))) (node (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 89464347790445215167578120) (lf 1134999473395925026) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956087) (lf 200119438647340)) (node (node (lf 1216014783430770703) (lf 3178845) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 62126769446959) (lf 109956397858850) (lf 62126769446959) (lf 62126769446959)) (lf 1638599) (lf 65427854778423)) (node (node (lf 101715631349909) (lf 86868263944196) (lf 101715631349909) (lf 101715631349909)) (lf 93694038668630720082395158) (lf 7986683991) (lf 140204578824415)) (node (node (lf 53328528777233) (lf 1116971880478425104) (lf 53328528777233) (lf 53328528777233)) (lf 94902964506261946789871642) (lf 70925010329633) (lf 3522821))) (node (node (node (lf 891803995751956616) (lf 3424567) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1342104577880973346) (lf 819750793317302306) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 106115691307167) (lf 62129856700463)) (node (node (lf 97317584773263) (lf 3342691) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318524526737) (lf 6845808674) (lf 97318524526737) (lf 97318524526737)) (lf 1941713) (lf 113643749955257345633878072)) (node (node (lf 51129237069837) (lf 6845808644) (lf 51129237069837) (lf 51129237069837)) (lf 31339772813337) (lf 66526963769417) (lf 70927023743041)) (node (node (lf 123708011454623) (lf 83569729093656) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026805) (lf 9445746397715736690848) (lf 3440913))) (node (node (node (lf 9740205152083657228297) (lf 3195205) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 103915728511117) (lf 98962892029986) (lf 103915728511117) (lf 103915728511117)) (lf 96716463925156082222497824) (lf 141303419363561)) (node (node (lf 15944596496389) (lf 3375473) (lf 15944596496389) (lf 15944596496389)) (node (lf 132503030800529) (lf 1144046255204073506) (lf 132503030800529) (lf 132503030800529)) (lf 100949364644900102929432590) (lf 68727732019293)) (node (node (lf 8117414157133615939732) (lf 85764188897284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023577) (lf 1117015867454455960) (lf 141304358969585)) (node (node (lf 352291) (lf 85768752349212) (lf 352291) (lf 352291)) (lf 68723570810925) (lf 7449927751) (lf 3473693))) (node (node (node (lf 24740957888517) (lf 3440975) (lf 24740957888517) (lf 24740957888517)) (node (lf 131404458746027) (lf 900822184887795746) (lf 131404458746027) (lf 131404458746027)) (lf 141300197695665) (lf 2040053)) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (lf 93091568007182266614972436) (lf 16175079633) (lf 9445872510601273245884)) (node (node (lf 8191210140077751713934) (lf 684626310479413264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 101716973658265) (lf 53332690001999) (lf 9482770506747171569856)) (node (node (lf 56628540203047) (lf 1080950779503984670) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472877) (lf 66527500509225) (lf 3162411)))) (node (node (node (node (lf 4630814725) (lf 3195187) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222821) (lf 819749693805658146) (lf 101716705222821) (lf 101716705222821)) (lf 34638576148511) (lf 16980517101)) (node (node (lf 11745353871) (lf 3375457) (lf 11745353871) (lf 11745353871)) (node (lf 62125695672361) (lf 1080973869248479266) (lf 62125695672361) (lf 62125695672361)) (lf 99135164195684672269221896) (lf 16645021878)) (node (node (lf 7969822190145161576596) (lf 94564845453316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104730989123407757334) (lf 6376054807) (lf 140204310257855)) (node (node (lf 53330676293657) (lf 711652306290196504) (lf 53330676293657) (lf 53330676293657)) (lf 103916399648939) (lf 106390194929471084095537184) (lf 3227913))) (node (node (node (lf 40133315338245) (lf 3178809) (lf 40133315338245) (lf 40133315338245)) (node (lf 12483674283) (lf 95663283355682) (lf 12483674283) (lf 12483674283)) (lf 105015911243935) (lf 69826438094895)) (node (node (lf 97317584773261) (lf 3457383) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030849705) (lf 139646433148962) (lf 132503030849705) (lf 132503030849705)) (lf 1941645) (lf 9445854497302812360920)) (node (node (lf 85837127537679366701088780) (lf 138546787434500) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 66524816023607) (lf 12691900407449987498008) (lf 70926889590849)) (node (node (lf 106113677893777) (lf 1143997876691812376) (lf 106113677893777) (lf 106113677893777)) (lf 33539064504365) (lf 1941737) (lf 3162391))) (node (node (node (lf 11342651529) (lf 3342661) (lf 11342651529) (lf 11342651529)) (node (lf 8707709974640019669132) (lf 1144013269854748706) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 96718788228421268019740704) (lf 8892402629997261095088)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320592) (lf 44535523123217) (lf 70926889492573)) (node (node (lf 1302559) (lf 95660598902788) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 191323345494044) (lf 141304358904001)) (node (node (lf 24741763391493) (lf 1144000075715067932) (lf 24741763391493) (lf 24741763391493)) (lf 106115557187757) (lf 6912794663) (lf 3440927))) (node (node (node (lf 1206988891270258692) (lf 3178833) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 8781505959783715651726) (lf 102261426962466) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9445602264933595545776) (lf 16980549813)) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 132505178546321) (lf 115457138711701987074490430)) (node (node (lf 35736342749213) (lf 774698303697993744) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184553) (lf 53332689936415) (lf 3227907)) (node (node (lf 11745435815) (lf 783718697226534946) (lf 11745435815) (lf 11745435815)) (lf 139100905971869) (lf 16175145161) (lf 3391789)))) (node (node (node (node (lf 1368201) (lf 3375413) (lf 1368201) (lf 1368201)) (node (lf 6789194545579406164104) (lf 94563771711522) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216672799) (lf 1941677)) (node (node (lf 26939175837705) (lf 3490145) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 5772001314) (lf 35737416572945) (lf 35737416572945)) (lf 99135754527527676485861384) (lf 70926621139001)) (node (node (lf 1269787) (lf 102261426962436) (lf 1269787) (lf 1269787)) (lf 9076653869361651925158) (lf 103367511432038939215052822) (lf 2105473)) (node (node (lf 88521357631633) (lf 810731499300339736) (lf 88521357631633) (lf 88521357631633)) (lf 138001394393243) (lf 123710025179345) (lf 3260685))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307651620) (lf 1116988373152940066) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140200551833759) (lf 17047609518)) (node (node (lf 114910844690577) (lf 3309929) (lf 114910844690577) (lf 114910844690577)) (node (lf 106114751766697) (lf 1135030259721961506) (lf 106114751766697) (lf 106114751766697)) (lf 7449747535) (lf 9445854497302006923448)) (node (node (lf 85837127663781805736230924) (lf 6715398556030482104350) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953542185) (lf 15101272217) (lf 70926621089889)) (node (node (lf 123705863905425) (lf 783712100156719132) (lf 123705863905425) (lf 123705863905425)) (lf 68723570860061) (lf 1941669) (lf 3424537))) (node (node (node (lf 110511187435657) (lf 3457353) (lf 110511187435657) (lf 110511187435657)) (node (lf 25841409253391) (lf 100061329932322) (lf 25841409253391) (lf 25841409253391)) (lf 141300197744825) (lf 2007157)) (node (node (lf 98966516727957) (lf 3228021) (lf 98966516727957) (lf 98966516727957)) (lf 1378133375436873762) (lf 62128917192777) (lf 68727329366077)) (node (node (lf 86441664234464075638292494) (lf 109955994894340) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115288719513) (lf 16980386013) (lf 141304224751809)) (node (node (lf 11611218085) (lf 810734797835223070) (lf 11611218085) (lf 11611218085)) (lf 103916399665309) (lf 62129454243913) (lf 3211559))) (node (node (node (lf 11611119757) (lf 3277139) (lf 11611119757) (lf 11611119757)) (node (lf 26941189365801) (lf 105558351282210) (lf 26941189365801) (lf 26941189365801)) (lf 9445602263833815416992) (lf 69827109511271)) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9002857885867424759956) (lf 1810649) (lf 141304358953199)) (node (node (lf 53328528793625) (lf 837748699420704784) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594024) (lf 69825364418591) (lf 3350935)) (node (node (lf 1384489) (lf 864783491727163426) (lf 1384489) (lf 1384489)) (lf 9298023808193998979228) (lf 15638012073) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p57570 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2823c2c8d311b21e143c687e70f66085400780a08fc31f841354cef81522f2e266864a90432f2c4104ced920223aa675c093055e0312674c0230229339e0ea83c105e52e865d087e699cb1264671cba30c9523fe41088ff0fc9338615285dd0c4e137464b86a699bf179434381ed0d4e33765ab821299b7235c3f44cd9842600241064cd786ce3356078811a99a72fa43254cd18f2622c42ec4ccf89b2189c65a4ccd8eda16c2665c62519692dfe0f68333081a2dfa664c4b5198f128c01380c2998b157c2d84cc3814e00140544cc1881a0cdc22b4cbf8eba158c2d8481f8ad61bb2189c2dd075e0bac1898c2b103d32f63d982150f1a1faa65dc0ef033a045247ec8ff11f92eb65d6886c99731d442c185ae96ff2dfc18b4cb791e2241265ac5d90c962eb44584cb3842632c62ec87e3120622c2657caff015532b62748c64994f329c1054cab8dee32a6480883e994f0c5c61587e2984f1f9c6138244962b2c5410a4ca58226140c08d4ca3885e09e2650c6150cad327e35685150b3532764218450993706b40644c998ea61b0264bc8f3192b2f9c3254c9381e2311a648c32316ea323e21182e4991b01ec5ae4c8b8cae1974644c7570c7d321e03e82d109e6032a640c07d1901320e27684b719060312642c4ed0192320e01384a499030b145ae4c7f8b5216c43ac858898fb024c15c8bbb0962032263dc2b318f307dc1134bb186f62ec263bc71f0cb931d633886c098e701ec0614c718baa1ab2637c07d097131b62b084b898d701f416080c498d303840174c67878208f2632c55d0b61318e167822698c31e143df4bab8a8a2eaa62fc7630cb93176595859a98b71c7c2cd4c5987420b9a62bc1f7043d315625a850898a7186425c4c5186f604625cec5611739313e3358508989b182425c4c4b9616166a624c3c505e5311e2148324988b1fdc1204c438ebe310633486c0987f0f046194c3d8e3e196a59fc785167d30ee4818896987319343fbc7f711fe234261bcb1f08b130d61e38c3388b230c658f823c985f14942cd4c2d91d630ae481882a9853108c170831e8fc32f8c3f1477f8efe1f82400c80112061fd25a7cb4f014d309e47887f898370adc60d47d98f1a1f62612c7550c7d308e06484b10181308636386e6983f07e41124c1d856a306e0fb822291ef1e4447b4c198a42046a60bc41104c91f463c687d0982b14ec2544c13859e1972608c7910f69303e0fa821e981b18e432d4c0b81c61a1c0818c098d5a301e3e188a111e930160e18c038596032a600c7b311422362417c8f1105d2ffe3c687b297fb0f541734bfb9786192a5fcc8ef11a52fde1348be30f551f563ea87ba97eb1eec0814bf38e861aba5f8c5fd04512fbe3258bed97ce21125f5c5ff09492fa644e8be791ae23525f2c89d0b35201e04981fb005d1e263c4880697c7240c4004be1885a0c925efc7430822115a5eec1c106be046a5edc3eb0e9a11da5ecc1bd02252f5e5e7859a97ab15442ca4bd38af2166a5e8c59d179f1ab45e6c8ef11352f2e47f88ec97930f5c11b466d8cda0c125e3c73f0c992f16292873f16692f0e3c888da9783240c4754bbf87ce0c125dec40d0e8a115a5cfc56b173d2eee04982b901812ee634386ac976f2e0c1324bb5908e227e450889e91df23c44774b83900e2e0c22b4b7f88ae2c765bf882a8f972c743e54bb38fae23c44424b87837e2e1a5d8c1bf02352eae06d8baa975f192c4008bad9206233a5d5c37302392ea62d48ba78ea216225c0c17717012e960db805501812b9657287e8974721745d0c8f111a52e7e1fb866d0ddd2e760dc84f10b612e6e0d18b998b0616aa5cbc4eb09492e561668226972710ac1924b9186ea046a5c7c425055a08c41394b8d8cf607841824b8b82aa05341f28128971303bc02b8b878a7e04525c2c7b11707235c42247d592061f525c0c0e9081a058c22b87d516ff240c41f4b7d81ca05ec0af4b7b829a05541ec812896f323fc4104b778bfa19c435e4b7583f20c925b9c0a916e3133c3d58b6f920621b25b6c6730ed614f435d4b6b89e2156429e85b096d3028c57f849c8143028426080aa96cf156429d850896cb15bc26d8b638b362c2c0544b61890e135c24a4b5f869a00d410a4b5d8196006c0634b5b962a11625acc6ad16af1fa45aac8d711e52d4e1508adc96a30a640558245169f1eb45a6c8ff0fed2d2e0358b4981562d1e00c87ad168b23fc3c04b439106147a5a0c7f915f2085259fc8ef0d592cf634086ac96770cdc59cc6890d592c4e58988ee966f134425c4b358d5a147c4758b339206220a598c3eb0ec61ba2597c7eb10c322844304b2d80f60552578caf10ded2cae3c888a296531d243294b27812200ba592c8d70f612c8e3e588ff11312c8622a8b1f8fee2c7647f884096370fac3b186ee96330f1c1224b17819e042258ac7e7162723c44214b1195da166a587c05b09492c3602984a496171ec446b889c9613165c25e859c960f06441a68458960b210c22c4b038ec216c2580c0a909322bfe42e8afd91e21eba57dc7af15f323c43f34af78f5a2bd647f87ca95e71bd4578c8971203240c48047fb8f121fea577c49f15db226c575c8f110b92ba60828ae790be2b9646b87c095c709d4570c279084a08d256fc29b15bb193425f864495b70ec4116823e95b30a3c56bc62f0c95) (ReplayFast.packedGroup 6 0x1745d84c8580aa3212649c35f19252b6e1408ada971306a45c44e3f857e38fa71ec0511c7938be0e18e2e981f0d746074549837e15226efc36b1bbd346e1628d1a9af7069c6bd4b978bee2e5a614c355185130760298c1c96ef0dc45bb41f3839a07ca0f8c1cd03e12db61b68b6c9cbb10a41394cfb99f6042272dc42f02cd3966699859c9caf1da43604d518c2613cc63e8d5092c3391c4b04e55850628d2729c2bf03be08a2724ce490c85394610f85bb044d393e7238a8e97ef2fdc0544e4d872e0b92605c33d1815392e0c780a69c932364430849e9c8f00042d9892a925324a40008aa09c8b0fb4721c07f04b124b64968001154939060128c22922b24540008a1c9c7f07746b9c3e704b1323e1928c8f064521766b9885c97730cc45dc4b3986762ce271ec0f1100d38ee3608e398d7a1d4c34c4e37804e032271ac0d5027d38ce1f3842908e938c63b68dee9c5f1db427c85ac9a5713cc2fb8d2a9c5b340c46c4e2b85ca0c82607c2b3181d38a604180a295fb2bf40834e2787da12bc12c4e258eda13bc2d647e79c4202943d788f10fce217410a8e23802e127a710c00f0022387e10a8b2f093d37166e280aa9c3b109423a4d89802a00346c447b191ae1ec270dcafd01fd386638f85ac9c2f2bfc052454989ea15242d44437886e0b5270ac5290d0a122c3568e1399f22eca708c5710b35383e573849c8f0f1e1c00c4e0d8e9e1a62705c225005204625c2cb8508b103fe084851101fd38262fc81df1835381e17083029c0b02540b6481f8d8e207a701c07f02a9380606681549a131d9c68048a3914634240844dff83f200ba6fec3f11bf715ac0aa4df989f2031a6fbc6690b8537d621983f108f137ce0da8d009793094c5e482589be310ec1924def8bf219726f6c35d03ea0c726f5c42908ed37a62b081a30b59379e30d84b88f3f23343cf4de58ed219726f1c61b0ddd1fa63f282148f631ec43f480ab1bc3003c10a424984f2092413d4ddf8366035c08b4cad837632b26eec43302d9376e1f484789bb321142284dd7835a05b23e1c8d711421fa43e18dd5842a004c0844dd38bf20b341104dd1885605b26e7c3e71b9b078c12c4dcb8bae084a6e4c1e30c2a17d46e3c6710b85235646a864a9b8b00340844dc3864a09c419383571b8308c41724dbf8a7a1afa6dec7af1b7723c442e84969b7301ec2b081b902a936de36386e89b6b13842ca4db38bee19726d8c43f02d91f363e6882391e2208a6d7c54b0b552c761f68150862f0c5c58e84509b2b077c6ca4dad885e11d26d5c2910c5a192a6d4c429084608da6d3c09304f13696207832b08a504e609d800d0271368e3b38da18bea19725a7c61d169d35c62f38d709687240c5a14d9f8e9e18e432a4d9d86e2014c1144d9b834605b26ccc5990a16167262bc2ab18ad365e24f850d093136562fc82c3045135f62148d7c9b270b941934d899b1202aa657ccaf0939364633d85c2982713cc6094d8f89b606640534d8d8caa12bc32d4d8b80ba318a6c4caff093d360e2ec826b1b0622d2441c51f1106165a444c8890a3d2bc62b88af10b35361e22b8b85198536160cb8c3a9b0723c44024d81833a35326afc1f7012e09e2699cb0b015530ee28f859b110730ec4414907862e17646af8830906b20d42e885cf1a660c5a41accb70dee175c4838835062d2ece24e800b0929058e28f8bb302c535fe0f78cb4996f147c37b8cb711092eb60448291099e2eb43254d7d8c7609e26bdc0ef1af310bc04b816c9a5f0394020851f093a34bc4414bc183de0cf4458c5d90d5a2f044584d7782fa03946b64c2d985a1ab26bacc2d062120d642588349ae723c444d859c9ae3122c24e4d1b836e346a6b7caed0b2935b60838b338a3e2ccc3dd4d6b820a005424d4d698026005c0828d6795ce126a6b2c213165e12726b1c7430d59358628f85d9110e357e46b88b69abb0b4432e4d5b81c20c825aac6330ded235646a8b550d59332e3458cca9ab317441074d319a62133a6abcce309393556669859a9aa7079c18f4d518c7e195a6a7c293079211626a6c0d70225352e3268d4997da11423c9c2b50f252dbe2678b6f112d351e2cd8bb508ad35165d082149057241437b4793812a030216ec3af05ba114441f879310560c3c28e83109a872c7c1224d4195ca0422688c3c301a2344269fc56f0b35329e0f4827f194d34f6036823c9a770b7419886891a730bb441086a88dcb1b9447ec8fd113134de68981049a6b062c2a985969a67222c41a4d3190da34be4818858969f0fbc12c4863831e0f340368b4f04891e463c888629a5b042457ec0ab0f7f2bf43df4d239a460422695cc830cb92d1600c8b4510b534a60f3802e9a4f2c8c09f4d2587860bca691cae7093d348660386aa9a3f1aa468ec82105e5346e03c80ca9a230bcc68881029a3323d43564d178386345616580c89a270bcc688cb790f79343e0bb83c308b1343646986468f072b9c08447818f061e0400c4d0b80460074064485f91ae217a5a3cb470141222e28f8791111534263c887c49a0f03cc5c94d058326041a681c8a10f8534062778c6499ff16bc25685aa99fb1cbc315864a99f700645a287bc99f32d5442f4cf799b6085267acb2f042933ce28c86ac99e31cbc20a8cab08ad304603e8cea91b708c41d447b3969a1f923c6c8db1822)) (q (ReplayFast.packedGroup 6 0x1db473682d10b0612dc6118d0b0cb2007c31f8f679cb610bc093847b073a09c27b2c0531a293d8e0118c228f6300d43d84f038bea3c0a7b0c0e11de53d7e1fb86ee9ebb07b46594f5b8dde1b9c7acc3db0d993d5e34c8f558856059c7a9c479063a3d461cc81269e9f03742844d459a8a192a666c4ef199932f665e80aa9e9b17bc01a83510a6a3d2e6c48e211a593d2636882f29e8f1aac36886d504893d1606c8cba9e8713ac2fb8020953f150c02c80d903663cfc08a85b90056249e2a18059094d12864938001153d0086254802109413d0633785451e7f159c06c85089e7b0fb47014d33802234cc6da4f3b8efe07ca79cc3790a8a3cde06c81b31e6b045c00e811c9a470fe437748df83260d3c29a8d890212348c3e0801111bd2fbe5f784589e670b0c7048ee7184a195a798c53f09de15640da80d91a0216a45c487550b113cbe29f81b501b20472796c06901aa2d22795c0d917113ca62148c4708ee09e4793c6ff0d293c9621985830e3a11e41ec83f10d953c8e29e876b06ee3c8633786c09c8b187c15f81df1c893c7e33a8e889e3b034c1a481089dab187c76a4f1b83c23aea78cc28301553c5e1f481549e2b09c4789ce4d08ed2bbe57785949e2313840ca853115de36d2787c6bf0a021ae2786c1f906ae0892785c4f90bf20b3c2d680c90eaa009404982230c7e16fc32b4bf186ee2fc266ac36319a93c263d780a49e0f17ec782c76b18e93c0e3b386c09e03014c2fc81df018a00941114df985a237e277fc07d12293bf614b82851406014c63e8a3495ff2bfc0554efb83be3aea77cc55f0ddd3bde1f786ee9dd713bc7754ef595ce39e2779c083005d3bc60bd80ec9ddf1afc776c5b90d753bae16686131c613ba632585cd0d593b9e30982c31bdd3b9663882129dc706e46464ee18bae126a76fc2cd1bdd3a8e27a8ea298eb0db463a4edd80ae2e4276dc4f10386320276cc64d0b8a192258ec07916393b5e1ba85ff1ca53b560ef85c29da70b4427b80c9004e22d2644cc890cad3b462a085fb06da310a767c37b04493b361e5813e9d970dec6ca4ec986ea0b3475d4ec784fa1c7c6f74ec58e3e1b02761c6691d831d7c7444ebf893e3af65d186469d7708a400f82209d73067c093816e9d6f0694048816c9d6b197432b87490c7d3ace0d88c8c9ccf06c47334af38f1222722bcc579082a2bca758c051037a0322757caa706a2280a756c4b10cb93aae3c387cf027d3aa60f5820e9d4f391c5514ea583ca170a6f2c5f51bc9228e451859a9d47017c0614ea18c46334274fc6110b853a761bd86bc915b19a44564e9b842e37ba74cc1df169d3a5e02881bd18f91ece3d9823c9d2b014c2fe8e9383c2307a748c1df18393a3e19c883c9d130fc47444e8d8ba6126a6a8c2d10c2617e40298c130cae1d5c31f8d5108e231ea745c2d11bc93a262b586ee9b8f07846e34aff95fe22da743c05511693a160db80c69d07075c3f4c7810fd13a060e1876b0b6139fe38f8d009a9b06c46a64e7d96ae085273dc07d16b939be0db8e6e9cf300e40844d2380760d3c6914e778122067c0614e7580aa31f2651c097194539ce04b802e9ce30a246614af395e6166a737c07b1cdb13cc1688b5c917b22f42f84e6b832601ac14c8d2c9cd301fc6294e6780f63992585cb0b0145399627982cf16b9398e0418d289cc31ed4055490388de1bba47dc67f0d5923e6164865891e317fc03184a691d30b246d148df964a02aa46bc4f500aa128a466c05b0c09232600d801f04e9231614a820e917701e41f9825891731fac10a48b7893e172424b48b58bee13dc25248b383320a7c05546058a82181425348af95da125a456c75b0d8122560668780907b07b41094003907a000a3edc83d0fb51ea641e87a8903b20f440e4865912a21923bdc8950ef5215644a88548f9322543e44893912a224a440c8cd11011de64668778915723344644853919a214a408c8cd10211e9e46687a68fe723343f9487f91d221fa439c8e910e51dde474877690a323a4428479791d21e5a453c8e911bd21f647d887c90e323ec438477591f61dd2427c8fb109d1e6e47d879a914323ec462481791f6205a43dc8f910f521be47c886e8f1723e43c5477391f21dca3eec8f90fb91f1e47c87c68f4323e43d047b791f21eda40ac8f910291fbe47c87ee9097212c4534869909621a2444c8a11111133e45084ce8efb22843be45d991ae1762436c8d710d91e1e46b8786910f23c4443487991e221e2433c90310cd176645b85d8915322cc2ec48a791761762452c8b90bb1221e45a85d88b6b22bc2da4885915a16d2440c8ab0b6921fe45485b490fb229c2da487b914a16d228fc8870a3d21e6442851e89fb220427e487590fe13f2439c87d09f921c643d84fc90df21e427e44cf90e6133a436c871099d21ae43784ce90d321d4267486790da133a255c86b0955219643484aa8f1f219c255478b90ca12aa00cc78f00311df63c5801880071df4001477b8ef6000a3bcc77900051dde3bb80028eeb1dd400147738ee6000a6e1c2ab1b852f063438bc0906b1a2c41a4d2f8a5634ba63cc2ab18f10b7620182dc975b13745d64ce18e823382189c403062538562f18e149cbf13b42544cc9895a33225efc18517bd2ef60c28bbc960f1d0c5834b5f853e2d7a673c33f19cd320e02a8c829763) (ReplayFast.packedGroup 6 0x3eae00084a11f162a9c02c8f43154a0dd42ff8c7b0042249c274802d005624a4728811b0e7e09f40d389e70ae6166c44e8b251986021451a4f8b8942000454f89c900d201647a18aa50bf619bc1bc8021124e3ea436084e90056280c38f8929023600d415181a70156279c3da857318b937167a18001154a00cc7d58aa71f1637145014f8b80023eac55380331e862a942ff802109d23e2a7d5c0331e86000455285fb0cde008425684af09d214242e180cd03a604243e087c519b62cac6ea8a03054608542f08aa29bab24a433785fb0942016c1bb88cd0d8200b401580270e3e1d4c728859b0b0a11cc230857302da279a6e2c2a30bd637143d887af0f822be46ea4f9b8002280a7c2c4e90bf6008278cc7911c8e29fc7238985094225847278f1909a2138c2708aa507562a9c49485291f4626a47238985006e391c25083ab154e2a8c550848b0d0a15643b68ccd0b4e06ec0d7856d1392279c06780e5166604221d5ce5707553c664b08e4f006e391c2508f190a1a14ac29489a9154e3d043378e5713923ea4552806914060a8c2f680ab0f5e2be45758215002e126278cc4a112c2391c7d58aa71e322a942f48f991f0a26a45518f9b1542122c70a8685140615640e08bb30e3e16ac76e88590ada03845a14f199c8e25847d58aa71f0a26a43098f1914063e8c2f78e4709422a8c550848b1c2a1cd4714871f15520a5433a8a1d1f5b159477b4f1986ea015c7758f189f57391c7c289a912c219bc72b8aa51f523e6c5014fa986f2015c2fe8fa79d3a1b043a9869919aa07e42398e509f0b258401b8e471f0a2a9c7d38aa29f331cfc7cc4fa79c8e128424586850bc62ecc42f87c111e6042435580cd019e197c284856713913e1607b89611c8e0eac5528e471f363e145018fa58bfa3c8a1d5c66f0c2617d43b485c30d6e1b0463a837706c2079434c82e3058e367c6f28d8d095a12c438587150a12037c1f6847b04aa05041d582369caf19bc2fa83791cad3e8e0e08fa18ab233327cec0d91e793e3e06d8a48928718e413b479192c2000453f8001130a14844a18a03006a1e4429d85430a8226a45538f8f00021e442a08aa70a8626a429d849112862614501850109d617dc30985c303a63e727cfc5711656165a7cec4ff0972019c01a80010a4212843c78aa31542229c42885e50d0a12047ce87c30fd21ab435580d30e6a199a7cec4a100022a8c34285e509fe12e403380350a4209f414a865d143a1c7c73486ad139223cc06787868f2300044c28943140614843c88aa51f370a8c00084a1151e2a8c27185ed091638a27cccc9f1766144c28c8bd68f23128400089851286184c50180350a0213fc2908a8f1546179c24587911c52134427084b9154214f43b68aa70d0a3e5c29f87c111e626a408486ad0d56033c36a8e6913913e5e66d885f042a3e5600b849a8dab019c0008985006a287404081d71d12085455486d18fca1b4436a8b4d04891f0e47987c311e938a601a8e21195d1e462508001130a250c5518a8f0c26280c28084ff052a28743c8853f0a8a2a8455384e11c2a1c7c39a8e288f2300042508943130a280c1448a35052a287413e8a8f1546179c309848f006a140427f8521135201943c88aa70a9e1a14277876d1cd219644e48639019e2aac08487c511ee1ab43908e299dee2aa23c8c4a100022a8c24586130ed217d46f28d9f1b1a1344555862317661a2c4308791114a079c7144f9387d20c126e2c0330f621f046e24e619c423e1c7304f91852a08524a1c001130a14844a185430a7e15141ba8057154e3c6600084a1151e2a8455185e309c23854342848b0e3e1cfc5d98aa510c217e41668b950c2619540f386231149327e575885f113623cc64f4943800226a429080331e3214ec2a08aa712863e3e7c58aa49f1b39144e44f8b89422a8455184e50e7e17743428f870d5a1f1447a8107113e145c2cd4e2980661ed43e28107021203840068e29005d250e00084a10a822a9c2ff805b092213fc29084eb059a2c3c0168b9504460d741b481d30b7e250c52484b90f82034c03387871f1312043c5884c9e3300044d48f19154a3e2429e8aa700660004280852109422a3c55185e309c63854245871f0e662ecc554885f0c363a243e08b1713913e260008f19154a26a42908f8580660004250878b151e2a84551888f09c6177c2458bb315d6217c44d87c1020e042428b8015019e3c442cd87390aad3dde5b48291011d3c6678c8eeb0a9d3c6616685f9000226a41bb8ebb0c26077c7bb84d11e3201ac50e4f199dd63c6272ace551439250e78e810701ce250a78cc033059a17e400085010a42153c1bb87691f0a3aec35c867d03be3e2409580cf038a04240ab87c1164a028c2558a1d0f523c640474f89894227240d089e701ca041c3e28aa3151e2a84245857311153e1e59588f7193d07761b481dd177d3e161bb82cd0ed2363423e86b90e2a1a64214863e9f071cfc2cd4f818d0a1ab27bfc30506060d541734f7d81562bf43da851718b93dee57e851b195d3de63728d989eef3b7c3b687690a9d1fce1758451070e103c20982df045e1fcc40c4f7581e204627b9c1bf09e2014403d80d919d333a40614f7180f6159c25c4f6f8c421bba7b6c66b0ddd3dae06f850898c717e46314f63837a01441658f631db93da627880911c5e))) (q (q (ReplayFast.packedGroup 6 0x28745d987a900d60a540eb8aeb10c21ebc3f580a5041e3eae0f5808e9f1305b423c8f238e021a523e1c9611c8e26140b88f8912523bac2ac8aa51f5626a40bd818700663a9c4f389c91f763d5c55586251e463e3c72389850942391450e829d0f862a3c245852b17662bac46986470c961824305871f1e3e2aa2791c5db0bba3c8c5534fbb8942391c7758aa5130a391450e829d00d612ac3d485210a0214ec3e18a8f0916177c5d98aeb0f5e234c052808f0c52191c32586090c161c7c7448aa89f573e244948e4702e20dd402b853f1e5e2e444e480ef02ea279a7c7c5ff1f1b13a40104f899c8e05c40ca818313523abc4f34f578eb22e6278cc0ef0a7e19bc1bc876b0d76046c67f801b003e160c7ab4eaf86ea015c754c0ef194936262f08ea888c3070479a4137826e1ec41948e47130a11842688d891e323abc01085f70bf616e45528aa709ca24a4796ce47140639545b383471f1d3abe7238eae9cab391c72a8a029e33134472389850bfe008429d892909ca2a9402d8f8c9b13118472389850f86393c6c48a0309c61384552892907563e8c78c4e5586a226a26c4ce471c9e280c2708f8b12511f0e72389851c8e393c27184e1154a3bac49444619c8e26142308d8912c23eac723832914061f0c5538351068e26a452480590cf6036c08c85091aab00ac25684a28f87391c7a18aa5054600d424885fb0cde008436084ad095e13a438f87530a12170c49481d31aaa1f0c4d48a9f01b627245248f891e59355672384a11d4e178455586250ae235525f4cbe90b353626723898508c225847d58e47065212847278a03006e362429585290a4626a455389291cae3cdc33785590ed6070455289c90a121aec67f82a30bda01a406d80ab14921ebc19681d915f2083c0f38aa314ba07ac66b80f10d2628d400d8589085e3d4c72d4d899c8e0ca472a8d89154e0d441a389a91f7229226c4c0371c8e0ca425083ab0cde2a9415185ed1b1226a479b89c900d232bc7bbc48b1545362601b8d891caa391c19484a1068a29245df80dd139201a465780ab0a363dda7dcc67b1f6f036c5df4fab9c8e3eac757c5430a823abc4d44fab8a02140c2908e47065225845018e4f1caa2efc5248345068e26a42a28aa6977f078c5df4e55806a391c2508ea70916179c50e806b052a32ba230ce47130a39542304f778f7e04026eac6610d492c460748b4288c3391c19484a1162217fc02d8021094e13a401682250b822584494846113523eac7d48525154d11861948b110bfe016c253802d044a078472380210b8239444b08a49095a14240668027005613a425087c3069200cc5538dd50d82226c3a9846108e631842c2810102da03944f34b119c8e0ca42508fb712c2393c552803716222a9c29485e91eee26a402b8f37139201a4753848b195e09f41488e5103ee28d27bbcfb70942391c4b08aa51c9e0ca45888aa70bd214a401b8349149219ec753848b09562ecc3d48aeb10be226c3e08fb91252156428480cd01ba04044e480e500d23ddc6574fb98e7e36642cd85510a2e142406681009623391c250866f0bfa3ea43608f2313521c7c3a989290a563a9c24585df15562ecc2b88b109f6f391c19485f9059a0eac75d81e1154e292419883491352015c5ca81f914b9395672a85ff0a82150c28085031c8e0ca402d89a9154e0d2452481e1171a0c0411283d503f20b9a7c6c5ff172e00b45ca4e559c8e26147238e551c9e2a944b080370a42391c2508aa30916177c5d98aeb0f5e3edc055806b00d23e3450e4fb78a02140c7238329053a0a4450e8a350c3e077c0ee85c318ae29242fe8057154e0d244d44e559c8e17e47758329059a3aec0ef81e112c2393c01b8a490a0214842508aa3143a122c0358fb71caa32bc2f18aa70a8a1da44d48fb50d720cbc31f869314b93ede166832903ee31ec00d801d00ae26a42a7832f0ed22974214847704e20c741cb82349f6b0b342fc8d8c9f67036c08c4fb1834211d27d7c0e502013e2e29f853d1e3326a41a88aa694ff1db432c4943805a0892490c65f0d551e462188942826f1e4478c81370f6324840008a7e826f3d0c24884a112c200044c28aa50f621f0c4d48059153e27240348f8b0a4a24a42ac84e90382008425185b10b52176c2ff85b90056009c3ac8a0316ce046c2c480350546033406d845f1492059c0ec811f0fd2085424087eb10a21f444488135026e0f442aa4f8b80022a7c4e4806900b23d0c5528491154e17ec33783790042249c7d486c10d7a134425684af005a00ac50187530a12170c08d803505461a6406680db03a6118c055831d14922d243d682db09022de417582ef10a60f4447086628f871284293852d12523e1455347b19e8625840008aa5130a12443d884d109ca00842ed85ff1252280c2fd85b70b72156401a82a3154e12e42848067019a1f0c4d48059153e070406d84a3139216c42d48a490056009c38f875903b2046c2c482150fd2117c3f587ed0902059c3e888f710a2047c3578891026e19842aa47c3819a00044c282a3006a1f0c08487c119b608540ec84a10f1e2a8c45386850d5a1aac39986669b8b10c413c47b19e8600045528dc513522a7c4e480691f162a9c7d58a03006a0a8c2f580ab0f621ebc3e78af9042a074c00981d914920dac06d867b060a14241d68551027d) (ReplayFast.packedGroup 6 0x3f12273c9610002139c0b88a0310ee393a501c96100023ebc5018f771f7e2a9c27381711f3639544d4803b143a09f416882b9154a17bc2508aa3146a122c3428fc2943b139c0b88f7709e2342c250896100023e6c4d48b5d00f627240b989e70ab23da40488c23003e3f045528fbf154e3ebc50185ef007639546408aa3143a28d424586851dfa3f0a7e0cca31af2160c31d4faf92c2000427381711eee3e6c4d484f100a6345c601809100f6279c0b989c89f3715642788f9a9f17340c43081050a36126a7bbc4a11f163ddc727852312513e2e4b0800109ce05c443bc87715453dde7c589610002139c0b8848f12523ddc4d480511d2e3ebc04880ef194a00bc1af81fc9f5f258400084e702e2279c0bc8fc913913dde4b08e4f09423e2c0008a031252139c0c589c91cde2a9426f8f771f5e2a9c1a8873f1c2a2a8a7bbc5ed12c200f400084a11f823ddc5d94fc192c2000443087eb1f9e2a8a7d7c4e702e2258425080011252062c4e4807b1f5e393c7c58a031cde2a942f684df02fe279c01e8fcb1f820ce40738fcd020a2b9c5d94fcb86c23f2a7e6cf7709413f2603d856701b22dea7e3ce7d0d593f060008a5c9f5f159c00080cd01a605541f48a489f17258400084e702e20b2c7c5805318460244494817f13cd3e8643088a49d0715043a986930bf60d8435f4e5791e61ab270cc42b02cd2a862a28e5689cf3a9c2d984a109ce01542768961151e2a9c3428877038606f40db81ab154226a44e489e70a4a033c2b980e51c32280c72a85e51cf21eec3e28b4311ee121435688b50e7e2a9270cc96109423a9c2d984e710ee06dc4e481bd1352033c2768a8f154e070c55085250356279c02a82cb1f5617fc5528b0f0bba1cfc0168c0b1ca20d7452e4877894216cc2768a8f154e1a1402a8ed318fa320443b8aa5146a28745018efd0c5217840f581d71c3208343f187ed19a223dc242850d0d5a128c39f853b125138661948e550a86329401584a2951f17ec2a0802090ef17fc74144e79d4e16cc2508961151e122c7d781c309e23efc6408aa7143a1a142f18e19140600f40eb84e713523a5c29f8a351f4207ac13f8aa51b1218a465844e792c2128475385b3151e3864501803d1f5e3efc55385290bc6070c2788c81143a162c3c588770916026c1a88fc70f82217c7cb849d1dfa139a70cc4a11d4e16cc4b08a8f1f5e3efc55385290bc61a142ac84f10386122c1658f8b00a6345c01d8e41012239444f3832901ca38627d7cea7094216cc4b08a8f09162a842918faf140600f42f38fc1037a06dc0d589a91392279c067857301ca04043e087bb10be2d0c24e868509be2a9c7de8aa49f833a9c25085b312c22a3c5508faf1406179c01e852309163f0455284df17662bac42f886111361f043f58fc906523f3c79b89a91caa3f345534f3780a23cda7e6c3291d4e12842d98aa10f16223c19c8fcd14ba3f2c4f34fcf8b6609f415c82c5146a28740eb8d889f9b15cc072859b0b2a040439c80cf0aad3f2e048842b01e605b423e87530b093f2675384a10b662584547848b1f5e280c2f385231f822a9426f8bb310be1f0401e8f99154e3f1c4d480511d2e151466b8a3514ba18a40f5828b0d1e32ca7e3cea70b66042458b80cd01a62724524807b1e2f159c78b4fc19f5e3a9c2d984f305a2184c6f28d0b154e3f1c1948fc11ca93f1e75384a10b66258416884f30c26379455386851902287473789c91a162a3c7d78a030bce00f4291848b1f8e2c5c4d480511d2e3ac46528a3501220d7c13f89e714ba3e5c2b980e90a3d3f1e25086850c26179c01e8523091616cc3e087c51f2e23dc13f86ad146a1c7c39486590c722aaa7d7c4a11d4e16cc4b08a8f0a46122c1658f8b1f5600ec55285df09be2ecc42f87c11f8e06dc0d589c913ce033c7d74fc780a612846118e41012239444f383291f8b03940834fc38c5207ac6594e19820e1eec3e28b4311ee15b470c86ac9f8301446524f9b80a214fc2d885a90eb216240778091194a11bc61149119f3624427dfc1c30ed62daa7dec4f305a2184c6f24fbb819e33ea7ccc4df1f313eae2798d509f170b2c02989a91e9f06f41ba8f3798463cb60118ca49e3303940814e83859632123e1c1ed04211b561ae81f91a0d04de09b87b112c2391c4c2817109421f0c50180351f7624a42ac8ea71f7a1b544d4853f1f422a941518e83151e13a402c80210b62128c2fd85b90eb212140158aa715562f7479686850c4a3d7452e4e838942391c0b8853f1f422a942ac848b09c63a0c4e4817513ce3c647ab8aa7155614a4393862519c62eca741c4a11e723cfc79b8aa70cea0ca470a873315511b560b88e4712c212843e18a03130a3eec4948ea71f7a12ac3d4878f10a2156401a817b030e279c4e486d51f423d5c7a78aa515560a8c34586251f162a3c24084e9004216dc2dc84b916ce019c03f80cd1d0628727c5c2a3006a14ac24584e319663eac3f346d59c8e3ef42ac8985006a128429085030a0214ec7c5853d1e7a393c5538a1d09161a1414a81d71f2e085447987eb0d5a1aac430871f176613442718aa50c261b5425c4fbd8bc2179c5528a8f0a763e827a7ce4706a20d145538a490cde3d3a7ddc0351c8e05c425081950306063c4d489c90ace3ce454f80d9154e393c79e852509c217bc753848b0956)) (q (ReplayFast.packedGroup 6 0x20cc48e902786ba07e47284833a03e16cc0e681d10002038c20d830f1066340c44f8103026616542b9892ea04716cc00083292046244c1658e5103f22474812c33d065e24d448d81e117e1408e7f2902189a216cc0e681cb0002391c276900d0bda0114107901b8fd621847e990029fcb19040588c05000216cc498806704fa031406084d102e206ac0de81b7121e242c4868ff9123240647ee8297122e406c80f8fe506a20ce41a28935123a246c0fd842907ce09e423b87530c75407e2d980010a4e24ba7f2c4d1180a00042d98931039a072c72384ed0aee40342f680451fca084280dc1b7121a16cc00081bd121606ac4878c051262019c194847108ce406a80ecb2f0421406e0e681cb1c8e12b425784ed0aee096480685c10a6217b402286ef04223f6c3f58739113e34d280cc17109a216cc00081f71ca20ca41b4837706ba246c49a891d01a21cfc29980e3202f391c804c1030aee317662e87c49ff309f42d981cd03a2000412d82850516245c48981df1d322fc47ed89350e6a154c299859d113620bc5e485b7044608a40fc8329123a038c20d830e8163301400085b31262019c00d8093004a24646fc80af1ff202c449982850516245c48981df0c3e3944233825881633fe40338c05000216cc4988df9037a242c0588091121e024c48c80270036026c0e681cb172e3ef46a8900d126a3f742f78351008a09fc10880730fd61e64681887710dd3fe60338c05000216cc4988df9036e24340de890b016205c4048890f1c8e15dc0498919004e006c04181cd039639b44998b971f7a354480689351fba134c29885ef06a201141068fe58fd6340c44f810902661652736c5b3000218bc26c8aa51012227c2678fe50b66000425185210a82166c39f89349bf316cc0008091121e391c2bb80931232009c00d80831cda24cc31784d91ff22a946fc88091216133c804892509da404e2a184a2a01316cc0008fd29ff300042d98e6d1266024c48c827d050a0a2c5ae8917122612bc0ef8bc89bf316cc0008091121e391c736893309b2024c48c862f0aee009c00d8083154a2024402880b099e2be45e18df916ba13b47f2d00d1fa7121c4974df9800216cc49981cd039602cc16582c51fba245c60a8647041e08347ea804506a20d1449289351da2246a60ac5b30002176c2f684a51249301603385b3000213c47e98df92012020c0498e4712323f9449181c3180a39b40658fdd126609f4552880515f23e6c4858c1506a23efc49a4f9b83863e6a7f2c5b30002024c48c84f11fca09f41478287050224cc4898f01122d3f962d9800109e23fac48780931232104460b8fe5100a1e2457c884520262d740b881bf0372242c74a890d182a115c7fc89130e3e245c7738ff51265404e60b880b1786201457c85b30002024c48c8e47004e13c40e681cb015e404c499900b059e2e5c49a8fdd201a40561a685ef0419404e2d980010c5e403c3248add09aa176c49290118a760082807c5b300021d0439d89351ffa24da804c5b30002019c2788df91fd6243c06280c304fa05c40e181bf0372248c485890d1d2a403c48b8ceb05820b2448c8fdd126610447fa884519b630527fac5b30002113c7fa8457075a0f2c1d983c3126a1c7c3978937123e246c33890091271403e0338df909e2030c0dc890d000216cc0e18923018a09f47e9900e997f14f465f50098d8e18743744df980a63f7402a900d1bf2070c80481b909e216cc00089231266243480889170c2a3f62808cfd300ce0a4c807cfe51ff140362d98001124937e66fc8fd309e2019c2d981cf03960004804892312662d7413e82c91fc2245c3f28b4d047e0eb41e483c1126e246c3b0855f0cee1844377500b8ece2daa804c5ed00623f4c2d981cd0396000449180511fbe0a8448582110fd61fb44308bc312c2135480184c50c8d401e295892e9bf3015402980311fa613c403385b3039a072c000801b16ba3f744928df904fa0ae449989190bda083c3f68bc309ce401626a862f0c8d400e000849d093214ac241900190a621d27ffc53d0ce63c0a7fec55f1f893fee57282109ff3073c0e583c7047d3fde11882549feb1d041a784569fcb1fe43fa8af917c63f927f9c60909e216cc0008923038639b464089171faa157c25c4ff180a63fa27f7c08b0afa133a552c1cf039a2a927f6c3cb08b13fae04881ad01853fa604982b501893f9e0e781cd1fc53f967f0800112c213c42d981cf039a305c06180c5037e06b474a890b1f9a305448982b512323f8e208808b04c930562d981cd03960004105820d008a176c60a89249fc307340e5803100a63f7c1058fdc982f16cc0e781cd0002020c04980911232305c7e64e95865216cc000890b069e0d041a58335126a246c4898e9512393f7e2d9800100a601447ee834b12153f762d98001122524362d9800112193f6e2d98001126d3f660338fce9fa7019c7e94fd7803a05b27eac5b3000224dc30589329fa718247e8c4f11f9f156425c4fcd8b66000448749398b66000449c4fcb8b660004485818912193f26278853d1d013f1629e875d0b611fde3fb8adc9f5f1d043564f778d12039c18a4efd8976126a72ac55909d214ec2d84bf784f209ec1568234954b18bc1344aa3881e1a0c1884a1d811218bc0e681cf17ed280e04481cd039e09a243bc52702fe) (ReplayFast.packedGroup 6 0x9940c285771012227c267859b0a1a24ba60cc1df04b1011e60280010b6624c405d893300e202c4491806718b6242c09780468f2f16cc0008545126a0d3419b8913123a03c46ff412f8652014400085b3025e246415a8fdd069a0cfc19989351236247471e80f11f661504247412f9c8e014413e80010b6624cc3a2862f025e2b6432485db0a9a182448982c1122e40cc7ea80b309da40342f489350cd2170c0f0891b06562474078848f1bfd04be317832900a209f43a281cf039a2364467889f17c63f9c5528267205e3f342658447017e03bc60c859a80e316cc00084d91255011e2d9800118b6242c0288c05126202c449180bb1266019c0978171032206147e68091018613b48068c05000216cc4988eb3121a242c13e87450136391c038879d0f2e214481c8913008e0ad448c90290bd240ee7a08934a0532b6446c9029119d40e675980010a9a04b43f587ed10c22f0c32584c5206f120c24a412f8b660004097892a9fcb36644974eb38b6600047f2412f8b66000462d890b00a209f460289310162248c05d89330e8a019c759891305820ad40978917123240cc276900d1fcb148c4974eb384fa301400085b312621d140e681cb0a9a08343f68cdb1786211456e8ad908b2246411d82af122d15362d980010bb617b42f58925126a13b42a684a898b709f460280010b6624c40588923017624cc3a280f7032e407c74a896109b204bc7ee8161124a015427687d90bb617ac254854112691f6626c81cd039608343f587ed113e2f0c2cd84c90c9505862f68045106504be60280010b6624c426c827d0e8a0b0415a8917123218bc099859b09962a944058789178621140974133913a2cac5f38849025f192411d8458825b07340e585ed041902ee05d84f3000216cc0588923180a24c403389610c26400480684d3026603140658083012602440b88919121e15dc2088c5b12163acc4868fe51fba0a1c60b88090f12227c3ec884502c204bc0968599160e40d638f8da112693f962d9800109e6031404989191e0237bc48b871f050240ca62dc5b3000213cc03380bb0266031404989190162248c048890f0822258460289310aee032c0b88083200240342698613039e073407b901f1d2a316c48985f91bde195c38f86230b362bcc1364c5b808a3f92099cc05000216cc498896100ce400480684d30c2602ec27980b11246073c0e681cb04fa0b2416782bd122e3f7448c8c5b0c4640d44858e95032e407c022820b0fd61f8c681889f17c6042460b8fe704d2030c7e684cb033e04cc2ca5035800225842d990330e7a24dc2b284b898b716cc00082bd12320b3c7ee82c9122e09f44b09001201a134c30984f318b6242c819871f0e86194c2fa8934a06740bc3c488451012227c2d980012062030c0488023121e06142bb84110b36115c2908329023540c62d9800102e206940d8890f121a10441e38454a05f305c7f380c3205706947e650018c2613cc2fb802109fe12e262dd01f032e0d2c309800112c216cc0e681cb008a134c105883319b6176c2f788450ca624d438f875b1a9e3f6a05dc4f3000216cc0588923180a24c40e681cb0062014c02a801b003a01447ef8fdd201a242c29881971fca09f405d82bd041624643f587e31a06227c5f1810912c2184c26988330bb6400431184c918b6194a800cfe71f9a16cc0e781cd0002099c1348401080a132c0b3891f0b2a0494099c13312193f9660280010b6624c40cb853109e6026c4b0861309a620cc2ed85ef0cba24d438f874f0eb624e47ed85750b362274595885f1092353c03987990f3a2144736c00110de120c2438496906716cc0e681cb000208443f58d0310c202f6083849d0a3624ba058cc05000216cc4988067039a072c05880bd126613cc16880c7018a3ac40d5803100a60154485890f1fba403480f89611f7a134c49a85ef06a208443f58d031fca21dc80040bd980a00042d98931106600c4029805500a23f74806890b0a6240ac05e8e3309cd02f605e8e6c9c6716cc00084df0a6240b448c85ed039a072c81787eb041e084414b832906720d1448b891d1c66246a817c53109be16cc0008fd390c23f4c24e502d8bda07340e5828b041e1fac3f1902990c22f8c814849ca05717b460280010b6624c426f81cd039609f415c820f12321fac3f1886117c612744b09029898e2a92736c0531fba01548068c05000216cc4988031013605c40d580bb121e17b429884df00ce16cc0e681cb0002391c2bb8e6d052e245c039861f0f3a21447f287eb04220d146e7891a9fcb00044308483093d39b62f684df039a072c10787eb0fda218444f8bc3093a16542628551189a191a5ddc08b154920ce0588c05000216cc49880671fca20cc06280c3057205c40d58919121e258426c862f0aee022c7368aa5090a133c40448338162019c2d980011066242c0de80c105963f745dd8329194a03c448e833b065a408e49a8bab12352eee00085b30162019c419890b037a03041658fdd177624647f28c05126206f426885b3039a072c000896109da18bc80685ed041a1f8c3f68be317862a94325808b0e7e3f3449a80ef06f23292419c4d11fca00042d981cd0396408c4198fdd1c8e13b480685ed008a406c1064833a04613440588c05000216cc4988067059603040b881ab036e243c48690191232)))) (q (q (q (ReplayFast.packedGroup 6 0x246474a81a5121e02e67f3892a80f305c42d980011232014c05c80bf12460c6448e8bdf126630f403c8ff51d2a40940df82c11262245c3a2903080f307e402985b300020eb4633891703be0b04728822306ae16dc48d8259078601e44864ff582e202e400085b3017e248c18c891d187a2f7c499891908b2113c3a28411126206b47e64c678b6600041d683c107920ec448d8c67126d30f65ef80470b66073c0e58001108a1fec61e82c1122e090411e8c311faa0eb41d8891b18cf19dc48f81e106ae0b8417e4c3d908a1e2460b87fb000216cc0fc8053008e39441ab891b186231ac48b4c31839e072c6334bdf83f2014c02385b3039e072c00085f9059e318c812822306ae16fc0ef891b1bde245c38f8c3e863300042d980bf124602e40b88919039a07442058c310372067c0d88931121e242c74a80e3061e30ac41f8bdf177a24d449985f5059e0c62618c0010b6602fc49180531232011c0e781cb121a30f44998ff51d2a40940df82c11262245c3a29031078e30c27fac0010b6630f4499890d123202fc49181711fea242c0df81a51262243c3a29009826624aa7fac5b3000224642058d51108620bc837892e9aa316cc000844f1fea0f1c48b4c3d8b6600040e88919017e248c2058053059e40940e68171017217e418c8311061e20b628e892e8633073c0e6883118561e2441f826708ae188c61e40bf817205c42d98001038606f40db81ab1262242c48780bf1aa224ca05fc5b30002246402982cb204e247420d80e3017e07340e88319126a0cf483a830e883319ec5df431981c6407c48685b300022fc40f0904112364034068832f09be405a05fc90d0596014c2d980011232011c38f831912661ce439f80bf126e24d4200841906ee11dc1ed891e8633184c76f40bf8e3e16cc0e781cd0396074400087390e7e1cb449b8935127219a45f883770bfa1ae40f081df0cfa1a4c48d8917123a0f3407183188173014c2d980011232011c0e781cd0396074427984f1017e02e4499893120121c7c3a287390e7e1cb44918937126a24e40de81b703563a643348bf106ee17f4485890d121e245c35c81e10cfa1a4c48d891d079a038c20d8319863208f45a6882ca01300042d984ed09e624cc05f805302e224648048923204a40f26a3c5b30002351c49750258b6600041948e5103f2247419b832b126a246c78dc5fd1e35402600085b309e224c4276900d1d6602fc0298171123207340e881bd036e06ac485890d121e40240fc891d01c6106c83b9025061d41de00085b3123241d6418878920ca139a804c4d10b660004728832906ba0da448e891b1c8e038c06890089e6f06f41bc8f36a0e706ac6114c9b8122326a6d8c5831b6141c603d8e76a0df07340e8840b01ce0c3a836c34d0e8617ac7c387ed00e5351e20885731a8d41ae5da859a888f18bc3a2828f0bda416c56c88d9119e227c5f1904d20ca111c2cd506981062a92833c62f039e072c12087f50ffe2f8c5e18aa50982191a832c1cf039a09942668266a0c7211422c4d4f8e7a0d2c0cb8d4ea0c314f4781505f913e1ff282ec28f15b21304552505b816217b45fdcbfb0fd9416602a9040a0af141425c505590c2400a3ecc73f0a6617ac3ec505398ba040a820c5fb208141460e681cb0062014c02a8fdd201a17b4107504f8c161922826c1cf039a132426582689a8307340e580451a820842825c1cf039a072c14083c108b221143fd8789047e09a430486230cad41261e08458a05f21242294bd38e5a2f4a6a6c045205909b63c4826c96b73f7c14983c716b63f82602c0f11a992e0e143813388222e0c7f340bb86c62dd2058c2a1025901ce0e681cb05420832038c2b504f1011e6028067013616cc00089310162248c05d89330e8a01c4023902f12163a540cb901f02660a3c150829b1232244c48b809303ee014c0ef82230bb616dc2fe825304b224d411883ad123e391c0398799208e166c2b7886ea08f07dc2d9800111362cac47788490d5a114c33e8401080e100c7e6891d01e6370a099cc05000216cc498902f121602c44918e95008e02ec499807100ce04cc4958beb832e1d142d9800120862fac4895043a03e16cc00087d902c2176c2f58925126a0154820c54109512fae2d9800100a63fa40628919004e2fac81e4133980a00042d98931205e242c80f80b11246065c74a8047017624cc038874509da40340b089131c8e40e481e8919012604cc22b9041108d04ce00085b3180a24c40cb901f00e2058448980531ca21d14200827904e2188c821891d0806247c1188917026640fa822c56f125d410e00085b3203e05844898365126a17a432588d92083227c81fcd3f125d40f6723903900a616cc000862f206610442058fcd123a0244079848f005d40ce0e781cd206540e62d981cf039a00040fb81f912322474317840b20672e0c133502f808e301400085b3126202ec49980710162248c0338c5b80a21d142d980011c8e143406280c109da12bc0b881b1034a4034486890f1d6615dc2cd889d16561e244248c5b1232373481482a10536244c48b81f703be394412983290462114c203891ea05316cc0008455081a24747f1c48f1c7937362d98001075a0f1c1e189171b9a246a62dc1cf039a0a3c7f1450d8e8a16cc0e781cd0002020c04980911232243c147862f0822) (ReplayFast.packedGroup 6 0x13b48204c3d800216cc1348933187a13542734c3d92061fb45e187e5169a1fac43080010b6609a449985ed00f224640238e470c5e4194552864b0802020c263871f187a245c1628c2300620144801890a987b16cc0e781cb000208f41d683cd08f20db448d4903800216cc13489330bda01e40e681cb025a083c018804512162eac2a2891b19ae0cb448e438f921a139c00085b304d224cc2f580791232011c0e781cd039618bc5dd8aa5209a3f3404184c1071e308c162891720ce18247ea8c3d124a13b406184b51206242c1a8820d0fca1fb45a68bc3047a192c1d683cd0e3e246c6a0c6770ddd240e0778675194a11944814c3d800216cc1348933123218bc2f58047039e072c6108d4d12163e6c498873f0c962364468889f169a164c2cd8131047930862d980011d6614d45cfc9311f36242a1c7c5b300022464018805500a240344858535205909a603c85b30002246402381cf039a072c2798e47071e3f74134803100aa40345cf892305a23ef47378c81126a243448b85ef0776083c83287e508022d3411e83ad07a611ec3b18936973f16cc000826900a2242c02a900d003a007c00d8031071e3f74723807912323f7c7f087eb0fc6340c4308be31fce41947e68401081610142098167123a247c49c81251b6224bc4868fcb126203fc291848709a6034424e891b0bde0b8449a84238d260c9a134c38f1fba391c30984f300f216cc0008919008e073c0e582691846030c16882c900f612d44918917121a2f7c1e38fcd047a1ff43fa87fb0fa22f8c42290650802102c2028413123a247c49c80f31b62059c498811f03222c1c09d89350aa619bc3a78c21126d09a61c78fdd1c8e184c2d980011232011c0e781cb0106009c0488b97121e403413482d10592248c48b8fe717be2014401890d15f22d3405c823d186224d41e4891b126e1d6c5cf4269871e3f74723861309e601e42d980011232011c0e781cd16ba01f403d8917121a2f7c4918fbd126a17bc13483bb8b66073c0e681cb000220144018af9169a083411e832906760eb41dd8475123a108c48f4bdf839e072c7f383c7100620ee5a6823c871f391c30984f300f216cc000891900a617e41678fab1cca304c32b80c9124612d438f863f0e0a02448128f0b121e24c40c281328633243c05fc1851a8d02e60e681cb202901e62d9800100f23f7405c8923037a242c05f8351126a0c647de8932863316cc00080b9124606f448580791fba02fc1a88935038624c480f89191c8e408426c8d4d20b2249205fc5b3000202e449181bd121601e47ee81cd039602fc106820b0062011449284ed17be00042d980791fba02e449181bd121607340e580bf041601144928031041a176c16884ed0c26322469540bf8b66000405c8923037a242c0e189310356243c03c8fdd02e224640e781cd0fc62f8c05f8935063224cc27982d11c8e184c0458269a0ca09a4210862312721d5c32c43198fb2139a05fc7e317c61f945a685b3000202e449181ab121e246405f89331776139a05fc0470b66073c0e5800109e617d474586090c2a090448b40b980f23f740b885b30002246405f891701720e3c41d84111f9a06b40cf8931121a0c6466d884508b22c1c38f8c3d0e8a24d449984f30592368218cc5b300020e3c05f891700f23f740e681cb1fc2083418c892509da01f48008bdfa08224cc47cc5eb126920ee1c780b902e216cc0008919089e23e4422438f817200042d980bf122e01e47ee8919039e07441948e95069a0ccc19f81a5036224d448e891b121e24340f186710822124c48f8121071e20ec47cc78920ca24aa249c2e107ba0bf205cc0010b6602fc48b80791fba0eb405c83291d2a0d34199833f036224d448e891b121a078c33883b305fa0b8448f40b9800216cc05f891717be02e4249884511f224925efc3ad0b66000448c840b08221014209891d1f9a247c49c819f121a0f0c1e5891b126e078c33b82e10c3a1b1c18185050dd923e627680010b6602fc48b817108ae350438f8c3d12660b246d944938172211400085b3017e245c03c8fdd02e224640e781cd06321f8c5f1849317be099c22b86230e3e30f46a0893309e623e26a0c17108ae16cc0008745126206e40df890d1aa2242a61ec5b30002185430e89330e763f6a5efc3ad02e216cc000891908161044202891d1f9a247c0d6819f034a24c4486890b1d660f0c1e58d41123624dc06681e30cee381a249c0010b6602fc48b80791fba05c448c85db0bde17b449a893309e61854164865d0e3e1d3c22b841312710c6600085b3017e245c03c8fdd039a072c106820b0162176c0228318817301e47ee81cd0396336c3c4820d0bb602e218cc90b126606fc2798615059224c432e871f063102e600085b3017e245c05c8fcd033e24341e1891b09260f2c7ed449383c6187433b85c2817316cc00080b912310c660e681cb00f23f74105820d02e216cc0008919008a124c759890b1a8e40aa05fc1710b66000448c80bf075a0f1c1e083c90762243448d8937123e06e40cf81b10cee24c44878e95201216cc000871f0e8a1cc449989390c2236da05fc0791fba05c42d980011232011c0e781cd039608f43fc87fb15f2211405f8459089e082c2088fcd035a0694498890b0e8a1d0c0228933126a24942799058817f1fd45f185b30002)) (q (ReplayFast.packedGroup 6 0xeee2c2816e826700042d98319126202d4491807901260af427980c916ba01444858197026624d42fa861300f601f432e890d122e1c7c5ad4319800216cc05a892300f20af427986131b4624d41a6813302e206b40df890f121609b449285f7202109b62d981cd0396000402285ef0a6a08443f58d03020e09a6072892e826700042d980b512460d3403c8093057a13cc02381cf039a072c6118b5d0062015403d807d201a243448b85ef078e0a4c3d98210816b01e415e84f30b6600043098e6f016a24c43b681c30cb2156431c8f690b12389205ace6f121a16cc0008fbd126a391c03c82bd09e6024c758890b031604cc0968925016a015476940b58b6600044978079057a13cc0498eb1121639bc486818b203e3ef449a81ab121e15dc05a8b971a56121438f87630eae03947ed89390aa61a04441412da03e0d442698045025904ce2d9800100f20af427980931d62242c737890d0316407c7de893506a2391c80080c5201a00c4269812d8bde20ca05fcae1119102ce32c85b70cb502b6417889a80f302cc03c827d0b66000448c8e47015a248c05f891300a63eac611893302e2070c0de81b703560a14498890b121a243c48b84d900fa3fe205fc0010b6602b4491807904fa246413f828b122e24cc30a807d09e62f242dd8c8a816701e42d980011232006c0138e47015a248c0598fdd04fe0a2c48b8933190e2e5c7de8171038606f480689351262242c2f78c2109a601141a88832816700042d980ad124602444878e47004a006c041807904fa24640e781cd204e3eac61e891d126620c420d862f04d902b603c827d0b66000448c828f05020a1c4998917122613cc03e8f0080f316cc0008919008e04b40568fdd0166243403c80bf0122305c723890f0f1210445ef8177108a115448b8b8307860ecc194834d0666246c48f8935123a19c40f1849280f304b400085b304d224cc03c871f0e8a1cec3a08931126e24d4278853d198902fe056812d088600042d9826900f202fc492805509da030c064807d05a902fe0568fdd025a00042d98269126624642f68133015a3f7400085b304d224cc2f6812d00f201cc7f080b91d2a0cfc81140b3815a3f7409680010b6609a44998919017e24c405984d109da40347598447125502ce00085b3017e24c405980ad1fba04b4134893300f2246403d8e4716ba18bc26c83bb20b6403402a850d018504ce3f187ed17c62f0c82e892a817f13c4056812d088609a403c807b16ba0b5430f8fd0816704b400085b304d224cc03c87450e761d044988937126a13c465f40ad80a604b403c85b3000224640238e47016602b461180cb012201f403d890f122e2f7c48640ad9c8e04b413480790b66000448c8047039e072c1608917017e024460b80ad121e200c5ef8b4d121a30c4120823d123618247ea83ad0cee15ac5c586ef01ae1c7c4858e9502fa04ca05fc0b31c8e014c09680010b6609a449980791232011c0e781cb018601ec4868bdf078e3f3411e87fd0fea227c5f19065154a413420584130982247449c81f901e636c401789310e8a0644247859b0bfe148401040b3800216cc13489331232391c3178053025a01e402381cf0396134427884ed096224c48068eb30e8a0c6405982c1122e0eec05f890d032230d21ddc12d04d204bc74a40bf8b66000405f8fcd1206242c0cb903308160eec079891c920716cc00080ef077641944018b4d1862246c1b78d80877716cc0008401080a059c092891e863300042d98269126604b427889310e8a13b48068eb309a2014c03c8919184640940488318825b01e42d98001124604b403d83bb1226014c1658c03184613c46fc89308777391c00085b304d224cc48c89030fd61f8c4308be3154a130426383bb00620154028900d121617b480143bb8b66000448c8e4704d224cc48187e317c62a940418bbb1f9a1f945a683bb126a04b403d892300f2011c0e781cb1cee030425782c5122e09047618fd4920716cc00083bb126a09a449990511206351c49243bb825a00042d98269126607340e585eb173e41441dd4b9f800216cc13489331232391c317812d00f61f8c3f68be317862a9426086470c963fcc39f893087770834194833b06a20d1c48e890b180a246a1c7c5e9178d04b600085b312460e3c4018b4d00f2011c0e781cb025a0eec16280ad122e37e41208ff3126104b600085b304d224cc48c8e470c5e0e3c4028af920a2202c5e18803169a243403c8047039e072c61182c50596245c7ee8241047a3f5430483ad079a246c33b812d124a13b476880c3126a12d42f586ef0e3e1d9432584d9126104b60e581cf10062d3402380010b660b1448b823d075a0b2c7ee826912662464317880b1786201457c80790bda240c26a812d126a192c194833b0e3e1c9c23c891d085a24e21ddc0010b6609a449989191c8e18bc1c7880b178620144178af9039a072c00d8091004a243c61e8fdd077640342f6890309aa083c49a864b008a1cfc5cf43bb8b66000448c838f100a20bc00d80250122243c61e8fdd004e2434134893300f2011c2768c85190230542fd8917077624d261ec5b3039a074400090271ca2247419483750836242c071830e871f00042d98269126601e448c838f1226014c1658c2320d2391a1c7c90d0b6600041c78935187a24946a6c0551a8f) (ReplayFast.packedGroup 6 0x72c6118171037e06c40d28931121a243c3a283c70a1a08f481287fb1fba211458390291a8e24d20cfc5b3000202b44858e9700f102b603c8093000202d42d980f7015a0ca474a89230572067c7ee833906a20d1448e8935123607ec214827904e218ec099c6930ea630a40998476833f01e4029816183ee3942096c0e7125d031e59d892e815b01e40498001016a16cc4998e47015a0ae40cf890d02c212c425a80c718fa3d94685803100aa007c7ee900d1c6624c47e48fc1126a243c0b9826c818f02b40cf890d00f20ae40638e470b660004096891d016a24cc0e681d102e2070c0d58931121e407c26c80e30aee414c2cd80d11136246c417830f062a24bc200841f082e1a2449c891f126a0f543a9836d08ed0586056819f121a01e415c80c71c8e16cc000812d123a024c05a893302c205c40e181ab1262243c80f84d901c615dc2cd889b18c2041c01880c50f664064489416180f20ae47238001016a16cc4998c7d16ba00c4029805509e23f740b0900c833f01e415c8e470126000405a85b3126606dc03d8ba518fa2d74806803100a613c47ee81619c6624c2056c0c71c8e16cc000812d123a03dc03c8093039a074449181611226014c15a8c2302e20df426884f1096212bc498901f0cb624340cf890f081a038c2bb830f015a166a32dc079056a014c0fb8e51000216cc4918093016a24cc0238dcd0a1a245c0ef8259183a094c2ed85fd046224d41c0891f07ea411c7ed85530b3914360e781cb053630ca1bec0790126014c15a8c2302e2000405a85b31266011c0e781cb1fd231ac03d8917121a0a6c61a4161818e391c2d98001025a247405a893300f2011c0e781cd0396074415087f5124a01542768c1120b2245c49a85eb00e604443f287e30c123f545a68c2b047a30c455183ad07620f1c48d8939123e243433b881e818f04b407b8001016a16cc499871f0cb6058449880c712461cbc3a0873b127224d449b853d0c36157c33485a70dce1bbc38686b70d7614242fe82f906f9031e00085b302c224c472380b51266196c3c9900d09aa01e404982b90a1a070c0188053003e00740638fdd1f8201ec49785ed121e24342958173106505867238001016a16cc499865b0f26403426a871f00f2407c3a2873f0e72248c49a89370572186c3348e89121a062c0b0891300a607dc1bb8e508cb71c7c03c8093000202d42d9893309e212b425789310e8a1cfc3968739124624d449c8937057210c433486e70dde3a2436383ef121a08d40c582710f6607dc489412d80f2000405a85b31266391c32d8fdd025a20c40b8888309e213b4498900d0e8a011449182b91c65220e096865b1fba391c00080b50b6624cc0e681cb0f2640342f6804509aa406c1084831825a196c7ee8e47000202d42d989330f661e4c80684d5200e05823c9c0790126000405a85b31266015482c89350e821cfc491850d126104b632d8fdd1c8e000405a85b3126601e409689230f2605c40e187b31262407c26c904302c20a5c492891710070154608479380f2024c0fd80010b6604b449182b9085209e4311865b1fba391c05a8933039a072c63e803100aa403471985ed09aa24c410884f10fda32045e18917052e192a096c65b1fba391c07b80790126000405a85b312661fd44928055025a13b40b88c731f9504b600085b3016a24cc723865b1fba1fd44928055054201e404980470f26245c096890d00f61ecc0619059037224d43ec89308feb0a842f680450162135482d87eb098a41523d9c001016a16cc49984d109e213b4498900d203e05823c9c65b1fba000405a85b312660a847238079055e187c03e8fd11262407c26c8beb02c213b4492465b9c8e01e40fd8093000202d42d9893300a60ad48138c231ca2248c0b88365126a1d0432d89170c3e077c635807d04a608c460e84d109e2096448f85db12620eb480f9047207d196e00080b50b6624cc03c82b500a6409c49181fb1ca20d9449a874106ae246c023829b18ce30dc6184579887a01c2286c07906330ae427881c3019104ee0d2879282670f9c11a4111839e072c14d8c4515bd02d605a85f900a601e415e84f30c8216cc0e581d10002024c7f481f7183a032472881e10b8216fc0ef81710652246c6f78657122e1c7c2388639124624e472383c1096a01ec4868133082a114c421882305d60334068890b02221422099c3c102e2011c2d981cf039607440008fcd035a0694498890b203e15d406882eb104a209c41187fb0fa2227c4218243026a34d4229860d0812230c3e38122825b073c0e58293186902d67ee807901260af427985b3000202d44918319126204b44928055018a015403c80470b66073c0e58001182201ec48b9059121a0a4c1e38935047a2c7c583412d826605c400085b3063224c405a892300f20af42798047039e072c759812d121601440d281b1121e24343098c111c8e245c269857705260f1c11e87fd0ff2227c57c859b017240d2096c045000216cc05a892306960c644988eb3026605c403c8093057a13cc02386131c8e134c0968833126a176c6cf86570cba24e4311871f0eb615d47ed859b113622645958c6115ea21246a7891700fa04ec0cf890f082a15e422986c5075a3fdc48f413b82e2041c07080f7000216cc4988923121a071c1e5855308a604ec223c401023e))) (q (q (ReplayFast.packedGroup 6 0x242c06b819d02a60bfc1d3812898430ca42d9800106960d3c4898f1b1269305e06e8154982b011c00085b3121205c40c98155180b035c4854c038e3e1fe402380010b6624240cf890d07822fac33a8bde97d716cc000833f0682244c485805720492f7e02380010b662424421845917be23e60c9890a8b031fe402380010b66242448b84a51246067c486856b0b3e20147238aa51232186c41c81cf03a22f1c48d83c10b023f7419f8beb0dde1b9c1f286c3123e1b3411a839111f2100c203891d1f9a07ec04b827097d70cfc2d981cb03a2000432f866905da24d44128cdb00e52f1e33b8f5e8b0300042d984a51246167c48b83c10b0240941a08adf80ae242a2c0c7f9008e00042d98909122e1294491819f121a15ac2cf88051c8e2a9448c861b0c82210c2c089390c761cbc2288401082a357c7e6458183ee1fe402380010b66242448b819f121a210c2c083e5123e08d447c8271012e243c0c08407089d23e602380010b66242442184010882113c0c0890e8b0307dc41c85b3039e074400086ef0dd617042dc86c30d8e088c48f823500360e442008270894b167c2d98001100a011c48489171c8e2a9448c861b11f2244c0fb8adf0b0224d42528431178e011c00085b312121fe40e781cb00da04bc11e891b075a0da423b45818c36011c00085b312121fe433485fd06ee3a24110890d03c204bc48d44a5808e00042d989091c8e24e44028aa5123223e448981f70b3e190431d8ca3121e160431584dd010e21ac2428adf0c36234c393864b0bb617a4492805b044612942e084ad1eb52b7e2d98001100a011c4848e47154a246447c891303ee167c26e864111a6226c38f87650ebe1d344988935127218ec2ba862b1946192c48785db0bd2060c0438bd3124a21ac290805b090a129a47cc047000216cc48489171c8e13744698adf126a17ac47c871f0e9a192c315893891f3167c2d98001100a011c48487f9122e391c55289190c36073c0e588f91262157c5f5890d00da04bc11e891b075a35025f5c3f103761bac23d842508621b3247cc5b30002245c56f89350c361cfc47c8bc68b3f16cc0008805008e242448b8e47154a246426e861b11a6167c49182b31fba300c5f5893111f224342b583f115be24d42f5864b0c5624e43a686750ddd2b7e3af8ade91f3011c00085b312121fe472384dd11a61ebc036812f031e246c05080a700861334492864b1da223e25f5cc030b66000440280471212245c7238aa51232167c49182b31fba137430d88d30abe1d9456f89350bd6192c3158beb1271300e2d98001100a011c48489171c8e2a9448c859f12460acc7ee84dd0c361c7c56f89350bd61cfc39389311272157c5f5cbeb124a13a429d84b9195a02025f5c55f1c8e011c00085b312121ebc0e681cb008623143f5886117d60284054806d098e021c486849d1f9a06ec2908f5697d7186c5cd8bc79e3e24325cdc047000216cc4848175030e3f3448585831af52b7e723861b008e00042d989090ff21ebc0e781cb0cd23a24486806d025e08f448d83ad1da21bbc806855f008624c40c780a08b3f011c00085b3122e186c320844305b2167c10c821b0cea170a2cfc6750ff2011c00085b31212067c486856b100a391c55289190c3620e40e781d10b3e1c7c3a0872f0e8a1b9c3778935127224c436183ad07ca14f448f8b9b0722101c487459f8ff2011c00085b31212067c48681f7178e15ac30d88430b3e2b7c485819308b2115c1d68c6707621bb448e891f17c7103c363893895bf1fe402380010b6624240cf890d17be0eb41e0891b01ae2b7a5efc047000216cc484884308b20664498853f1e7d167e02380010b66242442187f9042e078448d83c118621164228806702e206040cc8193080212e47e689311216025c077816d0b3e046a5e3c5b300022eec0f0891b06820d0c81d890a97770ca42d98001044a17f449a834f0686242c48d80d707ee0c125d5c3dd05cd2e961e7823e973f197c2e14aa581122a925c5c2ed11fe082a5c1c043201905ae092816a96b706347f64b1f839e072c03683d304792b860cc845895bf0dbc1824903808602aa464c5f51bed22660e781cb05320f2411e4883839e072c14c83c9047d20ce1eb847a90631dac1bc853d0d81207e2ae85088feb154c2cc47b38cc20bb23c9c21111fe0bb232dc5750e4a164a2a6c4ef18d9105e2ba87290b350df630a825884db1c342d5419f839e072c1e38d3c825f073c0e5806d079a08f2088c75908f902d639986610d5d02b60e681d11eed01e63448314808f02d403c80470b66073c0e580011266024c056890b00a2067c13e82b9056a0abc4918fdd122e391c2a6812f126213c40df80c3201e01ec25a8111121a3f541e38fc5047a24d43fc8af900e504be00080b50b6624cc056890b00a201e40cf82b51fba153472382af122e0ae4491827d008e073c0e681cb0e8a04447ea812f041a1f945a6823d18620eb41e3891b121a035c03d81b11bf504be7238001016a16cc49984d900f2067c15a8fdd0572248c056890b00a20cfc1a6812f123624d405b8baa833f09b400085b3033e248c056890b00a201e404980b51266308c03e8c11037e134462d8930861f036c18240738bd60d34039426d800216cc48b80010b66067c49180b512660a6c056890b00a201e40498047039e) (ReplayFast.packedGroup 6 0xc942d0c6931271158e2fe8422894b0ca42d98001069a0d3c48983b51215113e02380010b66242426e892a876b015c62b42578c3e011c00085b31212210c22c8b5b075a0ed41e2890d123e246c03f823103c6095a211c1df03ee0aac75d8223065200c422c80ab075a019c12c42659fb6011c00085b312121fe47ea8882828316cc0008805008e24247238aa51232108c221844f01ae3f6c25287230e721ccc49c8931126a050429e8264894b16cc0008805008e24247238aa51232108c221844f01ae3f6c46987af094a24e40a086cf1262099429e853b0a7e24d4806890b0bd2010467742658ab2391c13285b3000224bc02389090ff21ebc2b185090ada160c4878087014e02a403380310dd2243458f8917055a187c25c86eb02421684419891e8dd7011c00085b312121f5c0af8b7d01c203a44858bdd12391ba602380010b66242465680d9201a010448546cf8b660004497889b0ade36642cd85510aa6148480f8509121a036448544a58b6600044978e470846011c4848443089e035c7ed8641120a234c44d862b0af6192432586091faa176c48b85c303be3f742f585ed126a24942a08f8d126216642cd86cf0a1e1bca211c047000216cc4848443089e035c7ed88d30b72129449c87230cde140449a8e470c56108c32589310bd23e34492459f86ee3aea252c047000216cc4848443089e035c7ed8e4704ca12944988e470b7a011c00085b312121ebc28385590a02158c2c1890f010e029c0548067006212e427485a1201a0104021890b12260dd408e45639c8e011c00085b312121ebc2d38cff09d206bc0e0900d121e242c02085628b0300fc2b1c0870151129639c8423913616cc000866f125e24d42b784490b35099644d85b300021c7c3a98759126a24c4224903e8283011c00085b31212201413284311231035e00085b30282248c0238909089e108c49c874d01ae115e30e86751f59113e02384dd026d108e21180d7000216cc0a0892307de187402389091136113c49a86690ebe0de4377890b0aa2157c498872d203e06542ce444f8de2035c00085b30282248c46980470e4e113c48c84571262158c2528fdc8ac71d9415683ef0c3a077c74c825104621b3425a86ea88af00042d981410e4e234c224856308ae244a2b1c727008e12962f5864b0c5604da22bc0010b66050449184231136011c4848375121606542cd8571125d113e3938423000216cc0a08923008e24244698805039e07343168dab04ce17ac20e891306ba2472211c0d7000216cc0a0892307de011c48488d31136108c38f87650ebe1d34498893512721394227844908ae11d415f82ad1fba24642f58daa88af011c0b8859b0aea04da224c5b300021122227c047000216cc48481411246108c3b2893109ca1d3449c875f126a226c4028265123210bc487818317a61126292892e8847035c00085b30282248c1f7861d008e2424402842304ca2464156842508621b3437586e90b8212d45a742658802073c0e6826504ce02143168fcd086624e2211c0d7000216cc0a0892307de011c484880508ee0ab448c8aa5026d0ece15f83b180ae409a1d7c6ef0dda1d34366414181ae20142d981cf039a00040a08329075e24741998335066e0cac489890b126a246c0f085fd00ae19a463c822512320094016840b0f2e099c360862d0e8e24e21d7c1410652035c02380010b66242442183af126a1d041a68343069e244c48d890b03c207e433b805709262eec62b891f121a24640c683b3080a11521d7c3af0c3a19a4181c0010b660ca4181891b03c60c141d88fdd0696036c48543b18bfa170a181c3290b66000419f83411226242c0ef8302875f0ca42d9800107ea246c5f5833f06820d0c195824b1226242c49a891d0607015c2fe8c1e8283035c30e8047000216cc484884302821c7c3a0872f0e8a24d449c893106060eb41fa83e307f20b9448f890d031a113c2008407080a100c7e68919123a07ec0798422860719a477c414181ae011c00085b31212210c1818141075e156c1d8444581e637fa1d8c551008e00042d98909113624c42728fe4875f011c00085b3121206340cc890d0ac624c2181c3ad07f211640c6890c8283035c30e8641108616cc00083b108b2115c2008141121a0f0c1d9891b123e19dc37686c70889050620080d70c3a16cc0008449123e101c1d784050812100c7e6891b123224e448e8677178e0c0c04b80f30dda1bf40b7814102d9112606b861d0c82112436386750dd9112620085b30002111649c8413081e105448c891d1f9a025c11881fb0c7609ea181c0d70c3a011c00085b31212078c33b8bc7060a0c0c376844506ae0d64170835b1fba242c36689350e9624c4272901f0fb241b425044458b66000448e8be305cd0ec606b8047000216cc4848171031a243470185b30002011c48481931216063406c890c81af190402380010b66242448288d3100a1fe43d789170c36391c26e8aa51232167c2528923033e24342b585810e3e300c48d867707ee1bb436180d70762247c36389390c7618ac324823b088a305c0c98c050891305e02380010b66242442187af08ae029c200840f0106247437ac1fb04f111260b88181029e04947e64445888a112437a84cb014d035e3fc8047000216cc484819f121a073c0e5823d17be019c1948c171842)) (q (ReplayFast.packedGroup 6 0x16ec72142558c2a01fc12a46f1800216cc05889330bb617bc32e84eb1249117e378845e8faf07340e581d1052a0f3c5c546f1800216cc05889330eda24c43b4893508921d5c49c871f008e242444d836b1216065472384db0d9315d42cd445f800216cc05889330eae24e43b689310ed224d43b18fdb08d2117c237871f065205047ee8047121207340e581d112361984364891d06be242c01f87d711e623b466d8b7904160bb41dc8295123e1bc448b47d7889200042d986a90f2f1a0449746f1808e00042d98909007e07340e588f311ea336c681820b051224640fd8231125e09c443b80971f991b2600085b3016224cc3b18fdb0ed224d448d86610eda24c4224875712721b2438f81cb03a20c1c341841705c61aa448c88ed16f20bb41e783b9122e236c48f4141800216cc0588933039607441668141122e1bf413289310de21c7c3b187690eae3f6c49a893908921e5c813891d0d061f5c1948369123619841e78d388faf16cc00080b112660b3437e826512621bc438f875712721da449a84490f2e409c48e85f91d76078448d8c7b12320cc420b4797808e00042d989091136016c02b900d121613840ca859b0ae215d425046f1800216cc05889330dfa09944988141122e0b342fc80471212226c378891903ee195476f863909a212b4723893909d615d48068eb30f2e374c5ca85c100ae242c0ca859b0e4a3d6c49b4797800216cc05889330dfa09944988edf059a17e4275900d1d6613440a089170de22464023890906ee0dd449a890b032a0c0a37ec0010b6602c430989328de300042d980b11266011c48482830c26107600085b3016224cc0238909100a19543118a031c8d050600085b3016224cc16685f90c2a077c06b8ebb126a0ca41b4835d1236247413289310282112448c8bc9082e12c476f4417839a074438f87630eae3f6c49c8661083a1a0c6ba86a88283011c00085b3121202c449985f903be3b24485861504ca24c40ca80d7126a0b3444d8c1b00b6403429a84e106061c7c3b1859d02823f6a181c0010b6602c4499889b0caa18e472384171271099616684ef1c6102c602380010b66242405882a5053a0a8c49189171226099406bc5fd01ad099600085b3008e2424058829d122e0a8c48981df05222464152892304fa113c3d7893504ca24c418183930062016c80685e9043a1c7c3998727126e24e45a783ef0862019c23d80a3035e391c2b1c087121d08762d98001126a077c13b890b00b6403429a821d1d760ca41ae8563123908762d98001126a077c13b890b00b6403429a801d003607dc2db85b9043a0ed62d98001126a24bc1da83e705fa09441188f2905cd1bae7938476876b16cc000891b06920ed448e8429063a1ba66e08270872716cc00081df04ee242c0fb82231ca2303c2ed85ff0652247480685350726158e49783b58d1230b405643938b7216dc2d980010e3e1ccc49b83ef1df10c0e2d98001008e242405882a512460a7448b829112320a8c4898641060509de1ba83b484cb00042d98047121202c415189130522246414e8917054a248c13e84490e7e09940b8818f032a060c486890b1f9a0fb41ba8dac84cb00042d98047121202c414e89170546244c0ef829112320a94491827d089e226c2ce8551028224dc30e83ef04a208c433a83ae8283154c722890c81af077c1bb82bf1d7502c606b8fdb0c82011c00085b31212234c40287f9039e072c7238aa5123205040b880b11246099448d8277122e3f5411f83ad077a247c212839305663f742b1847906da24d439985eb15b9158e2d98001100a011c4848e47154a2464058892307260acc7ee80d70c820504132891b04ee245c7ea844f11a61c7c56e86490bd618ac49a875312710e4e00085b30162248c40280471212391c552891901ae3f6c320814104ca246c13b89170396073c3fc8fd5047e0ef448f8425075a05c4469847b08ea1c7c1b6836915ba24d42f58fdc84ef187c156827703c60f9c7214265800216cc0588923028205c440280471212391c552891901ae3f6c32088390396099448b861f055a09dc03f83ed04aa08c448f83b9072624c439c81950306242c7e6842f08ea0de41af8935123a11243308d3b125d0e4e0e781d10ac2054408f8129072610bc362847b0eb224e213bc2ad02e2011c00085b3121224340c7818702ea24c44858fcd1736025c21780ef0c76396c13b8231024d0c0e0b88047000216cc48481f705663914486818f030e05d4498890b1f9a03bc7e042659fb61fe40e781cb1faa2e92058c1410b66000440280471212391c552891901ae3f6c320873b04ca06340cc8193122e2434498890b0ac201fc181891b078a02c448981df03ee0aac02b8beb044616e45ef40b18b6600040a0864101ae099448b804712120664498818d121a158403f830312360cfc0584303808e00042d98909031a24341f98c14816300042d9864101ae099448b8141008e24240c6890d00fe066449885610c3e3f6c39d81cb03a20f145ef865f05da12e441284e919b602c480641418b66000440280471212391c552891901ae3f6c22786410282248c39d8265122e187c12b830303be078c7ee833f12350c0e1948047000216cc48488430f5e129449a85631fba0cfc199834b12362474485867103f603c41818493075a247c22a84010812) (ReplayFast.packedGroup 6 0x194c48c86231405100e02380010b66242405889330282248c12a89310a420e4480683ef126a100c27786131b4609f43b38e4709ae1fe43d782b705623f7448b8043033e02a448680871a02068c7e6440382e20634684890c87df16cc0008529125d0e462fb8f8c84ab00042d980b1126609542908eb31e86249212ac047000216cc4848e4709b6050449181991136095449c83038e621b22137c2ed123509562d980011c8e09bc49b8255008e242426d81411246066405889330c26226c41c81cf03a219d42b2892f0dde1b9c2b783ad0d861b1c2cd891f0e860e4449a8401080a100c20385f5123224747e68d9f012e18e40fd82b1046a09ea137c047000216cc48484db0282248c0cc889b0e7a40fa12ac047000216cc48484db0282248c0cc889b0e3e40fa0a0c0010b660504492845f126a02c4499826f0eda24c4224875712721d8c7ed871f008e242444d8e4709b615d432d859b0aa609060ca890d153e242a0a0c5b30002117c49a80b1126609bc3b6893108921d5c49c87631fb605047ee86fd008e242444d87f9039e072c27082551c8e196c2a8855309722434033807f122e0a5411e86e10481095602380010b662424058893304de1db449884e10b66000422f8935016224cc137876d126211243ab89390ec63f6c38f8255008e242444d84b1095a391c2ba865b0b36154c0b88183032a24347e6890b01b203bc2c28155194a116c00d816c84df16cc000845f126a05047ee80b11266011c4848805039a072c13784d109de24c422484eb201a010c2f7830304fa0aec10789190fd6218424e8e47098a280a181c1411fba1bf437880010b6602c449984eb201a13bc498844909a2095402389090f5e07340e5830307de245c23e8295118a05c43f580a910c2391c263849c87df10040a08fdd0dfa1bc400085b3016224cc2778931089213440238909100a1ebc0e681cb0606245c14a88c50fd62184723849d20ca131c48c80a9085e060c487430382823f7437e86f1000216cc058893309de24c422484d104aa011c48483ef08fe05c425882590b760c0c48c8289083909be2d9800108be24d412a81411fba1bf40588933008e242472387d70bb616ec2fb85b9201a010c3ec80b310660a54144891712320fbc23b826f04a10fbe2d981cd0396074400083ad07ce0fbc48d8fdb068e19843c94833800216cc05889331c8e1f5c2ed85b90bee40343ec80b30c46011c48484d702823f7402185bb08be24d412a86fd100a1ebc0e681cb041e280c3f2891916f220cc48b88c900ce02840528171010e11f42178fcc919316cc0e581d100022d3c12c8fdb075a0f9c48d83470f6520ce00085b3016224cc72387d70bb616e42fb900d0fb202cc40280471212188c50189190c7224e426b81411fba010c22f893504aa1bf43fc87af1192019c03684b9121a15ac4198fda9193073c0e580a1047a05c41d6847e9067391c00085b3016224cc44d84b90a9a154449884490cb51f6602380010b66242472384d702823f7402180b1126620143d781cd039609f416382bb041e245c48c87eb1406022443084c5014a400c24e806d1216148479f890c8faf1bf400085b3016224cc0238909100a194c419865c8d9f0fb423a446d807e242a22fc6fd088600042d980b11266011c48488050bea1da422f86531bca188c13e82bb1232280c09b445f8cde12b422f8fdb000216cc058893309de24c4275900d1d6605047ee80471212010c72384d10ed217d412a86b90cfa24bc55084870ade242c0ca86cf0e4a24e4349891d01ce0ce46b6445f800216cc05889330ed21bf433486ef08da0fbc48b425582821bf400085b3016224cc22f87d904aa24d41b688db095a13ac80687d7126e232433486ef07de079246dc6fd1c8e00042d980b112661f6412a89350bea117c0238909100a194c6f288338c4609f415d8a0312311f5e02380010b6624240a086fd1c8e135c3ec8255126a0db41bc890b016224cc2fa845f06521f5c16386550cba188c2778931032a20cc367892f0e4a121c2b7893910d6367c0448918906700042d987d904aa19bc49a47d78b66000448d8fdd008e242448b81e5173e1f5a3ecc1411fba00042d980b11266011c484803f0086242c49284658a863d0a12ac45f065205047ee80010b6602c449980471212226c0e681cb04aa24dc30884650de208443f588610fb215442af856b095a391c498890d0cba112426d818f0bee165480684c309391f6623280010b6602c44998255126e184422f87d9122e0fbc37785c10b723ab412c47d988be00042d98255126e19d4236c047000216cc48481411fba0a5405889330c221fe458d8e89123604bc4864465800216cc058893304aa24dc308845f065205047ee8047121220143fc81cd0396074413e846508da0b1c15d820b122e24643f28b790fb2391c3778a030cbe16e433b86231236194c09782ef0962380448647d9808e00042d989090f5e157c2b58e471262243404484db00da392a12ac45f065205047ee80010b6607340e5825512360dac1aa890b123a20cc13e87d9041520ce37e85b3039a072c00086f104221f663f18c2b015b02b4497425588be0ca40a08fdd000216cc0588933008e24240e681cb03a219843eb89170c2a0b1c37882110fca2de417683ad07720f4448f890d04aa08c448c8289083a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c29e866f06523c0a137c637062213bc02380010b6624240588af90ece24d4808900d04de3f7414f80b884df0c443b08fdb0c6e168448683cb0b6600043aa893903a207343b38935016220bc1c88aa3123a158448b86151046072c16181df1d76170c1ab865f04dd18de02380010b6624242fc845b053e3f722d0c5b300020c442b089170ac71854277807f1f9d158618884ef0c263f6402380010b66242414c845b0ac6067c48683110ac2184c6188899123624dc3b08bc688b7011c00085b3121217e422d8fdc8ac70c442779011201a011c00085b31212168430987fd17fe0a6411c831109de158c0408fce8ac7391c02380010b6624242a680670142010c02085631225168602380010b66242414c831101622be40c68193121a242c7a08f31126a02e47ee43118c2600042d983110d92244c2fc8391126a168448583411b8e246a2d0c5b300021b2448985f9072224d43378329008e2424498819900ae18dc2a290251b2a058474e86c104fa245c48c874f12721a642098c6716421682364c3290b6600044978047121224c40cc829f069a0ccc1a5833f08b624d448e890b123619bc2a280f101b6046435e86c100b21a4c38f900d1272138475985710b36227459587fb1092168448b81e309260c1448f83ad081211522d0c19f1e822432188c047000216cc48480b115f207340e583111fba0a7c105845b0062010c01f8925121613ac2a184a8862316cc000892f008e24244988199016220bc63085f90622242c80f86c90be2246c2d08d050de200c402089191b2a2494146906f122e13ac48e8c67208224d4723874309b61bf62b7865ba0d611622f8c1e11b2116862d980010622242c49780e7123a190449885f9008e24240cc901f0d9203840728fcd0776246414685f10586245c63385170162208c0e581d10cb60bb449a865f0dfa1c7c39885a10d711bf622c8845108e1fec44f8c310b36165c03384d10aa212e22f8c5b30002039c48e81f90a36407c0ff8047121202c45758ebb1ca20784018805b1236403432d84e1093a125c2f888bf10aa120a1ddc1f9056e025c21d8ebb04f20c7413881e10c720b941d283ba8d93011c00085b3121224c449783111216407c2fc86410d92246415b81f70de2038407380e5123a3f341ab8365012e10ec48d893504f2196c31c82990d2a370c48b46f1856e011c00085b3121224c40cc892f0622242c80f85f9016231846828031008224942758b0f208237bc32b8485126a1c7c31c8e471272136c2b7868118751b2602380010b6624244988199125e0c44485901f0bf21904058882f18c20a34837891d06ae0d9448d89350e86196c682810300820344492890d09d6008427f85011c8e39a42e18089122e085c825465b8e86011c00085b31212066405888ef039e072c28e85170d52197c33085c303be245c1e08459108a211c3fd889f047e166c30684db10ca232a188c311000216cc49885f90c6e015c02389090332073c0e68d95122e0a6432d890f02c224642088085176d058615b8160862300042d989310bf218dc49780b111de20bc0e681d106f60d8c49a891d08921a2455186a9062a0c4449c865f01d2100420585c31f9a246410b86391abd196e07780010b6624c42fc863700ae011c48481991b2a329448b819d121a067c1e38c368c6f16cc000871f0e8624d4337837b0a8a1b0222fc1cb03a20f04175445b81622be40e681cb0bb617dc5c1820e88070b0c77d43918b660004194834d069e0d0c19b89131216246c48e80571d25095605888230b66072c0e880010d7e1adc194865f0ce219a448d81419fb60f1417640b1800216cc058893304aa24c40a0892504af17dc29d8f8c828300042d980b11266184c12b827d04aa24c427781411246011c484829f122617e432b8623051a246414c89171c12015c00e801b03be3aec0fb84030ece24d43aa89390e3e391c482892f0d2a1a042bd85c30dee19ec2008dc30701095e2d98001016224cc12a893108061d9c49a80471212391c26b83910282248c12b845b1fb9095e2d98001100a011c4848e47016224cc12a89310eaa24e420e89190ece24d43b08fdb0e3e05044918843056e117c5ad890d04ae064c2b1cf311215095e2d98001100a011c4848e47016224cc12a89310eaa24e420e89190ec23f6c38f81411246210c22c82570792245a22fc0010b6605044919025069e2b7a20ec6371405100e00085b3016224cc12a893109de391c3098047121220142b1845f0806244c2fc82b70839100e2d9800104aa24c42b184030a7a24d402389091c8e135c1c881411246116e02185ef08b5117e2d9800104aa24c42b184030a7a24d402389091c8e135c1c880b1126613bc3098141124619746f7845e88b7116c05c4563800216cc058893304aa24c427786130282248c023890904fa0a7c6f789128807011c00085b31212391c26b8391016224cc12a893109de184c0a089230806368c32e8def126a117e2ed8fdd0172010c22dcfd30fd5100e2d98001100a011c48481411246391c12a8931016224cc27784031232135c3fc87af056e0ac47ee89170086067c4868d0102e2068c2b180a88807419420884131f9a24e42c185590b4d0e4600085b3016224cc12a893109de391c3098047121220142908391201a0fbc49a87671b4609f420185f5083b) (ReplayFast.packedGroup 6 0x3341dd892304de31ec48c80890c5e133c14e880915490eee05888230722117a0a0c0010b6601cc489805b0bfe02c441181cb03a208942e1832904de197c33a814112450c4600085b300e6244c2ff8021095e17c2039c047000216cc4848073121602e449980b115f207340e582a3007e083c2f5893504160d2c49185db062224942a08345123631d43b58931032a1c7c80f844f0ea624e41948671125e15c42cd889d17ce00846218e47095e18ac2e1864903c63f5448b4073800216cc0588af9008e242405c89330622249441181cb03a210744918073126a17ec2a083bb0cde116c0108373095a246c7a084490a11116e2a085fb00b202c441185b30396074400089270056082408c8f4112361126066890d07860baa1ddc0010b6602c457c8047121202e44998311124a1074491805906520ccc19f83ba86230a8c0e681cb0bda0c4220ec0010b6602e4499804712120a8c20e893508da113c2fd854100b2310c7ed844901e22f7466b893102e2069c0d98739121e24342a98e83125e249c49c857f1b321214723889d0c56021c43644498b66000420e89350bf602e4499804712120a8c23685410cde38ea132c05904c9107600085b3017224cc0238909054602c457c81cd039617ac2b0820d041e24941948347067600c41ddc91b123a099607882098a863eca05cc047000216cc48480b115f207340e580b9124608242ed85f70bf216e42fa845b201a3f7449a82950086245c108832906a20d1c4858fb71235082600085b30172248c0588209126a1da420e8913059a0ddc1328ebb126217042df86c10d72195429085410cfa391c806892f090e15bc55088791216038407380e5123a3f3434983bb0c7d107600085b30172248c10489350b0207340e5844904fa02c457c8047000216cc48480b91246082449a846d0b4213ac8068043041613bc4988eb309a2184c15d89190ed2065419c8345123a246c63a86710d721a4c497893909fe15c458d8fdb0e4a166c44e8789083a04da236c047000216cc48480b115f207340e5832906f211b410545a18b66000405c892308920aec48c827d041224d43b480471212184c32986231c8e0224501880917fe168449884db0b02105e0ca84168b4316cc0008209126a02e4491853d07551606550890a889300042d980b91246082449a87690b4200042d980b91246082449a8047121202c457c8c61039a072c27784eb12624034759804308920ca41bc836106da082c485891d12360a540ca89170212041c06680d101c624347e684ad03423cf2224c047000216cc48484eb201a010c05c8923041224d40588af9039a072c224891b0b02185448b829504162a841a2890a8b0316042d98001041224d433785c28b0316cc00084491236011c48484eb201a010c27789311d6607fc05c8923041224d43b480b118c217040f286b90cfa391c49784870ade2a8443c890b01ce03940ca8345123a3f3407f842b01a211dc1f6890c8893011c00085b3121213ac806804309de24c475984d10172248c10489350ed202c457c81cd039631d433886b90cfa24bc27f850315422efc4858917032a0a541058339123a1a4c49c85710b0216fc32a8b1b0c46391c7ed87250892166a2c0c6130b85082600085b30172248c02389090162208c57c81cd03960824275900d0b023f742b085ef008609f414a8211122e0d1c30a891b03c612c44644581841200042d980b91246011c48482cd04de0ec475d89370b8216fc0f081df0ec6246c48b86551c8e12b43118e890dde1b9c48683db0d9a18e448c8283140620040974209800216cc05c89230412244c16682a71fb60ec613780b1104616cc0e581d100023aec0f081df1236245c33083cf05da0d24198890b07622472104c209008e00042d9890901622be40e681cb0ac22494232890b007e0d441054449808e00042d98909113a225c59287fb12022c7c37b86f3121a1004362891f07b211d40b881a10366243c2c0890a882f00fc05442a78c22317a137c0b1105e16cc000832906ea0d74056c90b015a2472104c0010b6609bc49884490172248c02389090162208c0e581d104fa184c32e87631fb6105c48c8209052a244c153832906d2246c1e787b2854f02c441185b3039607440008ebb18f6078402b891b12160f3c330834905d9082613e86130b66000413789310892197420b89191c8e02e4491875712721d8c7ed871f016223bc48b82a70dc60824330891b07ce078c31b42098d4a082435446e38b6600043cb46c983f6311a31bc449008e00042d989090162208c464825100fe08c42e1890d123e197c0c78553077e1b1458488fd0dc50a9e00085b3122e011c48489191c8e136c05c864101622bac48982a71c122034407803100b62144736900c882f09f400085b30172248c023890905120a0c489891703be3aec194835d06d2247420b891a84df00042d980b912461db4137827d0b43184c32e426f800216cc05c8923008e24240588af904de0ca41328fdd06a20cec485891d038203c42b089250a76016408d4561839a072c2f783118086083a132c2cd04ca16fc75d426f800216cc05c8923008e24240588af9039a072c8088eeb201a3f74021820a817300042d98561122e185431b831109de09bc32e82c31fba09f4023890901622be40e681cb2022403405c8043126a)) (q (ReplayFast.packedGroup 6 0x248c152807312263f6c7ea83c911061fec422814106520dec47c8458828300042d980b91266113c7ea8047121204bc49182a51fb6220c3ff8bc30c9201cc48985fd013e24c40cf81411271067e29e87511e410506315892a825f00042d9809f126201cc7d28912813f00042d98073122602e44998047121204bc49a809f02820a9414e892301ae245a04fc0010b6601cc489812f126a17f404f80b912661d1439c8923083a24da0a0c0010b6601cc489812f126a17f404f80b91266113c0238909039e072c13b89171c8e0ecc44e87fb17ce05047ed8fd5047e192444183cf0c56248c48d89390ea631d20a0c38f1c8e0ecc5958849113a1fec00085b304ee245c0978935013e05040398913008e242430d845f1246067c486856b0ac20ca41b8831108b1158600085b300e6244c04f812f126a117c49186690766225c48085fd017224cc36086bd0e8e19f449c862b0de61bdc36184090dda0f9448f445f8bfa10761bb8c42871f0e3c72343b3800216cc0a080ad201a3acc05c8933089e40fa1c7c0010b66411213bc0010b6601cc489812f126a077c2fe866f0c3e170a097c141015a4034759858b000216cc0398913017224cc2278047121202c4575873f0bd2391c27d812f0766242c02b83b5123224bc2b7859b113a2cac5928be710920e3c3258609099a029c03384b90aca159c7ed8fd5121a245c0ef827718ae248c1948b5a876b2a943178bae8767010480184c709862d8a097c0010b6602e449980ad201a17a434d80731226011c484827d054a0a741488923122e246413781df0c3e07dc13b8c571d76242c00d801d0b720ed204fc047000216cc484841d0766027c03380b9126604bc4858545126a1cfc49784ff028202b48068eb30b16113c72384fb0ade12e42cd8609113a2f9c1c743b3800216cc05c8933015a4034097890b0a8a24d42f4873f00e6244c02b892f0a0614047598047121202c4477845f122e077c1d98923167624741b18c57123224ac243856f08db18bc5d6445f800216cc05c8933015a4034097890b0a8a24d42f4873f125e0504759844f008e242414e8e470ade166c44e8b2517ce2f2c05343b3800216cc05c8933015a40342f48073122602c447783b303ba116e48e891b0d120cc4356441d800216cc05c8933015a4034097890b0a8a24d42f4892f1d66113c0588aeb093a121c495412f800216cc05c8933025e1d140238909054a02b48068041125e13fc0a08eb30b16113c72384fb0ade2d94266859b113a2c945f380ab0c92019c626412f800216cc0398913015a162c07b854f0bfa40340238909008224bc28081411d6602e4499844f1246035c48b829d083a116c3fe88d91c8e2d9426686490c123f546e3875f025e246a22dc047113e166c2b78136825f0a74097890d0847186c744441d815a162c07b854f000216cc039891306ee17f480680471212010449785030a02050475980b9126602c4630871f0e721cb435c893712721a4c48e80e7020e0cbc120c91b07d62e3211dc0870aee2d8a0a0c0010b6601cc4898047121205c40cc8183032a248c7e68eaf121502b602380010b6624240a0853b126202b40ca8543121502b600085b3008e01cc48985ff0282150449a823b072204dc00085b3017224cc023890900e6244c02d85ff015a05042a0893504760e444918e53122e0a7463d89190a7624c439f8521089e2a9431782411012202c036889f178624342cd86490aea15dc7ea89391f9a0fc4219874d034211e211dc0010b66050429d8931017224cc2a089350e7e148422780471212391c20e891905222a9411d8809121e227c0c185770b35107672380ad000216cc0a0853b126202e44998541126a1cfc29080731226016c2ff844f008e24240fb8c7b18f208947288923122e078413e819912360f0437e892e8477391c05680010b66050429d8931017224cc2a089350e7e01cc489805b0bfe011c48482910476245c0ef8e53044a248c0cc90388477090403380010b6602e4499844f1c8e18bc0a0853b1262150449a873f008e24241488aa510162f0c32486090f1221147ea806d0476243420e8ae1124510762b580b1104616cc0e581d1000206841f88dfd02a2033409282eb075e19dc48d42419c8e011c00085b3121202e44998291154a20245ff8089028214ec498844f1b1e029c491818f04810c461e0891a815b00042d981410a8224d40398913016220bc194831112360d5c1b780ac862300042d981410a7624c402389090a8224d4039891304de248c0cc80b912660a94194873f0a4217fc227892f1c8e15bc2cd889d16562c943c48849154a116448c83c1122e187c21141418b660004188891b00e6244c02d85ff017224cc2278047121224bc01084a7095a00b401580271c8e3e3425789310ade050449a866f0b8614240ef80cd122e0a7420e89390c761614396845b12463ea41bb890b18f6407c0ca89190b362bcc552445b800216cc48b891b00e6244c05c80b11046011c221845f06520d04812832b12160b5c48e8cd71e82072421d8449863a09ec0b783a505c9107600085b300e6244c05888230776248c22f832906561af4349891c87770ddc64c41418b66000449780731226016c2ff8e471f1a24c42b78021095e129c0168485095a0c4448d80b91266113c0238909028217040ef8509122e) (ReplayFast.packedGroup 6 0x44e049378002275a49ac001139924ce0008994926300044e1492f8002273a495c00112e1249600089c8924700044e9491f8002274248ec0011341246e000899c923300044d94917800226b2489c0011351243e00089a4921b00044b7490b80022972484c001147924160008a2e91fb000451848f98002263246dc00112f92326000894a917f000452f48998002261a441c001135520e60008ab290670004558482f8002286a416c001152d203e00089a6901b0004548480b8002291a404c001153120160008a9c900300044e347ff8002296a3fcc00113c91f6600089828faf00044af47b3800228ca3cbc00114f91e4e0008a928e3b000455646fd80022932378c00115811b8e0008a208d97000453046c380022a2a341c001148919a60008a808cab00044ae4637800227fa316c00114b116ce0008a868b4300045084581800228122bfc00113f515ae00089748ac30004504450d8002282a252c0011509116e0008aae889f0004562441d8002298a1f7c00115850ef6000895a876b18c42ba88668767171c35443b18a4a358a1c9c4db0aee21a21c8ccd111d61aaa1c7c5df093a217c57588f311a63ba218ac56f09a621a2188cb59041901e61f48078822f0de40e0876b022e141c35d427786be2f82137c0f3005d09a629f8508817f006c05f42678ed20ddc787425582e211d210ec6cb0e3907460d785831bb9073e0d38ea8839b01b4053416b834205aa0e5c02304f1067e0ca859a828314bc2cd412f81de39ca096c3c117dd031e2b78888817b0a6422c40b989ae125c26380a8816313345b240ad87e62e3204fc295041501e60d0815480e7047c0b34047819a0422000c0b111de16cc00080b9126601cc48980ad201a04b449a85e907de011c13789230e82067c4858363018e2472023c5b3000204b449a809f126201cc4898141124601e4023890b00ae070429f811d19aa036c48e83311235011e03c81cf000216cc05c8933025a24d40e58727127204bc04f89310282248c3b280ad201a0fbc0398913008e24240588c6100820cf41a4891d123610b40f083eb0cee11e418281af019a243c134810080f3073c056900d0b660004096893507de02e449985e9089e011c48480b115d6318403c890b008202f203cc0010b660504491812d126a027c4988073122602c441781cd03a2015c0e0892f0a7e329466a80e100f224720e7c0010b6602e4499812d126a072c3938939025e027c498814112461d940398913008e24240e7890b00ae08744878f2f02ea24320e7c171030e05ec4868df51f99072e09780010b66027c498814112461d94056900d025a24d41f780b9126617a40238909016223bc0e5890b039e05c40c3817b121a3f341f88479085610cc48e8939067a1a0c35642418abe186c11fc3eb1a81073e056900d000216cc05c8933025a24d42f4844f01622bac1f780471212072c4858041093a0504491812f00e6244c4778c61125e146428d86ad02020d240668240839700042d98141124602b4806812d126a0fbc05c89330bd2027c4988073122602c44778057038224bc29f811d19aa036c22d4141825e00042d9809f1262011c48480b9126604b449a8741033e242c039891300ae08744878141123207dc72882ab122e157c0c0853f1e5e19d4284890d01b601b41e3891b068614320a0c047000216cc48480b9126604b449a8741054a02b480685e9089e05020cfc0010b6602e4499812d126a1d04056900d07de17a40238909016223bc6308041069e341441686ac825f00042d980b9126602b4806812d126a17a4227804712123f6c39981cb12460a940e78917025e067a10ec1a91d51073e00085b3017224cc0238909054a04b449a8fdb0e6602b480685e9089e3f5461c8882825f00042d981cb12463f6c09785bb017224cc09689350e6602b480683ef0bd201cc489844f016223bc5758c57094a00c4356849d0a3224ba0e5c0010b6602e4499812d126a3f6c39980ad201a17a404f893100e6244c0238909039609f414e8291122e246410e8392839700042d980b9126604b449a8fdb0e6602b480685e9013e24c40398913089e011c48481cf0396095448c81f70566394410e89171faa19344688b4d047e2c7c1d683bd121a247c0dd8e1c84ab00042d980b9126604b449a8733015a40342f4844f008e0504484412f800216cc05c8933025a24d439980ad201a17a40398913089e011c484812f12460ec413e82b3033f24640a0c3b5125504be00085b3017224cc09689350e6602b480683ef0bd201cc489844f016223bc57583910d5a02d448d81e1125e2cec28c891d093a07e40188224825b00042d9809f126201cc48980b9126617f429e812f124605040cf8939036a1cbc0968fda836b1d74620412d800216cc04f893100e6244c2fe8141033e24e405c8933025a245c0ef8ebb055624643168047121204bc49182a5039e073420982670f122114227853d015a403472381b5121601040c98a1c836b015c1128029023605c40da8455079624320a0c0010b6604bc49180ad201a01cc4898047121202c4630832906ca0dec48e890b008224bc29580e71a0904b600085b3025e248c04f89310a7a01cc48985fd016220bc0e681d102821d7433482550d8219f4194836506f62474485812d0629050600085b3017224cc0238909025e))) (q (q (ReplayFast.packedGroup 6 0x32f410a80110fd621845ff8499098e330a63cc5e708b531ce16683751ca12e2e5c587c098db02244334c6780ae07e41b1822698bf05c42d64c3998721f0262dc1d90bde39f45864c4580b2404a379c6ad19da1bca621c52d1e392dc65b88cc29883121c5b94c3d88b221144218b2510460bcc003800d014130e666d8b5e986f3694346840f19552b262988ac8986b01a42ab4c338a6a217c3e08f1c9863133c45248a38a66228a0a6c4b709660532617c5251f05056e15d87f282b305640ad8b42985b034c1a081931c3530ae0698c218682064c07f4c1f867e305e10585cb04290c5e0f78316982b076c5ec4c0f8a4e3df2602c1d9067e00d42f08d44980701ac14c80a08f7f02843df80fe97eb06642b78c2e97d7034c1a08d1301fd2f8e14f8cbc97c318443ad865c97bf0b3c32b4bd9878209125e5c0e720a52eee278876715892ede03e86c707f52ebe2c185ac975b1d0470a4a418a4e03945998a40884f10ac2134ba58a5605cc0728a9902012e7e5998100973700e41a281d903da3fec5b14b8b90be22da5aacd4308b1104e140841308aa32a45aa4b8395ce03fa5bec5fd06f608a25b2c2c919412d8e069832f01ce04125a7c73f1781173e24c85cf0c952c8631382a10e8a192a569c5e7091200f426987430a5e2ecc42f886111e61fac5694b1f84fa33da586c5ef0d552bce0c58ae1807214c42698e0f1cf12b7e2698bb295af2de45664ad58f821f1466d88f715a71ab4531c5c714c52b4626a85ed17652b3e2918bb2910307ac31a8411050e212c42484508f1303a42068525030a222c817426b8822022c31781850aee1d1426c8455108a1e24436826b0bae2202566c3c301aa0bca565c38905bd127e77e849e959300ec26988a2958f12242ef84d517652b163098ac3859e37ba560c6131825031e29380c6957f10a46f6442786ba0c720b5c42702d52af61e2873b08b1174e2e9849c957701445ec4ab9993e127255bc27d08f52ad62b784db18752ace207883495630664292874316c92abe1598e50955b0d7c18e4aab85a23ac2554c289154f010c1094aa590be147a551ccf90d552a760fb80931537014c01747d58d1615c45a1415f8faa057a54cc7c10f76217c5a184bd09392a5e23e842f0b112a560ca8594952706a42c44a9186ee1d4c23e4a8d8ec616ec32e4a8b81e607e418e4a8983c20c02543c8d90c952a160d582cb18452a0e13e80b2950306ac04a8e5a94fb17fc5864a7b8e2605ba53cc6a70a1e1aba53bc5e114eb0a8c7474311868e0a5c0ea831094e7078c2e141cd853a0732538cb250786418a537ccdd0d5929b62f18a5694d7136c1448089082d29a60f585e70425299e1458ad694cb1de443a48fb8e4e23ea531c5d50421298600b821094bf05b452ec16f0342049a52dcb1110b1296626b80430939295e02085350939295621d8dd694a70aec3b680b294a305c423e4a4f891a189c4334a4d806634120b1c18301d2058a525c741066e1ab2524c0531bfd291e2ff805b044929165a18bf4886f05b40b480c9024e109c21b4a438c561c9c3254a4182fe3c6251fc0911d7205b216cc27b04f208c416c47f38e9e18e46c646e59a6a0f4c2a986e4800300043f948818002220243ec00110f921ee000887a8b6b00042da477b80021dea3bcc0010ef11dd600087748ee700043b940038002000a43fc00110fd1dde0008776910b0004442422f800208ba515c001145528a60008a2893ab00044ea49bd800226f24dfc001137d28f60008a40945b00045164979800225e24bdc00112f526460008990946f000451b4a3b80022a6a51cc00114dd26160008984946b00045554a3380022922518c001146926260008988945f000451c49f9800227e2507c001141d28060008a00940f000450349bb800226ea4fbc00113ed271600089c4930300044c04a2780022a0a50cc001143126de00089b6936b00044da499980022662512c001147d263e000898e9447000455e4a2180022a9a50fc001151126be00089ae943b000451d498b8002262a50dc0011571285e0008a94942b0004563494f8002253a4abc00112ad2536000894c92b300044ac49538002254a4b4c00112d125ae000896a92cb00044b249638002258a16fc00105bd284e0008a769423000453d4a0d800229b2505c00114e5268e00089a293fb00044fe4a09800229d24bfc00112fd28160008a709407000453c49ed800227b24f4c00113d125460008950932f00044cb49d9800227624f0c00113c127ae00089ea93b700044ed4973800225ca4eec00113b926e600089b893bf00044ef49e78002279a4f1c00113c527c600089f093e700044f949ef800227ba4ffc001157d27ee0008a6893eb000455449e580022b424ebc0011569274e0008acc93a3000453349cf800228324e6c00115a9272e0008a5693930004535496d800225b24e3c001156d270e0008ad29383000456449b380022a324c9c001132526c60008ace935b00044d849ab800229924d4c0011595269e0008aba92cf00044b349a5800229524cfc001133d26860008a14933b0004521499b8002292a4cac00114a526360008a4e930f000452849838002287a4bec00113e925de000899a92eb00044bb49718002285a4b7c00114252556000895492bf0004513495d8002288a4adc0011449252e00089ca9273) (ReplayFast.packedGroup 6 0x10c52c85d315d61ebc0cc84d31bf205022bbc57701d940663098e729fb301147ec501787d60bfa80ac59b11363184083800720a5404e3b485f50d7119e633c8b1aa023197c7444c5d8a4e317407f500f832a3fda806c73f0a4e033c0c58c2f20a6226c28e8b3ea0130c8c18e842d0d29401e2dd85b90601400e43087eb1f85305e0eb8293182d4006265859a9df3178431384d9008a14c477c45d3913a226c42f88ef0ba6358a7ecc4d309393bb626d8fd89b7f3bb46df4599913e2ffc6fc85989ff701a409f4ff9853a01ac0ed8b489fef00cc14e806b1a593fd6148808901512c2e26d8577010e2c2a5fdcbfb04253fce1528cec9fd32bec5af4fe796be003c0554b8b832e134c5c54e2d832600cc15284dd021238b432547f78fee09120cfc56f033d018603084f51a2d3f9602e82b5044d3f8601e884b19a21fb442c820f1fbf005c6cb4fdd885a11f27edc3331eb93f661a68f691bc22272790c5451e413f5627c8e5e9fa715042fd86c09f9b134c70a4fcb8bc22c8426c87451c6623627e4c7451c353f1e349874f0d71017e2a1805e9f8b17943e087c519b623dc53186aa965b06dc5964d278316349a54cc52b153134460738d1109913f0e0ea8f9095332a6408244c98d1207b47e0848d0fc62d0c2648cd096af1a1c2f28fc116ae1aaa7e0c1ed0bca08427dbcafb1ec93eb603e82c11833187c60c4fa99802330a6f0c035053e2c9466d8fa91166172c6f04fa9806a0a7c5928cdb1166003c1054ee789de3b9a78fc7451e3d2b5e56b87e49ebb1234313868f0bc23d727d1c1bf16d5313e2b28c4e9f3b03741f98db89f3301a406787be9f2f00d414f8459108a3e1e5928cdb0142003c5af4f7d87ea1bba7bdc7410bba2fba5c5cb8b02113dde2f184d714ad3dce42484589ed3136c5fa4f6580d206340504f5f99f212527adc189162d3d5e0c98e289e53177c7884f2589ae237a25dc6270d0e07b410687e30fda33445e184bb1d713c7e26c8bee9e33137477d4f1189aa121c01d852b17662b9c5b14f0b8a562b42780c4d517593bf63428b2117f20ec277dc06b18593be62448d569dc713b453e4ecb8bc23b2a76bc55909e2397a769c1d711a6234457c8b4d042a00141224ecb8c4e12340f6868f1962083202fc4ed00bd3b264798be71d73189c2ee864a9d5701bc7554eb780de33ea759c5e30d553abe24485e309353ab626d8dcc9d5300e42968fc69d4714a472bcdd31cad3a661c3822e9a6b136c60748af8a4e15bc24384d3159200ec2cd8015115d349e0378553019e349c69a4bb589b6066422c8bb517e93a560c987be904320845664e6583ae0a4c6a780391cca21126f9cb5719b1307e29f8df291ff23fc60f4e93964a300a02fc05f09453a2e2a185089cfb075c7354e738bee170a169c65d0c720b4a736c039019e1fa2735c1890072033c07f87c11ccb336c60b47cd8f9a0baa72fc1bf0a7e16c23dfc0330f7d392e1b986c09c8f177c6cb4e438e8a366271dc1d9183d23c62a188f09c67149c681889f1c3538c62f3848b0a5600e407381ed1a220842713c89d0b2538863a886989c37065c2cd8517020d383e1a68e1496070b145814e098bea3a2a098c13105e5381e3af866b1b6d380e29e85590a11346e16d831c968307545a0823c82a705540a981a10251344e68981089607389c68d47cd8f9a04d22afc55f160538066eb88488d7f1d4434983650d7d37f63a085e90d5937ee29184df0b352c2e585859a9bf3132c054422986ea0b341144903852a240a110c5fd06ee0882643c4d7190d1e263a187889bef06bc7e04df580823dea161c2c31e0135162f38d44974b121c5d24c5b868e316a135c28f04d530161528c0482c715cc0b147e7806e1f9a677c19519dd2b4e1a68ad29533121c54c4c2d806630b256ac5e515a90c462f58310826710b4099423b89b608ea6f6c5251f3137762f08fc29baf14947c34c9f8a4a327a46fc03311bd374e01e8f969b9b00cc7354d2b80aa34aa6b4c03d1c4134460048d68995306246884c9989ae32a2546c03b1931185e30b8a8c948315cc5204bf58e862fd2590c4d91641371e0208f1099ef068c79242dd86560b72189c32b0625337e19d8cde94ab180467b48fb8bba23ea04ac09514a90e4e0438392862b121c18a41178a96045a05fc01f017d370e0d98f9c9b6f18847d64d89851636226d9c53f1ee536ae02a8e5e999301546644be18bea2f826d2c0ef1d6d36862788ee2817703c405d42678c02099a6c8c5fd1b8d04ee02e813a9b1f06bc7ab479185761e426bac53f1f45335602b8cd4963b06dc58e406380c63b5a6b2c1bf1d452ec62a58bb0992707ec6494d51811207ca6a3c43f0e0a050a155c1f7055504562a180590229351624481ed1ac9350e29388891a06163c0834d41832606044cb4d3d80a6087a1d9c3b30d5d34ee2fc8bde9a73062c58b41f583ea01c2684c2e307c20b9a680c7491b6d050e0b7814302d92ca63088b2899ef0dec45646038c0613dc5ef42ab8556088a677c4e5197d33b601b84dd0c4e177c244864b19ca23640088cdd97fe02822e7c7b517861ebc57585df0b9d33160cc8598997f1cfc4514cab854a00cc27185e911bd32460fc8c909953217c5928037001e005c05184c7092d32862f1845a9933034c29881089917015c7654c87806e076419f829f18f2)) (q (ReplayFast.packedGroup 6 0x7b448e4bab86022eac182515980a613c46084c71854231c42e89158967f189c2ee8b3ea2db05c463e4aa783da0cec553516b92be30445125029913e2ffc8145169a152248a8b3c9771822246a8b2c0870ff13b9642f886111e61fac77251638c4e2b1c26a8ce2a0530664814516189da3042638c2a10bba1d0464b85dd0e820d346389158a2bf07b44e84a4b8bba1a1c525515d83be0aaa46ac5d10baa23528adc1fb13ed45663a0834d2165455e0298aaea2ab070c4865153a2964546500914f8072203a8a6c3db046919fe33f8a01006a1f6285dc7272175452e01e803b13313d3e1658f4ea29317a45d94bc983be0afc1558bc8955f07dc5574fa985223ea271fc5b71c7e20ba8a3d123228b243401b880e886f0244061807b086d2cfe75c8bfb167e234a8a1c59911b1450604389f0a0571364151902b0c9544fe1da88970605428615e90a0a1db06ac2198a9096cb17d42798613059230445b290ed0cb90b0e279807d058544f668e86aaa2770f8436644038bf2100a89cc037131d322616685f919123b7a70bc0891c2d39ee27982c91cf544de4ae8c11143944d61498287105e30443d95133945e3044371513181260af406447e18fc2336271dc07d1379221e01a829f1c7520ae0c380691a59107e0f6841f110e20aa738c0891ce143463ab90d09aa3075c0358295041e0854052833b1aa119fe01b803d0ad518ce33f86328ce319c4539512f80d21fa25e8c67f0e522f42896c06b120544ae21481fb17ed44a610781eb11f9449e343867f139144960ca8980a24700cc01d87d8a243065c1a885e509122b4c88fc01315c13f163e0885f1d5e005c7e28ad5223b1cdc333511b832a136c2998351007217942448a5715c2217c430800d00261f043f58b691f82041c04380eca233122488bc0cf15e5445630e85c2a22707ac5175111853e0a2447e510f83d60a1c537510d91fa3d6c4df510b90c21fac57587af006a02240f58289041e003c05251098bca3e1a883ca2704ae1e5a882c2cd06d23aea881cc1d182630945ef454d80f61532880c43f0d2942b63a190ac9ef70d0c7bd50ff87862c1a87ec6091b2143ee3db88c2a1f30ed43d550f78f8a042287ac5e1164143ce30d85c2a1e315d4318867f186143be15b8d9ea1db1d3c31f4e0583563812673c08304f123fe0ea88ff19cd43ae0368d2c954714d45514c5f80ce12c462f8b68a18b18c486250a18c724282874c399064d2a8e5518a568b1f134c2f3849910b2189c151886719ca163c5804df98a5e134c2f286270e7e37e2873c067014943960c38100a1c71a1429488a510c235c2870c73f122d437e14e8caea1bb01b448150db8bda0a8432550d990be125a86bc2931229435626a864b1aae236428584cea1a719d428450d18c7202ca867c2a309c6010c0524b3f8baa2cfa859c5e521652aa60f58aa8a19b0a1c53450cb885611d2864c3e908fd431e0ca8a26a18b19fc66850c38e6a1aba860c721100942fe4bc827f12e942f68548800a17717743128c9711f542e60c180a2979b2f345dc50b7866218b285ac3f3060931666d48c58a16729bc2e6c5cd17f542c65768db4871f14d41c750af8cea18443b18e88a15b14cc35450ab8c2242a62ad8bc6a14f14d43a0838ea14b0d3435350a38ba2191a850c4f90eaa02ca64ac6270a5a1a141a787411f5e2cd447984bd1929427e2ee86850e8232d284ec1711c852c4e1a683b116262c1a6eac7351ba9426e0c78caea1330a5450c509780ce32ba84ac5231445300639d818d1801424e2ee85df1011424633785450a1142363a2908ca11f0a1465a508d8e82288a845c52914453bde30e8ef6984f309c1064dc585663712844c647042a18240e985c2a10f1eac05146338c6622c2842c69313252a0e42f886111e61fac35682130e3e2a0a7d7c6851f5d2bf60c98afca1070a843cb50818a5614b4404507f965e2a9a83ec72d1c2141ee26f8739052e355a83cc28b1bb941de24584e116d13de630585531ef141d63448a40a0df0644499506591a641927e4c48b0a4e177c24e885f0f8222747e4506d8bea3f1a834c6291aad419e3a386930d71419613e8ed8814f139415280a69d3f19d474f50638e6a1b0a600c0ab18023b6282ec3c708b1416e47783c71609416647986290bb1415639d8d56a0a7186c30989d2a0a3234c76c504d8d0a2cd42f185dd1059412e823890f06a218da823c34f069a2662822c5250a5a245a821c7430e7e16ca820ca070e8618da81fc5e51df940f634285e516693fd626e8ff4a0771ccc307503989123dda346ce8f03da1a346584f8780720d3414f81931cf23e1c3e05035810e219a7ccc1871f313ade0c48eb69acf359c7ad503380de39b2088c1110c753d5e19f82149d930a7c295834b1ead348e76486ac8c4318846914f0995d601ac0448f08989b1354313827d09e21564246852b00762b1c6ab8aeb0e3e234c5b58647016e31326aec4f10c261db46ae5031830e32ba817c34f1c2939f61a58e7ca05b14ac01d834f0bc61a146048f5a9d273a4c44e4d87810e10346c34ba397462b627d4ceb901123ea2815c8d9113e2ffc814c59b204b132c661502388622f6a810c33f17dd407e1968ecaa037063c2a98e58a02f123423647c3865a1f0a33bc677202d37e61518d56845317e411445d3891214bc269834d053e) (ReplayFast.packedGroup 6 0x179401a8983110601ac1a88195197a136c2504ea38bca38640e98035088619ec75186850a4a3c8c417806b1f261ffc8da901b1002377c40791b986a206548c9501b8cf6063c72c85510aa62c6c51d4ddf87d2377c17082fe9f27179419d8fe69e4714942f280350916138424e8e231c2a2bac43083510f5e1fac10781eb1c3a25dc48e891b225a0aec2148171031e11d41f489329c3b138470e91af02e2063c0c18931137e26e415d8429192635ec791847c9c3b19ec1f481b305fe3e241708905057638727c4c3e91bbe0b9a751c5e5006a19ec40689830a5e13840358e231d4622fc17f82e11f12252c6ef8883032a3d327c4c4e1031e32bc24484a09bbf03c40d98ddf022613fc00d801f029e04a42158f891725386601a867b1ce6386441c895f101201ac24585230bce13846578195031e246449180db1f2538662f2901b0a4a386406e80db2372122c2708e15235e0d448ddc18f126546e634285e5006a2004407818f236f0d448c94e19a036149401a84430cf60c1418083eb07d20f5409382e71c3220bc4008a3b00d6063c2a98e59236b136c09b4e198a4a179424584e11c2a0d448d7818f1c3224ca8d7c035093a2bac3d7912d195e418e03489bc9c3303c40b8818f030632944dc801b1c31406e01a867b101a260c29784e100d63a8c18280dd01b6252c441818f1e993a8e1f583e913ae406c4a543a18cf618540f183a10e3e46cc7519023a0c63e5c511873713fd3e5e3a1873d13c93a8e1638c58874319ec30a81e31ce609cc1d08ea3061e2602751d1a920463e5c38e8a230f261a142f2834d09163a8a7cbc1e30cf606647cb830501ba036c2e185db235e20e440489231232148c2708069069637d28d7c199069a46bc3429193101e138470a51af90e63ec43c74f9783320eb41f98f9710722024491848b0a46179c88dc4e100d232ba7cbc1990bca0d3422c8f97108a336c6f08cd909c212842ea8b131001408e0f181ff0cf6446c3348a27143e1e5c18284e101b6412c70a43a18cf618540f18e73235209cc221841907ce0b1c62c80dd01b60df417e82510ec6170c03384b10bb646bc09b823709260e8423a8171204622644c789890fb224341a88fcca04702843d787b515d62be4595902314461e4c55386caa0473ec426d848d159e36644008553147509ce13991b52356408c84c8981052625d284cc29f2131408e85f827d236e0a544c787350e5226448118992a36f257c39a87291452408c51551b584e61c7c13e867b0c2a078c62c91b320c60a7c4c787431311418e5139063143d46ce1fa86ef0a0a0c1262cc3e705fa094462c847684e719ec139829f052625d418791b18c2a078c739430f9132263c4c487d9069a3f344c242738cf609cc3348a271302287c30982950bca1a1409b8a19179e078c4878e73061e446e1f983f5235219a45138981143e1e5c4e286c30a4a13846b8818f0aa62172139c27d0cf609cc30a841903c60f9c06e80db0b860df417e82510bb612c409b91af046e446c2498899131e24344c4897911b6123429286351781446e1448a37223628ba8d7c23121a20b9c34a842903f6341c0e28474a237289448d8685179d3ec6438880d1072220c3dc911a84e709f48d391ab217e09cc8d6898f121a25d4292803906a2075c56a88771a7225cc495842f07d23ec28d6d1a7052a257c4bb85e50d0a2f3c09b427388ca09f48d391ab217e46a48d6898f0fb2179424581371f9a134c19d820511b609cc87151ad84fa0a544af882f0bca1a14292848b09c22ecc7118e1510c225c410288a504e703c421481fb0c462ab413982e1046942fe85f8289052a25ba8d5c989052a1b8a8d4c035007a1f628d3c983052a226275ec5df1d7a2b1a8d2c2931cd5468e30486469adb039c6b651a195fe005c5a8519f8c6a46760448b709aef15f46bb4fcb86963f2a8cdc195205546662ee852922c5465e31385e1113a226c5f385d911de3ae410286aca32b07ac31951938a5a3aa43568013232323d468180fea31f135c70a4bcf8a4a136c1a88bcf033d46360f083690596070c7208d3c898b14bc01b84e50e7e17a426284c28d4f17ac26e803505461a9c4798b2519b62f9c10a864b001e1334052518b8542122426a803d0c4e178486d916319ca234c00b8af9042a0d341a585368baf175c66c4fe783da1a1c5374d59806a0a8c32588d911a62ffc57c8fe68b9f138c01a82a30bc21ebc3da85cf15f22f0c00b8d590c95130e26c8d570c96130c5f444c5898a133465780111601105e26c82a3082d163e0ca803909b2178424485311df232bc00680110b1d462603e8dcf8c3e373a8c3c52f158d42ce15d90d09e9700d42f384e10a623d2a2e9c7430ba5388e2f2833b03da1a1c35688f319b6217c71182109dd317743e087c517ce23dc77450018596409a6d3c2b91b4d3f960fb8fe491ab23548594417882e0654800518589aa21928c1ccfd138146060fc83651ca12c560ec8b151a1d45fe147829b0f663a44417517d83be0b0475d5025913e2ffc8128cc4a2f7019c25c5179921a0a744bb50fb8aa21b9a2c7c5e109ba122424c88610fd629d431382a315d6234c32387af10be1f042c78739032a021c080912d01da43ec3075083a10628028bbc2a5053a286288ac1df222945d62d08723141d45ce48782a5121945c63968992a2df)))) (q (q (q (ReplayFast.packedGroup 6 0x14406d8bab01e2046427f8c6e824313cc33d8669069a048440685f708ca008444185210072184c80c8f7103a6252c09ccad51eb5048609c89830592048209cc1d715a61282090c34d0c2a078c45d894b0242220c89084a0824306440f1867b00a2036c5d58305092603c41d683f5141632944eb81a50aa627a4090840708a6211c3e8813884e717940a984f30cf60b4455d82730bee015401088b50a421214013802d005603242738171036e06ac3098d2b2032195c38f875708c6074c3118695064a449c23f856f083e0d4445881ed126200e456a8b16883f265c4db841f123911fe4e389e9117e15d420f427382a613cc1688abb04e619ec2a784b50e3e1cd439480b3120611fc5988a3b0e222012598c5250bca19ec245803d09ce15bc2698d7110be22742ca85510a1219e406689b506a22b8223fc17108fe0fac1f489d5031626d2481c67b13ae271c388c61116621c445ed44b589e60b4455d85e512061a1429284b51c3220bc40781d700720d4458d8ad5162e09fc43b88010f661fe40db83e91b593866292803d1b03139c5afc56f09a6166c5768d70896b240c34284f305a22aec2f28171096a20bc40781d7031605fc58d88010ff209fc1f48dad0f6512d627982d116ba149455d803d1cde12d427386790ade3f3426983511ae226d4499885f0aa6389a59bc1eb21c52a9e10290e2920713cc1688abb1306203444181d7007a14bc553835115aa2c5c4814abb837a342c1694aa785a213cc0b88d0b05a6220c0c589039cde252a1d0ce23117d0b4e06d8aba84e7054c16881e307ce01f41be415383fe0e840a9871f166e288c371898904e617940eb9023144e2d7c308872b0fd61bc443088c505a61e4a462c5e50e3a14a46c04273966e054c1d082730e3a288c37189890d0a17940eb806b006a23143c985f709d611940108917208a13fc1a88679042a27fc3f287ed169a23dc7a348c5966e262401a83a10dc601ac0eb8a230bca1c7413985291b022bac43087af0fd62a9c46282150d9607ac1a88a2f122e324c70c8695120613448594d818e3a122c52c8928966f09cc1d08153166e1c7c0ff90230c2236044af8a1f131e3a8c03581990e6243c416989c29b03184459b871f03fe1d0c394898113663604169c5f709d60b4c5944d81943201ac01a86690a4a17948dd8797091635c46578861032a1fac4878aa71b012cde59b898f0e6a383c4c84b37806a110c70e883912be46d475181d700d62cdc48c8195015643c43d785f709d6008457c84ff0cf2279439289c3216628940f588c50b92171409b856f23392cde751846501b62cdc4044e1d806a110c2f28735237238748e191c10bee13ac01084ff0cf228a44da81d700d60d448da8cbc8cf3184433c51c18a4a179401a91bb2382075c03580ab197a1ebc1a88aeb1ae2203a8e1c195203642bc4da51c1905e25dc1a891bf832a3d2a70ed1b90a4a00d423291bb1c3a01a40c780ab0f5e2bac6b88e0f1475387623291b9237e075c70e8a3b215e200270ec4652376036c29285e5006a122c6b888610fd62a9c10781eb1c3946fe51490af137946e64eb8e0f8c22159433c4153874209cc0a991b91c1e46f638e8a23144e1b8c34285e5069a075c58d8b5f122e1fb423288f70f2614a435651b99132263c4ba89810d0a17940eb830f163611944864e0f806a383c41c895f143e3a8c035819921e2119448c834b22bf303c26d8a20a1e320e401a88092376122c2f38cae9c1f383c29785330a4a220c232880c9c1f179401a81ff1c1e412c42e86850d5a23cc66d821503ae46e44bb4e0f806a3e4c2f2846521e236048dd8e0f03ae457a8ddc4db09c2393a8afc5e5006a383c0358cbd01560d343d7879715d635c2707c82f1c1e28626c0c465006a06640c7818314321e5c31689c513c6075c24584e101e2360424e801b003e21843f5820f03d623f421d831d064a0b8434a82350c7209ea878c5e5006a260c334880d03ae01ac0cc834d09c232f20a9c443074209cc33d81530e3a262451186e30d0a00d42f281d71636245c23280db0f26122c2948f930d96377c70c91af09ae04da70cc67b01b6377c49a80f102e205d40898e1913d5054e30981529e470fa406e830490bb260c0eb8f2282a7054c44c898f12ea1a142f281d71636243406d885c96370d44754485d931e2264292867b08ca46a43ec8f9311b6377c49590f116362174269898490bb21746b84b1b8cf615442a98b1b132143c633d8ddf125603c40b88179022625cc70cc01b003e10ac804816705c2049a0a9c4430cf600d40a9895f00d646d47518e1901ba036c282892320362c6c72c855313c93a8e41c85270a46246423288089c33110c0a991b512be01ac70c85bb03a600d459b880909d61194010891909fe065441c8d3f09712cde41c80350cf6122c2f384e1093a32bc4308195031e1fac48c8923041e377c8af41539c32074c01a867b0bca054c06e80db0a0a020480d8f2316361a1429291b7136a25dc499806b0aa62cdc72c41539c3216ec0e98ea309d61194010852109fe3c8c0a980810971406e0ca91ba82a7110c8da867b07d20bfc34280351f261794221901b1a7e054c17091b7123934fe03380ab0f6a04dc5958d3ea03717942218171032a060c48e8997085611d423c813705761d5c246891b136e07ac04490f09e47) (ReplayFast.packedGroup 6 0x286c1398138846f0b240f1837d04a60f7411b80930c7210f437a427389e6116c292888510aa09cc50b85f708ca00845e389af09fe257401c83510902184c7b881d7097224bc033818b1f7509ce22d88850a4a13cc2f78273094a1d0c1a688650c263dc42698487125e2ecc0c88c9e84e717bc22d84f305a22aec4d783510c263dc4753892f090e445a09cc13904fa09cc2fb84eb08ca00845e3852108b621fc4c589af12ba2cdc01a8351032a01ac6968c0f019e1d0c39a892f094a42bc50a4273827209f422d8525142e21fc4c585ef09c228e425282bb143a09cc3f380890f1d09ce51c8273094904e609c85f709d611940108503054d2f1e33d91b0854f116c442887f131626bc01a8351032a2cdc15384a50e860a7c607800d114615bc43242a790fe2cdc0ca8351006a19ec1538bbf142a257439a829500d6303a59bc4db0f1d28e61a687430bde00f429284e1053e0664730413988b614944c58a17006a17bc2708139094a0a7c0cc8743069a398209cc67b14721cd43948a150272270251cc4e10bde00d433d82730cee28344ae81e30832107c79180cd01b61d5c49789af1382063c2b888a2941b00d40eb8f908cef14943f587ed10c223dc6798ace84e713842f78035110a149433d8351067626bc20e80db1bbe2efc497895d00d2063c14a8153995e121c43241398c220fac33c8bdb1a02141421682e70ced04860a981210e3a288c34285e5027209f415e82d1145e289c0f5834d19b21f8c139879308ca015448b88b5125200e424289038c6a32ca139c1eb0bca1c74342848b19a218d449441398242288c38e815309e619ec1398a27069a1c443c98465122e411401c8613203234ac7b881d30e3e04e449a4711869a179438e868509e6122c01e87110e3e1cac05986f10c4618e451781eb050e32ca388c71d0a52122c1a685e50d0a13cc35688f31ba60a4c14386e3145e184c7b88c11126a0144816891684e70484511871d02a613cc33d8abb122e411401c835104e61e4c2fb8e6f203234ac642893503a61c7c0b880cf15aa03fa139c1211446054c2798abb122e0d4401c871d208a179434282730f8223cc356871f1cde139c49a80cf162e04145d2817101ce27ac23e842b0d95124e0f58cd0883f18540f18c5884e7048438e848b14460d4401c85e502a6336c42f8e3109361b2c00b827304221c44889412182a613cc33d81210926287c505841f0e3e408c39880b30c22270c32e86390b7617dc51291b3101207ac143895f03ae240a505c83909e609f415e82c9144a257c0f581d7120620242328919069639ac49186131ee1240e41c848b007a179c10787eb10c22b3c2698a20883f124c50f8ea3107213cc33d841f1012119402a8919116a0d2c01380c50c2640647b8807d03a6248c8d2895e883f20e401e841f1232065c481441f807a20e406d841f02e2240e5af8a2089270b44249871f120634ac404490389e60b44249871f0166188c55d8919007220e424585e71206274434781ed0672039c6a188a49207179c41c848b09e60b44249871f0166188c55d891900723a8c1398e6f12be248c0eb818b019e1c4451281eb04fe083c3f587e31a06334428e81008e230b442798093216610a40fd869504e230a411a449389e60b4455d89191d4620e433d8493101217dc02a8021054e22d428189e5004e2efc06484e712be06dc2b789230c9f0f4c693449389e60b4455d891900723a8c41c8e6f1246062c6c0427385a219ec30a81e307ce316424982510b8608dc3278093225504860a984f303fe179413981210e3e1d0c39490230cd226cc30885250e22412c4878039120609f415e82c911fa28640f581d7041e1fac6818d39138a15a62b48bc69207197405985f7041a1e5a388c61102421d0c39489b30e3e1794279867b08ca036c3cb803d041a02cc329827d057a0b242dd900711fa28641828d0905c207ac0eb83ad07ee283410789c5045a1f94037883a841b00f4334848b0bca188c31c87b111fa134c59b41218bca13cc0ff867b02421a14292820d0bee119402a904b116a1ab4242802711e6336c30990191ee2074c0f184b504fa0af466c8b1b0aeb07ac48d44b58d0a179429281ff20961ab4477884311ea340c47984f30192195c0b886230bb212d42ba8b1b08b225dc1e389328aeb0a4c10389bd1a7225da25ac90f096a2712106c1210a4a1a142f281ff041a09f415e8711091615d48258e568e231a142f287970f660d341d881eb1be515d629286850bca122c01e8f93080e0d341d88dd311e5101e028862d01e232940b88574841b048434285e509e6101c3888797105e0d341d881d7052623cc7548cdb101e08340f681eb0ffe3f8c3d947118a4a1a142f281ff09161c448258fcd0d5a23cc6e990d70f61204e0b88b5d00f611fa388c03d0916149434285e501b6107c0b88b5f0aea0d341d888f321ae374a2bac03d16be1ec220fc0511a16044a203c1210a4a1a142f284f30c8218540f188bb083e1e5c400834d0762064447a88ef1a06210c203880f096b00e458b440783c619ec02880db17560c1424980f1075a28e46528453034a101c3fc441f83c622ec11c85250d0a179404d81ff091600f420f904b1f9a1ab447988f510ca336c42f8dd31a06204c24d8015002e08440f582a908fe03fc489447f832e41ba20fc1e30cf6)) (q (ReplayFast.packedGroup 6 0xcec0f68fcd1162189c41647118e3e1cd439f89d320a60bde2b2823e85a7036c1b586d10ade123424785250d0a179433d82d305ee333c26c916303d6465c3ff87b3185e377c71e8801031e1f62368c44309ce04da169c0db06d619ec496882d135600f45af8ddf01e2247c169818f11f1174e47a8d0311e6336c40787ff0072039c7e080130209163626f8e1485ef19ec06d8bbf05460a5c4ba897101e20b4a090c71d0bca003c090858d05ee0ca425088330cd22c8415088d315f223bc66c85d503da358c45f853306b2220a17bc2f7106516362f284a11066189c39f82f706d60d5444188bf007214cc8cd847f1f250bde25084d90e7e189c2f282f707ee220c01c853323362cfc23fc899052e0a2c02a84ed1306304451b43f78cf6016406d8e8b0a86355410442f786a20cec4418265117d04860ff86070bca19ec2508833101a189c39f84d9007a14bc2448d57052e260c04fc61f14e5003e007844f001e286c09083290cf6027c17b84910bee13ac2328021178e148427f8613203212e40e9806708b622142528ea7135e257442a87430072065c149848119f6033c4978f711a6a262a17bc121001e286c04f832905ee13cc3098f7108b6285c01e85ef074314942528ea7125e1d0c24384d303222ae217bc45b142e262c51c84a4813f0ca41b58355013e0e842fb84eb004213fc33c845b0a4a110c09b856f135e21fc20e898b142a2cdc07381950e6a405204fc32906d6116c2928a170bde027c7378e0f09ce121c26989af142a24bc7ec87350316327a04fca1706d6116c1aa84430bde383c09b89af083a262c50a86890e6a2f3a007c00f02420ca45118839013e263c27982f7143e0fdc4048465178e24644af86131ee2075c1498e6b12450fde50584f31d4620e401e86131ee2288449184d3032235c45af88610e3e1cc43f580b3138618e48668a2485ef3a8c41c832906d60d5448c89d102720e84404413981ce1a3c01c848b1c621fac68188611112041c2c68d70813f003c5118ea310720484194867b006a027c50f829f033204e42fb84eb08ca00845e3891909fe257c0eb806b1cca39ac4f289230c220fdc408915e827320e440491bb0916179c714409f806a3a8c41c832906d60d5448c89d1032a07b407381070f82336c7188809178e257c0eb809e801f0484194867b02721c7400784f305ee289c3098f71126a11fc3c98465178e406448b86e303a6469223fc71d1252123434285e5007a1c4413e82bd145e0f760f5890285ef13cc38e86850bca0ca41b58355122e1b2c01c80e70c263dc41d08929126a1e4c0678a98801f04e409083290cf626243098929001e289c14f83dd0f2617dc2758021178e406427f91bd05ee20421eeca27053e1c7424685e50a52463c26b8e290e3e408c0c68574801f262401a871d0bca0ca41b5835508fe245c82286cb001e0f722bac569126912d6308856888ff262401a871d0bca0ca41b58355122e4114365847f0f2617dc2758021178e13fc37191ab0cf2075c5068f9313fe1b445ab447f8e3a23145978e30841b005c7e04139827213cc2f28121065219ec10684910bee119402a8021178e22d429084ff090a009c30990191ee212e40e982f700ce0e8423f868510221ab425a85d311e609f415e803919b615d466c48118e3e1bbc81145d38d0a179435684b5163e23ca23fc8750cd2252c441885308fe033c01c848119f50e862fb82d11a5611c4642420d827213cc09083290c263dc42e983a1041a0d64408803d229d204629286850bca20443cb8801101e0ec46038f5a902314942f2848b10221d0c3d8890f138a3f645738d3890233f3448986f5924a40b43d8420d8dea00f410646f58a4a1a142f287971c9e20043ff8743076212342b7819103da23d4458889f097e166a106c5250d0a179437a87430e521ec431689b309a607b41068a831ae11bd624585250d0a17947e686ad121623cc66d885f1f2a3f021d0c5e506521284406866904e600f429784d30e860d641d045d38c2604e42798f710bca048419484e706d60d542a7827306fa1c7c39a8e0f147600f427982d10166188c24685e509a62cc487181ed1262062c48e437d8ade12342928fcd207a203c187c0e70ffd09ce406894b2232220a09cc5e502420ca433d81390bee13ac2328021178e148427f82730d0a184c80c84b903a6019c1be85d3121a25d44c08039061d174e2f28035213208543f587ed17fe23dc6b187b1121e0654050437d84e61794194844306aa19e409b837d121a236c01c83dc86fb09cc2f2803506fa1cd44da89fb07bb039c264437d806a09cc34285e5179e46b47c9891c861f065c149874323250a9e2f28f9314de07ac48242739132469c42e413982420ca4309813904e60a9c154c7d91c9e3bb43cb42a784e61494153874314720c3a153c48b0bca19ec4c087b1231e296438f902310c215943f586ef141a0fd450c42738bca226440684a10ba619a209cc48f2352179419481ff05d2110c1b58355026e019409c86850a4a12342b782730fb2203c3ff819501ce13240098b9e84e715bc24685250d0a110c2f2864109a63f346b8873510b2217c5758861168623cc3d787eb01c21aac33388e11022094c2e88635099a3364108800f03ae0aa48e180a284a712342f290e31cc6219a09ccfb111310486090844f0242) (ReplayFast.packedGroup 6 0x3aea182c80d0a5a064c04d91230d0a078433d86ad11ea23bc6818843149a03fc22c80e7019a0eb43ff8357060916be2d784ff0b59349e356911d0d5534061a685e5221d33ce4c890ab1255329e42c8ea11505327e29f8329069a3cd40df898094df178c5378ee51dc131be0eb8ca6985305c40d7810101ca25ca5fec36903c209f414e8e3f1d752f6e0798db096631d942ad823e965b1d6434a48d58bca235258fc55b0cf129be2f28ee51d1a29ba230c67b04fa09fc20f898286d7036c29f836b08c115de26c85dd0cf60da40f08f2310e2252c40687b90a5e2b1c8b1885f04fa1f0444e8abb110600ec067818b1a720504080833d0aed2aee1b481e10cf6036c02b8301171a409c5fe483783c217fc52385f10dd700b42578b0e86a71b4422182e90b021a14292848d0ade2aec28687110bba13641848a01082e26641a98eb911b2234c44f80c711de30bc07e86ac86a71b4417484430b022aec28687110612280420b899904fa0d4c2b5805509da1bac0b8817f019202444ec46eb8da2136431385810ade12342928685185e30ec44e80e510da2764041907286a709f436882e90886160455d850d0e220c2450084171332136431385dd091a1494342819f032a3ea414e889d11362ad44fb897d0bb223bc07080e701ca187c0f183e704a2079c356857f13b236a419486c90dd6328a184c4d90c4e17742b7848d0a4a1a1456391990b1a216442f8a4f1686334444e830904ba07c46fd87dd01fa20dc1a94abb8da216042b7848d0a4a1a1422186131c1e283c39a8abb1402105c2758bc71e8626644be84ff0c9e12e44dd80671cde0fa42b5803309b606545858ab51a7e2764073827d034215fc1aa90ca95771b447078a0f0e6a16042b7848d0a4a1a1433d85e309a63854567832910b2217c5a1889d0b2605042a8855302e203f44dd89991cde0fa406e856b05fe053c0c18f89024a2762505c057171a2a241ea82e701e2409c2358ca4855f09f4147821f03ee28da090c5250d0a18dc8258d62822b07842fc9104801f027c227809f1436003c22d85b507de14943bf85eb0e7e3a9c2b784d9022a1294150834d0242285c15789af0072065c8db86778a3a4052157c45b0cf6036c7458aa70aca159c20e8a15125e1a241e58b1282430d3415084d90e7e17ac292803d090e355c6e986770c5e23cc66c8b3b03e5045604f800f07de286c75384d908b615bc39f85eb0a4a045420b89af06a2403449783e901ba159c09080b1165a262a058c03923360654058412184fa0a8c14b828b1316257450e84ed00fa024c7424115813e003c1f78a1b1d4e136422d856f0e7e17ac292867b142e00f42438ad110be2bac430889d0f5e234c3f5859314ce154450e81150a9e26bc2848351201a037449741159d4e16d43bf82d31d2e25746a8898a813f04545118115001e26a441c85e11442123431384d9013e287c150908d16422364469886115f22b3c4048121055e336448c81ed154e274204fc9a9013e105c48c82af0e3e187639c861d13c90abe41c8527144213642b7919b131e015427682650c96236444f84cf0b36020c0b8818b018601ec4914265852e0a2c8b5409f935207fc33d86071012099404f895e84cb20e42918a2115a22bac469803d09b20a5c83d8d570c8e279438f860905ed0486194834b0666246413289d0822b003c2f281210d0a04544d38929091a282c51382a1211a0d34780879314e61b2c553891700722c6c8db8ddd03a6075c0c98189145e1b8c4c489350c3e0abc45d4aa786b20fda539c5e51eba002425d4a0b9252123434285e5116a240c3c98417122e411401c835120f228bc5058b3f236e13740b88e751311282e15182971312204437149038c4e12342f28529007a13548719163040a385245ac71f0e6627fc30ec61b05ed101e30e91b285a70dac7dc416da146083a08ac1210d0a179400781ff0a4a0b4c0b69043022a412c35688f319b62f9c104885d19b2174432584d90f62101c489485d85420a8c14b828b1302286447e881180aa4582104c8111259045682185e50cf6036c74582090aa215942b384ad0d5a311447a88ef0056227c421811502e22c2449687b113ea24941508fec82db124429286850bca1b44388848d0ade105c0b686ad207a23cc47a88ed11d62f9c681889f1022189c26c8eb914ce22c44368c2f05460a5c103820102b202340b887a50f461064428879b1a7203e424080750f01204629286850bca1ab447a8d03135a00e45e78d3910ee23e448f89ef00aa13b4838416d882e1b442b7848d0e22149434285e506520d4419d89ad123a189c26c9197185e05c420c8eb9199e236446781e703d62224267891b01c2020c0ac8429063a0c944cb82e10d2a05b4389912a88330a8c14b890d12ee13b4640441786d60fda203c039032e46da104c05906520d3419d820901e218b21bec9751256037420c42d38242003c0ff82d3080e0df48254407a0861794203858d0f2e3bf47274407925a3f34416437da0861494194834d06761e5c3d885b3091600f42038df913010b4e29286850bca1b44246856f0e222044169885d0d5a3f34826837d11e623d4416880f01ca0d545928be7113e136480684170ff23ae440087d9035610ac13e83e908e9217624685e506a2203c4d6803d2332137c3138aa69023123429286850bca))) (q (q (ReplayFast.packedGroup 6 0x274448c868f01ce149c6c2481183c2177438888370bfe0ca41b785f1208a18247d788f317ce191456e8ed90c5224a451884e5183a2612388c6850bba393c3c9848f091a189c292856f09b2333c75c81e711b2222481484cf01c21f640418a9a8dd71874090809f05ea044c41c871d094220343a084d9106e3ae41ab836f11a622fc44188ef0a66292a30ec121013e078417a8641022609f4152829b051e42342bb8353101115de0f086ea86a705a47278793091e1f6441787b3091a14942b7805318ae2a7419480e1209905a64068899146e17fc60e4121813e0bd4320811302420d4c2ee8685116a05a42bb87970f62289c41b852509b20ca469145778d0a17740f0867b06d21b447918837091a189c4008793091e14942b784d9199e3ae40f388d9113e2224267859b01c2020c0c7818b005e1f6402e880e86a7027c0898a1f0c3a20220b4c27d0226027c09081e105ea19042ee8685116a05a43cb87b1144e20dc2ff805b091a189c29283290446079c45841698d0a0bd42ee827d013e0784089867b06d21b447918abb106e12343138801101e41143c9818b0ade13646178c3b113a038407380e510da17643ff87f9010609740f3842b20121b543d98d5f05c21a54389812714ba05a2090c80d0c3a19a204fc2f50226027c33d8a07140224444e785810aee14943a2856f09b20d4c2ee844b1d722364469889f11de164c090855101b63a2a225c2a505360a3c2b5897d102227da17ac113013e112c5fa82f5178e3e444d389a9105a24b4292856f0e221a1441b85ff091a0ca41ab836f0be226ac4d690530c3e039c0cb895b10f20f245824bc785ea2fd4221809f0226112c33d82e9140e280448889cf0a1a4104292856f20323d0c2758685178e119430981d309fe25f482589990972065c0338ab30ad63dc44dd864f078e11645aa88430c1a23bc46386a9114e199a559c0331a690bd6089827d05ea07847c8882d0dd717fc02d85f10dd6088a17ac27d17ea110c04f8113089619ec5038a011222273c28690410a4a15bc80c84eb0bee2f1c23286130cae25f4825899905320a042b589f700aa3dc46428639172e071c34a85a1005a00ac559857f087637c417a83269567039c5594bf5822615dc544cf91105a16cc30ec369106d15de04f8a07139e0d4c31b444b8cf620342c0883303c24062089cbf51f26177c2bb844b0c3a42340898a891441044e62c848b0bbe0ba42948685205e452470a919910be2bac194833712521e2c489889d11e6234c48588dd01b6015c352864d01e2199c08986dd2139187622585771f262fd47c8809f05d218742ef8f950da24664544d09522c5112e7c98c590aee122c2ef844b0a562a248468bb3205e217c5108a23113a15bc0cb8dfa98b3135426f892895133e4c5fa8f911512187638f88b51446187450f4bab8c3e316245ac711116a289a544c577089614ac13e8f9317ea078404f867b05d23e541b486d11e462b1c42c885f113a2a245d58a23124615bc0c58dfa9757189c24585df0d0a0c24668898903ce34f2544c577089614ac7c986d1158e217c44e8bf504fa07841b48ebb0b6e135433d8f230076177c0cf8291053a288c49a8a2f0dc61a1470a80cf174a07dc62c833d13d61b2c36a8f271945112e54485771f262fd47c8809f05d2244c48c9045122e134c56387110b1a0c242b7885f089622746174a8984fa15dc7c98bf503c2027c33d82e901b6015c1b78abb171a2a2410f81f903ee2eac68490231f2a0a6c7d8c28f12dd3e563d88a1f0612289a2bbcf930bbe2fd47c881e1092220e438e84a10a5e1c442bb8ac722c619a442f82a505360a3c4798899130628dc525805318ae0d5c45f4f9397ea3e444d389a9106624b429285e30ade1a1424584d31766216442f8b43113a03843888fcd02820ca40b880fd135a036c02b81128e231c448214f918bf2184c2f84bf5813e281c48889cf0b02149426984890bc60d4c2b78685176618dc820885910be3f345a1889d0652412c0708bf50282036c2b5817100a2044a7c4c4e31eeb01a48184f4783c217f470545d795d62be42eb84989e7314f40df8ee09e0f1a4c35d42c180a60b045d581f9043d3bf629e882d1e0e16ca770c0db06e63cd26e5c5b306d626b2699c5e7007a336c6e58dd295df13846998aee9d43078c85a4e8d921e0b2c4864e0b86e2015c06d85451c1529360f08a4d022a0b2c47c4e8586b6036c2a280511ee9305e1a58039182d399633d882d0fb217d46ef475b96fe17d44e98425136112d63ad84b49cc319ec4ad8ddf12e9395e13e8287052625bc4ad8d9f145538fe1f983f513a9389e1b9867b1fa62dfc2fa882c8cdb2e3c89544258cf6036c2a2837316fe1aec2dd90070d263424336440786da19ec0f18e19080e2642173c429084a0b9a711cdad0fb1387671c8fd29c330db433d81e3058a2efc62c85030b6e31d26f9c1e30592185445d4b7f86e63c822e6c2a101b601442a283731e6a04640b881a501c203c44f488bf03da0ccc2e68b7e9bbf036c028854506e6046435e86c101e238326d6c36d01b615140de8f349b53036c2a28f349b03026c1b6867b04fa0a8c8d388330ed2107a6aac195031e220c79c894a9a87015c06d853f1ee9327e194904b01b614fc64f8f35037e15aa69fc0db0a7e0dbc0df8f34949b16cc4c085f9059e) (ReplayFast.packedGroup 6 0x1334265825301e60d5a1c1d047229609f41c189110a1a266427786131f9e18742b58da100fa26ec4be902d0502118230ec27d051a463c230c9f70e3e1cac05986390b410e0e13e829f050e0a4c17a838311f229844ad43a380fa3f3a1c1c4ef0c263f3c17f83830e3e1cac059838f00fa25bc31c8a2a871f264c31c8978870713bc34285290bc61564356902d11e623d442f8d031d5e005408481710706368473d89bc870724ac734897485ff243403e897685eb24b448a898502cb184c03e8fd08227452c2ac8839094221bc2c08c791066220c82388dd09de184c29a8fc51eb6252c7b88e691132469c79240958cf6027c2ac8269229612440908113012a19042ef860702ca090430d86370cd2287c82585c30a52074c153ccf5158d059624880950c82181c090862709aa177c08984890cf6027c2ac826902ca0a9c48c89e50a562b1c57588d30c8e182430585c303c6257a153c62709aa177c8a5867b0a5224fc5638a0f136a2bac430835111a61fac8444165a29620e42c0888313ae0d44399838e812b044c09084890cf6027c2ac82692296292c04a86370b66287c82585e509de184c29486851ba60f7447988fd0d5a1c7c1c1863901660af41588981143229645978a0c812b292c09084890cf6027c2ac8269012a273c4d489190bce13bc309876d0a560594375820c82cb179c24482d10576263c5128a5909ae442a04ac09f0482292c0898121091219ec2ac82692296178c294868502ca14344cc8a0f09de184c3b68fcf00ce0a9c04a820d0cb21c8419483550c4616842bf90b301ce27dc54c81ef002a334442c8eae854f122416882bb0ad627dc26b8e171eed059652585290bc6044c09084890cf6027c2ac826922960a9c0b28dcb06a20bd41aa88b485eb059412089d30e4226c433d855904d2452c09084890bc61a146e5835107ba2424218871f0a520bd415c88f90912135c714818702e2376c48f41658d0a14a42f182410242122433d855904d2452c277816506520d5417f8623097e17445418bb285ff1a1429485e30912452c2308cb30e3207ac30e41658c2613bc7e7871f0ab219ec17a82d1058e020406e83e90376053c0b28e24854f292c34285290bc6044c33d809f0ab209a48a58095054e372c1a88b1b002e29ba153c5590cf613bc309876d05a20b1c15d8fcf010203741f481bb029e38940b2832906aa0a9a0b2c2ff08f20e8c0b281289497044c09084890cf6027c2ac8269229620e42c08c79106619a444184ef163e0d444eb8a9b0e42271c8598a3703d629a431a8cb30fd61a1c4308a4a953719ec2ac8269110614d41a88c7909123f9c7728a4b917e3ddc1aa889905a20c02089c121013e044c20f8a4b0c6e0a8c14b8a9793022864530c4f114bb01f430f8fce949712443208607013e09044e4893f139e0a8c14b898f1db6257a49fc733127d272650782a3052e264476d8a28927f14a45638aeb11a6189c26a85df0cf6240c3218a0f0c12182c2e181e312f909063b28240883f160433482a3052e226476d8982822709f409084890cf6027c2ac82690226107c4e789a9143e24642f384ef0c2608343b686eb8cb20ca41aa862313a21a3c38c441f822609f409084890cf6027c2ac82692296178c29480950e3e107c12082f506520d543758dcb0a1a22d668889aa8dd71c7c34285290bc609f4244914b09de02cc31184610dd6283c2bf872101ce168454c90d1002a27dc757881183de3e82375c4ef0e3e09f405986230c263f3c34285290bc612242ac86eb0e32236c4fd8e6f1c5e01f4390893112e227242c180cf174a09fc868893e8e3307b46588e308dd7178c2448a590512329c0f6861d93f6241439090b3139111862f18489229626641ab8ca710963abc3f68a60883f1c7c13e85590c6e16cc277861301663f3c1c18639222223f44c0827f00fa28621c1c71f0cf626cc39086c30dce44ec37742f58e3e1a1429485e30242122433d855904d2452c18082411b9614344e983510e4226c417a8f771d5e23e400a81c3153211f4073842d13550bd642f88610f821fac71889ab085a11f40b881bb162e247a04ac6850a52178c09084890cf6027c2ac826922960bd41948e150d5a463c26884bf097a23cc47a88b1166a217c6818eaf002a02546e585b301ce0d544d5409581c2079c33d809f0ab209a43098fcf083e18dc4878383130207ac072807d11fa278c049843b012a160c1388695046a0b84193441f81c2079c194867b0ab209a41aa876d06ae039c07281090afe236c4f0817103d639bc0488f6712090d5e8b7899885eb1a1429485e30242122433d809f0ab209a417a83011b9614341a88e15097e12f4458903d03ce07ac07080e5121237dc4f7430189de083217ac6850a52178c24486372096243c70a918f097e12f44c088b1207a079c0f681eb01c2039431688fd13c637c404a85830d2909a606d8268841b184c7e785590cf61db4059841f0cba16ec7918081038638bc666847d0a061c6418082e70c7d048636887b0822709f404f88390942160463c88330cd2122401e84ef0eda0dac05988830c460d4429a811306aa22fc0f68687194e212c75787ed0419044e3b684ef04fa156433d841f08c2469c51b81c31c5e42cc54b409f82260bd404f81210c3a1bac84688111442288c404848d0ade136441b835706de)) (q (ReplayFast.packedGroup 6 0x35822e9ca0104ae14321dfc67b0ab209a4056827d14de087429686850ba620b428685b30a763e342748b6705120a5412085b70b763f3c06680dd1212256c4e98067123e0f9c0c382511cf208c43de87c514062bd447b83bf027e1ab436986aa8ba719ec2ac8269015a09f4537821d0a5a1a142c584ef04ae441c58f820d140228ec1aa82890ba61ecc35690b3218129be33d855904d20ca482583510602143210ec80d04ae20ca056c80f04ae26b204ac67b013e15641348491091e02547c880ad043a288441c89a91232122426a86270a56177c01d8bb310b2217c57587c10f5e234c1ef91630c8e1c7c39d860913ca42a44918189019e3d6c7b28101066a263c070851713a22924525c08310cd0f7e152829b051e263c4af91591449087633d855904d2178c10e874107be24fc655853522c612844c2902d09e2014c0a68924927f220c8cc891287bf0a9414d828f07be0d3c3648f011132260c8ac8a368d9328c44c2915912290f7e48682ff123613c47f8421d8bc63e44248848f0cf615641348833125a26b4342803b043a3c9447c84f100a6053448f80cf04a62e94170c9ab13de087e0488444829b3dc403d80dd037205346dc8e7707be04a210ec67b0ab209a47c889ad069e00ec4198685125a178c13e821d11f213c40298da11936247c36489ee843b24b4419867b0532463c4ad871f0e6e187c7be89d2815b02540f0867b013e15641348121091208742ef8627015a20e450f891906d23c8c01d852b12462b1c42c885f0f82087c13e82cb1f12263a10fc0cf107214ac01d8489043e2e9466889f103ce044c69e89d1131e039c872421f90721474345868f0202270c4e881710eb23f72056c121043a189c26a85df0912025404f85590cf60b842948685158e21645758cd111a6079c05691630c8e290c38f87330c12077401d893f043e26cc36190a90dce271436380cf1f12094c5d28a99130218b44f180e10b0610fc51f421f86d2087a49fc5df05c214a409091630e66077401d8ac715d6234c26a86270c8e182438f8a4309121a1442c8cd103ce156433d8329067a087c4d986c30c5a42a437389c50d8e033c7c48ba51302278c2c1843f01e628fa10fc03b0bbe078433d82411e4627547c4893f059626420eec67b0ab209a44878241136902b6090821d0c4e12242ef809f012a0b843428529158e216466881e715d6234c42f88f310b62bd426a827d015a1ab439981dd0076087c49f898109e2014c6d08c9b138a1b244f1493f83c20da41208d3d1321087e2ef812109aa0b842948685158e216c57a885f11e62bac46986270912216466881e703ba00ec17486ab0d5a1ccc33388dd0fba1c7c13e87c103fe1564148829d03e2039c12981070a3e033c04e856d18be087c50c8e3f1831087e0f08369127d077633d855904d2243c1b481dc815b09f4090821d0c4e12242ef809f012a0b843428529158e216466881e715d6234c42f88f310b62bd426a81e10cf60ca475d85b703ba0cf410f829d015a1c7c399893f0d8646cc50c493f8cf609045d58a28815b027c0f381dd0242189c35280ad0c85087e090821d0c4e12242ef809f012a0b843428529158e216466881e703c2087c0188d3d0cf6260446d8f23022624ac4b986c9819e2e92056c1e703c209f410f801d03fe0a4414e81f10fbe228430786dd0dbe22d43648a19138a037405648b5819e061c7fd46c98cf63c8c04f89bf137a24c45d58b2d0d9107760f0827d043e007469e81210c4e3e4433d855904d2243c48682411e460a4414e89b51266246c4bb873300d237dc0ee86a50c86265c06686dd0dbe05d409f42e18242189c26a85df091207840ff867b0ab209a4438866911061f7c1b482410a6a275c563873310b2217c575916311e6234c13e86430c16260c1f38bab1f5a1d6444c89c7052223ec862833d03e1087609080951f22078433d809f0ab209a42d989a9106626b41b482410bc61a1401d8f23123e033c5d289ef04a626ac0fc80f30daa10ac089831d0d2a0acc17087590b0618f410e4253867a039c54c4113a04e03cc36a801b03a21a5204ac67b013e156413480950226094c48889cf0b02411c780425384a6044c2ef80950cf6027c2ac82692296162c45a8a211072246424484d50c4e14ac1a58d571a661c7c39d87c113ca3d6c30d9168916b177c3a090470c3a14a47d78d3311e51876250886f111a462a129c113012a110c04f82a1054a24444e78581193e3c02089c0950cf6027c2ac826922960ba4089848b04a628844e789a91232179c27786130a560d2c7e7861d1ba61f047ad89231ee2263c375c4d71d91187614f82930707263c03e895e84a719ec2ac82692296178c342838304a62444286899909de184c792856b0a9a26ec81680cf174a1c7c39589d90b4206b45d742538cf615641348383208e1a1429485e30916452c6e987c111e61ab438f873720a6094c4d689d31eb642a448f42538cf61564134914b09161a142f1904705d214a46e988f31a4e23743c583dd0d5a1cac3e0844309de3f3c03382530a9a11847ad910d214224da230c91b214226da129c4ef05d21a142f185290cf6156413490470916374c4798d2711ba1e2c35687370e3e1f048a58491091e01941298cf31eb62432129d0470d0a14a42f1848b2296296426b8caf0fce21646538ec91a82) (ReplayFast.packedGroup 6 0x10640f18dc9175616ca20cc95b143226f4707855314510e0e13e867b01ba3a8450c90bf12e20fa46f54319812a269c6e491aa843b02541b9821c860b02544d68dc912ed087609084d70912025406d90911b5215440b881110a4615bc8588ace8223269c5508a26815b148c5af409f812a360433440958cf6027c2ac8269012a0444056821d05ce393c404848f101a203c24687410bba0d3c1328c95060a038407380e50fb21ffc3fc80911491099617382a505360a3c3ec882f22b21eca10ec0ad0222025433d809f0ab209a410e8a211072202448c89cf0a7613a45b3826506963e3406e85b712463f3c7358f9903ae0e0a10ec0ad0222025433d809f0ab209a417490470e82177410e853b09d22d9c7c680cd01ba16dc7e78265063210642c08999137615ac342852d031201f4356905b12f91066132831909d214ec7c685b71f9e17743a090470ba600e436c86851d5210640eb81891c7624aa36cc06710de22644a5884d00fa12044c181d71cd9174e132831909d214ec7c685b71f9e019c2ee8741208e19042c58883122624cc17f890d0d0a29cc11c81d7078e235c02a891d005a00ac01385d316aa1164305884710861f44477813f214a1554333868d914e22422e9c933088615640b881770b52308c4cb858305aa10ec34a863b0aef059c193827b083f0e940934319a08e0c642c0899912223e644dd43198bba1d0401a831903261064250862709ba356220cc68523250c662ee8741122624cc31382fd89ba06346ac42658542112a10ec0ad0bba04443a0867b013e15641349047012a393c4068a01101e42043428039054231c48db8ea909ba06240eb87d910023e7441740ad8222025404f821d0ba602b44048257135108767c882e7105902b633d855904d202b41a7821d04aa099417e82570a762d9c47c8f8d01ba16dc48f8fd11cd601f40eb895a85fb095410e882d0fb2059430981d70a9a39ac400426584aa19ec2ac8269015a00e42f2821d0d0a14b41a78193236e1c7c39b826504ae2d9c49680cd1f0d0996829821d0cf6156413480ad1c9e28ec7cc90bc84ab0a7c143829302ca095c27488f91212200c4ad4165905a1f640b2882e8223025433d809f0ab209a40908111143e202448c824104ae14ec2748b6705ce27944d48f8d01ba273c31385db0b6e248c01c8fcf00ce072c106898f0386015403e8e5518fa257c38f8a2503ae182c6c48ba115b9083626e818701421eb43da8af51786192c32386d90dae22d20e5c2a3131e015413241118242025404f81111512072c173879704aa0832173c53b1f1d095626e85dd0c4e078433d855904d20da412088371e4628ec40788010e6600cc03481870f1a192a0e5ca8904fa15dc3cb81cb041b1f64029918c839709f40f083691d7616dc33d8f230aee3e4404d829117fa02043d983e718ae2eac0fb825105fa006c3ac823105ce18ec5fb41118242025433d809f0ab209a410685dd03960c6420c81110f2e18dc334904b130213a45b380390d0a123483c8055019a23f46088a1903ae2c6c10a871f0fd63954681817101fd04462ee8627012a027c2ac8241083e12342968111140215ac50783bf0a7613a40e188d70e660ae472a85a9005a27dc3ac846f0b122f0434a8d070afd044624686850482177431386410cf600e41a88ddd19663d740f381110a7613a45b38f8d01ba16dc7e782550386015403e8e5518fa1c7c4b781d71d51095601c86850bba236c4bc899101020d54214873307ce0ab412a91b682231f643d987ff09e2070c049842905720d54640811115c5107e33d886f101a160444c884d09d22d9c1a881c309020374640894b1306075c819441986320834090867b0ab209a420c82410f2e19a48258b671f3203744e2441989ba00cc2ee86270cf6106420f8a01141e2d9c39980dd0c9626ec46c8069030e337220fc52d09ba00cc33d83511f3223543998a3b13aa03745b3441989ba00cc2ee86270cf620342c089d716ce0d4439980dd0c96252c0c38784863308342ee81210cf61564134880f1332220c48781dd0a7613a45b386850e663e3406e85b712663f3c033831905fe075c30583d30fed0c660338883091a2664313809b006a1374040864b196a0f9c46c81eb06ae2ffc48d8355014210a415682548397048404f8095041a189c33d855904d2107c2468319039610643cb885d0c6d1066296868504fa177412089c90e660efc01c829705160d4445881ed04022b5420c84f1038632044178e7512dd106633d87d911b625e44ba8b6706aa10a41f380cd185211d21dfca01150615aa0e5c09f012a083420f867b0ab209a418c852d0d0a09f42ee864100660a44151829d13ee280431b897d16ce090406e8a0f13761ccc0c381cb0d5a301c58b41cb87ce078c04f867b06520cf45d582fd0afe1d6417381fb0d2a18ec0e583248633203c4cc890f08320a8c8aa420d824219ec2ac8269015a0874342848d0ba6179401c83bf06a20f74106882d0b6624245b380dd123e3e6447c809300aa0c62106c0390b1613bc12b91070f660aec52990b3041a188c40283550d1a1ffa1dfc5d30bca19ec2ac8269015a0874296868504fa0efc537882d0b6623e4541c53b09d2235c02a81c31c6d29be090848d0ab2162c2778257220e184c3b6820d0cb21f641aa86231c5e1ffc2b681ed01ce)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2542fa85c303a6200c6e4830500f20c543c6882f1cca1f64149880f09e61d6c7b888008f1b01e418283150c2619ec04a85f50b86074c7c887f70f1a201c48b89890eb613cc456cf711269201e30985f50b86074c403803d0916179c29184d3159e217c430889d0fd608541078329069607ac1ab890d123641b427982bd136e204c18148078c26244c4c2875b09e63dc4492478d807a02542fa867b06e636a46ef8f2102e226143c689888fef00f403c8305062a02546e486130bea09f41498e5712ea398448a86e30e6213cc40980ac862b025440186130bea19ec38e84a1101a31e444c8ddf09e6220c7b8834b04e50c1603c8095060a269c419892d09b6066418a850d03c217f41b88d911c1620dc829861f135a20b439e895b007614ac749819e862b20cc3fb8079012a19ec18a882d151e17ec2a084af095a170c28481d301ba036c48f89ad0eb70d2c7354315806a20cc496848d00f2066426d80950bce02b4764871f0e7a1cc43ad89ac860b1fdc04d8079012a17d47c88803091e0c14500809f1222281c2c0803700d6122426b856f0332148c0508caf0f5e1ed42e385c510f22cac18a80e10b36020c044871f13ee2dfc4cc806501ce00bc0fd857e860b02544018dc900f200d41828e4f0f2620bc406856f09b6066460187af0f6a2be45958c17101e036c8488e270aa21c7c66248038a823d0a182c0350fee01e42f388030916201c182819306963b247a584d712510c1624587f700f2245c182891309b6066429186d8900f200c24585e7006a02546e485f501b60dcc7a090911b523c842a881710e3e201c26b80ad0dc624d4601806b078e1eb43d78af515d604fc00a8498900f2494494806909c2148c72c48038bce00d4309867b012a17d42e181d31b921c74250898309b606642448c0300d61eb43d78caf197a2bd457585210a620ca424c8883115a005406d8f412122275c4a585511d991fde03c8095053e0a6404f850d12b6106630f8d90813f02546e48f9112f901e604a867b00f2380c17d85b3013e3efc47c409f80f2025429e867b1c060bec2d98f050bb620cc6e58efd0a56048424480dd123e027c01b84d71ee90bee2fa90610c260bec2e1409f80f2025433d827d013e16cc1b6876b02223e944ad82950a1904460f18baa813f13bc3098da280f3025433d809f00f2353454785fb0a82134427584af095a19c428489a7106616cc28688f912b6037406d8ed118ea00d414a806b2036247c4d689d30e3e154c2938e58813f048404a81e10bfa0dc47c88a891c163aec4d388330b6626b4244827d056629342b784d3032a467c4844079812a01e446b8121012a01e410e848d100e027c2f38111083214ac3fb89a70b6623e42b784d31fb222d442f891f113a062c40185950e3e15442a99053047e274a3fbc52b0bce00f4090848d012a19ec2fa86130b86074c4e48a2713023f643fb8861057a1fac89449c98c2619ec04a85f50b86074c29585e7007a1234247836d1f7a404c4c480650cfa15bc2698fd910b221845a187eb01c2083c0f385d1149600ba03cc09f091e048404a867b013601e450385810c6e143450085230ade134c246836d20262a846e480370cfa2664032897d032a01ac57f8caf002a17145cf8b7101c2039c04180890afe456c01740798136027c09080950cf600d403c8793101a1e5c416856f236a12341b6901315420eac7078dc90cfa203c2908a3b105e065403580a10f561ed45a18b2b01ce067c3ff872520da201203cc0350136027c090848909ae179c4e4811100f2269c4d684fb0a4615bc0ca8aef195e1544033806b0972187c4ad40798bce00d44e481110242135c24480951b9201e4513890f1432148c0ca86d880f3184c33d80950bea170c0e98dc90bce135c24480350756148427f850314b22bac430910b0f5e1fac1078a6f150632bc8d7912d1986019c043807913b52a0e04a876906da05c40ca8187145e24d415d90c894df02543b4836d060a246c1ab912d057629462148a509393048426b8489012a1c7441986691aaa37241d589830a421b660358cae813f025404f88070db2235e31b850d1f7a15aa403c797105a3ef43ec46d98242025404f821d091a09f4247803d0bce044420c852b0db21fdc4d385b30ade134c567885910be1f0444e88030e3e38644ad827f121222d448f80cf031634e408082050672038428e8cd11356201c31180be916b01ec0db80dd1e2d200e2c9859b0aa2062c0bf891f13de01ec06e80788fef00f409085f50c263ef42798f71144e271432e818b0f1b1c7c05646d9812a027c10e8111083214ac090848d04fa123c33d898911f22604032856f09a62b3c2fa876906da404c42c8d8d0cfa2d0c31180e110ce174e7318cd0883324344d68fbd121d0446090848d012a036c1b990911b5204442a881710707148c2b784d3063335bc567421d906619a47de8898813f09f409080950cf6027c50385810c6e143450085230ade0db480985f5154237247078769133225f4507828313ee1fcc34c85a108521c9423b864f07d226ea04fc095052a027c4168dc9105d027e04f812101360c642b78295006a123c24484d70bce087403283050a562ecc42f8aeb10c21f0444e87af0fd606540cf8db50e3e0e0c73c8107001a004c07080a31cc608421c1c27d012a19ec19483390706) (ReplayFast.packedGroup 6 0x13542ef84890c4e02541828acf15d6234c20c8d9107ea18da20cc6090c36187c321873914510fd604a8d9112fa15ac0f182c50d210c162c0866901ae260a07ec0790bbe124404f81210c4e190404a867b013600dc27d8305144e281c1b681e10bfa364406b8f231d76382c30d86e3126a09f448b80fd13fd0c1603c85df006e08fc09084d5091202542b78523159e216442f8a4f113a0c54182827d013a0a746fd871f07e6286420c863687e7025433d836d02223c6c4be423f80f2048431380950cf6160433481e10bfa0dc46c880d71e46382c75d861b1306252c441827d13ae03f6035820c813f01e40908627012a19ec2f0809f01fa0fcc11f8a270f26353454785fb0a823b4420b8989095e12b4338850913fe245c01a86e301ba01ac1068934847f048404a856f07ea101c11f837d0a4e1fdc2c7c78d0c3612bc547858e8fef26046a687968f1b01e404a867b05ee163c6a68a8f0a82264425685090ad20374495458f80f21f6451d88b50ad2200217bc75f05ed15a639c864e86fb203c6a6890c847f02541e58095047e0df46a68797058a20ba203c09506e60fdc711879687eb04842b7807909b20fcc24685e1012a00d41fa85690a4e02c439c84070c3612bc5478a3a880f01e42f083f3006a048424684d90ade0fd42b4852701621ce438f8195012a19ec20381d700d632f41948fd30f2e0bdc51d456980f2048426c8627012a19ec407890f151e17ec2a08ed1095a142463a89b501ba1c7c499901b0c96154c8a14407824212341f9807909b215bc01a83f50bc219ec203852701621c7c39c856914321b0c2b28f7c8ad3025433d836d1fa628ec703882e880f0254407815512ed0fd603c81210c4e02541b98da907ee05c43cb8b73034e45921f9c079012a09f4151829706fa0f2e257861f151e20ba1bec095047e35343cb878d105d08fe04a87d912ea05562fd867081fb048404f848d00f21784313809509aa00f41e583f501fa289c4c489170a562b1c57588d302aa355c323871f0c123864371860b05ee27fa0aac07904fa0a5c8c486e281fb00f403c812109aa12342f08627012a15bc2918acf10b2217c5758861149e1f0444e88d30fd603f4056831920fa1c7c39c855102aa191c30483f31d1e0df430781d7042a083c6c4832903ce17545a180e101ca08fc47e89e3136618b43498df0847f025411f8a3d139a27ec3498c4686fb00f446188cb0f42224c2ab80cf020214740728fe103d602320aac121091a01e42f0862704fa0a5c2c7837d080e055430d861f1451101e0678b17020208143fb415582aa201c0db85690d850df604a8981080e25d207ec0790bc2048426a848d159e21843f58aeb11a62164291856f007a189c0b8837d1aae191c38f87390c120fcc0c588bb02aa075c10a820f01fa17545a1415582aa26f44e282c5100d22ee495856913210fce48782f713690df60b8807904fa0a5c2c7818b06fa05544de861f100d055603d80dd0ace22d40aa83f31431201e4de89c50f1b078c348c07d1ae50df604a898106da0df22c7c90f12ee0bfc6e743f5879600f403c812109aa124404f848d0bc2189c32080950cf6026c15184fb060a289c48b836d0a563e245638d57126a2bac38f80dd1e46234c75085bf0c8e1b8c2b4860b13fd0c1603c84d5091a189c2918acf1aae2bac38f873911a6191c30483f5060a32bc2a8917a87eb065480d856913690f2e03c812109aa027c24685e1012a19ec06d854506e636a48488c4f02e215441928319144e36b44c443198ade148c18c4325807a135424685e10c4e0a8c676871f0d7619f47f081ed060a27fc36587230d261bc2182c56f0a462bba04fc12100f2025433d871d10de19a426c884d013e20342408d4d151e17ec2a08417113212bc25685c30ce2142444182a3032a00d40e9898305f703345a5409f812a0db443888e70f7201e426c85e10c4e1a6c2488489007a027c4418531158e216442f87c1113a0b4c44c88b5129609cc0c580cf0672040445f80e101da2f4c4e38691085a1a4c66881e706490b4e151858e813f02541b6807901b615146d48dad05a6313c0b88899234e275c39c8cec80f3025433d8079013e1564701853d04d2037417d8f85135a247c419892d105a00ec295818904b214340f085fd06e236445bb86c11d761824829861f0ea209f41e5895b0d3201bc786805311f2135c8d04259906624b424681890a5600ec2f3834b162e1f0466d885f182e35c452c895b09a2297447c409f80f20254182809f134e20cc49688f91a9a20b412c850d03c217f46c880531c16414c78689ad0e7a26ac0cb8335115d096604f89a7125a025418288f91a9a20b426988330a4615bc24680790bce00f46b8885f10c222743f58259062a26b41a58197223e085218ac0db06e636a4848817117a9096604f8095060a23e46a6882d007a24b441989a700f209f4149895b03c6187c03e825911760fd448f89d303221cf4056409f860a01e404a867b0bea184c7c888030b86074c18a856b013e244450385811402377c279848d0ade148c4cc914b1ee2065c4dd80cf078e01bc3c6827d057a27dc40385c7173e039c2bf835b20da16843988412900f18d429184d30ade1234567885b10b2217c5a688670f8208f4080825f0fef1474668478d8bea19745f0871f0c9e283a18ac6130cf6)) (q (ReplayFast.packedGroup 6 0x44410981dd047e18dc4c081e10bfa0dc46268eba847f3e947df856a8427025404f867b0ab209a407e81110076380c06e83570242122403c85df047e084c2958f8886af26ec7d289c4842701e404a827d053a084c31b82af83c217f41b88eba8427027c04a876b07e504464cc8fa5121d03f603c85df012a19ec04f8e0301ba03342ac8269007a03f41508111055e0be4109852b0696458c699871f0f823d6c07f892b02e22daa109c07901fa00f4157867b013e156413480951c0603742ef82a105f20c5429e891d06b6084c03c80fd007a0abc33d809f0ab209a404a8e0301ba177c15082f9062a247449984d50c4e122c088864b19ca234400b8011169a0d5c304861b0c3e26d44bb83d304890d5e04a835b0cf6027c70180dd0ab209a4499890d0a7a01e47e882ff078e091430589b50eba1b9c3778dbf07c21a4c36642f9891600f448989250a560d2c3ad80171acd0abe08880fd012a027c29e867b1c0615642c580790c3a226438f872f0e7613c44e389d70b4e186c37386ef0e1a0be46df411180f203f4150803d0bbe025433d809f1c0603742ac82690a7a138c088848b1d92244c4998315031a24747f9835b04271c7c3978dbf0d2626da088c03d0942220c4a5834b032601a47b28cbd0f5e005c2eb40fd807a01e42ef867b013e156413480950a7a048407e81dd0222084c2958ac722c6218438f87eb1d1e0abc4c0862d09e22dac1ad85a7035a36fc3498588855f027c03c809516da3efc120899111b61c8c84242138a7a243448784f11d01044604f807904fa0a5c54b809506da027c04a867b0ed63efc088897483bb19a47df889881fb0484244803d00f2177c04a867b013e380c06e82a301fa07742958ac722c63e2443089c50fd62db41208a7513aa24c43918693126d077603c85df007a0a8c07e812109aa122431381ff0cf6027c2ac82690c8202540ee890f06da2db43b5867d1fc207ac1ab891b0d2610a431d89b70e464354676808302e244ac1ea847881fb01e40908627012a19ec04f8e0301ba156413486691106252c1208069041a275a04fc079012a027c07e821302aa0a6c1578417083215d426c87450ade065c293859b113a2f9c76c86091b2228046a6856b00d615a22bac21301fa02543c983cb140d15a60c984dd0e8a12ca20cc419042603f404a89990796203a259c56f0066149c62580a08833084c07e809501b60dcc84883f7096636445004417842603f404a858107962032157c21301fa025472783cb1221084e07e809f00f202542ef8c5904260abc38e8929140e2624245862703c217f46c88e0b1b3a186c48b827d13fe00ec2b442af80f231642ef80fd013e02543a285750c4e12241578523159e15bc8b1885f15d60a6c44e88d31bf6105c20c81971b222662157c0fd00f2316404f87450aea084c2ef80950b0222640f085fd06e2382c02982af110614c48b1457580f2177c04a84a11222122c56781e10bfa0dc46c88ebb15d61824832421380f231642ef80fd013e0254152803704261c744948a070916189c0f085fd1b22382c30d891713fe15a629590548427027c03c82a518b2177c07e80950e8a06647f984a11222122c5678d9115d6182482840fd813e025407e82130ad2025420383f500f2178459084d911b2227c20b837d00723f2a20bc0db06e636a484881710aa2390a203c8991a9a20321face4f064b35344c2421381fa027c03c82a1012a19ec01a82130e3a24a43c98315151e17ec2a086cb095e12b43388aa70a121b8c48b80cd00d60d2c74a4213806a01e42f082a1012a1a6c33d874509ca066410983250c4e2c847e5902b11b214845ff85991eca154428480dd01b624ca192c0950cf61e2c727884d151e17ec2a08481095e12b42e186710a12074c17d8914842706643a280350bc20a84250886f0c4e2c84446902b0f0a0d2c29c40fd80f2178404f82a1012a316401e80fd04261c7449489890916189c18a86cb1d0a245c295834b1aae34cc38f873b0f8227fc7ad861b0ae90c561508fda842700f403c85e1054202543a283150916148c5678d5722c621842e889850fd6084c1a5833312263a14485431580f21d1401e85e10542025425088991df2173444140fd80f231642f0809f012a19ec07e871d12521234764891701b615141b98da92122313c0b88551064903f601e85e10e8a06642e78ff311661284034848b1d9224947a08912813f0254090809f01fa05541fa8315080e1e341be84170ad31e4c6a68988882f02542b785270b1d0fd604a87970c6e0f2e1b88836862b03f404f8121012a0db418a8793106e281a18ac09506da01e40aa829d09ba189c33d83150b7e16dc2578f23151e20044068a01031e12342b78ebb16e20acc04487b2862b01e40aa829d09ba189c04a8d9105ee16045078a010e72182c20b864913322364293889f033d055604a83cb012a36444be8155140103f604f809501fa0c545138a0713120db4348431580f2048426a85df0912189c04a83f5062a19a431b8acf03c217f41b88d911d762bac304827d1a190c5603c84d50bbe1224313809506da1e342b78523159e217c575889d11a60c542b486090b7e186c2db86470c8609f439c8ebb141d15a603c80951b220bdc4cc856b141e22d42b489ba8f1b02541b6858111321a460f085fd05963aea1fac0790242) (ReplayFast.packedGroup 6 0x44603c867b0222286c2ac8269135d044603c820b094a113c04a85611f22262c1f781111d4d082e04a80790ac226bc1b4867b01b6282a0f1c07908b504461528199098903f62148da6812b00f403c867b05d2116c43d887d110a23743ef8095131603f40f184a502220fbc2f6918505420834227853d1e7226bc295834b04161f047ad892f01bb037440f420d854217b401e834d0a521d04105884511e6349c59d8a790a32199c5d98d5715d6218446987eb0c9a336436f81f304c61142105c03d19b6217c7ef8214822301e40f184a5012a262c07e84f108b600f433d820d089e14f479c85f50ece418408886b7135e0ca41ad852b083a1a64073821312ba075c11b87c119b6082c0f48a1d057a303211bcf5b020e24bc0b88c6484271854474420d80f2078c25280fd012a262c43d88dd08b600f417485ef069a14a410689af0426257414981d7042a1fac3f68d0310c223dc693851d0a3235aa109c07908b614a443d88dd05d218546f9892f1eb61f1447b8d270d021a244e0841d00fa08da106c34d09e201e422d80db0a7e06fc0288f35170e44c41ac80e101de342c50e841d13da0b24208868918de25720f1c079012a262c07e81e31f7e113a0f1c07901fa02544c581c309e200f42f781e307de09046408ea7142a257414b860b0e6601e41b589af06a222d449783d31da62b720f1c07906d626bc278845b05a23a9c3098f71060224bc1aa80cf083a054e344825281fb01e404a898b110a21fc22d8a1b001e148c07e84a502ba054c3a281e3135e065c1a588af10c9078e3a282a100f2116c2a28e851dc210740b881a5066627b42b9906b17790576269878e82a7003c03c80fd094a0fbc04a898b022219ec2fa8ddf135e0d2c50d819708b6148c43d88c310fe00f40a9892f1a721f043fd885f0f1e184c24388af1b92170c24b873d12ba074c008860d1631054e03c867b0bea377c4d7845b1be625740a984b51429054e1a5873d1a9e38cc423411180f20a4c0ae40fd80f2116c50d800f012a262c442887f1b5a26bc7de83ef0bda461407e88b5125e1e3c24383190aa6285430d82f681fb01e404a898b031622d4497409580f221fc22d803d012a129414f80fd02aa04442278153135e14ac0c9834b03c60fbc2f68d691be9078e03c845b0cf641841ad841d01ce2bf4035815d9b9225720a9c0fd00f20444227867b01b6380a088c07910fe055407e8095094a0a7c43d88dd08b60ba42f788df02a604444d7415589ae1e3a0a9c529069a17bc14f803d1ad238a405585190f5e23bc693411180f219ec0c6892f0aba09a207ec079012a129414f887f08b600f450d800f09c2148c0cc809f0f82227408889af06e636a40a983ef0bda1d1407e8dfb125e15cc0ce89ec82a7116c2fa80b91e4104460cc852309c200f41a580ff1a0a003400a851b1b7a22ca05cc71f0e9e38444e0409f8332138414f803d164a217c459878f002202e204ac079110a21fc22d803d0cf602541b589af0a56027c227836d0a7a418478283ef0bb616ec8c282a31e4624bc0c380fc813f01e404a836b135e221401e867b0bde0d4404f83ef230a0a8c7a68171030e05ec49789ed01ba15741f4814f024a3dfc0e981e30b7e08544ae83af0fda28545e187330c16193204fc079012a0dac4d783510bde116c295887d0fbe00f4277809f1d4e121c26b8f9914b224bc2ac8aeb10c239a43d787eb1aa2257204fc079163e28543b684ef06d626bc1a8845b04fa0a2414a80b3143a257431190b303c618541f382511d4e270411887210d0215ec37986c51425025603c888510fe116c01e867b1436003c270852306da02541f785ed0546027c07e892f01ba2efc4ae806b02a503f60348caf090e1e3a04fc07902e206546d489ae812b003c1b6807908b6286c29184e110fe19ec2fa8aa10ed226bc360819509fe372433c895d142a075c14a912d00d61eb43da8b4d16561e3c2b784b31b6a1b6c36b824480f319ec04a8079013e380c29e80dd1f0a03f44008e4f02220554500806f03c23e942fe83711b222ddc75d87970d8206d4304827d0ea228ec34c8f0d0062014c3ec84dd1801044604a809f0a7a3e1433d855904d203f4407880d1c060374400807902221f642788e810f2e0a843ad81d714c220ba088c095013e14f47c2867b0ab209a407e880f007201e42f08e4f0c4e203470180dd10020a8c0348f99041a0d2c51d82410f2d03f604a867b013e380c06e80cd0a7a01e42ef80fd0222084c1ea83570a560abc0ae81e10bfa0dc45bb86c10e3e1d448b18699130a014c786415d8a5600ec2ef8559122226ec2b583e109aa2b1c8b1818909e20f1c037885b10b2217c38f872f0b4e2bd43e085a10ada160c09a8101149e05744ec42af8426044407e809f00f2025413e829b055e0f864be8a610ad50d5e10980fd012a027c29e867b0b020d5c44c43d5842603f433d809f0ab209a404a853d133224341abc1e10bfa0dc45bb80530d823c347104213822203f403c85df012a19ec04f8e0301ba14f415280370426064c1ea848b0a563e24492835713750f560888213032603f404a809f0a7a01e433d84a10b020d5e7f985fd06e23b12109c11101fa025433d809f1c0603742ac82690a7a01e44cc8913126617f41b8818d0d821c7c7f9411181fa01e42ef867b013e156413480950242))) (q (q (ReplayFast.packedGroup 6 0x12ea5e9c5271c351e2634487888ccf00cc333416d8bc205b22b4c2a50ad12f1e26d9028977f13747d44785806a1e125dec5e51dc92eae0218df8974f137c7e4459989b616625d0c03d18b51e36272878c8b1b1cfc2c648ff852623fa5bfc5dd1f5d067e293819e96ef14c47ec4b0b83062c2a5abc33b16ad08ee0c1823a96db17a46f648b5868232a2300c60111690946297825086e3136c1b843f78a4a0fda362c5e70d8910963a3842496bf01747a74aa98bce2aa25a5c34f2159029e0cc80a6968b0cec7e045478eb233da27cc5471f09084e27c8212965b10bc702455f89de157a590c2a1051623f258fc7651d11293626a836d149a387a58ec1710b612c66150828b052e23f46088a1896070a2c14b89bf12de01ec5814ad795ae15d2582c33f068e287a054c923144603640cc8cbb228202a257ec5671b852bbe2718d9695d30d1410a87eb1a0603fc61090c695cb203c3cb857515ca308256fc4d51b2d2aee38f87451f46281a54dc33f065a0d1c54bc6b7143d2a267f58ba6903f06f4758881f04fa2a0e03387e894ff22746fd4a758e82065c26c856f18b9032e06580c502e2024c65f8a2494df139c3d843e98a560fa46cb4a618a563e2a52ec6371f7e281a52ac7971f7e1e4a526c29700e91e6e70f821105160a5c0f980750f361f7a525c18112963cac4f44a138bfa3b3a505c883006622622cfc2cd0c02167a4e4c28b0f65250e2a28a5491d31d842ad8fd491cf0d9c78348bd90f622f246fc5ef0bce113a46bc039006615aa45dc37b18ce22ec11348cb859e015c1bd86010a8a362c63388bb84c600a42838c50916b0dec3b38f2090fb2b9c61048378e62384240fc54300a2331a403c3c31c69185614f86148feb198486144f581e2323a030c0530a7613d4030802709451e360698033032a3fe2379c03513311b968ae895e8ccb1cfc332416d8fd623640b646df8d22266436bc05320011b160ec803d0f851ade34889d0862306f465242c583d20c42094c1b7058a2c7423d843302511a4602881bd01e219ee1af8ca48cf3040407289d88cef03cc6bc4671868e0d1448c466781a6076415183450fd119962928033032a034c1a48dd721ed193601b8d968c2b076419f86148c87076430ac0351979175e2f0844e8b9f17847698c270ba2191218bc40b062d173606c81b1023916ee86c87c08b1f0d94833457583b2146a2aec19706822a3228dc2a11ead146629e866b0ab63ff428481b901bd145601d80d315d2365a262c54309ea008225ac03906a2085224fc5270a2a19da20cc0370076243220bc72b0b41104600d8f2c87ef1ca470843f3913200d42c0415f82be040a1f4c85b10be1e043e080671c3e39e413e817116b90f9e035906287ab1ce43fa43d3832a136c5b843cb851a27da1e4c71f19590ebe0c08d8686e713ec25c4371810e42e21b6c03b168a127a1b4c40b08a10d660678eb686af149c39c819e86ab136c2b78ab3001a3172058c5270e7202c218cc54506e63eca180c035042a1fac68184db032a32f40068e7885f7065426d856f0a5a0d4433b8bce85ef065460742c18a560af62ef9162855f1354313852b1d79098e30086c11c1a1af2105c2d10415094e1678c9a83c315bc24686850bc6134c0f042518bc6122456f4237810637fa106c5dd0a6a458a105c4f914fd07862928acf10b2217c5a1889d01c20504088c171194903762c18de8802700e414f81931f0e00340098fe90141025614381eb19b101e63a18fcc801f003c04a8079142e03741e5844e81bb01e422d8111001e025450b85ff03c2016c786841d01ce14b419e8f9105ce20dc75383ef14360da426c856f0e7e12940cb9014801f044404a80790cf6285c43d8561109a00e400785fb0a82008426884eb09da0fbc4c582a309d212bc2568481143619c42e18509032a25740e982fa801f01e443d884d012a285c22d81110cf6113c00783510a760374497825709d23e34753848107de176c2db8fcf00ce078c4c5807d12ba075c14b8e6c83c70a8c7cc411183c604440f0809500f2285c4d7805b11e217fc1b7894283c701e404a8a17135e0dcc1fb4111812a01e433d8a170ac226bc00780db16cd02560f1820b0a56044404a80790ac207842fe83711d7609f47c88ea71b220fbc24384d50c12186c30f8a1512ba0834252873b079208dc4c58053183a3c3450e841d0c5e102c19a8d490c9108de01d819300d6300c5a887af002e36ea106c1e300f2044404a85611b22187c4ae861b142a18247c883ef1d4e0ba434d887b11ba19941b881e1041614ac33d8fa51e46286c497856f0e721b92105c111012a01e42b08f47135d05361a785e9032e37b2088c079012a078c2b0820b00a63e44088803b089e14a44428ea707de4614243914910be1f0444e820d094a0d3c3a08e1b1eb6286c49784f10299083602980790596463445a9027143624bc20e833d1a71082e03c809503c615847c881e1022200ec22785290cf621fc4c58ea707de055424385e919564524252885f06d21f0444e8f23125e033c0c38f89020209f428b80e501ce30bc4f6841d0226286a088c079089e044403c809503c615847c881e104161294294867b10f622144d783ef1d4e223c8c280db06de34fc2f48741090e0b0450d914912ba15bc42f8aeb053622744698c2f0b2619340c8860b0aad) (ReplayFast.packedGroup 6 0xdb603a90810ce20b4c145835517361234150829704fa034c24781d903fe19040ee84d510b2217c43087c111e61fac07f81050422298c0b880e101ca145c0f3851500ca0db435884f116ba01f450c896f1bee276a358ca23144e1b8c48180b50d561c7c4ff86778cbe36da1b6c58b0b1a34e4512895f143e27444f8892308522cb465183ed06da16121aac1d90b6a285c3bf81dd1e2207cc80e42d380ea07640a8c78f10fe178425081211226288415087410d0a2c6a03ac1d903fe0ba433780750bf6150401084d105a613e425684b1095e14242e180cd01be079433b82a302a226bc44189170bc2189c246901f0ade24741aa88d911a6133c57c80870112146c10a89971236243c19481a108560ab436743558c4e178487a864b121e1c7c1b08fd282a30a8c095834502a2178450d888508b6149c2b78195112604241aa87c50e722cac2ab8a9482a30d14151823903b208543f68bc302a2116c43a871d0c4e22ac323864b0e72183a0a8c3450546076410a87ed17861f945bc87eb1a062ba407f8ec307da05c40ca817b13fe054450d89eb024a189c50486470c960ee47a4467780ea150433785fb00420b4c2568509019a13e46a684d10922101c1be898b13120d142f0848d0a4e3f2c2b78b9b0fee236c741858513261a2c3969079148231744bc897302e219da169c0750f1e21fc2f083250546244c19281d9068a08540a2c7eb1a06056203ac66f03b201d41518145142e203c727880d0bc2189c069834503c61374572821510021fac3f685671a062f0c07f86470c9606540bd86090e3e1e4c3fc8e890a7a363c51d8723100905160ff807501360194151848f0cde076417485ed09c60b4c1948345067e0cb44d788831226243c48e84890c4e1ac4290850f0a463f8448b81eb0ab2380c3b58dbf1236037c3498429037616ac23c8589028a025c07981668d63122427185ed05462b4442c8aeb10c2442c3d787eb1236083c0fd85d50a2a132c2bd857d0ade330c4db8997122e05c404b8bda8a2b293c7b08b4285a701d427185ed03fe026c03282a3091e076410a87eb0fda340c430815905a626bc44184890c4e407c6b8891d0a16143c267884b0106021c0f3826f84de265a169c0750bda0a8c0ec82150fd6340c0ac87ed17862184271866f05d2077422d84890c4e0b4c56384990c8e192c38e85210022182438f85591c06190c06f8171032605ec2d5866913d2160c74489c70e46275a0acc09b094204dc615891280eb07641748075080e285c4078e4f0fb21784069834502b208547ae87eb0fda1ffc6818bc301fe05c428a852714aa1e4c3ad86b08a2b03fc0b88bc31c9e285c24686270bc2041407080e50a3a41e442581e70a2a29543c98f5b0d6313c45b588010e3e3dc43048b528a2b1fe40488e4f142e19042c590f501fa1e5a0acc34501a6285c2f08e4f0c820ba4145829705421ecc417879714aa024c7038fbf0a4e13642b78a3b17361ce43ff8c5d03f605c40bf8c7d003a03f203ac1d90c820ba42f6807506520d1419f832d135e220c4868913121e247424484d51f7e245c567856f10b2218452787eb0106362448d81fb08520ae46d382710c761a4c3a98f13063d01d62f6848f03b207fc03a88991316019448689850a56034c0ee885f10c21f043f581051b12084407080e512f2079c017809712e501d62f6866f03b20ba403a82150fd61f943f68d0310c22d345e1815909aa1ac44d788830912189c5638acf0c96148428a89168d6313542f681dd08b612243138ac716ee192c290871d0a2b1c7c7018b9d01bd07762438f0a82b31e3c2508121122621fc295855d05f2122c24e849b125201ec26880111f9e182430f8c15122901d62f681d90c820ba41458297054229bc26a8075135e220c48d8977121e12240498e071f7e26d448b87390a462b3c2b780ad10b2218452781710fd631f43e18a63003a007c48e815901f901d603a8015054229bc26a828b0bda145422d8875146e19a40ee871d0912189c3d3809304e62ddc570817f011a06dc42c89e910ce31f4217856d1fad14561508a6f09aa0a5c145827d0bda076432082e91e22121c2958ad110b2217c43087c10fd603fc082821102e20384072851703ce0bb452780830a2a2c8450c862d13c610ec13c82710c7608c43498d928a2b3efc07e86cb1a72145207ec361191e1a4c2c2863b1ba203f44ee451592e224144f08931194635e421783e987da18ec1b6c70508f50bb679d85b480eb0a8453784d5052e0a2c2f681d900ea26bc441891b12ee243c244862715be381c7df885b10b2217c43089b5122e2de444e87eb0e72148c2b78a630f8608447248593168624740f386e10dba03841b084291a360bb203ac2a114de135414b828b0bda076406986b10cd23c442958adf14c214541f4836d10be1fac072851709e21f0403a8d39144d1ac606982a114de17b40ec8fbf0d62116c43a871d0f3e09cc298812b14991ac67df80d3054229bc26a8297051609f42f6866f03b20ba4788852b15be298428a83e906da217c3f580e101ca145c25687c1042203fc0f3817100ea04ac0c580df145e1b2c4f5850908760d845c986b108f901d62f68adf10b2135403a879b0f32293c3d0808c97ab0a2c14b91328197136403e8c11019615bc51b4b039a7204248b68b02971714c45c544bb8bc2)) (q (ReplayFast.packedGroup 6 0x3edc4434adf926a289c0348ad1831a185245cc0750a8a19bc4c085750fda2f0c3258cfd0e3e2b42450c4d51146178456788a110c20ca445c47a78c4e3d042a2866f11460de456f87d90ffe13740788ae50f4e1e4a572c0f11002162c2b7818f16e2020c04380890ff21ecc0d38dd10856059c64981fb0b0a1c047a94adf86f2189c7a085450cde228c2f084d511422b94581855903821dac6d78dbf082215b433e8fe103ce2be407888e715bd2be649886991b1e2be44f04b0389aa189c49a86cb00d22c0c51780891b122bec8674b0399261a4c37885850af635ec4f58af9810e2ba60ba8b7095cb0de42a288db131203c43d34adf9eaa1622450c4d51e82151433788a30bc203dc320858b0a4615bc56784fb057a216442f88610e3e1ce43968a4f02da3bbc33e851f15a2021c07587b91142183c11c806b0102175c36e89d495a3236c4738992914f393c0908925130a063403484e30c29228e245848d1c9d146e5268ad1091e0fa42f0807503b2229c80f8adf1b12146c45188fc95bf01442a285e10fd61f8c3f6886117862b7c87a8ae50ffe1e4c0df8cd695cb189c02885e109aa2b1c325850b0a1e1c7c5278fe10106079c01780f11f461b2a56fc0510f2e18b44258cd7037e289a453c07500a229347a085450d360fa42f081d90f1e393c0908925114e0cfc2ba8ad707861fac66d866310c2211439d8abd1096343c22881711252279c66b84f11972242c2078a3495a30fa42f0807503b21b443488f9b1d2e123480f87ff0d9631644828acf165e3622526c48f07d2178403a81d90c820ba4151828b052e0a840908627091a1f0c526898112f225d446d837901e2324c0fd84290d260c7431d8b8f05c92936150827d1e6e282659088a39c7a18b23e1c68f03da32c43e1486580d2175a425c4df159d0fa603a888508b6285c43291850bda121c1f48329068e0cfc196844f094a107433785451e8204a40788691125e262c03485d714361e9e2ac81c10ed62f742088daf11ce007c2c4879b8856059c23c8f511559175e291909a87d32214432845b090e17b48c2807503b20fa42278529229221843f5851b042a1294151828b13163a5c50e43e9910a219422d84870bda461403a81d90c8215147a0892f025208543f587ed10c22ffc5e18adf159e004450d83e913163d940528643094a020c043808902e20de43b589ed143a3bbc077842f1cb6074434c8479024e18ec0fd839d04f50fa644288650ab23e6c2788e5f094a1d448c1412984fa0a8c150898b1e6e129203ac1d905d201d4338835502520fa44d7888312321a144898627091a41e448d85d7042a1fb45e188f70f36243426e864b0e3e1cfc3a08733122e243c4da85590a7632b43cfc6751ed51e6e441805509da1d3429085250042245c3ccc5b90b6e2d9c7b880de8e9b1a143568b7f0e7e243c48b81c318f9175e1518297121a0bfc4bb805509da33aa1f4c129092201d41aa867103b2034c2eb81510c4e0fa441c887509fa214c40e848108fe08543f487e50fda019c5bc8bc30772275c36e86e189a213a4325873f0e390ee6399866119be0bcc17783b905bd1b762b28de688ff0a8c23f43e983b201d433883550252034c2eb81510c4e0fa415184dd03c608543f587ed1a062f0c47b80ff0c96191c0b881950e3e182472a8a2315d224d4342852d016a1aac80889fe87d3076403a867106aa04a406985d702a212341f482150fd6340c07f81710dba263c3428b1b0e3e1cfc72a89888dbb08543f58d0301fe05c402a84ed0dc214b428790790db91b862768055042a1fac68180ff02e21fb447b81050a3a41e436e8b7f16361c7c39f8e55144e31f451746dd944a024c63e80c3143e01ec3ad892287d3076403a867106aa04a406985d702a21234174827d05160a5c42e8667131e25e44ba86850a5a187c5cd88db03f610a41f4898909d214ec7e780210d9f01fc2dc80df16cd0fa629686410e7e13642b78a4111462cd4806897302e203844958ca307d235e2333c85d04fa015427681cb0a5a199c5ea85590a76070c64d8c7e8ccf0a2c13e81ff0e7e032c56a81e51605175e0698129092201d41aa867103b2221422d844f10aa219429684810bae262c26e86650cce286c03384e90a763f3c2db80208baf221424888550902116c02a84ed05a608543f487eb00ce340c07f810502e20394061809113d90b4e1458297226d04a603a867103fe1904174860705a604a44d78883101e246478089030e66243c38f89b503bb19d46db861b1d4904a6169848f00ea0d5433881d903fe034c094809b0546137403282150fd61f8c681886103ba0db441c903910190db63139081091a041428e851719a2079c28a41dd88b6077450b43558bd6175a094c2d300ea19c40ec81291072116c406853509aa2b1c638885f10c219a447987eb11f602d425a89c713ae0a5c33a874d1b6e260a094c0d305a601d433881d9210204a410a87eb0fda340c43088f7020a077407080e50a3a285c40487d90ff22c6c5bf88fb01221cfc3cb880503a21e4a094c0752102034c16986710c820ba413e828b052e0a841aa8b9b06da20243ec87b3105e1e5c3ff809300fa187c0fd842904f209c431d823105ca04a47e88792825310a40fd8685091a1cfc26c856f201a290481e88010ff203842b383ed02522cb4358c701064d) (ReplayFast.packedGroup 6 0x66c09482ef03b20d5424686270f860edc02c84d90ade0fa44c789d1124603c41af818f194a2dc40d3914087d313641a385250e7e2cfa0cdc075021a09dc09482ef03b20d5424686270f860edc02c8543092203dc04d84ed00be2a6c0108027005608542dc87e50fda336c79f8b79178621141f4844d0ab23e6c72f8b871aca1c7c066806700fa19143f48481109a215c4288855102a1f6c44888c711c6118c1dc85550c1e04f44e289d507821d2c2288459126e10540cd413d842a1f945bc87eb0fa20f34175813d16820e3416f446386aa07644918a1f12be2b5c3058662889b01d413b812906aa0bbc0ec848d0c4e1f0c08683b7153608543f68bc307d2336c42287e516f2150c27680210b723cfc02f802b005a009c02c8a230d9624d4342869101aa0f745138a2f07861d0460882eb08a22c5437182db080227ac0378b41064e369411586950e2609ea1f4c62709b243d4325873f152d0ede24680590a860a8c145885d0c2a263c46d868501e20d7c5ee8ca5131205c4292873f09b215bc8cb859a85df04a41aa827700ea043402c854309220764442844f112621541a3848105de08543f587ed113e23dc1db898b07d2286c2748f8d0b7216dc5b38fcf019a2a0a1f4c4dd0a4a1cfc2b780b50b36164c0c78556876f0d1c0ec821519b62114248888510aa12042a184ed00be008401385b91e7e24bc06a87e9103e019c2528d6507862c1c50d42ef8546262c27682d2825309dc03a810d00b2150c24881d903fe1904174866f151e35347a084f90bf6134425684af094e3a2c2e18485004e00b406681e50252178431387c3054e0bbc1db836719ae3f4c35e81710e3e1a4c602864b0c7623645ff80a100d227143368ff5137d0ede2fd8f410cde150c57283791c390bbe086827700ea01642a185fb094e009c01681d90922353427c866f151e12b474580cd0252178424286270f860a9c268864111b622e41b38e8319ae3f4c31d89930e3e118c2398279199607ac4bc42a79a9a190413e82a30516217446d89791d0635f2094cf41110a04a44c5892f14362154034818f09022d1a13bc075021a150c24881d90f1e214443f84810bc209dc1538121130a0cfc44387eb0fda2ffc47b82ef14421a143a083b1214a24a432f8b671e7e0334897892485df04845478f4109f21344492892900d222ca153c78f10fe1784086849110a2120403a854303b2026c5378325067e15d451084ed0fca1fb4342802111ee0ec42dc85b712523f3c5b38067112909de1508120821b07641f485e1021a128443a84fd101a189c455881d0912135413b889905460a9c41c8347042a1fac3f287e30fda21845bc8bc314b21264323864b0d3a1a8400a873319a20bcc177860f03da0edc16f42a7821a09dc44c82a30942203426a886f111a0fa431385e100ea03dc0ec869b1e82252c03482a7117e0cb40f68d450c862fec2c88536854f3d044a580690a8a19bc34d82a309421354244886f111a178407b8641054e1c7429b8559158e0af4657886122161fac51b82150a361134334451b86ce03c42a281c10ed62f7420885ab11ce007c2c4863b0856059c895831d074a09ea153c18f19da1c7c39688e7138d09de08684a1101a13541f486270bc201d40ec826d04ee20e454d82150fd61fb44308bc3230e192c453871c84ef01d4086826d0942203426a83e9091221bc44686270bc203dc34d85451e82252c13b88bf065a07b46a28bfb196614dc38f867d0e8a3bbc1bc866884ef1514028869119ae19a40b881bf067e0f0c78f871c84db0a2c1508a371d2e19a2086c3e90bc201d40ec88a3021a228428d86270f86282415388090fb21ffc342834709ba03c4659821503ce1fb45e186470c96290c304871f0e7e1d0439988050f261e5c51d82770a7e15640e0867504da1b9a153c07507d20434450851b03b2178445186270f86282432081ff0c0e0ba426a82a713a2263c57c8a1f110e301439d87eb211a27945ff853f0cea3d9479f892295f303c426a86270bc20d7c57c8a230a7e15640e08bdd0822007c8048c8f06360b9433e86951fc21d640f585ab08f22894389839704f52be626a85e103fe148c56782bd10c21c7c39c816d13ca1824526c6751b6e3a92153c5e103b20d1c29482a6941309f4151828b0542263c3ec88db12f226041a3858d12060d7c21489890e3e070423e451b82420cfc28d48a1821a0fa4451848f0bc201d40ec8a9b0a36189c3e188a1042a1fac3f688611786282440487ff0d0a38f483c87b29413189c26a8ac71096192c2948a23114f1c7c76b48a185160a8450486158d223a5c482451b821a0fa42f08e4f024228842ba87410d0a14a45ac410d87d2228c2f0807503b23d04526851b114e407c3d3810d10021f643cb8069031a137430a410d83b201d41f48a4d1146146c2f08f41114e407c3d386270a8a19bc24784d5114222e456f85591c062b940868887180a1fac38f872f17fe239c7b28936821b135431385e103fe19044e2806915f21fac3f6886117fe2f0c52c80a50c96143c044871f1fc223f40f3810c95f3271407884d50c4e17840ff86411b12083c47e81e7021a1c7c3a88ced21aa18ec0b8817501062be44f1410d81e21514473863b136615ec5818171021a3bcc5b84b0386ce03c42088daf0b122be621d816705b2049a572c62d1262)))) (q (q (q (ReplayFast.packedGroup 6 0x28944af8645803a006c55f84290dd1190e11882708b0f0d4c84088090fb217743428349053a20bc7228801030e2c5c3e288f70d5602d4356865f14761c7c6db43538da21234069827d0bfe016c173902701961774342814d13121b2c14e82770dc606ee32f8ed4829b0d2429684d90ade199439f8b3501ce236a065c48d131e288c4e885270ade065434780e7173d01c60cd827d00a606ec03880cb135e113c252834905360a3c4ae8a1d0126304461184f109da05c450d8b6d142d032e03881bb0136066c13e80cb024204344898a2105360a3c06986c90b0e24a40a68e4e819701c40dd819b00a6032c487891905360a3c1a18f0122ce13b440740cb80a609f406980cb092213542ef852b091e2b1c29b885910be07e43e08e5106520db2065c0d3013609f432080cb0692161c132c79705361d041478265105e077c1a945878a5a1a142ee85ff05ce32140b880ff0f8a23dc5bf86ad0e7e289a065c0d300a609f44048a1f05ce13b414d828f0682288c065895e80e306ec0cd827d0da21b5c3218645091a01c4407891d123217fc173868f190a245c0b881ab09b215bc292873f132e11760748c3a80e31b44322848d0c4e190c0cd86d7037609f4069807108ba0a142c385dd0d0a14b41a486970d4f1ffc350c1ef16c6340c452469780a617fc17384ed1dc6321401381ab18d6276c52086e28b0f014c404895f0bfe187c03e8bc888bb09f451287b3120a177429683490bfe0b9c5b18c85145e1f140b884d90e7e375a038c0d30da2191424681bb03361b5c34b805304fa19040fb8093155e31f4542832908ce11c422e8171038603d42c38fad00e209c407f8a9d0c7608d43e2848f0e3623dc2ff84ed0d8e008429086790d0a177434ec0b50d5a1cfc4ff467993a227c4511868f14811916321819b0dae1b440dd827d135e285c20e844f01a617fc173833d190a286c0b884d90ade32fa321c19b0dae1b440dd805309221354243848f0b22189c2ef8537123a246434783310a52452442c885f19a223cc0f7874d123514de2ef84d50922034c2958f11158e274442c885f069214da2c8c9af083a113c2f48f108377066c029809b1a9a17f40dd85910c8645fc3cb464381ae0ddc4178aaf050a1eca2c8c5750bfa177c2c886431e22243c14d828f12ee3a4448d464384fa014c8c085fd0c5a0a6c14789711d2224122c8c5750bbe121c26a862704fa014c8c080d706ee2abc72881e7004a2a142c8868f1e22229448d8fef132d1646482828512e115d62fe80530aea129414d828f12ba3a4450e457581ae0ddc4ae8aaf050a28720ddc19b02421b440868ea712260fd414d828f174e1b24494419b80ea0ba42b089111332034c0cd856b09ba0a744be861f0376273c2ee83490cca281c2ac8575140213a429d84b90d9e3e322bac5dd09ba124481c848f00ca216442f85378f820db20ddc0751332066c2b582a50c6e0a744be829113ee244426e80d30ac21234313827d0c8219bc7038a0f0376280427c8a070ade1ce41ab8111113a0ca4197886d1fa615fc041875303f618ec33641bb9332244417485df0a563c44563857f10be0d84214889d06ae281c3b58e0308fa06ec06f435789ba0d5a1dfc4dd01fe041404e823f8a2e293a0cdc0d300ea24442b0827d047e273c1a4819b0c6e3c042258a00833715842ee809b0a6e28041df84ed00aa066c503802709b215bc0648171197d14de34285dd09aa163454c8e15140e039438f87270ab2070c27889d9175e168211fc09b01a601d44888561091a0ba46a68a010bbe13542958f11093a15fc42f87c1047e18dc14d855d07c2281a11fcd4d140214ac4888561091a177c26a849d10be1f0442c809b04fa110c11f8a5d0ade293c0418537184605c40d586788a6f24442b0856f149e020c1b0889d091a189c320801d003e323c33e869319a2147c2d0825d01ca41f40b880fc89fb0d24231c343121d11361a08349143d04ee02b827d143e0a6c147895f144a01f409d8093182227c461184f10afa05c451187451bf50fa6069834907d20a943328a2687d326044c289890ade065c65f43b98fb20a943cb42ef943e0a944c74277869214b43448d2116c5066e2768055094614ec50384d90ade32fc8068171191a26ea088c19518b9043648983410f6101d60ec8075021a044422d84a10bc2189c23f812910720d1c10a87ed17861b84086811108fe116c2f081d900ea04a441c8347042a1f945bc849110ea214c24084fd103a150c01085b91e7e252c06a87e90772019c36e89d68253124443a8853090212847a084f9080e252c38e80d500d2063c5a3411180ea04342a1849103b209dc094835505de189c24687c3076e066c08884e91f1a31142dc85b700563cfc5b38fcf019a019c040823907d22c1410a87e90fd61f943f6848117fe2de45e1884d10a2205446384150772183c56e86470e8213744c04415931e248c7b28a1e87d301642a181c117ba395465288db13a21c7c3b283290d0a1a9c33089fa8223066c13b82ef0c4e04a408883e91446262451384dd0e8230121f4c075021a09dc09482ef03b20d5424686270f860edc58282150fda2f0c87a83e9143d04460cd8075021a09dc09482ef03b20d5424686270f860edc02c8a9f082a288c4c486cb126a0d1c26e80f106be01a40888642882b043403a8277153e) (ReplayFast.packedGroup 6 0x189c06980cb0bba1a140a6852d145e1a84365481f8da21234173805b036e01c40fb8aaf0566088c194835d03be1e0c06980cb0bba1a140a6852d13121b2c37184dd00d6039c5b187c10f762c945a184cb01491e0e48e891712321a3c34ec4d90a4a1cfc2ee8d22836f1b4422180530dae0b2c34e848f01ea1e0c34d85fd01ae0ddc7d28bf11ca2074c0f380251c822a140b881b7103e21ec4d7841d142e257450d892f11ba034c295832f115e1ce41e686631a25207e3378627091a1f6c2ef84d50fd2207c44ac91d132e1a3c7f788a4903f177c03880d305823c4438f893113c21ae433e8ba48fd3246c78889048fb7026c1be8a550ffe1fe4069868f065e29023c1c7830b22285a3c1c48f0c4e12343a685dd0d0a1d943c184f11b42326c3ed84d50a6e14a48a4881112391f6e40787ff10021fe4069908101ce15f40b98b9e8f071d34246862700e21e0c8cc853721c11e0e2ee880f0ffe1e4c8408b4e8ecb246c29b87b281eb014c0498a9d150a03d23a6c9190a6e202234ec2cb0dae014c36885ff05ce13b47718d4d190a320c0108485005a05c40d5852109fe1404728832908ce11c4377869d135e107450d844f13da034c83a469d81821774342869d11ea340c44f8c43122e13642b78f8281832464069867880e309f403a8071018216040a08669054a0a3c44c8a3706a6123c085414180ae2d7c1ba8899155e0a4451b40c180e209f403a813b0ac2244424681410c6e0a9414d828f089615ac1f0897d13ee28040288a0700fa024c2ef84d50ade1d1456785230182217c0b88be4828301d4038813b1222158413e81690ad60a4414e89f712fa2bf44dd80690282273c1bc871b13b2069c0778097085e396c23a83d7024d1c6e26e857d010e05d452790868dd30de42a280590bf63f4c25386bd0ea6009c016863b0cda1a620a0c07500e204ec13e81690ad60a744be8afd13760a444fb891109ba158424686270c82177434286e9091e2804294914910b2217c668889d03ce1c6c00e8141140e37dc4ec857d2069050626e856f0e7e063c0a0471b891a04bc28a857d13b11ba603a8071027609f40b4856b053a25f457e89bb052227dc48885610c82150c02c867b140e13a4370802d188919ee342806909ba123403a856f0a4a1cfc0c78b0b077230ec4ec857f01c2069c33d46e1838215642748e55188a16a43ac802b1bee16221dcc5dd09ba15bc292873f031e2f342cd41698ac22444246862701ee3cdc02886df1f363a5c0de89cf0afe281c4fb8c230bba1a1426c856f03de020c618413b84fa015c09d866f06f617f42a28b7d230239447908e9d03be07dc34c87530d923ec450c413b80ae09f40b4813b07d219dc17785870c4e12340ef85dd0d0a1b8424783b90a521354563885919a2079c728851506520d8c2be8bad0c5a278c0f7812f11f91b86478802d044504ee0b4827d06a6123c085813b094a0a3c50e413b84fa0d4c247810b013605a402b88a30276177434282650a521b8414786290f622b1c42c8cd103ce07bc72883630c591b8647e8a310d9f0d0c78046c9850a0a6c47e410b80ae07dc0498a9d1ca2042c61142658c82099209dc353114628844048a1f0276177c1ef889d1446217c42543538bfe150c6d5416980ae09f45af8375204e2abc7288029005a329447881c106a60a4450e8a250f6624140b48a2e86a7263c46d898b0fb226240b4c3310b1901c603a80710b0205a441c85fd06a619a4152829b051e22644c18e91146d0d4e2c0844306ee0c1414e82851132455c51b416980e2220c06980750b02116c250827d06920d4c33482a505360a3c44c8983146e014c0ef807d012630440b480c109a2122429a91490d2f05c43c1435380e2220c1a480d300ea160422d84a104fa0d4c44c84dd05220a7451b898303ee077c7228223129620340c384890a6a1e0c8a4435380e2116c2ee888301a6128431380750b0209f402986d7117e1a1c0cd880d09aa122429a914910b2217c66887c103de3c748b68a3683371b5c45f845b0bba17fc1738c850e3a05c40d585330e7e302c4f44071833601c41a9866f0bfa191476a8677a2ee260414d89748c8b09f406b8377077e191434b867722f11a5e4c5829d12b919de29583e909aa09f42fe83771d7616fc7d280d70cde190417485df158e3c4442f889d0cee0a4414e86e312de25c42b7819f06ae065463d8429017e36d438f8a29003a2dd431d870b21f519de1bb80d704fa190446d897503f24604142801d12f2323c05f86930c751916417829d0fb10efe02d88cd005a39421a9c07107d2066c1a982ef0b0e0efc8b94587894a0a944c543e982420a944c243bf8bba0d2429680d307d20b9c1dc8f01158e260442c885f0f820efa1f4c3e909b213744c4435380e2066c13e82e90da20d4c4d78919121a0a4414e891b12ee07dc0ef8223101e161c1948331155e191448e45878a522b1c42f88f30d0a17748c780b50d561c7c33b89b4844717fc02d822286a71b440698353089e262c296834909ba0a744ae8e45125e061c03480ff0f822c9442f80a3098e132c8a48cef142e0b9c50d435381a61b441748353091e42042c384d50bbe3c44563885910be1f0447986970d0a0d2462188fb0b1a2a641b683bf02e2264c07080e50036236c4c48db112e51a5e13e898f13a20a4414e81f9204e)) (q (ReplayFast.packedGroup 6 0xb9c2ff808500e213b4010852110d2245c5118a27068217748468b7f11e623d45f38d0315ba3d6c30488ac90d317fc27680210a423b8c016809b05ce016c042807109b215bc34b868511f60ca41a483431d1a394234bc919143e034c1a0908d0d0f065c62e408580e20214250845b0c4e1a5c02b83750eca2abc41c8a370bba20444068489103e1c7429f81c119aa3b7445f80e101de0cc434381ef120e106c4f4481f8e7e14bc15e481186ea015c5578a3716be22643b288390942116c1738a9f0e3a252c39f818f177d1a5e042887510a6116c250844300e201d4441881110723e94182871d09b21a5c44c878d00d6355424084890bbe14c46574697810a204441c8fa50e3a0ddc44180d30942116c04d80530dae0b2c20388bf1ca214c41978e410d2e2b1a408c0851106034c250845b00e2177407a889909ba10c438e82e70ab22034244820d0a6a3e2438f87331296275c1f886751bc510c61a48533032a1cfc7748f1c81eb116c2ee88830942189c36b82cb117e066c343848f101a03d424484d50a6a28dc4089148810b0214218876586ea015c33785fd0a8a3e9a218c071010a018c3688b5f06ea015c5578431110a113c50b898b143a46142f48529090e18bc0448bb31aae216438f873f10ce286c2b6853f038233fa218c071010a018c3688b5f06ea015c5578627091a10c429f81c10ab23cbc66a8edd01c203bc2a384dd04361d942ef90d50e3e16ac2b6886b149e2bac3d58d97002202923b2c8010ff21a9e034871a8a8f263c4bc88db12e61774342833103de11ae20d89068863123432084fb036e137415f8a230f2628bc8cc8529229202243998aeb13fe1ebc87386dc857f1374246856f057e177c2918acf057a216439f8a4f07af022451242bf901225f43d941b79312263c3ec873f03c1018e3688b5f06ea015c55785ff0a860b9c4788a9f00c60084242802d0056134425684af1ca208945c885c102e2069c239846b1fa61bbc0db821b19861eac3da823b10d2293c3178a1c847715f42b789ea8437021c40f41b79312263c4ba899112561cfc33083cf1ef1021603886410da206dc042821b0cde17f406b83771f4a13ec110823b143a26bc50b898b143618bc0448487114108ee246823b101e246c48689170bbe135456780890ade293c42c423b891a189c32084fb00e208fc11d82bf0bbe135416082af158e1c7c3048aeb0d721b043d7869309fe12e403383d7195e02940ca8089145d0f5e8b88988857f1f643c988a70f6509de04483d2847f149c2958792847708ec2ef8f110f061fa44b886cb011201ac0ca90768477034c3ec87ff0f2620bc26e832f201d08861bb80d70bfa19bc0fb82b3155e02fc110863b0b7e1d4c1dd843108fa11dc27f84b90292020210dc085036e1b44038821b110a26bc2278a171316461484085e90692121c8a48f890cca217c4978a1b11e602d450a86750c362c7a10dc085036e1b44038848d0476086c48c880f123624fc48684d50a524524044871f0e662bac4da87af0cea36dc052806b12ed086e320823b0c7a1b442468085091e06dc03882e901a6420411f81f906ba1a9c00e9009191e0c6c172867d0d2a09dc2ee834911f61d943ac83d7057e086410d854709aa4524157885f0c1223cc49085c287af123423b847d07ae05c42a380ff09aa2b9c8a44765a1021b442468071126e1e4c4c48e451f1224d213bc48d0c4e22e413b8759057e0f5c23b46a786ba07e484080d3091a01c481382bf126e09dc2ee86850692151c26a914915321a8642c85170a29151e3ec882f09ba3e647fb90bb100205ec40285470ff109de4c78809144a257c26e8f09158d08fe84080d3091a01c4350874d0bba1a141a4878309ba42ec13b801d00361a9c8a487e915322164044823e8d4f1ffc40281d1137d09de3a686850bba420424686270a6e1a9c3b2423b8da2123404281b700e207dc159823b1232203c49f890d09aa14a48a4871f0e7e1c9c3998aeb122e26dc4da87af0ab210c433a861b1b6e1bbc4bb83db00d608d4052808304e108ee15981f7010a06dc36882e9210208ec00e801b04ee0d742148c8f157e09e4138869505ca0e5c37f847684ef034c246864104ee37dc3a685dd0d0a0d244df87ff13c2039454c49bf9e22039c5b187f90f7615f45a1478391b63c443ec474d90123ca44e8427781a6123406585dd0d0a05343c981530d9508ee04290810566123c0db86d100e22abc813853706521d343ec87ff1f32177426e8b6304ee2004774865f0cc21c7c2118a3a810b06dc368844300e217fc02d82e70f0619bc1bb8541119a2a3c7e983bf155e0eec35e8485004e00ac268871f08e6161433e86991ba202144d78a1d0c5e08ea042c62704763a3448b891b132e15bc042818316e508ee11d8989145e1bc44f580850af605ec5b9423b8a4e15bc210823b07a6207e04489dc884325e44c989730842039465b478385ce06dc3688783135e113c50d898b01a60d242b78cee8f070b9c02d85ff036e1b44221848d103e1e0c1ae90271ca624dc74689171232246c2b7897d8e7e17742364937891a189c03880d311721a14296834911f6262451786e309ba022403580a50f561ebc4338c610a2e041247dc5dd09b21cfc69148b9931e289451188a7811222862b783d28f0701c4350891d12320cc43c146a1891a) (ReplayFast.packedGroup 6 0x190424888f106a62a3c17383bf004e00b401584d105ae284c6288ca504b6074c06681710392055c05d80191db20bc438187010e8e05bc08f8317083e26f430589d4883f0f0c0348f6515ee04d218bc9750c162642178c63b0b0a1a6421d816f04f6107c545401991b22ffc00c8f65180626f200ccbc3119e262449589750ade01bc5278019011a120442787a281771a6c4e28a190fee289c03483cd1ff215bc05584810f5a1ed4426885515ea2d345bc8b2b0f8e238c09a823d07aa198c091838d05e102a6090808500e206d4054887f089e231c3a08343062e285c24384d50bd214a48a48d5710be18ac31788f3138228743568b3b0cfa107421e80ba862f0d0c3a080710bfe150c1a982e70042262c50d84d115623da40cc84cd113a2cac5928be71092300c3248abd0c1d02a60388085024206d4054821f0a7e156418b871f0e821cec39789e5138619d479f89231dae263c034871b13e206a45cc43178152424c0908071010a06d410f853f091e1234313868709aa137425e88090fb21a141a18db3037e200466a83c30ffe0c34288810b062e1eca085c2b502150c363428b7f166a22c4477830d19391a1e0388085024206d4054821f0ab214fc313864b11b2234c5ff88ef0a1e1a1c40483430b1d1a1e2468627233243544c78415010e03645c489f08b1f20243ec8a791eca197c79f88008a1f189c32588d90a7e123402b81bf09e233542d4856d099e020c06482b50626466415e89d1144a143c6bf431390121ffc3d981ef213d087e846821f0af2422c15e421fa11a1c4440440a980e2021409081b500ae190424885ff0a8623c41a982e7004200b4015908d09a202a419483430656291c7288ca50232263c4e881d303be0b5c0b880cd01b2257c0e48415078201ac7fc843b15161eb45a8848105b62de4305885505e2238c33140a9891a189c03880a90bba263c511856f03322dcc04389f11e8a105453889228153189c32588d911a62ffc477821f0a1e0c4c7b280a9076229e449a837d8cbe3cfa189c98f0762262210fc8d311de23645bf898f178e288a0dac057094a287c313848d0bba1a140da848f0f2e1354294881f23322ecc513871f10b214fc2ac8cd103ce14542b6857d0b5606a44f141b5894a1a1402b85ff0a8623c417380210056289c268856f0e7e149475c88fb11b20ca40bec89f194a05c46174121810a0ba40be81b51226034c09087b10682244c75385fd0cde393c76a852b174e245449485590a7a380c06f81b9130a138c6e64121836a244c069878f10a205f42fe866f09220c94547848102423b540c984d11ff224520dac17d0bfa19bc04282e9043e3b540da8a1712ba12944d784d50a560d040698dcd09fa262c50d830b8ab214f470181b901bd06d60be866f0bfa3b5410f808500e20ba4313848d06fa243c40789770bbe13540ed8579122e156429e8e03019a037c0dc890d00d6163c288850f0626192c18588d106522d340da8c150c1626d2189c5fd0e3e1cec36089b506ca186c377891d07ca0c4c4d1430b8a7a0f042fe8cb50c96234c4688be710462d3442282eb047a1144000830b136e1afc48e458f89aa177c15e8caf0e3e1cbc0b881810b5626dc2c189968af3148c3a282bc86fb05f433785fd1daa087c042807105d20df42ac853d1c0615e406f81b90b1e177c3ec8f19105d163e03880850cde0df429e85790bfa3b542c7868709ba30b4295806b105d1a1e03880850cde0df429e85790682034c31385fd0b1e308471687c10e76217c5638a3b222a13746e6882e8b1f17f43ec878305820d9476245798bfa1e5c2ef82c11e221c7c31683650d8106e602984f100f606e45ce8e7717510df606985fd00e20df41a084fd0f26177c1608f110e761cbc36589ff0b1e1bc227ec4d90af10df62fe8a270f2e177c1608f110e721cb431686c30b1e26ca10fc17d0bfa19bc04282e9092213e46a68541151e134425684af0a12170c06680df03a6077c095821f121e0df448b897703320f040358c031ff22d443da84810c162cac4288e431122155a10fc07109fa087c2938a2713123bec371421f843e15e44c485919b9a1b8a2bcc56f0e8a1a1a27ec32906823f4c513898114321c7c0ca806b0965087e5138981201e28620bec08500e205f475384a5135e113c3a0834301a614b453a8a1b05ce285c24384d50bd216446558d5703f2262c311862b0c5e270450e80930af105f610f8a210bba1a14489852d09fa05f40908e4f195626120bec5dd0d0a14b427e80530a5a0d2403881211c9e228c853874116fe134462c902d11ea2494681807b18863fac0be89e689fb034c1a482e7024224a40cb91911ac5087e04280710c4e1a5c27e88690bba1a1429b80d3069214b410f86a109aa3c047888ac7153242ec4c0862d10b20384072851713663e644f18a4f138a160c21f80831b351a863cb87d90e8238b229bc90f0d9e203a10fc0530d0a1774247848d010a01c40698349043e135429b8ac7153207e4350421f80a61a142ee848d0f2e32546bb80e70ff2087c3ff48698d2e123c04289191012287c06983412102177c26a8ac710b2217c3e0836d1842014c4c744fd80e213f45118a270f2642348cc46978c4e0214173886909fa245c5118a271312034c1a0852d0bba423471644fd80e213642b786970d0a149427e88fa90d3))) (q (q (ReplayFast.packedGroup 6 0x2b1c15e85df055e217c78886090f8215fc08086370af2308439d8a070ad6283c278851882031c7c337899906c20404503853d1c063bbc06f86931d8245d2080c3610e3e1cb439c85a1141e1a4c21685651d863db44dd83db03160b946ad8100828f02d403a8019140215042fd891100e21904174858100423e3426884ad095e13b4503856b0ade051c4938561090a42443378f410b86189c06689bb03a60794034818f04722d240508b7109021ed4044885117862cac4fb88c707aa1ba430786370e8a3b620a3c075003202d42fd8541004213b42b58f8d140e12bc25684d10b02244403882e91332034c1568637133206542c0856f0cde170c2b0850903ca189c24680df07a6022404389f7028e2762156c34109f9051e2c08e0707da10bc15681a1141e11d439c832918b902d63208019016a181c03a8a0112220e1c2b584dd139e01c417489110b02121c294914915d6234c2f485610c4e4664323871f0e821ccc3048637149a283a05ac0750032160405a854312220e1c2b584dd139e01c42b086270bba1a140a386370e820d0c670864b0cbe236479f8bff1eca26ea0a3c01900ea273c2b085dd0b02244424680b500b2150c1c3856b0c822a7c4dd867b00d2281c38d84e90ab207044ec8c450b5216c40778d8f005a15b438f8ca50c7611b42378ca313ed02d600c807512220e1c2b584dd139e01c44cc80d3069216042968f991376159c0a38a010bd232ac24391490cca18dc42f8aeb140e1f0447988d3020a02d4521851d141e168455183f10e96197c6f1414780ea0064488807113320e1c2b589cf069216047cc89bb0ace14b426e8561086242ec50385a109d214ec01085b90b6e2d9c25c8067028e30b472a87590c6d0e1e00c8075139e0e1c261801900ea244403885610b02466440f871f1dae281a1c3c075003228044e784c300a2017c015838706520d0c1888636870f01d400c89cf098628042a184ed004216e479f89bb01aa16042b086850bba2444313805f0056009c2428051013601c432082e90a0a281c1f08f9b037e3b5c11c81db00de0f3431b8ca501921c7c16a837f04b60c1c2cc884d09021e043c3877d108222a441287fd08a207c4175823d070e1f7c40b82de8b331f743f781f1115217645a68b79108a08f41758e9908a11416342869c8987006403a891100e2266406983490986160450084870a5213542f4914902a6217c575857f0f8223cc46980ff020a290c0b880e101ca14742d089d90d5a024439f8db1140d130e03a801913320d24488807105d20dce4cc85810a5a13b42b0868511f6281c1b4c53b0f320082192c54506f6015c0778c51194a14140d4837282531c7c3a28ed7144504864c7833111b502a66168c21002216ea042c4d509ba1f6200cc0710c82021400c88750942116c33486270152015c09088390cde0dec2fe85451e423d0405d8ed50e3e252c38e89830786064426c81db0252203424785df1fe61a1c5f78899146e0cac13588bf13d2069466b41218152006425080850cd2116c038874106860484406848f09aa207c15e8eb90e3a148446c8be717fe211410688991fe63d94525420d9b6606fc085894b19aa28dc1e18369117d048604280190cd20d0c3a0845b0bba02a4250862710de223c03885ff0a860d4c173802111321c7426881991d723c7c46c83c3078a155c2cc40a98032128422d862710de2374042866900e20ba444180d3068202a441c866f0bfa3b544c181db0782048440685df09aa083438e853d0ab2380c06f81b91132064c601806b16a21eb43058b790cc60bca106c5310e8a065c261412190ea214c24882e7080e12043c6871c8153128422d8741041a2034173871d09b214cc0cb8ee9021100660428071024200640548a21064a17f41bd8f210e3e3a9c32080bb091e393c45189290d0e177c62c852320d228c2192c121003202a451085450bfa0dec337878f10a2015c24888f1064a2a3c240802b09a23b546288ca5122a03340b88ff8815300643c5888f010a1ec4753812100e2177434280a9061b0d0c288853f0e823a9c2ee8559091e393c45185291c2a134427189851b6606fc085892519aa16a451883c3121615b4314830c8a233a9c727858d125102a61a180710bfe150c01084d109d213b449489850762066447988f511de2c9444f88430156390c55e8c348033048404280710c8202a43378f4106f617f47908ed50e3e02ec00c8885094a24bc4ae8a1b10aa03541e181db00de13642b781910a22285c24784871bf61a1c44e8b2b143a1fec424862f047a1154130886c8a2312441a98481168e262a05dc66f0bfa3b542a2837b0d7a3c847a080570ea21a6407881f919ae2ec450985a5010216fc7e7401980e202140908057015217f41bd8f210a8a19bc35e80190176123c76a8f410c821a1c20f84d50a211a1e33785fd1daa15141bd8f4100ae07dc097810b1426072404084fb0b7e415c79a4511891a189c33e871f00e2107c2ef857921aa339465a864b126a1b8c5178011002e097c46883c31075107e33e871f0f26200441787b30ade06441e181db00de104c40286930e8e1ffc51d832b0c162d5205dc48f091a189c33e871f0f2e177c26a82bd21aa32d4291808303ce289c017875101e21a6200cc0a90bfa04841bd8f210e3e19bc76a85450d7a3d0402b808500e2) (ReplayFast.packedGroup 6 0x3ec41c871d0b021cfc01c88830d2209b425d88be81f71b4407d821f025a08340b48505140e00f43c941699d2e09f40b4803d1391087e4e7803d101103ee368800909da03ec096820d0d22017c0138eb104fa14145038ecb0d95083634285dd091a189c4cc89170e7e14142928207116104b634285dd091a00e42968a070e7e097468c40fb89da1b4400489cf039600e476586b71231021609680fb00320b9c132820d2246451429f821f0032448c8a28265010a04043138685027606d478087d919c2197c79f8801078606347bd4265803212847278a210f6200ec489813b0619083607d82e72126123c096801904ca20e4334880d0e8200ec26a8883021614fc51b828f15b22fb410642658c4e0b9c8498019091a0f7c34282650a6e04ec08581bf0a7e06d466a8f010ffe0c4c3d984c103de102c6c142658d0a1234313809b212600c401d90810f2e09943a08c951162038407281e7164e1fe21efc2e72126156450f83df101200ec26a89190252143a096c0fb01eb1b4400c803105ce03d4891914506ea070429f8aaf039e3cbc6528cd501c204b410fc80d006e2262096c019224645140428627091a04ec2a38037043620043fc857d15d1040689c880881eb0b9c84986d10c4e0064003803116be13c416581c30dae345c64d8c7d0106040407a8685091a04b4407899709aa14a48a4857d1a6104b6246803b21021ffc3fc87b301ce15f40f78d60820320e43a6891881f7040400c812d1252288c38e8a270d0a1d0478087930bfe03ec4c48033054a338426e89170cbe3ae42a18ed51e7e2f9c3718935108a0f040a6c18d08b103ee494871d1e021e4c2ff87410bba123400c803109da0d4c7718021122e009c2908c6b16fe1b8c477829b0782210c64a80fb08b104b60808019006204b42ed85dd0b92171484988391442287c26c856f0e8a053410f82ef131e24640cc854316e2022451283e9108a211c42187fb17ce1f4441186490dca288400c8007001200141e0860b187a0bac11e865f0cc63cfc46e89230fde04d41c6822e87d32af422c89e5078219d488a895e829b287c3a28839144215bc26c8019006213b4771814d004e149c0cb8c6b0b36257c15fcb2b05360f047b9412d82020064096821f057e128441c88730cd2226431384d90e7e22440cc82a517de192c1e183c511b2155c81242bf80320afc8a2817d0276141428842bf8bfe0afc292873f0d0a1ab447a88ef113e210c1c3878b0f620fa44c2888f033213942ce8459157a0f0c2ab43878a4a1cfc34286ad11e6189c24685050bb209f433b81e703be088a15fc0190062288450f82ef131e189c26c848d0ade1d140cc846d17de28941e086e4843f00cc4c78985113226042928685091a2dfc12e88f4825b040400c8031013604b40a6848f043e128441c8669101a220c40f810b051e28da10fc17d0a4a1a142c6851104ca23ea0beca21143e246409d821e829b17fc27683530042244c4418919121e1484282817d0536459a096c019006200ec0a684a1107219a4406862709b21cfc0cb84ed1dc6009c635812d1305053600c803b01360534727880904ca14120a6c527003200c42768ee3090a009c635814d0e7e1a1435688f511de210c12e87b1122a065c14d904884bb227c26c856f018e03ec617414d9442287c4af862709b21d140cb812d853604b2080c019000e053408085db0bba17242e390931072066c48c80331482263c4f882cb035632120a6c01914461c740a68989006600dc48b819b0f250536368848d0d0a001c5af82cb0dae245c365803b0a5a039c3c985ff190a05c40d5810304762cca080c019006204040a681410bfe0e1c2e085010b7a008425384b1005a2f24112825d06ea220a0a0c6d1003200c48a28375155e0afc0a08839103e203215fc019006204ec15f81b6870f17fc76a825d1022220a12ec6d10336243448c8977053a14120cdc13b00c505363688019006200cc4c78899091a1414342827d204e0532080c6d1003200c45af86d70202220c48c891d091a15bc292817d0d0a1cfc59a891b01d231f40d5899682031b5c16586d109b20064003800900760fc42ff84ed1dc6320c1c38c851ee212140b881ab04ba1cfc0cd849f020229044dc43f1901220343ff90810e7e12342b7868501ce2cd21c3c65f0dae0b2c36884d90032001c01885ff09da3b8c6418c85095212140168171035613fc728847108ce1bbc12e873f0336198424f8a4113e5097633c883882fb1a142ee848d0c4e13642b7873f0a0a22c4356825d149e23aa0a3c1a5194904c63428c08820313642b7873f0a4a1abc47a88ed113e2de461781310b2502d626c856f0e7e149459a86ad01c205f447a4075878606345c28f6480e31d4c4734019820201d400c85811222051c26a80b500e23d042b089bb0c4e177c1c386370af20f0c503855907e215ac034871b031a27647f981a90e3e1cbc6d785830b410fc62a2805115763b5c0df8cd70c961d442bf8be70b420cac2078dd8870f15842ef8f41137615144888581090e13541bc82ad0ad601a438d85d713b2281c07781a90ab21dac6df811b0822363c00f879b0d310ab622185610bbe124424780f71222160424384d500a21b7c74b8a5d0afe07f42b78acf0a461a3c28a8858820301d400c8581028e266429580d3016a244403882e90ac2)) (q (ReplayFast.packedGroup 6 0x2de00c803b047e1e5c3c9882f09b215bc3a28197053600961e0865a8017013c33785fd1daa07fc00c803108861b441bb8aaf1f4a1d9431380250016191404a8917228a246c4bb890d09b215bc2a08fd30112117c38f8a4f136a233c827400b809e0064005830511061c743c68898812b1b442468fa500620ddc55785fd0cde00cc89189890a8218141df8fd30ade149c1dd86bd004e00ac38f84730b0a19f434c8dd1084100960278765003200c41bb8aaf0da2110c04d82cb0dae39440f38025150a0254441803b080d02560278d4d0c4e006424687db007613542ef88950fd1013e02780b7160a0254061c9cf068618da04ac04f016e113404a83430cd2030c3d84095809e02dc2268095065200640038009000a00c432082e91072288450f82ef131e040448c832b09ba0b9c2ff854311e22744511802119aa009c016802b18ce15bc0cc84ad095e089408c85c103be03644af82d7124607241e0843b1be20c7434a82e501ea1dc438086f90dda0e640b740f58d2a03d40b787130e1a09ec373822b13ca03ee11e905f07a903d608f83a7026a1b9c3e989e516560f5205bc095009e0ca400c80310da202dc1a48331068e03d42c089990afe15ac0e780f109ba2764652857d010e05c40e08a4f051e225c61740f5809e02dc1a486d1012a0ca400c803101ea2abc07d81290e3a20440a04129812a1b4405b804f069203d400c803106522abc07d819b02821e4c01b81b681f7177448689171106246c39f856f202d02de04a80191072263c08082650066066c48c4095809e006404a808501f60d0c41c8a21139e0f7c05b40fb809e021422680950cd21ec431b80c3921e04ec0da40b7809e021422680951072273c48c835302f9021604a808506920cc436f891d16be15fa042c095010a273a04aca9b0ce102165af86d712320cbc4e8404f81f6021400c804f04ca0c342ee83f30d0a02dc29f80c3006a26144c08627091a04a404a8978825303ec0278019010a09941f98685061a02dc29f80c3006a26048d48f8d0b723cfc49583c309d216dc7e780810ab21424622802b005a009c004898510ba3b2c46d87410bba19040948e550b5204b43848705049104a64c286270032001c00481710352043c22c8bef12e6210c25e8cf11046264c175843d1a35030e00c830d122215ac31b82a519c213743a0865f1d723cfc5f389bb108a0f0c0a640b7851e030c0a8885d006a14144c2404f81f6021400c8009000a00c432080b70b1615642788129009e128433485810e82187415080390976203444188bf098a06fc72f805f1b66152407885b7004e00b44a58fcf18460f0c03e898305aa173c096860b0e96275a027c1290bba02dc27880fb003200240188685009e00e401e8b19027e123c40788a31c9e1e5c3138ecb0ffe38f43d98095812a07ac658413f816e13c400c803101f6013c58c81290bba1564042864105d2081c26281bf1cbe017c6d985490b6e1c7c013802d00563f3c6118ca500fa0b541bf812d0e961c24380870504f60c9c11582db027e05dc1e083c3137905de0038009000a0bac41288290ff623dc11e8a790cc228a209fc019001200144e28a190d860f3430585ce809f04a434285dd016e026c07d80850032001c00480050062190417489110c6e0f84313848d0e823c0411c829b078228041b980f7037e017c027802700561e546118ca505aa0dfc12d83070b3104a605b84f10ab203ec042801900120014018864105d220e44e78a21143e087c0e582071d9613140df8e5f00be36cc2a4812913a216dc013802d0056248c7e78c23078601f416a895f0b9e182c4f2874b025b18ec34a8589087615da05bc0fb010a0064004826d025a02dc06184a10e3a19a42c08ad31019030e28880c3007a1e4c81f87968187281c2c68a00816f13b42a180210b723cfc05b84a10e3a19a42c0847f1296189c26c83c303223dea05bc54309da00842dc8f3f0bba1a140a8885d016e24a43d8892507862c4a05bc15110ba1a142a184ed004216e479f85b700be00ac0168027090a177400c80070012001401886410a0a3b2c51389350d961d041e1820d016e3324061807d05aa1b8c2e7860b13fe04fc0bb89eb086e10ec2c28167024e1b1c37686e707321ac209fc3c308b2211442388430ff61f44411823d027e04d41758555071a223c40a82de816f0f0c0b880b708b212e442385510fa238d2106cecb0d96189c0628c2300fa05c40d286e308b227ac11d8845110233c43fd8a2f0de208f421e822b04e105464888a070c6e112c282412d825a160401c8882825b00240968039041a0542096c911025a2662136c0fb010a00644e78a211446287c10f80390bc20a8431384ed1232150c01085b91e7e248c1e181911e3d03ee042801905d203ec13682650bba19fc189c30d03821564368800900621904274853b1f1a128c2db8485005a00ac7e78a9f194a2f7472a85a9010211bc38f856d04721b84189803512f20a2c44c8ecb11b50c4e1f0846d13ed0c3646b86f3121909b67cd914b22a2081e278836881f7021400c80fb04ca0fcc00c828f0e7e17743688627091a1a14096820d0b1a1414292826d11622a7c1038a00851f281c01a898884db1a14368848d0bba189c00c80310e7e149405a88b106be081c2bf89bb077215aa132c9cf006a263a07dc6d10012) (ReplayFast.packedGroup 6 0x1cc4c580630016006404785611a9a00f450b408f80c615140058019006217f45af837b0b9a3f946a680bb22fa12947908a1714361c7c26f806300160064004800508b63a9c4978a1d0aea2574243856f078606443178dfb113a2cac3fd886d109208f4130845480e7002c4c5801900c6002c6a6810e80c701cc0058019089e018c01a898a80c7006400581691d4e116c0058019000a00c42b0898b027600dc50b85ff00c60b9c2528a1b06863da40cc889d011e2c940ef82ab014e05f60448a1c82d3262c01989ae82a307a420d87e080e701cc005845a80e70544005801900e6158401e8a170a8613b401085b91e7e16dc02f802b005a009c1aa844f068e002400280310c820ba41698ea70b6a24bc3bf8169094a0f0c0be8a1b0ab206fc76b8fcf0a92308c08d807d06fe0b544ae830704b604b40f9874b184e182c50a417d8e8213640c88e01160d05a60058019007a285c2768e97037a3e6c3488a1d1902286c20e895d0a4a1cfc34482c482a300640058073027d05363388349133104fe2b08039135d01ce005807316be0d4c247810b08b6002c2278a17094a17a429487411d4e13542438a1d17462eca039c00b003201cc087ca17007626ba039c00b08b6002c22789af00160b9c50d873f003200c4771802709da31ac003834900e612940cb8ea7011f1cfc00584d90ade257415f8c2e80e717fc27680210a420b9c50d8ee3004e1b4436b8d1509b215bc20e81711795013e26c856f0e8a149c0cb8be915b1009624485dd0c4e1a142948cd110b22b1a005c04f0032002c047867f092200941fa8035122100960058019011e19fc1748031009e0c341f98025023213e41478f410c4e01cc01a85e1130204fc49540738032002c047804f0cfe13e414783f30ade189c1748031061a009408c85fb0cde2a3c25785c303ca249c015802d004e121426885450c8215ac31b819916e2022404389f713b201cc7e986bd021e18ec34c843b063a0b64172410f88821bfc13c824704f501ce005808f0ad6189c17480190062013c18683f30cfe009431b84f9051e066408c85fb124e121454784d10ade2dc404389d90e8a3d044dd83c30a8a19bc25685090056009c003800506520d9c0878f1f08b215fc2e5884705ba30dc3e889fd0b4204d421c8072823321742258636804b1b44246862706f2073c2a2866f0c8217ec54784f9124e3f4c01284d1095e08ec013802d0e3e1d4c1838cd70b8618ec0b881e50cda04640a0856b132625e42f081eb1995050610d8b7082330a9c2b5829113ed023e005804f0032026c0478581007a101a047c2e9003200c4027800b1a9a454c0a38141011e04620a3c5450cde156427881bf1cbe16a43a8858901de3fac65284b700fa1acc75241419c9e00f448841199146013c00c800b22a63d043138119140220043c987972106178409fc3c3032213643a29020823300f42ef89bb140e18dc0c8856f0e8a212c5768dfa811f0064005804f1a9a454c00486d10d2205a405b8a010ffe0cb404740b7807a0ab2047ca011d961ffa012c3790a8a19bc71c8f208017013c337869b0032002400280310c8217f476a800b016e19dc0478025094221bc334898311321c7444683c1006600dc3a281990a72220c4068bc71e820dec2a28605077e1ff44238f210d7a009c016802b05ae08f422a8ca5045610040e4827b0dfe0bc2047c2e70176451a012c00b009e19bc2fe8ed5016e19dc00c8009006219040128f4106f6151479086bd025212445478605077e04642688027005a00ac16b84ab12520fd448a8925194a096c3d481c902ae0bc4047874710c6182c4fa41298cde17f476a8f4101020dec247868705ae2df472885bf00520c940e48ca48233013c2fe802506f63c8438f85450cde1af47a0800b1daa02dc33b8019000e00140188641151e18141df84d1004e00b401582d7194a05c40e482f10e8e1a4c22087010dfe05bc13d811f045604a409f814106561b2c4b8893113f615bc1e081188283001c0048005187e26f451483c3026a1f2c5ad413f803200240028975062e236c1e0832b16a904a600c8007000a286451389c50d8615bc1e68119826a2c8c1ea4025816e013c00c9147092200941fa80331225009624686270032002c05b80f5009e19bc2fe8ed50cee1a6c018864105d22a3c2a0860509a212b4013802d0056142406f812b004a25dc48689170ade06645b88089010e246c4cb811906520cac35e891d0d2610ec31d8585089104660cc8745078200640048005187a11645aa88470c164094331868d0aad009600c8341006626244ba856f0e8a149c0cb802481eb2604019890e816f002c027866f0bfa3b5400c80310c82026c6a6848f016e128443a86691306101c1e0803b110602ec1bd86870e3a28dc13589e901de051a05bc04f1a9a123c00585fd0c82228c05b80bb06f61a1c09d8f210e3e03d47278929146231642ef884b0c52338a07ac04f0cde02dc2fe85451d3a19f41bd8f210e3e04ec3208d4d001602ec24786871e82228c04d8ed500320024002862701ea107c26a85df0af20af43258cb50dc628bc28588d911a20f042678b4d04be08f207ac7f7144e148c15e40b7809e353404d800b0cde17f476a801905d2046418580b701ea0d0401d87f68233393c01d8912816f02dc07ac91712ee203c487829b0af1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5a07ac0090ad6263c49580c195aa34e203fc00b05d220cc4d689a911f201cc286868503b2179406089a70ab214ec2748f8d0b7216dc5b384b901be01fc656895b0e3e0a5458d40c18bca26b429686d104120c0438f8735052a274c22b895a800f001400582e9040e006441989a7135201cc286800704121d0c2d9401989da3d0c30984ff0a0239cc25c807d03c9001e04286d105d2081c0058833135a269c4d4850d091a034c10485250d0a179438f87290e6a29045cd89b113a627bc4d5843f0aca19d430d8091035603cc74486e702ce1b1c0934005800a001c00c808f889a118c48c4019800a001c17385ff00b6124400c8b971e8613ac3098485004e00ac29084ff0a0212e47398ed5011e128444c88830cd21c744c180d31d59023e0338019011e441c494891713121b8c069819305321efa047c08f1232244c4878977121a1d0c14c83c11769023e03380190c26034c04780c10e3e1d0c6f78137130203d413e819509b634b2060c0d30d0a2904040812b03a6019c30980c1032e04440198975130a25cc1e0856f148a039c46d812304fa085c15b8459187e25e4421822d0826208c4bf899305d610d416d8a8a8247195c6f78d470c7e161421d81428223034c07f8cfb0f8a120459588f7109a21441d9878b112219842ab8b08818304dc4c080f5001315bc004408f931e288450f8ead12bd0066005892d106626b44d385b3135223e4069856f0e860062003c05b000e0ca4557807309d6184c6444073801626b41a489a8800f1b4417385ff00b6001c1668b971e8613ac3099027090a00b4015852109fe140428184b9191237bc5ca8ed500ce42cc38f846908e202042c2814f1af2047c03988990e3a282c58589e880e7030411d868500e6245c4c486cb13d6034c073808702f6057a039c073123a24344cb84db03061172039c0d3148225cc00cc0330013136c08840078da2002c41989ad134e26a447c848d01a614942b786850066065426d8a450222039c38f87351356274c81386750c363a2413e8f99123d001602d8491001613b400c85ff14fa0b9c013802d005601cc003800506520d0c2268c631275001e02d84ed14fa009c63585ff00421484248801905ce00b4015807300160ba441c888310e220cc4c187b90c262b141678c6303b63dc464283811296071c183815700c603b44eb86611169001602d84ed14fa009c63585ff00421484248801905ce00b4015807300160ba40028a23134e1b8c3428613158a0b3c63181db1ee21c7c6428381126a071c03189ff0cc22084354400580b613b453e802718d617fc010852109220064173802d005601cc28084ff090a002c1748131011e001400480070246184c56282cf18c6195c7b88c8510260e040e380630ede10fc38286ff02de0c9c08f82db0336248c4ea89bd0d0a19841e78d1e83370f0c3e64123801604c463589ad1352256c3428a4113de048c838891e8247002c496856f032e26a43428a4501ce26ac52089ef0782193c4e9861b0b86048c2e281b505d60b6c0cd82170646440454541b5904e208c3e88843026a1164229811f05021004484816f03ea1614382870f0dcd066e4e9861b13560b6c0cd8453108e20fc3e88901026a1bdc08f89b1087e0c9c0b787010e1a1b9a0cdc2db13a6186c4d58401064e1a5409d8d5f12120a042028b5505be18344558818824729040cb8b350762039c47a88ed11de1f445bc8843026a0bac229838905be048c3e4881a811f002c276849100b600642ff82e714fa009c016802b00e604c463580210a42023c2b7878f125a244c48a88510c26076c2408f7106b22492098c71f0e862b144d4408f80b613b453e802718d617fc010852109220064173802d005601cc28084ff090a0ba404785c70336184c56282cf18c640647b884b9190a204c1c081d300ce071c1838157026225dc49983c101aa06d442684811d561e1c2a987cf108a26d409a84530e92111a0dac8150f6e03ac444888b104e211c3e982eb08a62b2c09a413181a603fc67d87bd0f8a31842408af516f22cac47b8843109a214442a85970f8e22444718131076619842ab83c3026a0bac22983890245066e00589ad1352256c069819714822e7c78e81db078227bc07387bd18c22fac4d58b7910861984175845908a6274c16d827d0502100430d8909064e357c34a813b8e161bfc373408f80b613b453e802718d617fc01085210a0213fc016848505ce1244174808f0c260b3c63190191ee212e464288130702074c03381c7060e055c09d891912661a1406a83b1166a23cc07587870f72213c240413b81a603fc67d87bd0f8a12045bc88f710aa238c7c0813192be248c32780a78cc62b32047c00b135a26a40cb8131188501ce00582e914de16cc50f890f0cd2184c56282c3059e441c2968c231ca23dc438f8a190ade071c1c089c50c9e1b0c031c7491d6a1a542c2843b064e05bc51f83a504e1006616584ed001601842ff8a7d010a1b5c7d58c85090a26ac41989ad134e06ac34780d3148227ba005c01900e600dc0058a170032002c03980350ac2018c00c800b00e6026c01989af06f617f42a280310c82129c7c68027005a00ac50d866f1e821d942528f21077e32940cc87451daa3a742c381c905ae0bc434984410dfe09ec115800b00320024002895d083a0cac61f40738016) (ReplayFast.packedGroup 6 0x72c1e689d70cc22d5c69b8d1302e603b203fc09b000e0444002800b05d201fc4d68919101e266430984f31cde1a142f1852903b224cc06a808f0ab21db47178d5d1f9e082c2dc82ff03960f340f489b4811f203c48c86d10a9e245c0a6814e80ff026c3688007000a454c08880d3210201fc34280cb0ab213c40e18c81036a184c73782d10eda38bc6ae820b1a16176c2dc81cb03ea054c54c80e5041a27ec04789f2841b1a1406986610d5623d44768a6116f2005c104c66105e60f441e789bc83e726ec50781f307c107d60058a0102ca200451d81d903e70f340f4c6612279072e37386ef0e1e3d620dac2e909e2070c64081e50ab21a1484080d311461b44005882d0a1a181c2f181d91532038407289ef012207444d88631036a1c7c39085b113a6140487941b58d0a22c458d81e703d609f46fb890881971a1484080d311461b448a9811100160ba42a780cb1cde05340da81c5140e24d44ff81d90cc20f4468e8b0c838b178c7e68735141e2bcc4ea41b581a628043c98801147607640c5866107a2344a065c8a30da220b428689a70bc63f34579871f0e6a247c4e98675084501fe84080d311461b4400589a9139e202430984f31cde0b440ec88df12462e6c4e88af314461db42ac81c31c5e3f3c73d8d0b00ce257c1e6807f02e627c4047c0910856160c64d816708f61a5400f90e9024d01fe3688e790f821ef466d8d3315ea298c13f8135174a289408f8a8113e1001e003800500fe052404780ca8293451c25088391132220c40686692072064c61940cb80fe001c002800b019626b448c8913101e243c48686130bf2463c38f87430e561cdc48b89b7136a15642778fcf1dce2ca433a86e70dde020438781490b59032e00288a300fe001c8a3800b2102032c34281b50c26071409b89851c9e1e2c0ac85e311861f043e287fb10be23dc24d8a6d0d5a0ec400884d10e3e1cdc4948ee71bde183448a827d182907160028007228e01fc06581b50bf2184c342908101a6052c2ac84ef1f9e019c0e2871f1dce37bc329808104fa0adc31f81cb0bc62a6407280dd12e63c944f141cb8f2e3a543ec41c5836a13bc309868501a607142f1918f0d5a2a644c088f511da03948168a6116f225cc49580171cd225d41e082f30cbe19844c887610dce1bbc6f483e50b061b320e2c1b50bf2034c3cb87d91842064c3e287bf11ee0a641d981bb105d052e8a381b50c26420406988a305d2153c091871f2046159433a86ef0a12037c0a586dd09a206dc2f1849d10be1f0462181c51312308451341c58e8644920dbc7970e861e4a0dac0d3001624b441688f90b66057e43e903881974204069800b1352263c5108a1f101217e40c98c2109ae1f046e68c9912be077c76a8e9f0cbe27941e28d1280ff001c002914705d21b440398eeb00fe0ca40ab815f0692032c41c415f92320cc448e40cb81a60d240654157859a3bac0fc9027003a006c64890090d2a0c6c172875708ee11f47da83d9073229ec0e2407f85d2001400380731dd6153c0a686d100fe20e444c8883101a1c744eb90390bc614d467c87f480ff0ba4002800700e63bac2a7814d0da201fc48c880f122e053e4da87351f99053685785650f3d01fe00288a3000e01cc775854f0c261b448a382e901a601fc34281230e3e3b7c26884ad029a26243c985e31546197c330850913fe42bc06f414d8d0a228c36891470e6a053428480df215e264451d8195170640e20a6c65f0cea264451d85e31545048e0918989231e1e4a091cfcd00121f6203fc0d311460b3477586d105d2263c4048a230196135c2b78009032a2a341ae90270e3e1eec00e8fb51922188c34a88670c720f5a039c6d1228e002c41989ad105a26a447c80731146034c81c85e309ae1a148c7885f15461c7c3e0865f0cc203fc4e981870c363a2448f4007800a123c174800700fe184c2798f7101be03d4098808f024504c6250883911062034334871d04a22b9c2ae412385d213cc3098f7101be03d4561871f02462464489880f1f9a245a091c4f30c262b0c38f8f7102461ec47278a21205a2492091d08101a60ba427986131ee2037c07a8ac30e3e34ec16782c300a6048c098814281eb13cc3098d3b158617e4029855922061d542e080f482871e4c513902d126904c634288a300a63f342b78a410f2e1fe44098091148a11141874123a102034c38f84f30c263dc450f895f124620240ed83c1031200ec4578d131446197c2ac875501eb142431f85a3226101fe0038053001624b441989ad105a26a403985b31146034c840803b0bc61a146bb815305c1001e00586d1010a1b5c7d589ab106626b441689a90d1e039c069803b0bc62a62002c007000a0ba403f80c10bee3d0c275861304ae148427f8501097240640e981e5047239a4126865d0e3e03d425088391132220c2c0866901a6442207ac111061a03d448c8913121e245c17f8eed133103d607a8137130a2444492829f0eb50306005892d106626b44d488f90a1a16cc069852d221101fe08882e90da201fc2fb8f4309d6184c12b852109fe140425c901903a6079411c82c71cd2185c32e871f0eae0302088c671029a273a060c30d022203d441c85810e3a03044a541119232245c17f8999126626d44db901b09b617942a98bd081eb034c07a8a071446262449a8ad5030e)) (q (ReplayFast.packedGroup 6 0x17f43378ed500160ba445180c1065e032c13386130ed23b7c7da84d10c46007446d897102621b2c04482830ade06545b9401d859a1da41bb906d03f2460431f801d003610a403f40cb91463e9436885fd0cde3b5441688f9134e13ec4ad84d70ade065411089090c6a02241418b7281833e9411f88a306ee034c2fe866f1daa002c06080cb04ce167c309876907560b340e98edf1f6a13fc28184b101ba050c3718149126a3b0c4ff83cf028a05c423e811116f50516035859f03a61b441bb80d30bfa03fc0a287be8293167c0e986d106ee034c2fe8f99030e2c5c1e6814585061ef45178b7902c2056c175801d0d320b6c55f41438ed23ed431186131dbe13442cf81d304ce19f416686d106ee034c2fe866f0ade06545468a450f821ef407080e710da2de4044813120da18fc55f842905b611dc1d682ea82631a640ad890481bb19f4069898912ea29044b980dd1256068423e81118e2a10ac34c40dd81a629044b986d10ade34e40c583cd0f7a29145bc80e101ce0bac46d82db03f2109a065cfa50da217f43378ed511f2269c27d895b032a0884035890905061efa060c23f0da20ddc069800b05d220b43ec882f0f26099c3b482cd00d615bc0ca867d0f7e2914520828301c2039c3fc87b30ffe10ac04b81f700ff3c5455f4073800a17f43378ed5000e1a6c00582e901360c2c039808f125a20b42d98341106614ac245807e811f014c2fe866f0c260b3c2798ac30cae3dc43a7863f01be05847f886b518a901fe01d80d30016269c4ad85b30ade134c0ed855d032e0f0462e87c11a261c7c398873d0ff6217c33189b113a6127446e88e10aca186c37385c50b8e1e8445586c710da35dc3068a0315b60232039c0530136034c005844306ee1b4416586d71f56087472889ab134e228c11f8e410d1e0cbc073856f02e22912003c66f0016200c6a68a8f0bf613e44968833135a23e44d384d1095e123406980330a4e15bc0ca85c303a6001c28683451cf200243e0871f19b637847e98a630b660d8452280e71355001e069800b09f2269c2fd854100b63b54466895b005a001c2d9801786823732003c92d06ee0eec63d82271362242413e863104ed0016003800522a6005c0398149114601fc082808f101e243c48689990bc614a44438b2f14b1023e8a981050292030408880d32102032c06e808e820b04dc4c28911028a221a06ec4ef0bc6034c3428a9901ca04140ec81310ac6050c009897312ea0a4c58d871f0e5603744c941438bc626040da8a188263178c3098131002624ac816875b0e3e1cac13e8287071e1962098c981029e2712082c0d30ad6057c31b40cb81a60524840808f0222052c09b8985122228e4494408f9c9e28043cb91090fb101fe03980cb144101ce00b8007000a454c088800b00e601fc44188330b02203433481310c2613cc29a8fcf0a9a01f44a589831eb60a4c69987c080ff01cc04d8017000e00148a981110016228c342807f135a244c407890f1332184c27985e30a5207647b88ad31266245c06a83c31f9e019c17f82931a660f745a08825108a1184395800080ff01cc04d800705d2005c1c2800522a60444005908100fe178c04781050f62244449682f50c260a4c2a682f8820b13c42ac85e301a61a1400582e91532054c07080e5020a184c7e7854d00fa08340a181d902e61d8433a86e70dde0fec1cd839f0d8e0e5434a832113c202440d6816682e728a436189d505261d6a0a1c9bb0afe276431b8091035a40b46d88416820b13c428685b304b226ac4f7891f0122068c03d8da11ee236c47f5861f0d2a007c6f882d4811f04448a9908100fe034c00582e90a9e023c30984f31ee2037c0919023020a1bd2091c56521a504164519023038a050a076ca0700f218da047c92d0a1a16cc89089a680ff002c4168a010f2e184c27981d91ee220043ad8f5b04aa06dc56a4073802e001c0888005001626a45108839143e24644e788090c2613cc45180d303b2237c7b889230eb62bcc1498a230746257a00bc007000a454c08886d100fe032c00b8899110621c42c0880d2072034c3dc81d90a6a217c43087c10fd63c740828b451de1005e03986d122a6044417488a30d0a005c407890d1332023c2f1852914b215643b6885f10c223cc3f586ab1f86197c33089771dee26d200bc0730c261b448a9811101a6420407685e302461564277876d1f9e005c32f866102e642bc2b18a0f132228a40dad003207105ce36880811dee283c4c889d5029f40e40c38ef4802f1a1436880d30bc62a6407281530d5623cc47a88ed10be340c5308b79207230a400b82f30ad6236c4b983ad174210ac55b412381da178c0698685114601cc368915302220ba42a78123029a053c50789ff13220654570414f8bc6198439a898909ae2a8a076d08101a61a14039861322a604441748a0103b21794076855909de1db47e7814f147642bc33a8ef70101053e330913d07a20f3c4008563105d03b6368854f02461e4c0a687351475032e003800522a604444c788391232273c40484d71146034c84081d911be127442c885f10c21f043f58e79020a084410a85170ba20274433407f8da2001c00291530222002c03f8839110621c44198581101a034c3dc861309e639bc0ec85e50a6a252c139871d0ab2070c3b68e2f1aba082c64085b91306) (ReplayFast.packedGroup 6 0x1974421871f001204dc49e829f21fd001600089af01a6002c1f7861305d217e4002866f011e200c2e18ed5131605a450b80dd0a56286c2708007026e005c4a04007832a1384295869b03fe002c1f782e9090e22f44ae8acf00d6217c65787c1113a0a645b180b9094a107400e8fb4800b002c00083ef135e034c174844f000a14b41a4810f142e001c25280731316064c61087c10f7a1f145bc8b2b00fe3a9a065c1db07820a64122407f964a002c1f785f91ed232646018a1b12ba158c76a892f0cbe2b32039c00105d2002c1f789af01a600142278349000e129450b85f90c2613cc1618c131ee21c7c06f80f51436153c2ae819702461ef4457894716f2250449e866103b62b32003c10f089e26bc3688fab1dd6262c50d854f0012053439a8a14800b002c00083ef04ae286c22780d3069200142528743032e001c4c5816900123a9a003c001094a002c1f785f90c263d0c28085c303a613ac27f84b900ce2c3c015802d004e016c12b82e9059e308c3018c131ee2318c0e3838100c61dbc38387050dfe0c9c0b782db023e066c497400584ae286c27586130da23eac76f898b02d21c7c0044001800a002c174866f000e123c0399153000226b44418913101e266430985f51146179c2e181e500fe243403284d70196243c443829f0fd621845ff8acf1eca245c2b189328197244c00589ad0bce01fc48684d703b217d43b483ab058e148429e8d8d14b2245c3118859221615bc43387c31236020c043891d03f609ba03fc613122613cc1098e7b00fa245c0b884b90aa20e0a000c005000e01cc8a9848f0016034c000810500fe20cc2c0880d11320d1406586690326321a065c4890bce0eac29e871d1aaa2b8203fd153020a019433782e900fe184c2fa85c303ca032c07e810d9c06158c06f40fd80fe228c11f811101fa281c4c48a270bce1baa07ec0fd05d207940e980d309a604ac0ca800901fe043438f87c10aca3dbc373885f07f20f8c1258d7113761b3431b8f991b3e0f2a095c56b1302179c060411181fa034c3ec87930f2e280426d8de10f823082065c2e900fe17d433786130b8607940e988a301a61da41d582c71c0e363429084ff0a0614f46f284d101960ca41a2832f2026281c2b5857f0cfa1a4c2b78195173e18fc07080e503f600bc04b89d8819701fc163876901a6032c0888a071312179c6b88b9b10be442c36587c1145e0d845288e78822304340b8818b032a3cf4495410d8ade034c07f88af0f821f1442f8b2b1ae2165450786d30db6344a065c7d90f26280451d8195001203fc39287c1100a2c940ad8e710f6501fe45180d3001620b447c850d0a56135c0ec83450bce35c45cd8ec910be218488589ab0b661f043f5890906c239e47e18215085205c40c3895b04fa11d41f6891e8003034c002800700e6454c337800b05d201fc07e8001094220cc2c0880d0cd2184c2fa85e70912170c06081e504261c72000c0fd22a619bc17480010c2617d427985c31ee207941098e7b00fa0b240b884b90cba154438f874f019503f61a283410c6d032e11f88a301a603fc3de87c515ea2cac06580fd115e165c2b88a3481fb281c51389350bce0f0c6b380111c69032e7278b090f25000645180d322a619bc00582e9125a20b42d9850d0a56179c19f81d90182269c29e84f11c06146406f89d31b422e747b883c504fa1c7c3a8861f042a34cc4d8895b0fd61f94412884514c22d340008011047903060cb8ae080ff026c069800b05d2110c3688fbf1f7a087411f89a7105a143445184d30bce07641a28d7115c22e6c430817102fe26ac3f589ef0422024407981e703d603f2039c005000e19bc00582e90bfa3b5403989ad1106244c40789770c26023c45184190b86243406e84d700d6245c291856f00fe243c0cc8299180632bc3d587b50b8a219c59580890606246c87789b680ff220c489866f0c2617f42e180dd122e15bc76a897704ce1da41668fb50c46007434c815b0e2a246c5488089050605c45b94073800a17f43378ed5000e002c0698073228e01fc0608873106620344c186691132055430983411b9a170c29880dd0e390306002800700e6451c03f80d30bfa19bc76a848f1146030430985c301ba08fc0658329021a0d0419787971302289c50c862d09ae15bc0ca806b20da26cc3458631173e038407281312302044400d871f02560a0c259413184fa086411b83d2822318b430985fd1b1a460431f801b04b604aa065c66f0bfa3b5406086130b86037411f81d301a61a6c0658111026e393c494891509c23732088c23f1146034c08884d702621644513413189ae184c069856f032a002454687c10f8a217c24e88b70b8a171c008886d072629143df808301120384073827d02563734398897114560d94836412b8bfa278c47e862d087607dc6cf836504e22a2c2c28235074a05ba088c82f0f263ab43cb40cb8fb2032c4c440dd8ece41842778e9a819725d44c083c10a56261406982e90ade134c2ae819715921f14689871f0e621cf459589931322198c2ca85650dce1bbc47186c711260fec09585568183034c005892d105a23e44ad85b30a56135c00b407f81a617f40ff866f00160ba422186d11f4a01fc10e8833101a0c1438e84d704ce1da4298806b1aaa3ed400e88bf0d320cbc0ad8d2d050628da03fcfa50da2))) (q (q (ReplayFast.packedGroup 6 0x1e442c88fd0c6a31b207ec4db091a15bc3cb87b31ed218d40448b6e81bb136c342848d0a4a15bc2c580570bf207dc15b8c1b025e319c0ef80dd04a201e442c862d1622278a06ec1b70f2e20bc3ff87f905320eba069c7d900f2260205ec56f0bf2113c4c78a1f1d46123426d8199017a2894065c63501120a345b840bd891a015c0fb82b7025e319c4f889d1010e1a3c206816280e7015c2fc861306ea1b4477582cd18e631ec72981cf204e079c014802d1912329447884d102e206cc0398a23143626243718a2f0f26228c03582830bc600dc2948cae80e702e42928073142e107450e89ed1316121c344841b0112058a039c52511461a1405e821b00e6178c01b83e720ed01ce3ff87b300e61fe205ec68511461f644bc897311b6178c31a80e908d502e6227898f13a228944f888a31d46086c34780738836058a00bc2e9000e17e4309800109e62b0c5af82cf05860d4c7338bdf0e3e319c24782e3021608cc75a863f07fe1d5438287070df636941d480171252289c37189350d9628bc4f5823b0502022c5c0401780e602e43d88915124a28c400b8a04817308ec05c84a5142e24bc20e89ed0786121c3c440b991463f343cb88010ffe1fe41e1878880e7287c4af8923144a284400bc19103b60a04037822d187d001e000800b125a0fbc246800711f2005c4d4866f1e82247c03480730a1a076403f89a709f220b426b85e701722b442d940b987de24b427c882d0bce135c2ac80351e82247c03485450cde0de40e0876b1b5e3bbc33e80a9197a0f740ba890913de146c6c78698815309f4144847d12121c5c214869880ff00d4034800b125a136c03f85b3110e2bec459407f831e24b426d803500d2123403f882d0bce148c1c18caf0aa60a544e98e0712b501fe1bc892d09b601647e981cf0ea627bc4d8808721f20dc2039c00b125a000400b89a91e82247c2a2866f000e23e41bd8057017617f43b28f210d7a04a44d38ed50b661c7c47883bf09b606441e18027005a00ac13e82d708b2329442381c9204a0bc42a9874713a5005e005892d000e23e41f78001002e14342f2803500e6269c29f807f0b66221c14f87eb0fda2ffc47b8f65123e036479f81230cbe274c39b8a7880ff002c4968073134e00d42f28685091a01fc4168529231e135c24e871f10be218447987eb161a283432f866112b636dc4e9407f838214fc0ec800b125a123402c84e91caa31143ac802b13622f7431887c3135501ce01a85e503b21a14005892d0a4a15bc77685b300e6247c54f8afd105a256c801825080e724b426d803500d2063c65e829512b62f5c38f873508ae274a00bc00b125a001c47c83ef091a000402b80090b66005c4d382e70a7e123c41685e3006e14a48c784d717661cdc57589d30f5e19d479f891f00d206347b280a3051a021c48489ef03ee04ba00bc00b125a00242d986850a4a3da40cc80790e86226c595882d11de21242a185ff0d52197c79f8ed5123e256c1e180bc8013015c496848d06ea073c55789ef043600244d382e71e5e20b448f85e3006e14a426b806902ea2da2004c92d121218d44f7857d04361a14246852509b6060c435814110f209f407490271355001e00582e907de24b4246800100a2001c6a6848f105a0024286814703b2179c01e89a709a62b3c43087eb0d8a08444d581eb1c7a2422004c00b125a00047a0891f1a9a20b41bd8b5f017617f40858f2122fa16cc4d389090e3e256c1e185230ade064426982810cb5001e00583ef125a123400089a90d0a002428681d90bca001c2d98017091e20b401e852900f2269c76b871f1c2a340425f89090f8638f44d540178016000417489a90012001c2d983ef0a1a179434280510a8613b402f8021004e00b401585b91e7e247c1e180171626269c2ac81bf1dae35942a48c2302361c7c03e837f05aa04b421e87051b621d2c380827b13de0c9c1158b1505b605da00bc27d0526031403e895a800f0fbc496850d0bca1a142468e971f361a4431e8909134e07f40f586350a4a22c466883910e3e1cd43f1865f13a633646db800680130fbc342892d091a2d7c1a985b3091e20b408585e30a52242431a8079134e14fc0df8ed719aa1c7c4d581ef1161001e13e895b04fe24240498ae2800b01ac06540018002116c000800b05d20fbc30989af01a6001409f8561068a001c33788030bea285c2e181e5002e262c004813702b21f043e28b2510be2cac039810d128901ce0c9829f0a561384459882b002224f424b85670a26166c38f873d0c42251a004c00b07de034c1a28017131614ac24384d70012129414f80a8801317d41d58e070a7a285450d8195001239e439287c113822c940ad8e711439005e29585f50c2613cc73d807d0592084c0b884b90cba286c73c85510e3e1d3c3e288af1f3e2522003c001135e00142b0834503b204fc069844f000e285c46f8017131601cc09b8c3902b101ce296848702a6296443087eb096a084414482ec802f3a9c00583ef09e6184c7b8834503b2034c243815310fe16d44978891103a2bcc50d85591f9e019c03e895d079a005c32f8661142a15543b0813d04fa0a4c32c84a5039638ba00bc52d227a147469b40078a5a15841a280d300160fbc30982e9003217dc7a184eb04ae262c27f85010972286c2e1819503ca39e4734824d18c2) (ReplayFast.packedGroup 6 0x262426b8ade820b184c33785f5020a170a04ec5e715423d042fa866f03b2148c2b784d3159e216442f8861113a1fac362821504221744433810f110e027431680ad06ce1c7c790410f930224ac46d819106ce41b418189928203393c3cb87d91002221c14f8fb681a70434000800708ca005c06e81d9021e04040698ea7094a285c4c5829f0086121c2f7852919ea2962069c00108ca184c34285e50cfe034c0888529023e1ec43c589851252221c14f888f0a7e13bc7e787eb1742019c3e8865f0cc23cfc2aa8925031a201a08fc5290002119406985e50d0a228c0ec8613023e048c26b918f14b21c7c42f8861221623cc3f58b0d110e08543308a2711fa09f436185590a7e13bc2d386590abe18e454941238c2600044c489810ab214fc2778fcf0ac624ac06a83c3227a197c33089910ec2157c37386ef0b4e06a412785890e1e196208fc5290bca1a140ec811f14b2426467a411f8a52184c4c48975130214fc2778fcf052602041be8ba08223184c72787930f2e1f6429f84ef1f9e221c14f80670fd61fb45ff88f71eca02842c7880102e239fa069c2a901a61ec451c898481a70aa42f288a303b215bc0698eed04a2134c7e6885910c2442c39487eb11fa26cc3628215042218e4316827d03ce174421e8ce710cd04062278a21020220244c78a1f1146179c26b8887053e1fac4308bff159e35c432684151446148400a85631e7e257c32f88fe821f0434000800708ca005c06e86d11aea043c088887f0b6a285c4c58a1b166e1dfc02184870bde14a452c885f15d6218447987af0fd61fd46a88a1512ba19d43b18db6822335d436881d90d0a179433f811113121e4c8c788c50a521c7c42f886111e61fac35582150cbe19848d58db713fd04462f2868511461b440ec85250ade044412884d31f9a216442f88610e3e1cd439488f30fd61aac36282150422197c13e81e70ba207ac4338083023e36dc51e89fb139a18e4336411f823e25e4506896e823f2b8c31c838f141a28aa088c6d10ade14943ec84db022220bc57e8801031e2f5c38f873508ae28ea088c6d109b614940ec829500d63f0c65e87ed031e23dc40087f5215e28ea087c00105d2001c6ba86d1021a119400b80dd03b2113c0808809131e288c45185e709ae3a8c2b78bb310b2218488587eb144a298c3628a0d04222d0c4e8895f03ce1744070835f09ea4024433869505ca020c1188790821b000400382e9002e0434076c6130cde17d40768ea4821b0ba4003861309e63dc40008465002e03740ec848f021a043c08884a5142e24bc1e185ef007a14a406a83a1143623a476b8755142a270433086812279044630984f31ee2076400084650d0a179408887b11c9e24941e1852901aa44f40958661125227d458986dd05263bfa088c5e50d0a000423288a300a20764088811f007a14a4091812b144e28bc14383dc8257179427980510ab214fc0df8ed70eaa16a438f85890d5a326c479827d1a65048e2f284f300a238f489881bf034a1b2c4f580e90991047e2f286851146184c2798f7100a2026c0ec800b0f26059440088e9037e3b5c3aa823901aa28ec898880504121ecc3188b7903d622a2088c5e50d0a228c30984f31ee214942b78111007a047c128808310b2329c5a181e718d104462f286850f2e20041e191351625043e27980510c26113c5108809143e087c45185e7021e288c0df8ed70eaa39ec89889c312be2894345829307b9043e2f38f711246287c5108191015a0e0c38f87311f2e15444e186750dce1bbc5db86dc821b13cc06e8e97037a1b447cd869119022aac04180910476043c086887f142e286c20e89ed02ba121c2f78529159e1a2452d410d8476076445185e5022200f408f8a2f021a1b2a08fc03d0bca1a14292825109a6216465385d110cd04463d9882f0ffe1fe431a827f02a1043e0ec844f1012087c51289d11146179c086c6350f85037617486130ac2228c50080dd139e19bc2fa8f411542170c4dd863703ca0f0c076856b031a032c503810589de368c1268fce8197244426b85230ade041406589f6820b24442b782b10fe6168434586310e622bc489f8c3708021024041857f13fa07ec32140ed80a22d9206ec9111402228c30986850bc614a406e856b0cfe135c8c7849d0e3e217c57588f30f5e1aac32f8661141e159437386ef014618dc076872b0a7e13bc7e78c1f0b4e1684040870f049e02ca051c6130aca1bbc37389111aea42bc6db83db140e26ec11a86cd031e01a4051808301121e444fb40dd8a52178c34289110c26026c2798f711376035406e80ed11d20f840ed81f281bb13cc2f18685122203dc74b86df1f362aac4fb857f140e020c31a81ef09a615bc6184017800e184c00085f900ae005c33785451e82322c1bd88cb1176098c0408f2101e2194482b8c50802f001c2fc800108ca123c00b807301ba03f450d89890f2624a45118529006e178c3428a2700ae12348c784d71766408c42c8aeb0cea44543d786e3053201ac60180a50302133404489eb19a228bc0f3812e81fb015c2fc86131e6213bc7e78f330101037606e8137130a3a9c7278a210e8646ec70a40dd80ae17e405e852501ba21fc2528a1713162cdc7b48199090e00dc44e8b2510be300c24b895d0022077c0518c1b02f903762b7848d01a6136c06e80fd04a2)) (q (ReplayFast.packedGroup 6 0x3bac4fc876d0ab200ec519899b091a3574737807d05a2082c71781c30b7224e431181cb1a16033c5d2871913be26740488c9b03a210ac00f863f08f6059c138839d07f9018e000800f0032202c0058995133628cc37e854f1f9a053439a89a48033002c0078001132a266c4cf852d146601fc341806313f200642f2801312f5018e000800f0016095c37e8995133e01fc34187430c263d0c27f84eb0972019c28085f7133628cc76a89a1010a25ec1678c851ee2018c0e34085832e0a645594063801e00042fb8f430a023b544d084eb161e00ac016802700b6095c37e8995133e01fc34187431466266c2b786130a5a2b141678f7118c624e41c0864f00c6269203fc00f00023d0c280901904ae1bf42fb84eb0c26266c2968685146601fc4fc801903ca17944bd82c718ee2f3a03fc00f000228cc4cd82570dfa15bc2fb84eb0c26123476f805b191231ec7d5871f06ba25ec4ce819509b601d60738c3a8017003c00089951336267c2968a33130e177400589f9007201d43418fcb1e02004c37e880b040e25ea03ac00f0002267c4c3800b13f226544cd8a3300ea202c30389030e3e1ccc0ee89a480eb003c000899f001627e401c8995133614b451980750dfa081c29d897b03c61374151893907922cfa03ac00f0002002c4fc8039132a17745198627133614b4342848d0e7e13642b7850505f622c45e28bd7040225ec07c86668017003c0008995133614b43428a33091a002c3418b7f0e823c0447a880b05ce1bf426c825d1c65002e0078001132a17744cd852d0d0a28cc005880b091e1354563803b0b1a385442c885f0dfa1c7c39987270f8226944e586750c363a2449c80cf174a2a641b689df01c2006c0e8400b8bba003c000899b0a5a1a14519848d00b60b9c37e873f0ade141459a827d01ce409c4ce400785a202440d5805509ee0322002c3c105022d52000c001000a3d0400384a100ea16042a2800b05d220cc4a58465075603b44068669113206346434075800a001c000800b106600de337837b0a8a01d41314005800e00040058839000a0d0c1a38581106600dc3344005800e001441c400981fa34ec0858c251585001600384a10002002c22d88330c2611944068489194200142c081d9007a00243348ad30e3a14fc2778fcf00fe226426b8887190e1fac3f2817110c22de42af849913ae00543308c4880ff002c003883309de000429f801711d201f44a589d71306035433088fe8013001c2508001001620cc232880d007a0764650845b1aea1c74128852f10be218447987eb0fea1b1410a89d7117e19d43b186911b6e469a002c0010016001c4198465091e184c002871d0ab213bc07e8e5f1a76042c6124005800e1284000800b106600dc33480570bf211944068ca108b6122443988c704a214bc3a1885b10be00245a688f30cbe19845dc8ed50c1a22fc4c1836300fe001444c403780ae17e42508465101a328422d84891dd608a45af8375039e31ec38e81df113227a451b91bb0a5e260c01b818305061b62011c05109e60c440118aaa8103103c578407b8ece3b5a00bc05101b206c403d8ce88013134c7098bf2800f0004174800908ca001c19480170cde17d42a28f4115423c0c79086bd0e3e1d3c34c807501da02042b0833f0949020630982e90bea19bc2e181e50cfe020419f8101026e289c4c089c5031e02b2040c8a3140218dc2b589bb140e06341e180ca80eb03c42fa8f211e82151430980571b2a232c6338c510102194482b40178012001c0008017089e0d0c1a38331094a158420e802980ae0b34813401780020024232848f000e228c0148b05002e030c03a80f1010a0ca42fc805702c203f46338dff194a09f404c819d013a0d0c2f18137144e26044e284d3006e219204eca21017a288a014c00105d2002423288a3000e021419486d11aea00a404e832d068e20244c789d11446237c26b80f1159e442c512809f8576324c0fd84290d2a40243ab863905ca11dc1cb8e5c813b19fc6ba86d10ad628044e78a0709ae178c294868504a2217c57588f30f5e375450786750ec6028a014cd750da2021419485f900ae36540b082cd18e6073c63380290242329410d8171013a0cc43ff86cb12e200dc2f1852900d641da04ec0b9144502160288a9b010a0ca403a80c300ff07e4631407580ea0cac1a189d080eb42dc50f401790120d0c3cb4009800e0ca4000800b07de005c47c8009135219bc2a28f4100ea16cc19f832b0a1a26ac2fe80bb1d3a07e40788c6719aa3b5434981c905ae025c1784075801624b4000800707de005c47c800913523d0448f85450cde123419487650a1a0cb403f89ab134e03c403884f90ab220c40e0876b022e26c4416851b0bb636bc33e863109ae242405481eb1fc100260058343068e16cc004850c802f002c0038001002e35342a2848f00ea16cc19f832b0a1a26ac2fe80f118ce29240578cd480eb001c005801700021d94348850d065a26aa00bc00b135202141a185b2800f0434000800705d2119400b80dd03b2184c069869b0cde17d47a08aa10b860794082809d14363a9c43f887b094a285c4c5892f0a462374021829f013e01d4412873d014d027617486130cde17d42e181e5020a2a847a088a30cfe04042f3809d0f622614494892503320a7c291911a813b179c5508f41013a) (ReplayFast.packedGroup 6 0x17745198627001a266c342800b065212345af805712f6073c55784dd13be086c516857d052211b443581410d4621e40b880e119490036007800113362654342800b065228cc246899f0a5a0d3c19e83510d0626744fc81f90dae25ec0ab8033130e177426e800d0dfa0b9c405801113be03cc36a811320121a5413e82e50b063e240b58938802315f4697400d8002003c005833d133a0d3c341835113f21b5c4bd8329133628cc39f819506122efc4058a2d00b617fc63d400b801e0004519800b0cde00347a08939002217d423280370c262a8440589f901da170c341803d0bce25ec0e9818d09ae01a45f140118002003c005800d1e8224e42a2866f133628cc4c38627002225ec26e80150d060a940c6801f13f2178401a8f5d0f0a2674038c64b19fa1c7c47389ca803f00040078987002225ec005800d1e8224e400a8683031a0a9451984dd0c4e1514337899b091a17f41bd80571daa02ec7908e9d13421bf4094871f078e15bc46683bf08b22dc4013802d00560b5c4238087113e277c1ea82f10e8e269200ac001001e002c0068f411272261c008897b00d215143378a33133612343b2837913f20a8c01a8f5d0e3626744ef80f100e2069c0e7842b0c76272c208801f155a059c34582e5074a41e413d8a2c80230034005800f0002266c5198d4d00a2202c0088683002a27e40a382a1003315e437e40158002003c008868300163534247880b001a19bc4cd8a330bfa3b5405d810b13421bf436485788023003c0008a330016353440584d5001a266c3b28f9b1e6e1a4405b82ad0dfa09f44ce85231a8900360078001001619bc4cd8a33133e00344c385f51006202c29580110d0600644bd84d7002a26840828ed50dfa27e414f91be802b064c01d806b1b9a0a6400a8afe8033000400780110d06002c00689871006202c309866f0bea170c4cf8a3313361234279808f1ee227e40f289390bce084c06780c10df9004600780011336267c005800d130e200c405852b0c2619bc2fa85c314660eac7de853d12f61bf40ca88af002227e40f281391c0e26744d28361002741b439289ca80230004007800d130e002c7de897b133e0eac29e86fd032a28cc4cd856f0ed2200c405803b0a5619bc24682671f6a19f400e8d6d133900360078001133e002c4cd8a3300261a0c00c897b09ba00cc0c98073001a004427e80ff0dfa1f0427c885f1c8e202a039c2a50326003c000800b0cde266c51985690f7e1bf40668e028033000400780130d0628cc313899f001619bc4cd848d1a9a202c2ef84d50a5600ec5d38bb30dfa2bac29e8e030616234c06f89f921b61c7c5ce4013801e00044cf800b1466266c246801313f2178401c801912f613741518f5d133a0d84031880b091e01942958bb30fce2164430910b09961fac5168cd903f6175428a40638bc2003c0008a330c4e19bc4cd84f91fa61bf438f8527233500660078001002627e401c85e1001628cc4cd848d1a9a3efc405823f0dfa1354567856f0272216442f899d149e1f041b0808310ee34e44ef8939035610ac0798dd102ce161409286931c55004e00780011466189c005899b091a035c7d289a10dfa1364293856f0026202c2ef803b159e216442f8a4f0f82020c43b89df003225ec0ca806b21bd00660298a8480270004007800b1f4a1bf406b89a106ee19bc4cd8d4d077e3f4c4bd809504fa1c7c03582f68017003c0008a33133612344ca86850016004c23286131016123c2f1852900321a0c03c86fd0ab214fc2778fcf00ce00244fc803d025625ec26b829f231e32bc38f8b1c801313bc30980088033003c00089950016004c232880b0bc6266c5198d750dfa09447e688610e3e1cd43f589a50cea36dc4d0801913f200f450681d712f608545a2827f0c290066009800b001e00044cd8b5f00e5004e005800f000226544cd8a33130e189c2ee80130d061d04780880b0a86006437e82e71f1a27e42dc8f3f1272018c17e897a80c7000400780190dfa261c4cd89951466004c3418f01101613a400585431f1a16dc7e780670b723cfc49c874105ce27e408c8a73133a3114015802d004e156402c8ed700fa06fc2a480c913420b540eb83c7025a173c3a5860b13490066000800f130e266c4ca8a3300261a0c780880b0bba002c282811906a60e1a009c00f0002261c00589951466266c246801310161354294858d1c2a452437e871f0e4e21642ac853f1f3607042d589cb12f615b46c78a4f010e277a009c00f000226544c385dd0016266c3428a33091a150c54f801313f2006437e85591f360704274897b062639542d48c45054641e43ac8027005a00ac7ae8a2d025a267200cc00f000226542ee8a330c4e002c4cd8685091a1cfc2928505116207b41db4013801601640078001132a17744cd8685146612341738375016a1bf2005c00f000226544cd8a33133e14b400586130032202c2f180630d0601e437e84ef1f9e02144fc801312f601f47b889a112720a4c73e40858002003c4cd8a3300f21bf42778685091a00ec2968d7713be178c309807f12f63c94763918e80ff014c1294063801e00044ca80191016178c005899f13361a14519848d00c63bac277876d13f201fc4bd84d714da2a8c8c788612216197c3f58a2d141a42cc4d089cb1b6e1c844d2407f801e000430984ef1f9e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c20a0c52b0a4603546ba80b6827f15ec315886a8247048c1598270827b1cac3194099a1da026203fc07f013104e61788098800f001c04c413194be0262097cdb1013104ae22280988253074404c41259b1e0262091c42f013104860d7809881e703cc04c411f82de0262077c0ef0131025e04b8098823306ac04c409181220262089cb89013104462198098804b15640288ed7004a13c403e8a88818b13cc164861900fa39ec7b880c50122071a087cc9b01310436279807d18a5042e1a7819717ad041665d8098820306b404c40fd8a522ae207dc1a9013103e62c18098801f19cc00740ed867e2af2074c1a701310006000896c81bb00044a940d580022532069c00112ad033e0008954819700044a740c9800225aa061c0010779030600088c8817b00043eb40b98002259a05bc00112c502d60008958816300044b440af80021952056c0010ef502a60008778814f00043ba40a380021dca001c0010005027e0008776813b0004241404d80020132024c001009101de000807680970004025409980022542019c54500650256000800310ae000442f852309be2584243903680170ddc005408f8002041c2958a64810b08ac13d40798a5213547af86ac80e719cc13440718e562cf2037c00114c901ae1a385eb054614a40218e1f19ca3afc0ea903a80d3123c004406380020ca401e89690cde418201ec00106520d0c19b834f12b20ef46a1894c80770114757403986ea015c728403784ea09c421e863a806b000433e86850d1e25a41de85410cde0d9435e403386f61732014c52d069e2dfa012c4f1037e16a2011c3611e0d007e0008964803b13bc3b385b08033152c74e401580022582009c4d914cd003e1ad86b88003003c000400d8ce617d42a28e4a80170b2c0298226800300044c6800f000228cc4cd800b0652003433780131e8224e400a85f508ca00dc55090611e42202c4fc86830dfa1c7c01e819101590056000800f001a004c7a089390a8a19bc0058a33130e189c00a8683003a27e42f083330542267400c897b09ba00d47b287b5178601c200cc00f0002261c00a8683003a27e41508013001a266c5198d4d00a2202c0a38018803b00040078987002a1a0c00680131e8224e42a2866f00160ca44cd8a330bfa015c05d8ed51d3a3c8437e89a109b215bc0c8829b00de0f1c2bc880b1a9a23341df8027005a00ac16b8a13194a074c0e482f10dfe1c0c3a3827b134a08ac07d4015801e00045198627001a004c7a0893900160ca44cd848d0eca27e42f0801512f61374034803505461c6c00f89df101603bc0d385d708221bf408b81d10cfa1a647f0830704061e9a00ac00f00020034009876513f217845198627133612346a68f9b1d2e1a4440586fd145a267442581eb0d1e3e82009c00f00020034337800b0652266c519899f002a261c401906110161bf426980130d060d2c19a819713f22674047840320da25ec4d089cb053201ac39884b28027003c000899f001a00544c38803101600ec337800b0652418437e85f50c26170c4cd8a331f7a25ec0ca801d13f2079419c80ad1c0e267400989a4803b003c000800d0cde002c1948015130e404c33e8fbd12f61da451988031016418437e84d3133615bc4cf823f0bea12347da8623003a267434c80e702b6147c516808910d900560078001133e0034337800b133628cc00a8683069627e42fe8ed51342008c4bd8033032601ac60185690f5e1bf457584f9101614ac56340238002003c4cf80150d06002c1a589f9001a19bc2fe8ed513420a6c4cd8a331a9a0c2c00c880a802b003c000800d0cde002c1948a331336123400a89f90bc20ce401c899d004625ec03182a310160b04157852b0e3e18247c489391d82269405887230dfa272c29e86931ddd008e000800f001600544fc8339133a00e42f0800d0cde0ca44cd8a331a9a3efc405823f0dfa1354563856f10b2218452787eb0106008c16082af0e3e1ce43968609134a272c2b28e070dde1a4c21689a107b6075c1728d53041d008e2f0800f000228cc313800b0652266c246827d05160a5c1028a2d134233440fd84290cfa09c46e0831e802b003c0008a330c4e0034337800b0652266c06b8fa513421bf426c8527002a25ec04a806b053a065405084b30f5e1c7c5758fd3158e202a00ac00f000228cc4cd800d1f4a1bf42b78527091a353436b880b133a2b1c34780e7154900360058329001e00044cd8a33132a003400a898708ca202c24780230d060d344fc805700121bf43a181e08047003c000899b132a003400a898708ca202c29485e30d0a002c1948a33091a008c6ba897b0dfa135c2b7825110b22d0c070802513f20cec885899d013e28b2012c00f000228cc4cd848d132a003400a898708ca202c2948d750dfa15bc342825110b22d0c005832900ae00a40e7899d01d2277a00ac00d001e00044ca800b0652266c51986270bba0054341834d0e820cdc4fc899d00ae07e4728827d2332202c17383530dfa25ec26c8525178e2a1a00ac00d001e00044ca800b065228cc4cd848d002a27e419d899d01e21a444bd84dd054600d400f880b0a5200948a48bab1206079c10188610dfa1c7c399900902da15644d282e50c1219d41ed86ee803f002c194800f0002266c5198059153e073c49c86a713bd00560078001132a) (ReplayFast.packedGroup 6 0x1e5404f88c70fe202f402a8d4d08ca3d0c74380b101aa148427f8501005a17940c5810d0972406406e804b019e019c0e98fab158a17c463180af0e3e02d419483c701a2344c07f86610f821ef4630860d0ff62bd44218243000a04d4229838b045d011e00a806f006602dc2b785270032030427986131ee2032c0c4801f091a000c42b809d014e1f7c07b8443001e02f402a8d4d018a02c406786850e860f1c6b18bd7166a23cc47784bf01ce1764421845905260a040f8400f80de15bc29380190182134c24a885f113a166c38f800f1586011406e40338032030427986131ee201bc00f8015091a000c42b809d01ee095c05e852b0066217c01a849b008a03742fc85f101be03d201ac5e30bce02c45dd80dc8067095c05e8019018213cc3098f710196062400f806f0f8223cc01a80e5006601fc2f380dc806b01bc29581070206011406680f501b900ce0378257017a14ac00c80c101c2039c07280c302020244805812f016201c40004019802a01bc01a80bd0a56010405580b901ae007c2ef848b093a2bac469885f0f82003405b8019016219bc152819319fa00047018033008d00d603780ab0172035c00c80b10cde007c15281930bf6150401a80210bc2037400a8f8d095e3b5405b8d91019e1d140cf80b507822cac1a08f7281af137400a403580de007c05580b9054a029c3ef81930bf6150406b80dd006a233424280151f1a02dc293804f0e8a333c55a80e703e1035e00a803f0a8217ec037801f015602e47e58f8d016d02ae04f80e3017a055406b80aa81c7027c2fb8803016200642688b37004214ec05b40ab80de007c04f879d032614ac0208155001a122c00c80b7093a02c442f8aeb10c219bc3e087af0fd6418419481070212039c061836506b6037405a829f1f86034403b80aa81af01bc00c80b1100602f400680b7008214ac0018857003e19bc2e485e720c2037419483650186039c68287c110be027424b40198032005204cc00d016d006603780990172006400f4099869e01bc296801f0d0a026406b827d053e0a6414680dd019e034c2fc81df1daa07dc111865f1d6602f206bc09900de007c24686850c26190404f88c701ae176c2f285e301ba02f47c882e709d63d0c05a80b709fe14047b48b4b09723b542e1889d0cc2019c06781d30ff618345ec40d780de007c3428613069e14b40c98d63016e095c27780bd1f9e010484b409980de007c24688f311ea217c44f8a6d1ed202f412b80b680330a9431380290bba1d0464b400f803e1cf439887450e8602c406480c10172000400586110bea0374007827d050e367c069400f8a4635c443087eb0bce1d0c0588745017217d439880010e7a1c7c00c80d5032e003a00cc66f0a8a3c844738329107a030a006c0990e3e1d0c3a287310e7a02c403780b900020324291801901aa00344a1866b0a8a02d406e88e7067e010c14f80c3003e179c6b881ed20fd026603781990032035400a8095803e1244244814b00de123c2b7859b0006227442b885f013a125c24a8031008617142f185df01ba21b405880b90106021c2a2837b0cde04ac13140198332010400c80b1012a007a00cc0410332026438f87450e621cf405c80010bea007c007c0150916032433580190a4615bc04f80031122215c04e8b8b092e217c3e0889d020e1654073855701860344349800f0169026600f85230082026445b800310ae027204cc66f0332217c57587c1113a234c41b8bd300020ca41a583350682037406180b50bfa3f1c05c82a521fa3b6204ac48b0e860d3c2f180fc81031d1404a8a7e80bb007c037848b0006215c04f85e703fe0204534805d0fd6055443080c101ae14ac06a80510131035e04e849a8103007c0f5806f0916179c0ff80310086011406080d501320204058813d0002035c05c87551dad035e342905916fd020601881ff0101026603785290162020679c814680bb007c037800310ae179c53487eb10c202746cb403386960d3c19a80dd0162030c2fe853d0d7d0066194833520ce030a005c15f0172002c057803300321d1404f815d0a46166c2b780148033057c05c809b113a217c0ac400b82be02e402985230bfa0b2c1bb800b003e00648c08c7b03ce1d9424585df0132030c06980d501c615cc34786291ac100ce0cb803300ba035200cc001003e19bc2fe80531a9a01bc8c080bd01861a6404080b71f4a14f400c80af0d7a0354397840f065214ac07388350af60052040c01f1a9a02f42ef806f09161a2c04f80530c4a17f4396815d0a46020405783770016035c55781e7019e423c0694081806602020afc06f1a9a02f4291809f02ba014c2fe82cf003e460424580c311960354073815f00021a643ea8267112e02bc019883682bf1d3c5604033832e064406a80330195056600a80c11a9a02f40a584d300de121c0018857003e02742ef849482af1d0456c415191b2054405880150c5e13642fd8541003e01bc6a680210cde15bc06084af095a0a440448509149e225c0a9864b033e178406a876501b9054e337871f0e7231d436080c906f23a2406f41518e7e23d446c801509b2007c2ee8eb900de004c14285250d0a037406786a50bfe06ea0a7cc2f0161053616580531845052e291806e82931cf426981910aa6366403741458322166a0a1c52b0a4614a406a80b700f6)) (q (ReplayFast.packedGroup 6 0xeac40180d51b1a19f429080bd0082188c45b88591686219c07080e501ce020c04480c301a607e43498429157e048c2c28131072e11da019c009016e001c06e806f013e2cdc368856f000616d42468613059a14943428033017a1194275805b01aa37bc81381950e3e01d406140338006001c06e85b500de1a1400480b70a4a215c04f8b37013a1b442b7848d0c26045405a82cd0bf2178c5b0885910be2d0c47980e11baa03243b190af0cea15946c686ef0dce188c0e583db10ce1b340938083010e044408f40098012001e01980b7000e1904002403380de190400280c1006602c4401801c8087006406a402380de02f424585ed0086138c1518023016214a46388d571ae202bc39f873315d6027c00180b70192234c46388570c8e182459880b5013a01aa011c06f017a122c2f6804309c6008c24e852b00960352011c01500de123c05e85ed0546138c57588d30c961c7c32388610fd61ebc42f889d10b219bc2458043013607fc04f800300962244463885701aa019404e801914ee02bc0618361008e02dc29e80230d76000433e813f0022334404180f31a51011e2f684e30ade1ce402385571b8d012e2f68043002a01bc24385450546035c320800310ae027c4638627007e02743378f4119ca2bbc065885910be2bac44e87af11a6191c02380b70ab2012c0b8818d02ea33fc05780ef0ada03e408b88670d32022428d80d28097005404f88c700de035c2f680430006215c04e8aef10be227457587af008e02dc24382a316024374043860f01f61c8c67f80f90001011e2b7818f07aa4374307403f807602c47a080cb007e02bc0c6829f0e3e005406b86270bc2192c5f38845008e02dc2ac80730eba02d407680c8808f1c7c2f0803f015e0a7c06b80150c4e192c469882311b2227c01d80b11e82032c0c6866f091a000c472856f001a33141ea84cf017a15440648663010e016474585fb0c3603bc18c80cd0b8602d40e9833f1a4900fe38f803b01623d04065809f002a1dac550875f016e02e40648b370ade063c15186270bc2334c1ea403b802a123404d869b00661a142f280b7000e02e406b82a30c4e00ec38f8cb503da07ac06180d3007e02bc3ac8695192500fe00a809b000e02e431382a301ae14fc2ac85e5069a338432f82691e7e02d406583c3031a2fba01dc09b006602dc00380b90546035c29f85590bca1a140018857013a0054246803b015e0d343a08ce11d7201e432f8be7017a09a479f88451caa02d40658d0f01f500ee00a809b006602dc00380b90c4e035c0018857013a123404f88c703820dac72a80b500d602f201ac09b006602dc00380b90546035c0018857013e231c00a80f7003200fc1a8852d015e007c04e848d0c4e235438f87330192186c33a82411d1202d406f806b16ce02f2019c01f006600640578351007e0654292809f166e005434285e5179e1c7c39f87350172032433a8e0f215e36dc05a80cb019e034414a90ea8067027c59b88c7006600d438f87430e7e1cd405780b90192183433a8e0f215e36dc05a80cb019e075414a8862806b035400f85e50d0a0054246809f166e00cc292856f014e1ee401a80b908ca02f452c809510b2217c0c18b4311e62ce407540358546293c4678eb88067007c06a8015010e03bc26385250ade029c3dc86850bca00cc06180eb1686225c42c8f6914b202bc05e80e906be016465240338bca005426684c7067607b445288b110c21cfc52c80b908ca02f200ec0c100de001c05b801f017a027c59b8043002a052c6b88aeb0f5e216400680af0bce123c24681ff0bea2a8406a806514d6034c0ad80010faa1a2c31883b501c2174a003c0c100de000c42b809f000e02bc00c80d50a7e119405e8155001e0374021829f0ab213bc00a8613003e02747e785e700ce365c57587af014205c400e85b101621c7c294834d1779003e2328068800f13bc03780151aea095c05e8141000e002677580dc800f030412b80bd01aa07fc032800706520d141a880b51ffe02c2003c06f090e027c0aa8491007e007c24785e71ae2216443087eb1552034c8598a530002188c345857b19a200445a181e7012e31a2002c00310ae005405c84f3000a02dc12b80bd0c26007c037809d091600d42ac8143000e02bc7df8eeb1aba1db41688d750386389410580b101ba16e468580d50ada072c342803b06a2032442c885f168623cc07286ad012204a43908000800f001c06a80330696018c06e400789e6184c7e7807d019e095c24780bd00a206fc004807b2262037405880d305260d3402e4005802a02e400f806f091a001400780bd1a9a119405880d50d0a001c057834f008d001e7a1852100de005400382d11f56039469580dd018e1c7c1a88d18801f184c2798f710196007c00a806f091a15bc0018857013a050c269849510b2217c44e804b01ba003c05782d11c1202c4038818b02f203540488aaa80e301bc34283f70b36000438f90b30166034c3118492801f007c00a806f091a050c0018857013a134c24a885f113a184c2798f71019615bc22181910606052400785950b36000406480d50aa21c7c3a18675021a1b9c37780b10d8e10941fd404b802a01bc2b784f31f562b14057871f02890016037801f000a178c2f380b100160372002c5db0172184c2798f71019601bc00f809b0146) (ReplayFast.packedGroup 6 0x44a004c005018202b400480b1110a178c2ee80bd0172001c05784650085002605688850bb6037400280ad0b92171400480b9008e02f402d800b015e1d941bb80d518f600cc069400b800a0304037866f017a037454784af0b86074c2f880b501723b54067829d002a15047c680b70ade016c253802b005a009c06b80a30f2a00640cc83c101aa01345b9837b1d3a3d0404380891fa6032c069806d02722d443a3860b0191002634d80dd000a030400188c1013e190400385f3015e05540068019016e180406a4005802a001400580d5001202f42768d4d0a8602c400980af037a3a5c6408f631b56034c06780dd0bb60a1402f8f9b00de007c24280b70d0a07ac39f8cce8027002405e8d4d0162002c06a854309da026c0518795009201440028641002a017c00b806f003e00842428027005a00ac06585dd0d0a17fc06e834d05420f7418a903f01a6030c05b8c11154e35942ac81bf1dae033c05a80670a9204b41e38b410e0a10f40424009801603540288005002a02b4023806f004a02c400480b70ade00a400980af010205c40c280ef194a0ca42828884802700940588005001202dc39f806f0a5202b4023800b01aa005474b869116be034c06180dd00262fe459c402980160354002827d005202bc74b8b5f01a60a2c06e402980de005400480b70ade02b4002804700160354028808102e206140488c22801300a400580d50a7e15640df84f10b5215b40378025016214a400a800509aa124404d8d3f01ba007c34280088053002c06a8ed70e3e3e6c05781bf0ab213c429f8025016201bc0568005008e12440288641002a000c42b80b5068600a40618cd501e203743038b870a0e00bc30484b900fa3a92017c529090e13545a988d910c2027424a4029890e1a2404e8078804b02b40028047002a135400580d500a2151401480b709e23e6c0df8f391dae00946d98ffd015e335c05a871f0ea2033c06580c901860f0c000829b0c16103c1958d4a8053002c06a854500de02b4002804700a20054017856f015e02040c8818501960364082400b815a001401480bd008e002c0578059016e00bc05885330e7e005402580d30c5e136404d806f110a15bc24386851782002402e4029801602bc02c80b7000a00bc058873f0096034c00a80ad00aa13b401b84a90946176c2ff806f110a121406e868503d60a2c667400b800a02b400585db008e02f427680370041002e0378005009e02dc278800b017a01546a68037095202c400f85ff0b6e1d041a7852d16fe03747b88fcf11de0a84065807d1086062482e80ce8017013c05b806f000a005405684d5008a002c058805301a6055c46988ef0051014e02780b7008a002c058800501ba014c00a806f090e13c405682b522b2043c06780e5053632544424045802a001426a806f0a5602b40228061016231c4442404f80de001400a804b009e034a005c06f01ba002c05b85590a7a06e429580f7000a17f400a806f090e13540018857003e19bc313809d1daa380c24a80cf01be2bac14d8d9111a6468a030c01500b202bc0378487000a135429585ed008a0d2c150849d10be2bac3e088d319fa00043a88b6b02e20404072808e80b302a443a81c309e23efc058852d00b202f402a80371caa018463e8f8d09461c7c3ac80dd003e034c2ed848500020d448ca40599f7e02c42968005002a000c42b84d5090e17a402c80d30c5e007c342809d092a216466881eb03de017606e86d7018501660028fbf016217a400a84d50ab23b6c06781c309e2024c15c8c7d029a2d7401880bf01ba12dc31182971aae1c7c39985b10b5e032428081ca8097001400a809b015a136402c80af005e02c4299888500de1a14025856f00aa014c00480dc80b3005400284d9013602b43a2819700de149c2b7859b113a226c42f88ef0052056405840298052221201bc06f1a9a02c40028055015a148429d8543016e035401b80d3110a012e39f80150ade136424685dd0d0a012c08580ae809731f40b8811901ca30ea01bcd4d0162001429d80b70e7e150c06a852100de0054056862f110a12342ee86851782013c06180af0dae054406e825d06a241e2019c0c1006602dc01b80bd00de14ec27480210bfe17ec06e8035016100de0608019015a04dc01b80478bbe221201bc06f006602dc2ac8487011218bc2958041003202bc06b8291013e1e7424e8d5710b22bac38f88670f5e234c09f857d1fea02948028001030e182409280cb00ee14043058e89019100ce00c80af032a035c148806f002a18bc044856f006602f40a8889f17fe133c5358ff5090a03740188605029d00ce0208c40805f026c0548875000e02e406084e709b2000c42b856f1a9a02f40a5800b090e03742f6802f0cfa007c347868b013a030c00084950d220d84216875310b22bac43080d5149e234c3f58045010600cc069828b0116299c53481190e720d1423c80c907d602d2019c753085a0d8415c81fb006e11dc18f81331c9900be00380b90182353405e800b01ba139c0a5856f09b202b44428009817a17b424380c10006215c04f87a50c4e123c04e849510b2293c5a18cd1010603840f381eb005e023402880e501a9001e3208007000a0302003c009016e001c06e806f000616d416685f910ae027c59b86d1091a15bc04e803301621d941bb876904ce))) (q (q (ReplayFast.packedGroup 4 0x1bc00380b900061cfc05b82e7017a1ccc064872700021c7c00580af01ae07fc00485010a7e36dc06a8033001a034c0908111012e0acc0fb8271229a11ea006c4870082295c0bd801101ca217c34f87c1011d000e00580af000a030400380b901ae07fc004806f014e1f7c0018857003e1a14006848d0c4e027400780bd0a5201e424a885915d6334446981e71d7209f4148803903e20cf406a400f801a0014060806f003e1234342800b015e001c05c81ff001217fc02d82e7016e15bc23680d3056607dc63d902700720ca406180d501ce2f12006c005026e002e00380b9001602c43a0800c8017027c3c780ad110a17f400280c10032035400380b901ae07fc037848d0c4e002c05d8098801b001406080070172035c01380bd001a02dc0098025000a0304037801f0d0a001c05c8027017a14a46fe88ef1086035c00680b70032035402b82a503fe002404f8017001e032c06c8f2f02260d8c66080c2804f0014060806f003e009400380b9054a00541738505016d009600280c10032035400380b901ae00f41a18337016e02d4061800d154e02f200bc2a517de189c3c7400f800a030400c80d5075a0f0c05a80db06de2e32003c0050182027c00380af0032035423280bd02aa003400780b680270014060801901aa06340c080cb01b2) (ReplayFast.packedGroup 3 0x14001801d0171000e00080dd000a030400a801f0c4e008a000c09f0f1e002c0578003016200043b280d480030014060806f001a02dc2b7800b015e000c05883770bfa001c05c80d703fe00240198527032a034c0fb8c7b0062006c02d80bd090e127442f889d033e2a541ab907d0e3e154406480011e1e19ac6e2861b0275003600580af00063e9405840038016001409b8005018201bc00380b900061cfc05b87330192156c39380010e3e002c05780d703fe002417380bd090e14a400781250afa021c00680d500ae0dd40e08f2f0236335408e80cb01c2030c28381750d1236dc5a180cf0f560732007c0050182)) (q (ReplayFast.packedGroup 2 0xec00f4003815a221400280c100de000c2fd8803017200542a08021095e12b47c680b70002037415180d70c4e17843378509000e035400c80af02a6334c0cf4007800a0304037866f000617ec40180b9002a150401084af0b86074c256850900020374151803f01b63f4c05a8367203e030a001c00101ba) (ReplayFast.packedGroup 0 0x602c400080dd000a0304037803501aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok57570 : (runProg 6 (evenMask 217) (s57570,get4 s57570 0) p57570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1831 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
  have Z4068 := (m.outerC [1, 19, 38] (by decide))
  have Z4073 := (m.outerC [1, 19, 50] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4090 := (m.outerC [1, 21, 50] (by decide))
  have Z4106 := (m.outerC [1, 22, 50] (by decide))
  have Z4121 := (m.outerC [1, 25, 50] (by decide))
  have Z4135 := (m.outerC [1, 26, 50] (by decide))
  have Z4148 := (m.outerC [1, 28, 50] (by decide))
  have Z4155 := (m.outerC [1, 31, 38] (by decide))
  have Z4160 := (m.outerC [1, 31, 50] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4187 := (m.outerC [1, 38, 42] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4211 := (m.outerC [1, 47, 50] (by decide))
  have Z4221 := (m.outerC [1, 50, 55] (by decide))
  have Z4222 := (m.outerC [1, 50, 59] (by decide))
  have Z4223 := (m.outerC [1, 50, 61] (by decide))
  have Z4224 := (m.outerC [1, 50, 62] (by decide))
  have Z4919 := (m.outerC [11, 55, 59] (by decide))
  have Z5074 := (m.outerC [13, 38, 50] (by decide))
  have Z5151 := (m.outerC [14, 22, 26] (by decide))
  have Z5534 := (m.outerC [21, 38, 50] (by decide))
  have Z5699 := (m.outerC [25, 26, 38] (by decide))
  have Z6151 := (m.outerC [38, 47, 50] (by decide))
  have Z6163 := (m.outerC [38, 50, 61] (by decide))
  have Z6164 := (m.outerC [38, 50, 62] (by decide))
  have Z6256 := (m.outerC [1, 7] (by decide))
  have Z6257 := (m.outerC [1, 11] (by decide))
  have Z6258 := (m.outerC [1, 13] (by decide))
  have Z6259 := (m.outerC [1, 14] (by decide))
  have Z6260 := (m.outerC [1, 19] (by decide))
  have Z6261 := (m.outerC [1, 21] (by decide))
  have Z6262 := (m.outerC [1, 22] (by decide))
  have Z6263 := (m.outerC [1, 25] (by decide))
  have Z6264 := (m.outerC [1, 26] (by decide))
  have Z6266 := (m.outerC [1, 31] (by decide))
  have Z6267 := (m.outerC [1, 35] (by decide))
  have Z6269 := (m.outerC [1, 38] (by decide))
  have Z6272 := (m.outerC [1, 47] (by decide))
  have Z6274 := (m.outerC [1, 50] (by decide))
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
  have Z6319 := (m.outerC [7, 50] (by decide))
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
  have Z6340 := (m.outerC [11, 50] (by decide))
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
  have Z6360 := (m.outerC [13, 50] (by decide))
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
  have Z6379 := (m.outerC [14, 50] (by decide))
  have Z6380 := (m.outerC [14, 55] (by decide))
  have Z6381 := (m.outerC [14, 59] (by decide))
  have Z6382 := (m.outerC [14, 61] (by decide))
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
  have Z6397 := (m.outerC [19, 50] (by decide))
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
  have Z6414 := (m.outerC [21, 50] (by decide))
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
  have Z6430 := (m.outerC [22, 50] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6433 := (m.outerC [22, 61] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6437 := (m.outerC [25, 31] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6440 := (m.outerC [25, 38] (by decide))
  have Z6442 := (m.outerC [25, 42] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6445 := (m.outerC [25, 50] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6456 := (m.outerC [26, 42] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6467 := (m.outerC [28, 38] (by decide))
  have Z6469 := (m.outerC [28, 42] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6472 := (m.outerC [28, 50] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6484 := (m.outerC [31, 50] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6495 := (m.outerC [35, 50] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6511 := (m.outerC [38, 42] (by decide))
  have Z6512 := (m.outerC [38, 47] (by decide))
  have Z6514 := (m.outerC [38, 50] (by decide))
  have Z6515 := (m.outerC [38, 55] (by decide))
  have Z6516 := (m.outerC [38, 59] (by decide))
  have Z6517 := (m.outerC [38, 61] (by decide))
  have Z6518 := (m.outerC [38, 62] (by decide))
  have Z6527 := (m.outerC [42, 47] (by decide))
  have Z6529 := (m.outerC [42, 50] (by decide))
  have Z6530 := (m.outerC [42, 55] (by decide))
  have Z6531 := (m.outerC [42, 59] (by decide))
  have Z6532 := (m.outerC [42, 61] (by decide))
  have Z6533 := (m.outerC [42, 62] (by decide))
  have Z6535 := (m.outerC [47, 50] (by decide))
  have Z6536 := (m.outerC [47, 55] (by decide))
  have Z6537 := (m.outerC [47, 59] (by decide))
  have Z6538 := (m.outerC [47, 61] (by decide))
  have Z6539 := (m.outerC [47, 62] (by decide))
  have Z6545 := (m.outerC [50, 55] (by decide))
  have Z6546 := (m.outerC [50, 59] (by decide))
  have Z6547 := (m.outerC [50, 61] (by decide))
  have Z6548 := (m.outerC [50, 62] (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u50 := (R u114 Z2522 114)
  have u33 := Z3893
  have u97 := Z3894
  have u102 := (R (R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1924 102)
  have u98 := (R u114 (R u106 (R u102 Z1774 102) 106) 114)
  have good : Claims4 f s57570 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z990,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z990,Z990⟩,Z1572,Z2672⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3706,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1203,Z1203⟩,(R (R (R (R Z1752 u33 33) u38 38) u42 42) u50 50),Z3005⟩,⟨⟨Z587,Z3880,Z587,Z587⟩,Z1357,(R u106 (R u105 Z2146 105) 106),Z3243⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1462,Z2402,Z3330⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3564,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1592,(R u102 Z2780 102)⟩,⟨⟨Z374,Z3763,Z374,Z374⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1219,Z1219⟩,(R Z1884 u98 98),Z3064⟩,⟨⟨Z621,(R (R Z4155 u66 66) u103 103),Z621,Z621⟩,Z1409,Z2223,Z3265⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1503,Z2470,Z3382⟩⟩,⟨⟨⟨Z159,Z3615,Z159,Z159⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1118,Z1118⟩,Z1618,Z2840⟩,⟨⟨Z400,Z3800,Z400,Z400⟩,⟨Z1239,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1239,Z1239⟩,(R u37 Z1981 37),Z3104⟩,⟨⟨Z698,(R (R Z5534 u103 103) u115 115),Z698,Z698⟩,Z1425,(R u106 Z2263 106),Z3282⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1530,(R u114 (R u113 Z2557 113) 114),Z3436⟩⟩,⟨⟨⟨Z186,Z3658,Z186,Z186⟩,⟨Z1162,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1162,Z1162⟩,Z1660,Z2959⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,Z1281,Z2048,Z3178⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z748,Z748⟩,Z1446,(R u102 Z2370 102),Z3304⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1552,Z2635,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3542,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1007,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1007,Z1007⟩,Z1576,Z2734⟩,⟨⟨Z310,Z3722,Z310,Z310⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,Z1790,Z3009⟩,⟨⟨Z591,(R (R Z3995 u66 66) u115 115),Z591,Z591⟩,Z1368,(R u106 (R Z2169 u98 98) 106),Z3247⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1478,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3335⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3570,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1603,Z2794⟩,⟨⟨Z378,Z3769,Z378,Z378⟩,⟨Z1225,(R (R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1225,Z1225⟩,(R Z1889 u98 98),Z3075⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R Z4188 u66 66) u103 103),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1413,Z2231,Z3270⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1514,Z2483,Z3390⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3619,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1124,(R (R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1124,Z1124⟩,Z1637,Z2864⟩,⟨⟨Z404,Z3814,Z404,Z404⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1243,Z1243⟩,(R u37 Z1991 37),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨⟨Z711,(R (R Z6164 u103 103) u115 115),Z711,Z711⟩,Z1429,Z2267,Z3292⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z827,Z827⟩,Z1534,(R u49 Z2578 49),Z3447⟩⟩,⟨⟨⟨Z258,Z3668,Z258,Z258⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1664,(R u114 Z2983 114)⟩,⟨⟨Z531,Z3854,Z531,Z531⟩,Z1307,(R u102 Z2067 102),Z3206⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1450,(R u106 Z2374 106),Z3308⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (R Z6376 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1557,Z2645,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1013,Z1013⟩,Z1580,(R u114 Z2771 114)⟩,⟨⟨(R u67 Z331 67),Z3745,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1211,Z1211⟩,Z1837,(R Z3022 u57 57)⟩,⟨⟨Z610,(R (R Z4068 u66 66) u103 103),Z610,Z610⟩,Z1382,(R u41 Z2174 41),Z3252⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1488,Z2454,Z3339⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1607,Z2804⟩,⟨⟨Z388,Z3784,Z388,Z388⟩,⟨Z1231,(R (R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1231,Z1231⟩,(R u102 (R u101 Z1954 101) 102),Z3084⟩,⟨⟨Z687,(R (R Z4211 u66 66) u115 115),Z687,Z687⟩,Z1417,Z2241,Z3274⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1521,Z2487,Z3395⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3635,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1647,Z2886⟩,⟨⟨Z471,Z3827,Z471,Z471⟩,⟨Z1247,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1247,Z1247⟩,Z2030,Z3169⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1433,Z2329,Z3296⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1538,(R u49 Z2588 49),Z3456⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z3684,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R (R Z6467 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1195,Z1195⟩,Z1670,(R u114 Z2987 114)⟩,⟨⟨(R u67 Z546 67),Z3861,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1332,(R u102 Z2071 102),Z3211⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1454,Z2388,Z3316⟩,⟨⟨(R Z957 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z957 u3 3),(R Z957 u3 3)⟩,Z1561,(R Z2650 u50 50),Z3521⟩⟩⟩,⟨⟨⟨⟨Z61,Z3559,Z61,Z61⟩,⟨Z1027,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1027,Z1027⟩,Z1586,(R u102 Z2776 102)⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3759,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1215,Z1215⟩,Z1860,(R (R (R Z3051 u107 107) u115 115) u121 121)⟩,⟨⟨Z615,(R (R Z4106 u66 66) u115 115),Z615,Z615⟩,Z1386,(R u41 Z2184 41),Z3257⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1498,Z2459,Z3372⟩⟩,⟨⟨⟨Z155,Z3593,Z155,Z155⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1614,Z2822⟩,⟨⟨Z394,Z3791,Z394,Z394⟩,⟨Z1235,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1235,Z1235⟩,(R u102 (R Z1976 u98 98) 102),Z3100⟩,⟨⟨Z694,(R (R Z4224 u66 66) u115 115),Z694,Z694⟩,Z1421,(R Z2247 u42 42),Z3278⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1526,(R u114 (R u113 Z2550 113) 114),Z3424⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3652,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1651,Z2890⟩,⟨⟨(R u106 Z498 106),Z3831,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1253,Z2038,Z3173⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z729,Z729⟩,Z1442,(R u106 (R u102 Z2366 102) 106),Z3300⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,Z1548,Z2600,Z3465⟩⟩,⟨⟨⟨Z287,Z3697,Z287,Z287⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,Z1674,(R u106 Z2991 106)⟩,⟨⟨Z566,Z3866,Z566,Z566⟩,Z1345,Z2076,Z3238⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1458,Z2392,Z3323⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1565,(R u114 Z2667 114),Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3538,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z991,(R (R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z991,Z991⟩,Z1573,Z2673⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1204,Z1204⟩,(R (R (R (R Z1756 u33 33) u38 38) u42 42) u50 50),Z3006⟩,⟨⟨Z588,Z3881,Z588,Z588⟩,Z1358,(R u106 (R u105 Z2147 105) 106),Z3244⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1464,Z2418,Z3331⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3566,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1038,Z1038⟩,Z1599,Z2787⟩,⟨⟨Z375,Z3764,Z375,Z375⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u115 115) u117 117) u121 121),Z1220,Z1220⟩,(R Z1885 u98 98),Z3071⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R Z4160 u66 66) u115 115),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1410,Z2228,Z3266⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1504,Z2480,Z3384⟩⟩,⟨⟨⟨Z160,Z3616,Z160,Z160⟩,⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1120,Z1120⟩,Z1625,Z2861⟩,⟨⟨Z401,Z3810,Z401,Z401⟩,⟨Z1240,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1240,Z1240⟩,(R u37 Z1988 37),Z3105⟩,⟨⟨Z699,(R Z5699 u103 103),Z699,Z699⟩,Z1426,(R u106 Z2264 106),Z3283⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1531,(R u114 (R Z2574 u98 98) 114),Z3437⟩⟩,⟨⟨⟨Z187,Z3660,Z187,Z187⟩,⟨Z1166,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1166,Z1166⟩,Z1661,(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,⟨⟨Z518,Z3848,Z518,Z518⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2049,Z3181⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1447,Z2371,Z3305⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1554,Z2636,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3543,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1577,Z2749⟩,⟨⟨Z320,Z3724,Z320,Z320⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1208,Z1208⟩,Z1792,Z3016⟩,⟨⟨Z597,(R (R Z4016 u66 66) u115 115),Z597,Z597⟩,Z1371,(R u41 Z2171 41),Z3248⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z790,Z790⟩,Z1480,Z2435,Z3336⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3572,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1604,Z2795⟩,⟨⟨Z379,Z3771,Z379,Z379⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1228,Z1228⟩,(R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u38 38) u45 45) u53 53),Z3076⟩,⟨⟨Z671,(R (R (R Z4190 u66 66) u103 103) u115 115),Z671,Z671⟩,Z1414,Z2232,Z3271⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (R Z6337 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1515,Z2484,Z3392⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3620,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R (R Z6442 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1642,Z2865⟩,⟨⟨Z405,Z3816,Z405,Z405⟩,⟨Z1244,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1244,Z1244⟩,(R u37 Z1992 37),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,Z1430,Z2268,Z3293⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1535,(R u49 Z2579 49),Z3452⟩⟩,⟨⟨⟨Z259,Z3670,Z259,Z259⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1173,Z1173⟩,Z1665,(R u106 Z2984 106)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3858,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1328,(R u102 Z2068 102),Z3208⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,Z1451,(R u102 Z2375 102),Z3309⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z943,Z943⟩,Z1558,Z2646,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1581,(R u114 (R u102 Z2772 102) 114)⟩,⟨⟨(R u67 Z332 67),Z3747,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,Z1856,Z3032⟩,⟨⟨Z612,(R (R Z4073 u66 66) u115 115),Z612,Z612⟩,Z1383,(R u41 Z2181 41),Z3254⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1491,Z2456,Z3341⟩⟩,⟨⟨⟨Z152,Z3578,Z152,Z152⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1608,Z2805⟩,⟨⟨Z389,Z3786,Z389,Z389⟩,⟨Z1232,(R (R (R (R (R (R (R (R (R (R (R (R Z6531 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1232,Z1232⟩,(R u102 (R u101 Z1958 101) 102),Z3096⟩,⟨⟨Z689,(R (R Z4221 u66 66) u115 115),Z689,Z689⟩,Z1418,Z2242,Z3275⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1522,(R u49 Z2498 49),Z3397⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3637,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1648,Z2887⟩,⟨⟨Z473,Z3828,Z473,Z473⟩,⟨Z1248,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1248,Z1248⟩,Z2035,Z3170⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1434,Z2345,Z3297⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1539,(R u49 Z2589 49),Z3458⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z3686,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R (R Z6469 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1196,Z1196⟩,Z1671,(R u106 Z2988 106)⟩,⟨⟨(R u67 Z555 67),Z3862,(R u67 Z555 67),(R u67 Z555 67)⟩,Z1333,(R u102 Z2072 102),Z3232⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1455,Z2389,Z3317⟩,⟨⟨(R Z962 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z962 u3 3),(R Z962 u3 3)⟩,Z1562,(R Z2654 u50 50),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3560,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1034,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1034,Z1034⟩,Z1589,(R u114 (R u102 Z2777 102) 114)⟩,⟨⟨Z353,Z3760,Z353,Z353⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1216,Z1216⟩,Z1861,Z3052⟩,⟨⟨Z616,(R (R Z4121 u66 66) u115 115),Z616,Z616⟩,Z1399,(R u41 Z2185 41),Z3260⟩,⟨⟨Z799,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z799,Z799⟩,Z1499,Z2460,Z3373⟩⟩,⟨⟨⟨Z156,Z3594,Z156,Z156⟩,⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1115,Z1115⟩,Z1615,(R (R (R Z2834 u103 103) u115 115) u117 117)⟩,⟨⟨Z396,Z3792,Z396,Z396⟩,⟨Z1236,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1236,Z1236⟩,(R u37 Z1978 37),Z3101⟩,⟨⟨Z695,Z4919,Z695,Z695⟩,Z1422,(R u106 Z2260 106),Z3279⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1527,(R u114 (R u113 Z2552 113) 114),Z3432⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3653,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1655,Z2891⟩,⟨⟨(R u106 Z501 106),Z3832,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1254,Z2039,Z3174⟩,⟨⟨Z733,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z733,Z733⟩,Z1443,(R u106 Z2367 106),Z3301⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1549,Z2628,Z3475⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3699,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1675,(R u114 (R u106 Z2992 106) 114)⟩,⟨⟨Z570,Z3868,Z570,Z570⟩,Z1347,(R Z2081 u103 103),Z3239⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1459,Z2399,Z3325⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1566,(R u114 Z2668 114),Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3539,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z994,(R (R (R (R (R (R (R (R (R (R (R (R Z6394 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z994,Z994⟩,Z1574,Z2674⟩,⟨⟨Z308,Z3719,Z308,Z308⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1205,Z1205⟩,Z1784,Z3007⟩,⟨⟨Z589,Z3883,Z589,Z589⟩,Z1359,(R u106 (R u105 Z2150 105) 106),Z3245⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1465,(R (R (R Z2429 u103 103) u107 107) u109 109),Z3333⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3568,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1600,Z2792⟩,⟨⟨Z376,Z3765,Z376,Z376⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1221,Z1221⟩,(R Z1886 u98 98),Z3073⟩,⟨⟨Z647,(R (R Z4171 u66 66) u115 115),Z647,Z647⟩,Z1411,Z2229,Z3267⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1509,Z2481,Z3385⟩⟩,⟨⟨⟨Z161,Z3617,Z161,Z161⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1626,Z2862⟩,⟨⟨Z402,Z3811,Z402,Z402⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1241,Z1241⟩,(R u37 Z1989 37),Z3109⟩,⟨⟨Z703,(R (R Z6151 u103 103) u115 115),Z703,Z703⟩,Z1427,(R u106 Z2265 106),Z3284⟩,⟨⟨Z825,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z825,Z825⟩,Z1532,(R u49 Z2576 49),Z3439⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3661,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1662,(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,⟨⟨Z519,Z3849,Z519,Z519⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2050,Z3184⟩,⟨⟨Z766,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z766,Z766⟩,Z1448,(R u106 (R u102 Z2372 102) 106),Z3306⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1555,Z2637,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1011,Z1011⟩,Z1578,(R (R (R Z2755 u38 38) u50 50) u53 53)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3725,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,Z1801,Z3017⟩,⟨⟨Z602,(R (R Z4036 u66 66) u115 115),Z602,Z602⟩,Z1377,(R u41 Z2172 41),Z3249⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1483,Z2444,Z3337⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3574,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1605,Z2796⟩,⟨⟨Z382,Z3773,Z382,Z382⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1229,Z1229⟩,(R u102 (R u101 Z1952 101) 102),Z3077⟩,⟨⟨Z679,(R (R Z4191 u66 66) u103 103),Z679,Z679⟩,Z1415,Z2233,Z3272⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1519,Z2485,Z3393⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3632,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1133,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1133,Z1133⟩,Z1644,Z2866⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1245,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1245,Z1245⟩,(R u37 Z1993 37),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1431,Z2269,Z3294⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1536,(R u49 Z2586 49),Z3454⟩⟩,⟨⟨⟨Z261,Z3680,Z261,Z261⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1174,Z1174⟩,Z1668,Z2985⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3859,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1329,(R u102 Z2069 102),Z3209⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1452,Z2382,Z3310⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z945,Z945⟩,Z1559,Z2647,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1582,(R u114 Z2773 114)⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1213,Z1213⟩,Z1858,(R (R (R Z3046 u107 107) u115 115) u121 121)⟩,⟨⟨Z613,(R (R Z4085 u66 66) u103 103),Z613,Z613⟩,Z1384,(R u41 Z2182 41),Z3255⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1496,Z2457,Z3351⟩⟩,⟨⟨⟨Z153,Z3579,Z153,Z153⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1611,Z2806⟩,⟨⟨Z390,Z3787,Z390,Z390⟩,⟨Z1233,(R (R (R (R (R (R (R (R (R (R (R (R Z6532 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1233,Z1233⟩,(R u102 (R u101 Z1959 101) 102),Z3097⟩,⟨⟨Z692,(R (R Z4222 u66 66) u115 115),Z692,Z692⟩,Z1419,Z2243,Z3276⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1523,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3399⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3639,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1649,Z2888⟩,⟨⟨Z476,Z3829,Z476,Z476⟩,⟨Z1249,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1249,Z1249⟩,Z2036,Z3171⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1440,(R (R (R Z2350 u38 38) u42 42) u45 45),Z3298⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1546,(R u49 Z2590 49),Z3460⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z3688,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1672,(R u114 (R u106 Z2989 106) 114)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3863,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1335,Z2074,Z3235⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1456,Z2390,Z3319⟩,⟨⟨Z967,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z967,Z967⟩,Z1563,(R u114 Z2665 114),Z3527⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3561,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1035,(R (R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1035,Z1035⟩,Z1590,(R u114 Z2778 114)⟩,⟨⟨Z361,Z3761,Z361,Z361⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1217,Z1217⟩,Z1862,Z3058⟩,⟨⟨Z617,(R (R Z4135 u66 66) u115 115),Z617,Z617⟩,Z1407,(R u41 Z2186 41),Z3261⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1500,Z2461,Z3375⟩⟩,⟨⟨⟨Z157,Z3613,Z157,Z157⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1616,(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨⟨Z397,Z3793,Z397,Z397⟩,⟨Z1237,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1237,Z1237⟩,(R u37 Z1979 37),Z3102⟩,⟨⟨Z696,(R (R Z5074 u103 103) u115 115),Z696,Z696⟩,Z1423,(R u106 Z2261 106),Z3280⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1528,(R u114 (R u113 Z2553 113) 114),Z3433⟩⟩,⟨⟨⟨Z184,Z3654,Z184,Z184⟩,⟨Z1154,(R (R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1154,Z1154⟩,Z1657,Z2892⟩,⟨⟨(R u106 Z504 106),Z3842,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1255,Z2040,Z3175⟩,⟨⟨Z735,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z735,Z735⟩,Z1444,(R u106 Z2368 106),Z3302⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1550,Z2633,Z3498⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3701,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1676,Z2999⟩,⟨⟨Z571,Z3874,Z571,Z571⟩,Z1355,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u42 42) u45 45) u57 57),Z3240⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1460,Z2400,Z3327⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1570,(R u114 Z2669 114),Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z995,Z995⟩,Z1575,(R Z2679 u115 115)⟩,⟨⟨Z309,Z3721,Z309,Z309⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1206,Z1206⟩,Z1789,Z3008⟩,⟨⟨Z590,Z3886,Z590,Z590⟩,Z1360,(R u106 (R u105 Z2153 105) 106),Z3246⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1477,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3334⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3569,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1601,Z2793⟩,⟨⟨Z377,Z3767,Z377,Z377⟩,⟨Z1223,(R (R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1223,Z1223⟩,(R Z1887 u98 98),Z3074⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z4187 u66 66) u103 103) u107 107),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1412,Z2230,Z3269⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1511,Z2482,Z3386⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3618,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1122,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1122,Z1122⟩,Z1631,Z2863⟩,⟨⟨Z403,Z3813,Z403,Z403⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1242,Z1242⟩,(R u37 Z1990 37),Z3135⟩,⟨⟨Z708,(R (R Z6163 u103 103) u115 115),Z708,Z708⟩,Z1428,Z2266,Z3291⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1533,(R u49 Z2577 49),Z3441⟩⟩,⟨⟨⟨Z247,Z3665,Z247,Z247⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1663,(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,⟨⟨Z522,Z3852,Z522,Z522⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z2054 u38 38),Z3205⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1449,(R u106 (R u102 Z2373 102) 106),Z3307⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1556,Z2638,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1579,(R (R (R Z2759 u38 38) u50 50) u53 53)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3742,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1210,Z1210⟩,(R (R (R (R Z1831 u97 97) u103 103) u107 107) u115 115),Z3019⟩,⟨⟨Z603,(R (R Z4055 u66 66) u115 115),Z603,Z603⟩,Z1381,(R u41 Z2173 41),Z3251⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1487,Z2445,Z3338⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3575,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,Z1606,Z2797⟩,⟨⟨Z387,Z3774,Z387,Z387⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6529 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u115 115) u117 117) u121 121),Z1230,Z1230⟩,(R u102 (R u101 Z1953 101) 102),Z3078⟩,⟨⟨Z680,(R (R (R Z4205 u66 66) u107 107) u115 115),Z680,Z680⟩,Z1416,Z2240,Z3273⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z813,Z813⟩,Z1520,Z2486,Z3394⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3633,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1135,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1135,Z1135⟩,Z1646,Z2871⟩,⟨⟨Z470,Z3826,Z470,Z470⟩,⟨Z1246,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1246,Z1246⟩,Z2002,Z3166⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1432,(R Z2274 u107 107),Z3295⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1537,(R u49 Z2587 49),Z3455⟩⟩,⟨⟨⟨Z264,Z3683,Z264,Z264⟩,⟨Z1189,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1189,Z1189⟩,Z1669,(R u114 (R u106 Z2986 106) 114)⟩,⟨⟨(R u67 Z543 67),Z3860,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1331,(R u102 Z2070 102),Z3210⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1453,Z2387,Z3313⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,Z1560,Z2648,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1026,Z1026⟩,Z1584,(R u102 Z2774 102)⟩,⟨⟨(R u67 Z343 67),Z3758,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1214,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1214,Z1214⟩,Z1859,(R (R (R Z3049 u107 107) u115 115) u121 121)⟩,⟨⟨Z614,(R (R Z4090 u66 66) u115 115),Z614,Z614⟩,Z1385,(R u41 Z2183 41),Z3256⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1497,Z2458,Z3353⟩⟩,⟨⟨⟨Z154,Z3581,Z154,Z154⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6427 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1612,Z2807⟩,⟨⟨Z393,Z3789,Z393,Z393⟩,⟨Z1234,(R (R (R (R (R (R (R (R (R (R (R (R Z6533 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1234,Z1234⟩,(R u102 (R u101 Z1960 101) 102),Z3099⟩,⟨⟨Z693,(R (R Z4223 u66 66) u115 115),Z693,Z693⟩,Z1420,(R Z2246 u42 42),Z3277⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1524,(R u114 (R u113 Z2549 113) 114),Z3422⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3641,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1146,Z1146⟩,Z1650,Z2889⟩,⟨⟨Z497,Z3830,Z497,Z497⟩,Z1251,Z2037,Z3172⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1441,(R (R (R Z2354 u38 38) u42 42) u45 45),Z3299⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,Z1547,(R u49 Z2591 49),Z3463⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3689,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (R Z6472 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1198,Z1198⟩,Z1673,(R u114 Z2990 114)⟩,⟨⟨Z565,Z3864,Z565,Z565⟩,Z1344,Z2075,Z3236⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1457,Z2391,Z3321⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1564,(R u114 Z2666 114),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3563,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R (R Z6411 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1591,(R u114 (R u102 Z2779 102) 114)⟩,⟨⟨Z365,Z3762,Z365,Z365⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6511 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u107 107) u109 109) u117 117) u121 121),Z1218,Z1218⟩,Z1863,Z3059⟩,⟨⟨Z618,(R (R Z4148 u66 66) u115 115),Z618,Z618⟩,Z1408,Z2195,Z3264⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1502,Z2466,Z3376⟩⟩,⟨⟨⟨Z158,Z3614,Z158,Z158⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1617,(R (R (R Z2839 u103 103) u115 115) u117 117)⟩,⟨⟨Z399,Z3799,Z399,Z399⟩,⟨Z1238,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1238,Z1238⟩,(R u37 Z1980 37),Z3103⟩,⟨⟨Z697,Z5151,Z697,Z697⟩,Z1424,(R u106 Z2262 106),Z3281⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1529,(R u114 (R u113 Z2555 113) 114),Z3434⟩⟩,⟨⟨⟨Z185,Z3656,Z185,Z185⟩,⟨Z1160,(R (R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1160,Z1160⟩,Z1658,Z2946⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3845,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R Z1280 u9 9) u57 57),Z2047,Z3176⟩,⟨⟨Z746,(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z746,Z746⟩,Z1445,(R u102 Z2369 102),Z3303⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1551,Z2634,Z3500⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3703,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z1202,Z1202⟩,Z1677,Z3004⟩,⟨⟨Z586,Z3875,Z586,Z586⟩,Z1356,(R u106 (R u105 Z2144 105) 106),Z3242⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1461,Z2401,Z3328⟩,⟨⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1571,(R u114 Z2670 114),Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p57570 ok57570)
