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
private def s58896 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 1008901980485435426) (lf 1384489) (lf 1384489)) (lf 34638307647519) (lf 132506789159081)) (node (node (lf 25840603766799) (lf 3178857) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 1117015860944044066) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 99135754527527676485877828) (lf 69827109511255)) (node (node (lf 84626873552489231146975240) (lf 94564845715500) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9002857884217955877012) (lf 1810581) (lf 70927023841393)) (node (node (lf 35736342749201) (lf 756690501989842972) (lf 35736342749201) (lf 35736342749201)) (lf 94902964506261946789871642) (lf 70925010313249) (lf 3375377))) (node (node (node (lf 1630345) (lf 3457353) (lf 1630345) (lf 1630345)) (node (lf 8560118005452542083208) (lf 1144013269854748706) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866527) (lf 62129856897071)) (node (node (lf 26940249612303) (lf 3482023) (lf 26940249612303) (lf 26940249612303)) (lf 62126769446957) (lf 5436448781) (lf 113643491687329514818043960)) (node (node (lf 7969822190145161560200) (lf 98959536439300) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653868811560468630) (lf 53332287348809) (lf 70926621089857)) (node (node (lf 123705863954589) (lf 774706000279388190) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 9445746397715736690848) (lf 3522841))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059277) (lf 1080966172666970146) (lf 103915460059277) (lf 103915460059277)) (lf 106115691389105) (lf 70926083956785)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 1958031) (lf 17047707834)) (node (node (lf 103914386186381) (lf 783705503086952464) (lf 103914386186381) (lf 103914386186381)) (lf 66524279119913) (lf 14564270233) (lf 141304224751809)) (node (node (lf 123708011454609) (lf 810740295393411106) (lf 123708011454609) (lf 123708011454609)) (lf 106115557187741) (lf 7986815079) (lf 3457321))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 1135017065582231586) (lf 25841409253391) (lf 25841409253391)) (lf 9445602264933595480224) (lf 2007157)) (node (node (lf 30238650343447) (lf 92365822164996) (lf 30238650343447) (lf 30238650343447)) (lf 1378133375436873762) (lf 14027399313) (lf 2089087)) (node (node (lf 52228882882575) (lf 774702701744504856) (lf 52228882882575) (lf 52228882882575)) (lf 136901614297257) (lf 138553499295900) (lf 3391749)) (node (node (lf 11611218085) (lf 864785690750451746) (lf 11611218085) (lf 11611218085)) (lf 139100905906333) (lf 57731273269289) (lf 3227955)))) (node (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (node (lf 89462576903014139050622984) (lf 1135002771930857506) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405495) (lf 68727060930605)) (node (node (lf 11745239183) (lf 3342697) (lf 11745239183) (lf 11745239183)) (node (lf 26941189365777) (lf 136347495743522) (lf 26941189365777) (lf 26941189365777)) (lf 99135754527527676485877768) (lf 66528440148023)) (node (node (lf 84628054252200188107210760) (lf 109958008504392) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855654) (lf 6376071255) (lf 70927023808609)) (node (node (lf 35736342732825) (lf 819740897712554012) (lf 35736342732825) (lf 35736342732825)) (lf 138001394393259) (lf 106390194929471084095537184) (lf 3490065))) (node (node (node (lf 1368215) (lf 3195211) (lf 1368215) (lf 1368215)) (node (lf 32438747504683) (lf 100061329932322) (lf 32438747504683) (lf 32438747504683)) (lf 140200551768223) (lf 1648386740367253550)) (node (node (lf 82209907429036952849072140) (lf 3195253) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695639569) (lf 7315628109) (lf 9445854497302812360920)) (node (node (lf 12483526811) (lf 109955994894340) (lf 12483526811) (lf 12483526811)) (lf 31339772813337) (lf 48934106505241) (lf 141304359002361)) (node (node (lf 106113677910161) (lf 864777994168975390) (lf 106113677910161) (lf 106113677910161)) (lf 35738221977645) (lf 1941737) (lf 3473693))) (node (node (node (lf 9740205143287027277828) (lf 3424599) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304007577741) (lf 1008911876090232866) (lf 130304007577741) (lf 130304007577741)) (lf 106115557171377) (lf 111225898279995991998988336)) (node (node (lf 15944596496389) (lf 3416479) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 62127843418185) (lf 68727329366109)) (node (node (lf 121506572181645) (lf 900799095143415824) (lf 121506572181645) (lf 121506572181645)) (lf 66524816023577) (lf 1117015867454455960) (lf 141303956250849)) (node (node (lf 303139) (lf 900812289282998306) (lf 303139) (lf 303139)) (lf 139100906021045) (lf 7449927751) (lf 3391789))) (node (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 131948912148514) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 42336097181701) (lf 16980582645)) (node (node (lf 1252030385236410391) (lf 100062403674116) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12483739827) (lf 132506252353737) (lf 115457138711701987074490430)) (node (node (lf 8191075032088930599054) (lf 837753097467215896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 136902151184565) (lf 69825498701855) (lf 3457285)) (node (node (lf 1368103) (lf 1008900880973791266) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 66527500509225) (lf 3473717)))) (node (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 89464347826477860678582280) (lf 900818886352863266) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691372719) (lf 1639378441600868396)) (node (node (lf 11745239183) (lf 3309933) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 1135039055815114786) (lf 62125695688745) (lf 62125695688745)) (lf 8560226109437932765320) (lf 140204444672183)) (node (node (lf 101715631349909) (lf 139646433280076) (lf 101715631349909) (lf 101715631349909)) (lf 93696104730988573316399126) (lf 6376054855) (lf 70927023611969)) (node (node (lf 53330676293661) (lf 85767678607388) (lf 53330676293661) (lf 53330676293661)) (lf 9224227824150620029098) (lf 123710025212065) (lf 3293461))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 12483674283) (lf 1116992771199516706) (lf 12483674283) (lf 12483674283)) (lf 35737953509409) (lf 17114718383)) (node (node (lf 114909770817679) (lf 3252619) (lf 114909770817679) (lf 114909770817679)) (lf 106114751783085) (lf 1712327) (lf 9445854497302006923448)) (node (node (lf 85835946946058649289785356) (lf 136347495186436) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524816023607) (lf 66526963769369) (lf 141304358969585)) (node (node (lf 106113677893785) (lf 1008893184392314910) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 2007277) (lf 3490079))) (node (node (node (lf 13490069641) (lf 3178841) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486540) (lf 1135012667535654946) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 141300197728417) (lf 141303419363505)) (node (node (lf 1243022086335823893) (lf 3383707) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 132504104607913) (lf 62127843418129) (lf 114852675792886373586534460)) (node (node (lf 8117414155484147122316) (lf 79171682582544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288719541) (lf 68725987057693) (lf 9482770506747171700960)) (node (node (lf 1351717) (lf 92365822165026) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 6912794663) (lf 3522861))) (node (node (node (lf 42333143932933) (lf 3260771) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943849737030778894) (lf 123151745466402) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1630279) (lf 16712114357)) (node (node (lf 12282175639) (lf 6845726724) (lf 12282175639) (lf 12282175639)) (lf 64325255864341) (lf 1080987069898621072) (lf 141304358756543)) (node (node (lf 8191210140077751713934) (lf 83568655351832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115288604825) (lf 15101321375) (lf 3522821)) (node (node (lf 56628540203047) (lf 1135001672419213346) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 13282196226605859799080) (lf 3473719)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3260743) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128105521160329) (lf 98962892029986) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117039) (lf 16980484269)) (node (node (lf 11745353871) (lf 3375473) (lf 11745353871) (lf 11745353871)) (node (lf 35737416605737) (lf 1144052852273938466) (lf 35737416605737) (lf 35737416605737)) (lf 2703436) (lf 2039929)) (node (node (lf 7969714099905612644488) (lf 86863700541444) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7010591510958326464662) (lf 5839052823) (lf 70926889525345)) (node (node (lf 53330676293649) (lf 1116978477548191772) (lf 53330676293649) (lf 53330676293649)) (lf 35738222026797) (lf 9445746397716005191888) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3178833) (lf 22541666164741) (lf 22541666164741)) (node (lf 90673421184014633310388236) (lf 900822184887795746) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 96718788228421268288176160) (lf 62129856716849)) (node (node (lf 114910844690577) (lf 3449251) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 1827015) (lf 207816154374202)) (node (node (lf 85837127663781805736230924) (lf 702640708988928016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953542185) (lf 15101272265) (lf 141304358904001)) (node (node (lf 123708011454621) (lf 1134993975837736990) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 2007205) (lf 3227943))) (node (node (node (lf 92919001391241) (lf 3244383) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 1008916274136809506) (lf 26941189316623) (lf 26941189316623)) (lf 141300197630113) (lf 8892402629997261095088)) (node (node (lf 12147957909) (lf 79171682435076) (lf 12147957909) (lf 12147957909)) (lf 8855301943827497320616) (lf 62128917192721) (lf 9445872513900345000124)) (node (node (lf 52229017165839) (lf 1143993478645301264) (lf 52229017165839) (lf 52229017165839)) (lf 106115288719529) (lf 16980386013) (lf 3227907)) (node (node (lf 29140078338053) (lf 1144006672784883746) (lf 29140078338053) (lf 29140078338053)) (lf 139101174472861) (lf 62129454243913) (lf 3457327))) (node (node (node (lf 10470162573) (lf 3424615) (lf 10470162573) (lf 10470162573)) (node (lf 8781505959783715651750) (lf 138546787303458) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646791) (lf 16980549813)) (node (node (lf 18143619768341) (lf 136347495743492) (lf 18143619768341) (lf 18143619768341)) (lf 93091568025198314593222676) (lf 2007257) (lf 9445881521099197104318)) (node (node (lf 53328528793629) (lf 1116976278524936216) (lf 53328528793629) (lf 53328528793629)) (lf 7084382990303170461848) (lf 1843297) (lf 3162383)) (node (node (lf 11745435815) (lf 864786790262095906) (lf 11745435815) (lf 11745435815)) (lf 69823350956063) (lf 16712016073) (lf 3359035))))) (node (node (node (node (node (lf 17314365444) (lf 3375425) (lf 17314365444) (lf 17314365444)) (node (lf 31339370061863) (lf 95664357097506) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672815) (lf 1117024664621220008)) (node (node (lf 148436083146767) (lf 3211625) (lf 148436083146767) (lf 148436083146767)) (node (lf 1450033) (lf 1135030259721961506) (lf 1450033) (lf 1450033)) (lf 99135164195684672269221896) (lf 69827109511223)) (node (node (lf 84628054144109948558278664) (lf 100062403854390) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9002857885867424645268) (lf 1613973) (lf 70927023841377)) (node (node (lf 53328528793617) (lf 774704900767760412) (lf 53328528793617) (lf 53328528793617)) (lf 94905178124557991190806554) (lf 70925010280481) (lf 3408145))) (node (node (node (lf 1237135) (lf 3490121) (lf 1237135) (lf 1237135)) (node (lf 8560118009301034123400) (lf 864791188308672546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015642808479) (lf 69826572574767)) (node (node (lf 26939175837705) (lf 3506545) (lf 26939175837705) (lf 26939175837705)) (lf 62125695672337) (lf 6241755205) (lf 113643749955258445145505848)) (node (node (lf 1269787) (lf 100059182284804) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 66526963769431) (lf 70926620958785)) (node (node (lf 88521357598865) (lf 783713199668346910) (lf 88521357598865) (lf 88521357598865)) (lf 33539064438813) (lf 9445746396616225063072) (lf 3375389))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 900825483422728226) (lf 103915728511141) (lf 103915728511141)) (lf 106115691389089) (lf 111225898279995991999184976)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 1071978771065127054) (lf 2072701)) (node (node (lf 121506840682637) (lf 810727101253828624) (lf 121506840682637) (lf 121506840682637)) (lf 66524279119897) (lf 16711884953) (lf 141304224686305)) (node (node (lf 8264866511433774596240) (lf 819747494782369826) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 7047274567) (lf 3506473))) (node (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049810447) (lf 1144024264971190306) (lf 61026049810447) (lf 61026049810447)) (lf 9445602264933327044768) (lf 68727597867061)) (node (node (lf 47830836387863) (lf 94564845453316) (lf 47830836387863) (lf 47830836387863)) (lf 102816619602099) (lf 16175079633) (lf 69827243663455)) (node (node (lf 86441664369572614550798358) (lf 783709901133463576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297241) (lf 1826911) (lf 3416479)) (node (node (lf 12148088997) (lf 900814488306286626) (lf 12148088997) (lf 12148088997)) (lf 9298023808194401632412) (lf 66528037642313) (lf 3309875)))) (node (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678582308) (lf 1144009971319816226) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405487) (lf 62129722466349)) (node (node (lf 1187983) (lf 3178861) (lf 1187983) (lf 1187983)) (node (lf 62125695688749) (lf 138546787434530) (lf 62125695688749) (lf 62125695688749)) (lf 99135754527527676485861384) (lf 69826975162455)) (node (node (lf 84628054252200188107194376) (lf 123152148201548) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855638) (lf 5973401671) (lf 70927023808577)) (node (node (lf 53328528777241) (lf 864776894657347612) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276715) (lf 106390194929471084095471648) (lf 3522833))) (node (node (node (lf 1630359) (lf 3244363) (lf 1630359) (lf 1630359)) (node (lf 102816082665643) (lf 1008906378532012066) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 17114734831)) (node (node (lf 82209907429036952849072136) (lf 3228021) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446929) (lf 6241755149) (lf 9445854497302812360888)) (node (node (lf 12483543195) (lf 123151745040388) (lf 12483543195) (lf 12483543195)) (lf 66524279136309) (lf 66526426882073) (lf 141304359002353)) (node (node (lf 123705863954577) (lf 900806791724810270) (lf 123705863954577) (lf 123705863954577)) (lf 35738221977629) (lf 2007273) (lf 3490077))) (node (node (node (lf 9740205152083657170948) (lf 3473751) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6936768500368374268044) (lf 105559961894946) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 106115557171361) (lf 111225898279995991730552880)) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 44535388905489) (lf 68727329366077)) (node (node (lf 121508719730829) (lf 79169937752080) (lf 121508719730829) (lf 121508719730829)) (lf 66524279021593) (lf 1810525) (lf 141303956250817)) (node (node (lf 319523) (lf 92364077334562) (lf 319523) (lf 319523)) (lf 139100906021037) (lf 7449927719) (lf 3440941))) (node (node (node (lf 42333143965709) (lf 3162467) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 136347495530530) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 178125984563269) (lf 16980582645)) (node (node (lf 1252047979033116695) (lf 102261426962436) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1482805) (lf 123709085524113) (lf 141304358985951)) (node (node (lf 8191210140627843104918) (lf 864774695634092056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 69825364418591) (lf 3482023)) (node (node (lf 30239724216359) (lf 94564845453346) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 13282196226605860044872) (lf 3359031)))) (node (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678565896) (lf 98961147199522) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372703) (lf 1639378441399271468)) (node (node (lf 11745353871) (lf 3211631) (lf 11745353871) (lf 11745353871)) (node (lf 35737416622097) (lf 1144046255204073506) (lf 35737416622097) (lf 35737416622097)) (lf 8560262138234951729288) (lf 17047683319)) (node (node (lf 101715631349897) (lf 79167119032324) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091735) (lf 7986733143) (lf 70926889590897)) (node (node (lf 35736342700049) (lf 1008892084880687132) (lf 35736342700049) (lf 35736342700049)) (lf 9224227824150619963546) (lf 141302345490593) (lf 3211543))) (node (node (node (lf 13745036271621) (lf 3440973) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 1135007169977434146) (lf 1417261) (lf 1417261)) (lf 96716463925156082222497824) (lf 1974385)) (node (node (lf 114909770817677) (lf 3375481) (lf 114909770817677) (lf 114909770817677)) (lf 97318524526737) (lf 1827025) (lf 9445854496202495295672)) (node (node (lf 85837127537679366701088780) (lf 138546786877444) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 31339772715033) (lf 66526426767385) (lf 141304358969569)) (node (node (lf 123705863938201) (lf 86868263976990) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 1941701) (lf 3178789))) (node (node (node (lf 11342651529) (lf 3178845) (lf 11342651529) (lf 11342651529)) (node (lf 8707709974640019669132) (lf 1144019866924613666) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 106115288670369) (lf 141303419314353)) (node (node (lf 1243022086335799300) (lf 3441023) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 132503030800529) (lf 62128917192777) (lf 139105067049149)) (node (node (lf 8117414157133615890572) (lf 1080943082922590224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101717107974313) (lf 68725718491165) (lf 9482770506746634698944)) (node (node (lf 29140078370853) (lf 1080956277062172706) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472885) (lf 108203214782563847118569510) (lf 3359023))) (node (node (node (lf 42334217674757) (lf 3309923) (lf 42334217674757) (lf 42334217674757)) (node (lf 105015240155303) (lf 6845808674) (lf 105015240155303) (lf 105015240155303)) (lf 56630687899719) (lf 16712114357)) (node (node (lf 12282224791) (lf 6845808644) (lf 12282224791) (lf 12282224791)) (lf 93089501971846011145191444) (lf 2768982) (lf 140204578824383)) (node (node (lf 1318945) (lf 1008889885857431576) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 140202833862815) (lf 3547567)) (node (node (lf 10846928735012546469922) (lf 1144008871808172066) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823350956087) (lf 16712081641) (lf 3506487)))) (node (node (node (node (lf 1171593) (lf 3375433) (lf 1171593) (lf 1171593)) (node (lf 6789194545579406164104) (lf 1080962874132037666) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117023) (lf 138554573168812)) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 5436448837) (lf 113643749955258445950943320)) (node (node (lf 7969822190145161576596) (lf 92361661366276) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651925158) (lf 7986667543) (lf 70926889525313)) (node (node (lf 88521357631641) (lf 1134992876326109212) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026781) (lf 8302034753247350751392) (lf 3424537))) (node (node (node (lf 40133852209157) (lf 3162451) (lf 40133852209157) (lf 40133852209157)) (node (lf 90673421238059478307651596) (lf 102259682132002) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 96718788228421268019740704) (lf 62129722695729)) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 1958087) (lf 140204713140411)) (node (node (lf 88521223397525) (lf 711647908243685392) (lf 88521223397525) (lf 88521223397525)) (lf 35737953542169) (lf 16711950553) (lf 141304358772929)) (node (node (lf 106113677861009) (lf 1144001175226695710) (lf 106113677861009) (lf 106113677861009)) (lf 68723570745373) (lf 1613989) (lf 3375401))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994319) (lf 109958008471586) (lf 34637904994319) (lf 34637904994319)) (lf 7121298999747529801888) (lf 9445818464107209818288)) (node (node (lf 12147990677) (lf 83569729011716) (lf 12147990677) (lf 12147990677)) (lf 1466419) (lf 12396716473473078755344) (lf 9445872513899808129212)) (node (node (lf 17044242358287) (lf 702645107035439128) (lf 17044242358287) (lf 17044242358287)) (lf 106115288719513) (lf 15101304989) (lf 3260675)) (node (node (lf 10773132750418941878306) (lf 783720896249823266) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103915996946589) (lf 62129454243881) (lf 3506479))) (node (node (node (lf 11543904397) (lf 3457383) (lf 11543904397) (lf 11543904397)) (node (lf 8781442908838841073806) (lf 139646433148962) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1646665) (lf 2007221)) (node (node (lf 31337759301653) (lf 138546787434500) (lf 31337759301653) (lf 31337759301653)) (lf 9002857885867424759972) (lf 1777813) (lf 9445881518900173848766)) (node (node (lf 18144022437905) (lf 1134990677302853656) (lf 18144022437905) (lf 18144022437905)) (lf 9150449853405433594024) (lf 53332689952801) (lf 3211535)) (node (node (lf 12282306727) (lf 900815587817930786) (lf 12282306727) (lf 12282306727)) (lf 34638576148511) (lf 16712016041) (lf 3391803))))) (node (node (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 1080959575597105186) (lf 31339370061861) (lf 31339370061861)) (lf 69823216672799) (lf 1941613)) (node (node (lf 148437157003279) (lf 3228009) (lf 148437157003279) (lf 148437157003279)) (node (lf 26941189365801) (lf 1144037459110920226) (lf 26941189365801) (lf 26941189365801)) (lf 99135754491495030974873608) (lf 66528440279127)) (node (node (lf 84628054252200188107210772) (lf 102261427109946) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 2007189) (lf 70927023841345)) (node (node (lf 53330676293663) (lf 783712100156719132) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559987) (lf 106390194929471084095537232) (lf 3440913))) (node (node (node (lf 1368207) (lf 3539273) (lf 1368207) (lf 1368207)) (node (lf 8560118009301034107016) (lf 900819985864507426) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833775) (lf 69826438291503)) (node (node (lf 82209907356971112272592904) (lf 3539313) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416572945) (lf 7315497029) (lf 113643749955257345633878072)) (node (node (lf 32437673631771) (lf 102258473975812) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558581) (lf 53332287348761) (lf 70926084087873)) (node (node (lf 106113677910169) (lf 810734797835223070) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 843811) (lf 3391773))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 105558217064482) (lf 97318390243469) (lf 97318390243469)) (lf 141300197744825) (lf 111225898279995991999184944)) (node (node (lf 7674638256168252833928) (lf 3244411) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 1712209) (lf 70926889558125)) (node (node (lf 121508719763613) (lf 819734300642787344) (lf 121508719763613) (lf 121508719763613)) (lf 35737953443865) (lf 136904298930377) (lf 141304224686273)) (node (node (lf 8265006124671624773784) (lf 837761893560287266) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 103916399665325) (lf 7047274535) (lf 3522857))) (node (node (node (lf 24740152582149) (lf 3490145) (lf 24740152582149) (lf 24740152582149)) (node (lf 61027123585063) (lf 123151745384482) (lf 61027123585063) (lf 61027123585063)) (lf 9445602263833815416992) (lf 204517485248629)) (node (node (lf 47832447000599) (lf 95664357097476) (lf 47832447000599) (lf 47832447000599)) (lf 12215287987) (lf 15101206673) (lf 69826975227999)) (node (node (lf 86441664369572614550765582) (lf 810731499300339736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115288703145) (lf 69825498701911) (lf 3424517)) (node (node (lf 12148121765) (lf 94563100622882) (lf 12148121765) (lf 12148121765)) (lf 1564735) (lf 66528037642281) (lf 3391797)))) (node (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 89464347790445215167578120) (lf 819754091852234786) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405471) (lf 68726792233005)) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416622121) (lf 139646433280034) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443769540) (lf 69826975162423)) (node (node (lf 101715631349911) (lf 136347495743564) (lf 101715631349911) (lf 101715631349911)) (lf 93696104703966975552176150) (lf 7986683991) (lf 70927023743073)) (node (node (lf 35736342732817) (lf 900805692213182492) (lf 35736342732817) (lf 35736342732817)) (lf 138001528610987) (lf 106390194929471083827036192) (lf 3178773))) (node (node (node (lf 1630375) (lf 3293515) (lf 1630375) (lf 1630375)) (node (lf 11678351531) (lf 100062403674146) (lf 11678351531) (lf 11678351531)) (lf 70922862583869) (lf 140203907735727)) (node (node (lf 82209907429036952849055752) (lf 3277173) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 91882494649641645491191824) (lf 7315496973) (lf 9445854497302812229816)) (node (node (lf 1286173) (lf 6845382660) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 66526963769417) (lf 141304359002337)) (node (node (lf 123708011454623) (lf 86866519146526) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 1908933) (lf 3522845))) (node (node (node (lf 10268844169) (lf 3490135) (lf 10268844169) (lf 10268844169)) (node (lf 8707709976289488486564) (lf 1080969471201902626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197728441) (lf 111225898279994892218925104)) (node (node (lf 29138736029701) (lf 3539325) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 62128917192781) (lf 114852675792889672658419804)) (node (node (lf 8117414157133615939732) (lf 79170608840720) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94298575369917379513745432) (lf 68725987057741) (lf 141303956119745)) (node (node (lf 352291) (lf 92364748423202) (lf 352291) (lf 352291)) (lf 139100906021021) (lf 7986798663) (lf 3457325))) (node (node (node (lf 42334217707533) (lf 3195235) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957880799342247591950) (lf 138546787221538) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 178125984538628) (lf 139104933028021)) (node (node (lf 10671562903) (lf 105559961894916) (lf 10671562903) (lf 10671562903)) (lf 64325524332597) (lf 132505178546321) (lf 141304358953199)) (node (node (lf 8191210140627843104910) (lf 900803493189926936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 136901614280873) (lf 1576329145255452702) (lf 3490053)) (node (node (lf 56628003282983) (lf 1080958476085461026) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 13282196226605860044840) (lf 3408183)))) (node (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 98961818288162) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117047) (lf 16980517101)) (node (node (lf 1302671) (lf 3244399) (lf 1302671) (lf 1302671)) (node (lf 62126769446959) (lf 1135043453861691426) (lf 62126769446959) (lf 62126769446959)) (lf 8560262142083443769480) (lf 16645021878)) (node (node (lf 119309428072601) (lf 83565165608964) (lf 119309428072601) (lf 119309428072601)) (lf 135802505322675) (lf 6376054807) (lf 70926889590881)) (node (node (lf 53328528744465) (lf 85768752349212) (lf 53328528744465) (lf 53328528744465)) (lf 1548349) (lf 123709890896033) (lf 3227927))) (node (node (node (lf 22541129293829) (lf 3457357) (lf 22541129293829) (lf 22541129293829)) (node (lf 90671650296583557193433100) (lf 1144014369366392866) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 96718788228421268288241712) (lf 62129856913457)) (node (node (lf 97317584773257) (lf 3408249) (lf 97317584773257) (lf 97317584773257)) (lf 132503030849709) (lf 1958097) (lf 2056315)) (node (node (lf 85837127663781805736280084) (lf 139646432722948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136297) (lf 12691792317210438467608) (lf 141304358969537)) (node (node (lf 106113677893777) (lf 1080950779503984670) (lf 106113677893777) (lf 106113677893777)) (lf 33538661785629) (lf 1941669) (lf 3260709))) (node (node (node (lf 13490135177) (lf 3293533) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 109956263641122) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 141300197695665) (lf 9445818464107210014928)) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 53331750363153) (lf 9445872513900345131228)) (node (node (lf 1302559) (lf 1116971880478425104) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 1567320846489067548) (lf 3162371)) (node (node (lf 24741763391493) (lf 1116985074618007586) (lf 24741763391493) (lf 24741763391493)) (lf 106115557073053) (lf 1908841) (lf 3408175))) (node (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904807) (lf 131948912230434) (lf 105015105904807) (lf 105015105904807)) (lf 179226167279687) (lf 2072821)) (node (node (lf 100066162573463) (lf 123152148201476) (lf 100066162573463) (lf 100066162573463)) (lf 93091568025198314593337380) (lf 1810649) (lf 9445881521099734106334)) (node (node (lf 18144022470681) (lf 83569729093656) (lf 18144022470681) (lf 18144022470681)) (lf 136902151184537) (lf 17114587295) (lf 3383707)) (node (node (lf 10847144912193109418018) (lf 810743593928343586) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 35738356146207) (lf 16175145161) (lf 3522871)))) (node (node (node (node (lf 1237129) (lf 3408201) (lf 1237129) (lf 1237129)) (node (lf 8560118009301034123428) (lf 1116991671687872546) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309487) (lf 1957999)) (node (node (lf 9346855575561) (lf 3441009) (lf 9346855575561) (lf 9346855575561)) (lf 62125695672361) (lf 6241787981) (lf 113643749955258445950943288)) (node (node (lf 7969822186296669536392) (lf 94560953057284) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076626847213796245654) (lf 103367511432038939215052822) (lf 70926889394241)) (node (node (lf 88521357631633) (lf 1144000075715067932) (lf 88521357631633) (lf 88521357631633)) (lf 33539064504365) (lf 9445746397716005191840) (lf 3473689))) (node (node (node (lf 40134925950981) (lf 3195219) (lf 40134925950981) (lf 40134925950981)) (node (lf 90673421238057828838834188) (lf 102260353220642) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 96718788228420168508112928) (lf 70926084186161)) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 1958111) (lf 17047716091)) (node (node (lf 88521223397517) (lf 756683904920076304) (lf 88521223397517) (lf 88521223397517)) (lf 66524816023605) (lf 15101272217) (lf 141304224751857)) (node (node (lf 123705863905425) (lf 774711497837576226) (lf 123705863905425) (lf 123705863905425)) (lf 106115557187765) (lf 1099008067021340836) (lf 3408169))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 1080973869248479266) (lf 61026184060943) (lf 61026184060943)) (lf 9445602264933595545776) (lf 9445818464106941382832)) (node (node (lf 98966516727957) (lf 85768752300036) (lf 98966516727957) (lf 98966516727957)) (lf 32439284441139) (lf 15101206729) (lf 9335178535360133824700)) (node (node (lf 52228882915351) (lf 711652306290196504) (lf 52228882915351) (lf 52228882915351)) (lf 136902151184567) (lf 139103322218653) (lf 3293443)) (node (node (lf 10773132750418740527108) (lf 810742494416699426) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100905971885) (lf 66527500755017) (lf 3522863))) (node (node (node (lf 11544002701) (lf 3506535) (lf 11544002701) (lf 11544002701)) (node (lf 8781505959783715651726) (lf 123152148201506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 57729259970569) (lf 2023543)) (node (node (lf 31338296188949) (lf 139646433280004) (lf 31338296188949) (lf 31338296188949)) (lf 9002857885867424759956) (lf 1810629) (lf 2105473)) (node (node (lf 35736342749209) (lf 1143997876691812376) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594008) (lf 70925010329633) (lf 3244303)) (node (node (lf 12282355879) (lf 95662612267042) (lf 12282355879) (lf 12282355879)) (lf 69823216705591) (lf 15638012073) (lf 3440955))))) (node (node (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 1116988373152940066) (lf 57727649128457) (lf 57727649128457)) (lf 69823216607263) (lf 68727060930637)) (node (node (lf 10671497359) (lf 3309929) (lf 10671497359) (lf 10671497359)) (node (lf 35737416622125) (lf 131948912361506) (lf 35737416622125) (lf 35737416622125)) (lf 99135754527523827993837576) (lf 66528440279095)) (node (node (lf 84628054252196339615170568) (lf 105559961993280) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93694038668630720082395158) (lf 1098999269854576788) (lf 70927023808625)) (node (node (lf 18143888220177) (lf 810733698323595292) (lf 18143888220177) (lf 18143888220177)) (lf 103916399648923) (lf 106389051217826615441096736) (lf 3457297))) (node (node (node (lf 1630351) (lf 3162443) (lf 1630351) (lf 1630351)) (node (lf 1400875) (lf 100060658843682) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 1648379043718676526)) (node (node (lf 82209907429028706310520840) (lf 3178869) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446953) (lf 5167947789) (lf 136905775456441)) (node (node (lf 102815008792731) (lf 105557411512324) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 66526426882121) (lf 116061638510497148122693696)) (node (node (lf 123705863954585) (lf 819741997224181790) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 23757373474) (lf 3440925))) (node (node (node (lf 9740061028098951421956) (lf 3408215) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130304812916909) (lf 105558888153122) (lf 130304812916909) (lf 130304812916909)) (lf 141300197744801) (lf 111225344864161882050265136)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 53331750395977) (lf 70926889558077)) (node (node (lf 103914386137229) (lf 864770297587580944) (lf 103914386137229) (lf 103914386137229)) (lf 66524816023593) (lf 136904298930329) (lf 141304224555201)) (node (node (lf 8265006124671624773776) (lf 864783491727163426) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665309) (lf 7986864231) (lf 3375405))) (node (node (node (lf 42332338626565) (lf 3514795) (lf 42332338626565) (lf 42332338626565)) (node (lf 61027123585039) (lf 6845726754) (lf 61027123585039) (lf 61027123585039)) (lf 1613893) (lf 204517485223988)) (node (node (lf 47832447049751) (lf 98962892029956) (lf 47832447049751) (lf 47832447049751)) (lf 12483723443) (lf 16174948497) (lf 115457138711704186634747966)) (node (node (lf 7010483411371519295630) (lf 819738698689298456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115288703129) (lf 53332690001951) (lf 3449251)) (node (node (lf 98967590600869) (lf 94563771711522) (lf 98967590600869) (lf 98967590600869)) (lf 35738356244535) (lf 62129453998121) (lf 3424565)))) (node (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826474012186542088) (lf 864790088797028386) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117051) (lf 1639378441600868428)) (node (node (lf 10671497359) (lf 3260781) (lf 10671497359) (lf 10671497359)) (node (lf 26941189333009) (lf 1117024657037197346) (lf 26941189333009) (lf 26941189333009)) (lf 7969930299079227113608) (lf 65427854778423)) (node (node (lf 119309428007063) (lf 138546787434572) (lf 119309428007063) (lf 119309428007063)) (lf 93696104730989123407757334) (lf 5973401623) (lf 70927023743041)) (node (node (lf 53328528777233) (lf 85767007518748) (lf 53328528777233) (lf 53328528777233)) (lf 138001260109995) (lf 106390194929469984315408416) (lf 3277077))) (node (node (node (lf 891803995751956616) (lf 3342667) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 12483657899) (lf 1080963973643681826) (lf 12483657899) (lf 12483657899)) (lf 70922862567473) (lf 16175194287)) (node (node (lf 97317584773263) (lf 3309941) (lf 97317584773263) (lf 97317584773263)) (lf 97318524526761) (lf 100344827939109294114897932) (lf 9187586568371679461560)) (node (node (lf 51129237020685) (lf 131948911804420) (lf 51129237020685) (lf 51129237020685)) (lf 35737953558553) (lf 53332287234073) (lf 141304359002305)) (node (node (lf 88521223381137) (lf 86867190235166) (lf 88521223381137) (lf 88521223381137)) (lf 35738221912093) (lf 1908901) (lf 3359007))) (node (node (node (lf 11342585993) (lf 3539287) (lf 11342585993) (lf 11342585993)) (node (lf 8707655931444491223180) (lf 1116998268757737506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 106115557105825) (lf 141303419363561)) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 53331750395921) (lf 114852675792889672121417788)) (node (node (lf 8117414157133615939724) (lf 1008885487810920464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 94300641436780481776877592) (lf 53332555702301) (lf 141303419248833)) (node (node (lf 417827) (lf 1008898681950502946) (lf 417827) (lf 417827)) (lf 106115557138605) (lf 7986798631) (lf 3506477))) (node (node (node (lf 24740957888517) (lf 3228003) (lf 24740957888517) (lf 24740957888517)) (node (lf 91277957943850287122137102) (lf 139646433067042) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1646789) (lf 2040053)) (node (node (lf 100615985504407) (lf 109958008471556) (lf 100615985504407) (lf 100615985504407)) (lf 64325255864357) (lf 132506252353681) (lf 141304358953183)) (node (node (lf 8191210140627843072142) (lf 83567984263192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 136901614280857) (lf 17114603743) (lf 3514795)) (node (node (lf 56628540153895) (lf 1116987273641295906) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211759) (lf 13282160193960348811304) (lf 3424567)))) (node (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222821) (lf 1008905279020367906) (lf 101716705222821) (lf 101716705222821)) (lf 106115691307167) (lf 16175177901)) (node (node (lf 1433743) (lf 3285391) (lf 1433743) (lf 1433743)) (node (lf 62125695688721) (lf 1144050653250650146) (lf 62125695688721) (lf 62125695688721)) (lf 8560262142083443753096) (lf 17047675062)) (node (node (lf 6789122479188201341064) (lf 85764188897284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 135801968418967) (lf 7986667591) (lf 70926889590849)) (node (node (lf 53330676293657) (lf 1080949679992356892) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026805) (lf 141302345474209) (lf 3375385))) (node (node (node (lf 40133315338245) (lf 3490125) (lf 40133315338245) (lf 40133315338245)) (node (lf 90673421238059478307651620) (lf 864793387331960866) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 96718788228421268288241696) (lf 70926084202545)) (node (node (lf 114909770817673) (lf 3424633) (lf 114909770817673) (lf 114909770817673)) (lf 106114751783081) (lf 1712271) (lf 69827377979451)) (node (node (lf 85837127663781805736280076) (lf 684626310479413264) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524279136281) (lf 12691900407449987498008) (lf 141304358904033)) (node (node (lf 123705863938193) (lf 1116979577059819550) (lf 123705863938193) (lf 123705863938193)) (lf 68723570810925) (lf 2007237) (lf 3211559))) (node (node (node (lf 13490266249) (lf 3211615) (lf 13490266249) (lf 13490266249)) (node (lf 1433647) (lf 109956934729762) (lf 1433647) (lf 1433647)) (lf 141300197695649) (lf 9445818464107210014896)) (node (node (lf 10537345173) (lf 3178881) (lf 10537345173) (lf 10537345173)) (lf 7084346957107568115856) (lf 62127843385361) (lf 9445872513900345131196)) (node (node (lf 18144022421519) (lf 1134986279256342544) (lf 18144022421519) (lf 18144022421519)) (lf 136901614297269) (lf 1567320846287601692) (lf 3195139)) (node (node (lf 29139809902597) (lf 1134999473395925026) (lf 29139809902597) (lf 29139809902597)) (lf 139101174472877) (lf 66528037642343) (lf 3440943))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010555477762724118670) (lf 136347495612450) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 179227241136199) (lf 16980549813)) (node (node (lf 1253401) (lf 131948912361476) (lf 1253401) (lf 1253401)) (lf 93091568007182266614972436) (lf 1777861) (lf 9445881521099733975230)) (node (node (lf 18144022470673) (lf 1080947480969101336) (lf 18144022470673) (lf 18144022470673)) (lf 136901614182553) (lf 139653010940062) (lf 3178761)) (node (node (lf 100617059377319) (lf 819750793317302306) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 16175145129) (lf 3178809)))) (node (node (node (node (lf 1368201) (lf 3424585) (lf 1368201) (lf 1368201)) (node (lf 8560081976655523119240) (lf 1135006070465789986) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866543) (lf 69826572574823)) (node (node (lf 26939175854093) (lf 3457393) (lf 26939175854093) (lf 26939175854093)) (lf 35737416605713) (lf 7315529805) (lf 113643749955258445950812216)) (node (node (lf 7969822190145161576584) (lf 95660598902788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651826838) (lf 1777753) (lf 70926621089889)) (node (node (lf 106113677910173) (lf 756691601501470750) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 9445746397716005126304) (lf 3490073))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 102261426962466) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 141300197744829) (lf 70926084153393)) (node (node (lf 7674638247921714299016) (lf 3539321) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 1826959) (lf 16913490106)) (node (node (lf 86322065875085) (lf 774698303697993744) (lf 86322065875085) (lf 86322065875085)) (lf 31339638497305) (lf 16711885001) (lf 141304224751841)) (node (node (lf 123708011454617) (lf 783718697226534946) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 7449944167) (lf 3424553))) (node (node (node (lf 900812294652559497) (lf 3408225) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34637770743847) (lf 1117002666804314146) (lf 34637770743847) (lf 34637770743847)) (lf 9445602264933595545760) (lf 9445818463007429755056)) (node (node (lf 1237015) (lf 86868263944196) (lf 1237015) (lf 1237015)) (lf 1378133375302656034) (lf 16174948553) (lf 9445872510601273245884)) (node (node (lf 52228882915343) (lf 756688302966587416) (lf 52228882915343) (lf 52228882915343)) (lf 101717107875993) (lf 16980353181) (lf 3326211)) (node (node (lf 99517413531813) (lf 819749693805658146) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 66527500754985) (lf 3309873))) (node (node (node (lf 1171471) (lf 3539303) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 1080987063388209186) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 57729796874249) (lf 69827109511271)) (node (node (lf 48932092911641) (lf 92365822459944) (lf 48932092911641) (lf 48932092911641)) (lf 9002839869819446395028) (lf 2007261) (lf 70927023841401)) (node (node (lf 53328528793625) (lf 711654505313452060) (lf 53328528793625) (lf 53328528793625)) (lf 67624059232307) (lf 70925010313305) (lf 3326223)) (node (node (lf 100067236446375) (lf 95663283355682) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705567) (lf 136905372803241) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p58896 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x58a65ec3ef086532ee0408164997318742614cb79546122a65ac08b018532ce2b884c299632ebc3504caf813205ba656c7e505f1031603b80c499570b3c0614ca985f22c543cc4763913a191a3b0c7630ec20062653c023003a030a652c12902d12086450882096e72dcc085484f8a3a1dcc4274ca38ee61e82588c0f3162132860798b2e993f069c0b74c9d9542042264dc193021132661d8823e992f105c64ac09904fd324e433879e9923168c259859c991f0a5c04080aa991b006457c879898f712bc63d881c99172c044104c8995ca084a643c79d0211321628b86a2990708ac1c84c8195fa1ef263fc1f904f52dce21d8ac7958e1e6a3f2cb730fc931f6257878318f723244184c7981120acc05f4c77966e1efa63ac80b0f5604e2639c48518e32ce43254c6f847e1f243224c6d80ee02ea635c283043531a63f288c90f791e9609c87a5086d319e58182108f8322843e04c65956a1ef2631cab5113531863b387bf18bf0844004820a98bb0d8c62dc0f1023d314e3b38c5298b32e2c3254c578eea21dc2e94c558e7615bc2d04c3b8ba630ec3214b3f893e192a467cb3f119d314e3df821098a31bf46264c4f8c3e30f2626c1ef065a312e1f88b16989302a400280aa988f0fc4198843a988b1cfc2ae85a28f131e24109876f0f85310e076819b0231231e46488c698831ccc2b985a0987f2b4421b4b17962e0c3a469c8b911a530f62e9864b18772cfc43b4c398c3e30de1088c358ba61eec468887698672af40564c3198560822617c6e9185b2ac44014c2b861e30a65eb87ba979f1efc5e7823e984f045c27d811e984b185c32c4c238d46144c2c64c218aea307e31884c2983b06a45fe4c1b8356030a60cc8bb1712192a5a4cb490879305e0788bf4982b10241734c13856e30460fc8222981f19c43594c0d8b9e1a8a605c3a9046930262ad85a2980f0b4c1114c058ece1e6a601c4e109292cf62a18b3c98031d1432f4bff95c216325fec2d509ce030a1c5c38b05d12fee0fc821a978f175c5e34bf986ee04725fbc66b0a0d2fd6208831e97e718bc32e4bf18e822fbe33486b297db0ea45ee4beb8ac6130a3d7c6fd0cb91e8e3d788d10f452fa63d78be791a221725f2c23917c719343e4c7c917c3232444d4bdf95a610f25eec43d17b72b4c11a4bd991662f5e46887ea86371024171831a97ab0f9422f4bd396e61f225e8c7cd04712f3e45c87ca97930aec5e447b18ede1ec25e6c1fb04412f2e15c8bc983f2087a5e3c6210c952f1635188bf8ee622fa5e1c55d0dbd2f0604582cf177f070427280c2977b0fd413447ab8ede1eaa5ddcb9b0c992ee60fb821a976f0f640a94bb58c5a19725d9c0e10d0e04145d8c6a3175f1e7c43388bc975b1e2443388a296d32da421b4bab8c56185432a4ba789ca06f45d347ef91721fba5d4c4e503822e9e04880c2974b1dbc3c44ba386060bfc5d0c3bd05d12e7e3c58b9d914a192a5cdcb4711392e663e98780972f124c2588496972b1a243504b938e461a925c8c5fb04492e3e5c48808971b163c3268b8b90c62e26450889e970f02240fe802e8fb31dac3ec47d391a21f4a5c2c72307ea10ea5c1c3d30e5e11725c0c1bb022d2dde5bb858c96ff134c38f8b7f0d46171c2e6864b167212025bfc8b711761d9c3b5889d1042192c5bec5c909012dee2b4858c96f3163c5bbc6a316eb2d1c4304b73919222d25b8c3bf04612dbe159827e96db0acc5b5c22b04f92da63b9880c8cdb19b41814b678e3e19325b2c5230e3e2baa5b1c64d114b1dcc4524b6191a222ca5afc48f0b5a12525aec3cf06052d6e187876f0fe52d661f8872508752d5e55a879896ab022415e80ba96a71a1c3514b51963609a25a7c58f169b202c5a5c86710c92d2657686a2968f22e445b4b1b8fb22c6c21d4b45817612dc0624b1788762b4658b87ea8f4b2b443d24b1f837a2c7a5a1c3ad08692cf606c8b3c96831f4c59fc8d111312cf61b7812095432a843e04b3b8916193459cc81f166f22e444e4b3587be19b436f4b33834215cc2ce4b3185a2088a597c413063d2cb61b8811e96571244594c4f709292c9e20582b1045609e2592c67b03c60c0a591c4b90962166a590c0ed00a62c7e29e8118963b10cc3c3c787163722844044b1991a21eba58bc8d110052c5646487e4962717ec33886ae962307ec18f4b0f8ce61d3429d86ac961b11a4033848b157a0292585c0a5157a1222584c1b902a52c1e1a3803504252c16062801b01812c0e3e08b01914222ea57fc29f015a08fc3c18afd91921f2257dc0ad00321e0c57cc8c90ec12bde422851c95eb1f2c55b821295e71a043514af186622bbe34486a295db2b1c45b4aeb8d4614744598ae991a22112573c3d30e8a1b5a572c7c315c7219c4114ab395661ba2570c77310d12b7e395865495bb22843c34adb8f4a232442f4ad98576196256bc28715362b5621c8ad38f922b464648804959f0f4c3a286de959b03240854acb88762b263df8ac79172201a562c05709212b0e3c388a110c52b060c8834708792afe2428abd903e2aee45c878495731e1455bc8b90f7d2ad646487a48ff323443fc4ab390ba2ac646888ce8f9b1dac3e64aaf8b122ab63cd88b910c12aae2458aa990c22a9e45c881e954b041c551c821154322843ce4a9f84f62a7613f840b045d2a6e1cc8229046d) (ReplayFast.packedGroup 6 0x235634588d4999314a46644aaf81c62aba608c2af18211dd61f38774971b13345c64b7f8bb22dfa6e2c5dd1b89354e2a78d5295930cb45644b85830a2e125acc18516b12b063918ac0960f0a945834c1786b6305a54dc28715352c860d38b209c0f0b0c7034df9809a37e26f1c1c11bc52ee61ac8bb89baf0ac46eb4d8f86ce363a689c1a51a2532ce26e8cb2983b023c60e4ba9857a2ea218dc35106352f2e0278bca9783013c5e04b1386da2c4a0fac1cb03e907ce0e581f2961f0da458741dd839207720edc1c903b53236646810a97cf2f9c2c74b41968209aa707c74b0d65383669986a0966f0b0c0f08224903f207c59b86429c1738243214be1843616bc1114bb3866e2eca418c4af0c9a2f844184e0991462b8c2454e0783be0f3c12a4c15863e305418e4e059696163a701c2d10bee1d3c11285b50cbd341e683881e9c032d4c6ffcb750b092d4e1958b529bfb159c2c34bd58dfa0e545ea4dfb866a2bba6fcc0f1170d37de35787350d2d37d622a84410df537ce04080a89be31a4c5fa4def819e04e26f6c41108b537ae3a78d9c9bd3181c3264de78e9619726f2c3e508c5378e3a784ef0b3d37865d88108804f009c5954bb9856e2ee26efc54f1bbb040c28a85869bb7154c09c48b7916e04226ecc06b0159375e1df822b049535ee33f8d7a9bab374405387bf8f0a22e43df881f0426374e00b848a9ba3003c0088dcf84263736572848a9b97102c22d4d2b802a00346954dc9916e36c25adc2c518d92abe2928567155e04223cfcb5b0f3d371e6468db09b8b149c34284730d46322c6904dc38aca1632556caad17311da63b480189b8312943264dbf83c608826dec7310d2d36ee1108029023936e63e78db7974a02b26dac4a5090136ce64586a29b63042c28781009b5f12a409c4dad83c22f226d5c2e30601328e046816e90d321a4651810a9b5307ec0174da78ace153c2c348c989de03023fdc8c90ff5369620d8da387b2117a6d0c7c110c52dc62a38598849f093c5b88254974719c45d14d9f88321be26cec5f70cbd233640788cc9b370ac412a4d998e96197a652c16f081a32926cbc799020136563de82129b27003c1094d918026084a6c7c1b101aa046a6c6c41b02dd362e0d5816e9b13104c0b74d878e9e167a6c2c0611609360e2e882109b03079430b85f31aff19c42de4d7d882209fa6bdc5dd09ae187c383889f913e192a6bcc5f5091935de0848d758a32120a6b9c31f04ee0c841a98d7184560b9a6b7c5cb042135b63c28d6b9172207c2414d698d761b5a6b3c4d50b0d35962fa865e9ac7109c0b747e791721f9a0a7c3d5029d35861878ad1086935060f08d409abf105c22d4d5d852e188c3254d5b882210241184d59811209fa6abc3f3064a10da6aac137001a04d26a9c4c703222e6263ecc7d015935463a48d4f8be6197a662c6191989353639281991a0b193425680ac95ef178468248d191a22bda6a5c7310c5a195a6a4c36d009e08926a3c3d306053126214816e9733162c284858e84df31245cc826e97f70abc5fd4d4588d2350e245850b090935062fb82c7044934fe26b80ac9a7b0b9c1904d3b806e135c0318d2b9a5602b2619cc33091134e61cc83809a6f14442404d358cf616f23dac8970f6934ce645848a9a63122c697cae5041934b602c8c069a572af42454d298462094a693c8c9106212ba586c4cb006e2c32185c51d06161622426c84d0a392ace2b28ab30b1932ce04a84791965349616980c29a47066c6724c958c5e3252684c1f9192933d6254858497cf2b0c056486590ce21942c648458a3a1634185cbe710890b7616e830a99970c3c2e98cf50fe1235646a85cb0b92332c18748d591a61ba42e888d51a120c3a690c4890016120268fc0cb0271347624e858c91a7147437488d31091346e0fc8d19812e09fa68bc7070c853456303861f0c85344e0768d11882e32ba664c0e3008214742448cc910892d860f8833710ef174c3518b6110ed233e37488cf0c89343e1878bd997b21a8a686c4b302dd342e5ec83089a13203c3fa4d07917221842c74d0588e61222574c51d15d21e5a681c68b0c4a15ac67b4d01820e00542434cff8026005c0838cfd9546121a67dc7230d45208e3e18867104633e6243849b09111fae66487ea99ef14742e9884b19eb228443d4b018c4a1ba244fc89f16021a8a5c6c6070a9a2e325c5cb8b0b1d313e3458c4e99e7172c1064cf198e2122262ccc590b1933be1fc843a99db03bc08b4ceb87ca10ea674c299076210f2673c025017d339606a81168ed71dac44f864c99c719345c7843495af0e6456b4ce18b1a2d3421d4b6983220eac5b44cdf98ee084a5b4cb690b191dd61cb82dd086a200c3ba87eb060e146c1844cdd901610ea5b4cb6910d1336e569823e95930fbc0f5828d04122b242194cd99542042a66bc54f0b1d33565638432986307ac1428c3099a715342c24cd180d208d2667c2dd06561a243f2c2f50fca1a7a3cdcca9020d1d9e3b3879b021133360c585510b11332e42787f49993234440d4cc783762d12662c3d704a9209628985848ee71dcc4124cc380ee31e255dc10b116f02b455d879a8edf22dc45e87670ede21843cf858d198314540824cb7996e042a41ac4af0ed620d257cc01915f2207265fcadb02711e8e1fd856702f2049407381370f46)) (q (ReplayFast.packedGroup 6 0x3246464f3987a603641b383029e6f153438a8b989dff134c77f40238046309a79ac0e302093cce0f7820e9e6313d408d4f2f86b207ec6504f2d82de117c377c6ef0d253cae3838c4e9e532f3c104405d88de0172793c37100a63c960768c269cb7176c72d4f23837e3b1262cc61f0aca3162790c67b1e3f03645aec1e516b93c76331869a8c37078c59281df0b7a0f4c30d4f1b81b2047278cc19f08b53c5e07181029e2b1bfc34d4b0987aa2c22789c0ad0f0a2a9c6a14f11805a0882787c5531d3d3c363518f0b97362cfa784c41904fd3c1e02a848e9e0b392c35987350d2e316c0fd845917c13bfe38f8efe9d6717ec7594f038cde17cc1ba8e0e9e031c543334eff98463484288851716ed1b1e3e088210426005c24346c58f7a1b143638afd047d3bf601a8dd118653bee1e883029c3737447758e1a8f7f37443df80ac9df32b8477984829def0a6c1094c23954e208443088bb18453bd65a585150b193bce288858c9de322ec3504eef876e08f2776c39506053bae57088bf1845077e1b281df16b93ba638f858c9dcf0c0c180835105d13b9605688b70f1614545ff4db79b6e1f0a771c8b70a3230ca770c0f102390436086802e9dbf19ac36f4c078bee301a76ec04f19553b6e0d985a302a61bf476cc39508793a8e2f98ea29daf0f7c36f4cdf99be192a76ac1d50f131e240564ed38bd200d41a585331a5734ac6e88aba9da31a8436286c7047d3b3e06b8c429d9b150402a84929d97125c010848c9d93035c2834e278a5a1c7c7134ec786ea150c06b81b11d8b046c00e81209d8719ac1f086de9d83064c1a485331a56042c714879d002222c275fc2170b793af629e81b301ae048275dc0cf15f53ae606b8b209d6f11c424346ed88222fd422e827f0dda1a4a75ac3c107b21afa759c53b0e9a0dcc758c66f0d653abe066834302153ab60f18e6a84df07c41374aab9556161a755c6b109f21aaa754c1fb06a608825c8c3731721316e1af8c5a9adf35bc3254ea78bf23a963a68e889d471d243594c778bb607b4310821118ee2cfe59f864491930b544644ea18e6e168274fc6070e2620c255ecabd01593a763038d269d3707847354e9987ae1b7a74bc61f18e53a5632585c70d453a4e60682109d2317442434e8f87ca1182746c2d11b393a2e2e486469d130da46074b2d80a62cb2743c0730542182c693889b1d0b1934741c5bf0c91053e03b814e89db07842de40c5835e031208ac6770db9009e27685f5009a0b4c01380bf018606bc03e8d4103c2045410f802d09293a0630185bc9cff39c41094e7d8a7e17e41b48bf09cf70ecc09c4e7986ee350273bc1f906ee2f8273ac37105a239aa739c72505562f9a738cb630f8939be5d68c8e9cdb122c59c86469cd7089400f821c9cd304a40b84e6787621b3a732c1a3010e05ba56bc3e915ad398e02681bb01853986040828f0155397e3af87ca9cbb1da43d481389cb707b41064d998be63662434c8690b19396630e8c569caf188472ac60b0c8d394e0f186771ca318542de4e4f80da182c63e4e4d95ba2e2442d4e4b86ee1aba439c66910e53926305864c9c8f12b43264e4583c23312721c04f0bf639060f18bcc9c7f07845e548018666200271ec5cd090d38ee649810a9c730b546cc4e378bba218c4308821168e12042e686a29aff078c6bf4e3587b21b7a55ecabd10f938ce3e1820c9c630b540da80c09b2b1d846ca4e2f83821d342d14ce5835e3392716cb03042538ae01c810a9c5300ec1a48cb69c4f2aac2c24e259712190a711c3ef04d13886049802e9a2f179468b4e1f910217b270ec19300ca0a7c55d4ac3958602925c9c48b19162e4a70dc78b015938661a38b929c2f00dc57d4e158cfe1a8a709c2cd0cb5384603981d50ec135363af87a691870ddc359405d8bfa017424948c1859a354245cc7a9050622c656e80ac89d713ac028848e9157006c00f827a91530a6c10648a189d235e244bc2d30bee1d0c32f488f82e602b2442c07707b6095243fc7210d4921f624585c3090521ee2fa84ed092121e60cc82a5015921d63af882890e71cf4359485b85563532400c1ef0421000e40080028eff20043bf44f390b613ca413c85b104d1d7642d875c9027216c409479190b61e4242ac85b10a9211e44b88468eb7225c3ad4871912e223a40cc8971031210e4588842906722c4419475991621d62437c8b11109204645888108f7322c43dc486d916222aa3cac8b10f291f8645887e09083230c420482f918620ba24cc8c309311d5e461875690cf230c454483f918220fa416c8c110591db6460876c8eab23043aa477991821de2407c80f10d92136433884c895f219c257476590ce1d922e9c8a10ba51da64508768909722e4425483b917220ea3afc8b90ebd174e43d85d290db21fc2e9486b90fa174a425c8790ba5169e43a85a6909321cc2d3484790e2169a421c86f0b4d210643685a6907f21ac2d3451d908e147241ec84b0a3920ee424851c89e7210c2794837908213ca419c83f09e520be41e84f2905b20ec27944af906e12ba414c833095d12664148498905720bc24c4827905a12623b8c82b09311db6413849880331dc400c47658eda00623afc7650031000e3af80028ebb1d74001475b8eb6000a3acc75900051d5e3ab80028eab1d540014d73855e35ca5b0c68716c1) (ReplayFast.packedGroup 6 0x239403a8a9b0762188c1fa88dd11d623ec47e8f69024e1aec1c94fb189c23e8e23c8b2a885b00042d280b711da02d447a806109ce3e8c478808b094212ac05f80bd05060b3416982c102e6238c7b788e500ea23740d7819d11b63dcc46f8fa5085a23bc23c8b5f0a7e23e43918b4f170910b647884a70942072c0e4804504121f0c3de87bb15c62d2c57e87d3090611c42164fab8b4a00040b981a3035e237c46e83f5075e10e27d4c1a31ed13e8e27380010b4a02dc47680b511ea072c0e48031009e014400d8021009a3dc47b78f8311b614bc0cb8fa305060b34160820911c623943e187bd0f762d2c57e87d3085b07340e581c911e2128425684ab046e163c2c3842d0ac632e41354fa3816a00042d288f5032e14bc27381cb039223c425084ab1f0a17547c382090f862d2c2c786fd0e22197431588fc9f0f1694000828d05322394471862f18493e162d281cb0392000410787c319262b8c6e6c109091204be28c88f2816f02d400085a511ea018404580b711ee139c16a8e31017e398c46e8031009e014446d8f6f1f063e9447885a503960724000807511c6185c6cc88f90bd20d2c7d18f96816f022c05a80010b4a23d4030812f0062013c028801f004201347b78f8311b614bc7c280b7018212d46e68fa906660a444748d7d11c902de05b8f869f0b179c0e581c905063e127c3c04f1ede01447c185e7016a00042d288f50a5e134c01881730352237c7c388e511e2129c2558aab0ac615a42618fa18c6223f27c3c5e7039607241488f859f0e0832097c08b00021694030812f017e02f416481b51f0a238a097c08b00c21694000812f11b606ec05d82cf1ede3e841918c2701e223a419a83271f4f23e459e88e69f4300042d2808b00c204bc46d81bb01760b2447182cf1ede13147d380b511ea072c0e488f109c212b403a8f8311ba179c10587c5114a193438f8ec711f104be7d380b50002169447a8fa5025e3ea47b7412f9f56131404580b50002169447a8061059e02ec0b981a9036a237c46e8fa111ca04bc4748faf86b207ec5f0412f9f4a16940e581cf0002038420083070fe6324c5a58105025e161c2b388f29f57169400083231f5623841678be103f623a47d6c337065223e447381e317213eae05a80010b4a23d47d28fa71f5313140e581c909c223c47c184a70bce34c60228d309f4f022c05a80010b4a23d40308283017e02ec2628173035206ec0da88df11b623747ce88e51f423dbc7d28dcd066623a40fe8f9f88223e7a7d2c5a5000214944794dcd898a072c0e484e111e23e0c25385e7008a37327d1cae5041d3e860fc8be108863e7e25a827e97ff2ffc3d04f9d850616940e581cf0002095c145829111c623840f08e4517223db447c87150aa214c42c788610fde093c2d4821f044a07ec19188e901c210041834f9b8b4a00045af851f0a7e163438f88f89f3315045af40b5811602d27c8c3471f1717a410540b58b4a000403084e5016a3dec46f81cb039202fc05e828302e607040de81b711da236c46e8f731f32238c63c82c5059a23947b788f707ea3e0440487c10fb2082402288ef08f23e427c0c5a5000210cc7c5843b072a0ecc1cd83ab11f21bf438788fb11d6239c3388f8111f93e6603080b509ca02f40db8f84988b14ec6224f8d8e8e15742cf4f818d76186436b40b5809e3dbc0288f831f0207047cc80b5036e06f401884e50b4a000447688f711b623747b88f8d11c6185c6a888f90a6617a40e581c9041e3e1e3e18ae31f2e23c27c1c5a5000223ba7c0cf831f02139403085a5039a07240008f9911da23dc5828283059a3ddc47187bd15fa08dc1ca83b1075223ec47387431f0e19dc30a86de9f3300c42d2800111da01347b888db11e207242f381cb041e1f0c57185a500023e5c29488f29f07014402780311f02139403085a503960724000801b160a3dbc47788c905060af447b88e50bce08343e187c515c6229447884a11f2e191c28f86231f053e5e25084a70915206624584850a5211de23b8819106d37366e6820e9f2b2a841074f93838223227c8c1cd03960fd41358f8f8c3a188c261856f11f93e3603a88f09f171c841a4843a9f1312844784f878aba3e16478807511b93e0e62a88fc9f0312b44784f7f809e3de27bec3b308793dee04381ab01793de604482b9017d3dde0e581c90062013c7b882091edd3dd62d281cd0396000403f8089010e23945de8f6891e3169400088f09ee70c8c2d2800111b60d2419d8345065e23e447388e11c8623a27b8c5a50002013c0268f6f068a236a7b7c5a50002238246ec5a5000223727b6c5a5000223ea7b5c5a5000223ec30488f69ed3169400088de91fb169400088fc9ecf169400088db031223727b2c4e50a7638ba7b1c53b0e7e168a64ec0e302fa32727b0c1cb039e0cc47a9868317b13d7e395865c9c4707340e58e229ebb1c843514f5b8d1203941864aad8196153c55681049eb307340e4860b04713d5e13f8281056208ba7aac5590a7616625f2c2a3039a0724305806d17c93d4e1f98f518d060c2263bc29118ed3d3e1ec83d700f93cfe292817f1e7d3d360f6820e9e97324c57181070a32121a7a4caa31a413d1e71686a29e8b14fc39a86910bf20d743584f4391761a8a7a0c41302cd3c0e2a18f029e7f038c0844f3d8c4207b461b4f3b80e2))) (q (q (ReplayFast.packedGroup 6 0x10ec30e87ae8fdb02c402781730b4a000447281c1037606d40d482cf11ea236c46e88df1f4a3ebc47480e108021fb4746c5a50396073c000832306ca0c1c47387f30196324c08247ed8b4a0004472804f059e3ebc474840101c23e9446e81cb039e2f8401280bf0fda23e419b83070fe6324c08280c70196239c03e8ce78cf62d723f6cb910173078403e40b3859e013c2fb8e8d0b6a185c10f807d19cd02c602785a50002239403a81cd039607240e784e709ca02e405988f711ea02c437e87250e321c7c38688ed11f623e447e81bb036a06a4722866917220dcc2fd88db11ba237c47186ab03c619f434888e711d20ed40708401062208d457e87ec816300042d284e511ea13847c18fb7016202e4262804f02e623947d688ed202240647b4819d11ba405c1f788e903f603cc80950178876405c40550198b4a000467088f2a0231694000832317c207ec4748331064a23e44738ead8bf63ab27d6c0010b4a02c405c804f02e623940e581cf037606d40d488db11ba237c808901303f623a4070840120323eb418350198002169427288f509c23e0c7db84c50fe6405e5a5858f202b153c4785013896200ba808c02917c20d6407a500f836a01f2806c4c911e1402e20d86faa01314442c350079d8e01f2802cf251ed1400e1eb84609f13237403b8f889837021c60d50019d7a23727ffc0f5005d358e2b98d629ffb072c0e783ef01ca0c1a7fdc3470e46179477587c504e53fe63e187c5169622942c784a90c993fde3e187c515c62d2c452864d095212947facd370b0933861fa856719c12d365a6858c9fe715bc2614ff18ab2168a7f7c1cd0392183411c4ce98e3a0d140cb8ce89fdb14cc2a6817f098e1c542c74feb8ad205fc2c44fe98ade167a7f3c53b1d453f960e681cb03920a1410687c30f7a2b8c57e8239093e12942454fe38ace16227f0c5e30c993f7e29c8b969fbb17542fe864d09923e0a7edc53b0e661ac27ecc56f1ea93f5e0cb858e9fab139429d87331fa715bc2cc4b9d973a1f127e8c051092d37f60bf8dfc9c0b3d64266854f1c0a1f3a738c1cb039200c40288f830bce1324738820c9f9f2ffc08244978bf2125a698c1cb0392179c2978d309f9b072c0e48031009e01447b78f830bce08325a0c1cd03962d043244fcb8c2a1cf432a4cd9839607240228cd9041d3f2616680c499db0d7c6764be9901a10da0b1c56916f62fa40b14fc790661dc25bdc70d16f53f163d081049f13139c7184b4f8e220fdc1c94b1b81e23392588c089058202fa3b5c8610fde0c1a216c2a71f6509ce0e581c9054e082a086c2b904fd02de47880b5894212ac2c74075816a01842d2800111ea02dc476842d11ee1c947c4827300ea236c7b981971f4a043414a82a70542239447088e303f2013c7bc81e1043e16a412a83950ed52a6e0fc85a5000221845708b47101a1a8c21b867d07ca0fac1f38f6911d203cc6b9476b896a346c47883e509562d3c21b410d816a00042d288f500ea236c7d280b711da065c139842d11ee3e243928061021a022c47880bf09563ddc6d0858e892f14fc24b410d816a00042d288f500ea236c7d280b711da065c7b98273085a23dc7c484e11f063ed408688e0872707340e58b1b04d504367c487250b4a000425a88f1095a12ac2c7886315c22e2440686490c9a10ec2f183e511f2346c47283f50c460fbc7b488fd11d21a441b08b1080eb09cc05a80010b4a23d421688f71f1202dc476872500c201340458b4511e202fc0b981af095a12ac27084b111ba3e0c03a8fb711c6163c4318b89021a19342ea85e70bc6238447c81e106ee39aa086c5a500020a5415388e511c207e40868be084e702d400085a511ea10b447b8f89016e23b4392806105060e4c46d804d04e623c404584ad09562a6c7e1847909623e0c05e88f302e6150c5cc88f910c6178c3b54fc38b4a00042a188f9068e0cc447088e901e236a254dca9b016a00042d288f5016e23b421688f71f120e4c46d827311e20c8c026872511e63f0c08f812101e20364474832511cd3f0e25584ad050602d400085a511ea3e240b980b9035e2e645af88dd10c63e0c03a8b8911c619341628e438bce3dba54dc0010b4a02dc4768f890726236c13988f106460134015811f023a06bc06c88dd11ce01d419c88e3058a2382139c5a500020e4c46d804d050602d447a80b711da10b447b872500c2072472181730322061446e8f69010e03b405e84e11f0612cc25888f102d205bc01784ad024e0f9413988eb11ca2a6c47182c51ede179c7dfce711f652a6e1cc8a9b15a610d2721c5a500020e4c46d804d050602d447a80b711da10b447b872511e212ac7218f6f1f7e218c7e0cb9911e53efe2d281cb039200043e08fbd9f66082c7ddc8ef1f7317547d84e438002169447884ab095a022c1c988db009a0a0c05a88f5016e23b421688f70e4a01840e681c9058a0ae447188e500ea23740d780bd09c23e0c7db858f10c62b843e68b89101a08dc326843b0752178c1f788e711f223a41b58e429f6f1694000852111e53ed62f380451f093ece0e581c90bce082a1c9c0010b4a02dc47680f71ee602d447a8fa5032e0a0c21688f70e4a072447884a1095a12ac2c7886315c21f043e68b89101a3ddc3268649087610f42ea83e5072a3ec47c185e711c20b1415c88e3045a) (ReplayFast.packedGroup 6 0xb343918b8511c64064404849f17a12fb604588f109ce02c42d28001025a153c0b088f906962fb47d584c711de01447f5c0c3017a0b3403e4bed811602c42d2800111ca072c0e4886315c21f044068209170a00c45fe88ec82c303dc47884e70b4a072c0e480010f5e3e0c02284c71f56218c3e087cd041211fc7b988ec8163169400080b11ede058447681c1037606d40d488f511b6237446f8fa517da0c8c1a58333067e23e447488e70ce2408447b84e70be611fc3a58e390d561f3c47886150d222d2c2a78f6d11fa1c0c7f550218b4a00040b088ed0376236c0588f6f17da0d2c47c81a911be06d446e81c111ea23c42a787ff203f23bc80ec4e10f5d1ffe2668fa50b4a072c0e48001008a179c10687c316961ffa7dcc47916bd384e2f288f9092f11bc24b4bed800216940588f6f02c223b40dd88db039607245f68209008a23bc0188fb904152fb62d2800102c223b40dd88db038223d47d280b11ede05cc3e18b4b17da23e470988f70b4a00040b088ed0352237c0da88dd0376236c0e088f511e2153c7d584c7203723bc7e8c0511f7717d47d84fab9f4a169400087fe9c27179438f88f11a9f13347fc4bed8f7a2bf43e18b4b0b4a00040b088ed0376236c0e088f51f4a06a446f81b511ba11fc47b88f10a9e13343ffcdfd11e511fe03a85a5039a072400084e70be638e430286170472238a0b0c0b11ede05cc2d2800111ca05844718bed0ffe384c1fa8f690356067447a88dd08fe1f04404843d15821bf47d5872511f223dc27382cd1a9d11fe2d280010ffe02c47b781cb039211fa7d4c53f0bca23e2709c7ff17da02c47b781730b4a00040e581c9086620243e0847f9eee082c23f8fba9acb3ec447747ff97da00042d2816111c602c47b7817311ca01d40e681cf06463dcc1a3832d067206f40d181af11f223a447388f511be23740f2867107ea3364475812507021ffc3d59015026d336617183c505f52fb600085a502c2238c0588f6f072a2fb41918f73068e0cb419c81af11f223a447388dd03ca19c41cd82fb05c623aa5f6c0010b4a05844718e1317da33644048d6511dd384e1ca85a5000223941f783f507d20fdc4748f6911d623f40ce88dd07560ecc47388fb03ca19dc17186190d760c0428086dc9acb138400085a502c2238c0b9843b1fa21bf47d588f7059a359266ccbed101200042d2816111c602c47b7817311ca07340e5847f0f761f4c7d48cd904d610ec30e86fd1f563f4447b84e71c253f460b9843b0b4a000439288f5036e06f446e8f8111b53eae2d280010c2e186447b871b1ed936ae0228fb7098e3e1266cc39502e6169400088e507de0fd41f488e91ed223ac0d5819d034623d446e88db1f6e0eac1d98cd911ce23ec06381e50cee36aa7d4c0010b4a058447180b11ede05cc47285d50bd2179c47c88f709ce185c166865f0dfa1cc421d8daf87ee23f223fc0010b4a058447180b11ede072c0e4820b041210b42ea804508fd2fb600085a502c2238c0588f6f039607243e08f77041608242ea8fb11f060114216847f91b623dc0de84e70c2e0b3447a865f0dfa11fa3f6c46f0b7911fe0e581c901623dbc104820b02e6169400088e5008a11fc7db88db20323ea20b0c1730b4a00044728075039a07240b08395075e0ea41d8839911ba239c47d88eb036e06740d7867711ea237c46d8f731f4a0fd43f6843b203220243e68239093e23c23f6c5a500021bf4392871111ee23f430a8d6882c302c47b781730b4a00044728075039a072c0e482350f961f3455b880902c210f4219820907ea3da40d581a311ea236c3928723008a23dc47c88ef09ce1ebe2378fd082c31f3440480b11ede169400088e51ee60d1c0de8fab11f223d437e871d0e221c9447d88fd11ee185431584e70be61952058c1730b4a0004472804f01621fb4476816111d21ebc47b8bed203636bc7b99011037a0b1447a88e30e4a3eaa80dc1fb009e169400083951816238c0f082c517c2087c1a985a911ce09541d5901380ee23726d7c173016200042d287ed11da05844748bed0f5e23dc472843d08661c941fa88f503563da2605c5a500020e541d483b10732239c60588fa97db1ebc03a85a5039a072400088090f9a2fb416288e3047208d45ed8f6b072a0e644738c0b8cee23ac0f1835305c60bea5f6c8090fb23dd440587ab17121f3400085a50f5e23dc0fd804f00ea2f8405f836106be0d4c47c88db11ce1c845ed88e303c201dc10f88f111ba3f7406583ab1b5d2f6e0e681c918151ebe0fd804f00ea16940e681c9000217dc1698c072022087c1a985b503c2239c6ce88e30dfa2fb20b0c0010b4a1fb447680b102e623940e581cf07de05840db819d035e23d446f88db1ee603841838bd710062e145ac88f911ee17cc16987ae82c300042d287ed11da013c4728075039a072446e901311ee05847b99011037a0b1447a88e30e4a3eac1d78bda82c300042d2901311ee237447287ed11da0fbc0b981cd0396073c80d88db037a068c47a88df16b21c94404880b100e1f645a587ef04d20c1c0b088f1099a153c2c5501b8b4a000447283ef1f02201c3f78ffd11e53e062d2800108663e041d788e2a027169400081cf11ca1fb447683ef009e0b4c80881cb02e602c42fb87af06120c1c7d6c51b11e51ebe0e681cb0fe22f5c3ec880304d6)) (q (ReplayFast.packedGroup 6 0x38c46d4e678b4a000437e871908ca0f6447d4b678bc62d9a3eac0010b4a23b409788f70162239403a88dd1d1e1f6c3eb87d50fba2d2c55b8afd114a3f34478808b17fa3d647c188e309920b245df80c311ea12cc2a78fb71cce23847c888f90bc61c7c59f858f0c46062c0bc88fd11b63da40768d8c9ccf02c45fe8f830002169409788f71d1e1f5c55b8fcd1cce3eec47c4e8f8b4a00040588e8f11c23e4447c82cf009e3ebc47488dd025e23dc478808b17fa2f045a28edd1f0623d403e84c50966178c2a78fb70e3e3f94191837111b6062c2c78861168e2bbe57788f29fcb07842d2800111ca07340e58b3717c216a40148fe508b609341f2823104d6103c31188fc9fcb23742d2800107ae0efc7b68129171a05a40bc88de9f230b3c0278b9106e617ec0f08223004a01f405d4e8f91ba16940008e8f11f2407c00085a5025e23dc8068fbb0f8a22947c888f09f7700042d2812f11ee179c05881cb03923ecc1068031008a3fbc46d4f918002169409788f70bce23947c888f50a9e3eac31188fd1fca1934305860711c623ec1648fba9fcb169400088e5025e23dc31188fd1f6e179c05880750e3223ec7dd82c911c63d647f287cb0062011455b88db1f663fbe59e854311ce317419388e89f773edc00085a5025e23dc2f380b111ca01d43ff83d71e9e238c5a280311fc91ffe39a85a500021184232841b06ea237c3ff88da9f5700042d2812f11ee02c447281cd039609ac3238b3f07ca182c30386fd11c623ec16490029f2300042d2812f11ee02c447284e50a7631543a688fd1fe2188c7b68701167d3a3e46e80010b4a04bc47b80b111ca072c0e485e5011623c45fe8f830992399c0188021009a083446d87c30f8a14cc1a58ae3114a3ed4245818b094a23d432384e51f1d399e47880010b4a04bc47b80b117fa3e0c264808b0bca23744728e6705922efc47a854f1f6e1c7c747860711f60f5c7c88b3f0c4623f4397846108ca106c19188df1f6605e47fc4f918e3e3edc2d28001114622745a58ab70b1e3ecc0bc8323066a3da422d841311d13a3e7db854f09921694000864d114622745a58ab70b1e3ecc0c581790646401446d4e6791e200042d2812f11ee02c403a88e300fa3d6430580bd0fa213944528b6711e92ff6045805109c22e1606180bd059201f259ac6770dbd2326348832082972bf411a412f89ce02c42d28001011604bc470804f1a4904be04588f109ce02c42d2800111ca04bc46d804d17fa030c05e88ed059a01f40a588f5166a3e0c7db84c7119205242af84f51eda0484621871d0646237c466c185203123262d28001025e236c59a8f83029623d404580b109ce013405e80c3059a01f44718bfd11da01d446488cc966b01347dd48cd91e2169400084c7170a23e45f68b350f9e1f444668e671eda1c7430683b1095e1b4423386610a863b22733c5f30c2a19a432a86df20421b5259ac5a5039a0724000823917b63fbc30288e7166a23ea5c2cfb70b4a07340e480010bd205843de87c515fa22fc11c82351fde3864302839511f6198436f48c9800216940a588f5011602c4273812f11b6013405e80c3059a01f44718bfd11da23c44728075039a07247e88f831f6e232411a8bdb1fde0e541cc88e711f623ac06a873d029a23e4093834711be06145c248c991e2131c7db86fd0b4a07340e580010f9e1f2c3e387d116962adc3e988cd02c223e45f6873d0e6216147b688fd0c1a399c1fb86e304d505860e581c91f21052e04580b109ce1694000812f11b6013405e80c3059a01f44718bfd11da23c403a81cb0392379c7c48f830f962adc2ad814b0e923e4447c414b8a7a3242097c08b11e2139c05885a50002239403a81cd039607240b088f51bce3e0c7d5812f11da0b543a788c92046238c03e90250c0a16a411c865d0f8e187425e87d31bc609ac0a58e8ea04b01142d280011b32197c47c85d50a663f92811c0010b4a058447a80b111e2139c6f38f831f5604bc476874f05aa3e1630b8f678cb612f46f184f50b4104be02280f709ce02c403a85a500020d147bb87c30f7a324c5718afd1f12238c30b82cd1aa22c1447c80770a6617a47b381091f0a126c09784869f1316940e681c9000208e411a8bdb1fde18141ca83af11ce23ec7c488dc9f57139c00085a502c223d46f38f83008a022c47880b100ea07340e581c917fa030c05e88ed059a0d14471807d04121ef457e8239046a2f6c7f78605072a239c47d8f898cee1d0c5e14de780a22f4623c847f8a722d7a0b0c5a5000205847b4847f11f22b4e80d8fa5011623c42d2800111ca01d402285e915963f940cb818b11c63e244764acb86962f4223fc4e700ea16940e681c9000217cc23f88fd0e6218ac32a8b4f0c0a185c30a88ed11c63db411c8ad319d111fe27387af1f0601142f985a5000223940e581c908fe2d3c4768197068a0fdc3888acb04112d3e16a8de688ff022c27380b10b4a000447281cd0396187425e8b4f11da0b5423f8ca70f8e05bc3e983e504d52d3e0cb8345169d2fb62f988f10b4a0004811416191e2139c2d2800117da23747d588f90be60584811c54b0a9a23ec33486150e7a1b5476f865520430f3431586c09f5705fc7d288f106962e140288f8317a317a46d54b85811623c427380b10b4a00044728075039a07245fe80c311da) (ReplayFast.packedGroup 6 0x139c2fb862b0cb902ce00085a501062384013870d0e2223dc05988ec8107009c37e80b10506169400088e5051a0a1414888ed11c623dc30b84e70cb6366431588f90e1223f2013c08b01620a0c2d2800111ca009c1468285052223b447188f70c2e139c6cc8e6311f2236c0418ad311e9020e2d2800101622394013828d11da0a4447b84e705060a14471861703821d3c7b34027811602c414185a5000223940e581cf11c2013c09788f709ce17dc06180bf02e602cc47682872022238c30b81e100ee367432c821f11ba18ac0fd88fd11d20fdc01388f50e921d0c47c8f6d1ea60ecc61f402780021694470812f11ee02cc47688e50bee139c0588283050e238c30b86590c5623f41fb808b009e02fc03b88dd1a82404406188f10106068c013836b11be3e0c47385691f6e131c5b4408391e2022c058828300021694470804f025e23dc27380bf11ca02cc476828711c601dc46e854f0af217dc30b86590c5623f41fb81e1043e07ec474861d2022030c04d81cd0396073c46d81c51f4a055409f88f91ea63d843f887f30fb22d2c1388fd70106131c3be886f0bdd04fe7d285a5000204bc47b85f701620a0c02788e5016623b414388e303c2087c0fd88e909ce022c05f807711ba4044061817311e235243d788e71f06131c47980e5155902ce04580b10506013c27380bf018606d4059807d08ae3502097c04f011602c414185a50002239414a828b11da238c5df88f5025e01dc46e813f02e6062c0bc8edd11b63da425980ed194904fe47880010b4a013c04580b10506239414a88ed177e23d414588e3025e01dc46e854f03c22e4447c84cd1f5e23a409f8bfd1f06178c7db858f10c22d1c16c8371043600a461342d98b4a000446d833715dd051e34488f2827f169400088e50396073c0dd81a911b6237c0708fa5066e10043b5858e825f23c400085a5011602c414188e5052a23b45df88f5099a02ec0b981bb036a06a446d88dd1f3a237a058c0b1011604fa058c1470002169409788f701621bf4392871b0e4223d447d88f909ca14ec7f8413f85b2237409f8f6f028e00042d2812f11ee072c0e48ad711de014427088f11bce1ebc23c88f511f22d7c0c884cd0bca0d1c28f8ff904152b5e00085a5025e23dc8068c450f8a229409f8f6f0002169409788f70bce2b5c3254c45827e3dbc00085a5025e23dc2f38147016209cc7bb81611ee60ce47d34ad78002169409788f711ca23c431188fd027e3dbc2f382d911ba051c05887c30f8a2b8c452864d0c0e129447d87ff11ea13947c7856f0e5a11c42d0851f09011ffe0c88fb71ff10b6609f8f6f0002169409788f70ffe2b5c47a82d9098a13847c185e71f6e23c46228fb31fee23ca622c0010b4a051c09f8f6f05b223c462284b1011602c41918f7306723f0c09080d511cd0b66478813f028e10ac09780b101160b64622c0010b4a04bc47b8ad711ea13343ff813f1ede01440268e711f06236c2528d3095af1ffc09f8f6f028e00042d2812f11ee02c44728075039607242728ad711f6311447c85e5068e082c3de87bb0f8a2bf43e988a51eea23c47ac8b3f11c63e3c03b802101792b5e27288f10ffe04fc7b78147085600042d2812f11ee02c43038e7101160b6605e80c300ee0b623ffc1470002169409788f701621c9438d872111ea23ec47c84e5188904fe0a380010b4a04bc47b80b10ffe3e4409f87250e361c8447a88fb188a23e209fc8f10002169409788f700ea02c4027808b0ffe2d6c4718f590fa222943e78b4b0c16051c4728fdd1f5623d4266813f0c92188c7d888fd1f063edc5b38ad711f13eae7c888f10002169409788f700ea02c4027808b0ffe2d6c4718f590fa2229430588e51bce3e0c26486490c9a188c2f188fd11f2156c7ea413f8002169409788f711e201d4058804f01161ffc5ad88e31eb21f44452860b1fba3e4405e814711ca13340c281970c923da446d862301da3ec447e8f830aea2d9c0b488f9027e0ddc08b4f9191e200042d2812f11ee01d4058804f01161ffc5ad88e31eb21f4445287cf1696182c0a388e5098a139427088f51f061c945b38fb70c9223e431188fd15ae06140cb8f6911b603b41bb8c2695af16940e4800115ae163c475854b0a9a23ec1e6867516371ca435d86d88fff022c02781470002169409788f70162239446e87ff11c60b140619011098a139427084b311ea3e0c39281911f6e405c46683e507de3da447480f302dd1ffe46e808b11e2013c0a380010b4a04bc47b80b100ea08cc03e80bd09ca138447a8f830e4a06447db8e048fab03cc47441478faa00042d288ed025e23dc05888e500ea23c40458147009e01440268fcd1ede3e0c46d87bd0f761f1426485e715fa1f4c4528fab1eb2188c47188fd059201dc1ea80c109ca23d469884a3094a1ffc5b388f8828f23c43ea80010b4a23b409788f7016201d40e581c9028e3dbc74788e31eb21f2c55b8f9111f217941058323066a0d2c1a088e911b62c6c4734f918b4a00047dd901e9d1f0b24733c0771689051e04588f10faa00042d288ed025e23dc05888e500ea072c0e782cf1f5e3b745e08b5b168a23a426284e111ea238c7c18f590c161f2c3e887ef114a2d9c47c8b9106e617ec2dc8be10052399c324862311fa1cd423184650d560f9420d81470cfa237c08b831111e6)))) (q (q (q (ReplayFast.packedGroup 6 0x23a40e78027080a23b420088e105721fd4044804f15a60c1c5eb88030fe62d2c47880b111ee3de40618173088623d47d284cd0e4a3f5c21d854f0542237403b88e295a716940008aad81ca23ca3fac3e507e63e8468d47af9f4a16940008ae3169616347eb865b8946120428888f28887009c00085a50802238415c8089009e030c7bc840511da043447480b111ee072c0e78c1b036e237c03e83f101c207841838bcb0fea17542fd85fd117e23e47c187210a6610b657888f2880300042d2840511da23c40138089016223dc1538401085a00c402880211eee3e0c3e187c50992179c57188a50f5e129473886470e1e1c9430e88fd1fe623d2216c4010002169420288ed11e2110c21644018002169420288ed09ca10040cb88f4885b000405885a511ee0a9c013808900ea030c15988e31eb21f2c55b842d04e6384c47744438002169420288ed016223dc15388f102e610042218f690356067447a88dd1f4a1334392854f1f6a3f5c477886308f21f045af8fa904e5110e00085a5080a23b4478810d11d202c447b802700ea072c0e783f101c20c1c3f88bd70f9a200c7ac8f8111c6330c46e440591e21694000810d11d202c447b81cb039e2ab447a8fa5099a196c0b981b50352237446f854f01c210147b78fb5080223bc028847916be14fc47c871f0b1e21843f78147061910162d28001021a23a432d81a911be03840da88dd02e62ab447a8fa5004e0af4044804f03f22f842218e8d04fe10147d0465b8002169401382bd021a03dc0448ad311c2013c0fc8edd096212d432d4ad38002169455688f5004e0af40448ad3018612cc25a840102fe3da46888029192d2b4e00080b10b4a23dc4788aad11ea13347d28027057a014400f801d1f063ed40bf8f691a2212f464b4aad91e21694000810d11d202c447b8027039607240e78ba9178200c40288f6f1f06179c264820f0f861eec5718bd711e60394294830d0a2e122254ec1cd03920a845ee4401800202c42d288f7098a139427088f51f063e947da410d804e07f400080b10b4a23dc20088e1009e0ae45f0836111f204342ea85e3043e23bc2dd84e1115711e4562410d804e02240fe80010b4a1004470886f11fa02c447b82b9009e3ebc4768be106c223e4390835311ce23cc29586810d462d1c40388ab021a0f9420e842311d6237c1cb817d086d22ae00080b10b4a23dc20088e1004e0ae40278faf11da07f45f0836111f21c841a988e711e614ac044886f11fa1a0435188bd192622ec5c488f10c3a12d425d8b3f1ef2030c6d482a102e6037c471810500ee032c46e486f8c621094086440191e2009c0fe8089000202c42d288f710de23bc02884e108f22e1c5af80f30a3e14e429f88df11e623d447c856702fe13342f28ffb0e3e3e6c4768861057a10445a3827f0d4618c4200486f91e2009c0fe8089000202c42d288f7039607242f380450992083c3e187bd0f8a2b8c57e88a50f5e12944378283053a0a9c47188ed082209fc30e86310c86219447e486f804e07f404480010162169447b80751eb2238c159864d0c8e187413f8865084a23f2432c6fd0b4a000438387010e1a1c3c47c88fb11ea23b41eb86191033156476f47af8b4a20623b5c027057a2efa32dc02f192e03d22f7c1b700f9100634088fc85b30f3c11740b1816217dc01382c109ce2f2c2da862f0cb109c6211827e82ab368410740b19ede1694000901b04e205cc00085a502aa23d405888ed004e022416084e705b2236c02681a3035e02fc46f88dd1f6e169400088f100fa18bc263854f0c2e020c32c86fd0b5e17cc2c788f915c20d1c4068401086e0e541cd838d049910062d2800107ca0fac13e838d845623aa16cc0010b4a055447a8fb704e205cc05888ed004e0b0427381cb03920d1402288f10c5e2b2c6d584c7010623e42ea86fd0e7a3e1c7b682090a9a1f0c5a58fd684e300042d2815511ea02c4476802701120b0427380c300620144010804d1ee23e0c46d819704e223e42f98fb703960724478862f1f0e131c04184c304121bf42b188650f8509c600085a5016223b40aa88f509ce009c04482c10186013446d819700a23e0c56588f082ab00042d280b111da009c04482c109ce072c0e4862f01061d2447c834702aa030c0188051004201347c184c311b617a42998571041e237c64e88f282ab009c04485a5000205cc0d581bd0b26237c46d84c302aa11e447741c58a723b2a0aac5a50396072400080450bd214cc10787c319260424097c0e311e502c62d28001004e0b0427380891cc6236c31788f101061d2c3a788f911ea02c430b86590bea3e0c56581730316404c58240b1800216942738027058218bc041874f11ea1d2c47c80891cc6236c05881b50186007c059ca9d115502c6478802701120b0427385a50002237403e818b017e2b2c02888ee8107196c2d4865c804f169400088e501620a0c01386fd010623d427280b311ee04bc7b7828d050a23b447181c11f0904fe12684610dae0e34118412f8002169405988f7010623d427280270dfa02c414188e5178236744768617050e238a059c0010b4a020c47a80b111ca0a5414888ed17822382041c02701620a0c2d2800111ca020c470804f016623dc14a828b0e3e23b447188f903c22e42059c0b311fa00042d2808311c2009c37e80b10506) (ReplayFast.packedGroup 6 0x23a46d582e8822b3d8430c80270002169446c88070ffa07340e78173031a06040cc819311ba3da447a88db01da3d9476b814d11d6048c04a857102de0f9421a8383072e1ad408a88e69ecb1694000802711b2064c46d818d01ae23727b0c0270002169446c87cb11c63d6e20f88f09eb307f413f4ed782e606040a681271ed13ab619185a500020d141a488e11d5a23e2746c5a500020ce419d88e111b6014c8084e778326236a738c6771dad384e02988da9bf30f640dc86db08c2102c20c86c09b570fcc35d88fc9b430c8c2d28001044217ec47c8349067a236c47380d507be0c0a1e2c3c505d1359601880ac9a631aec37c4c6985ea31a41044d1f80863e0a668c18d1ef9330e30687ae994b07340e48069077608d223bc5e908ed31b60e581c90baa17d41058c6d1f053276093816c98db010c61f4c45808602b261fcae508ed30a60c38d1e97fb07340e4829f076208da5eec7130c9911de2d2848b090a149c23b4b878a9a163a5b4c56f083218c439d86f896ab15bc20c86310df109ce13982088f5f07340e487ae95df0dcc3594ad790c21e140ca8ad3816a02b254dc55b0a0d1ffe33182f48ff7083c63482f48feb1c0c2c247af80da08e23b5c6150e8a125e32f84b50cad110e30b8254883f01b47ac4405839a07241d78cd0878307340e48069076a08d2139cc290619090638981638cc61a920aec1cb039e3d6a086c689061902c62a98173027101d62a18120804f00042d2802702ba0acc47182b91ede0af44768283021a236c02680b111ee01d424b88f11eb21f3c3e58b4b156e110c13988f906460cb419c88e911ce37e40788479167a33947c181bd11e6237447a87251aa505762d28001021a236c0268027011202c447b81cd0396073c0b188ed080a090415388e103f22f840f0901106ee0dac1af821f11f2239c47485d50bfa1c847c18ba70fea23c447a84c91f6e3d8447e86311a3610a420f88df11d606141cb84371536201c402858d0fde1fec183815d0701090620280010b4a058c47680b111ee1ebc7b7824103ca2b4c4738f8306721ffc7d942418002169408688db009a0f0412087ff1ac909063d78f6f080a1dac00085a502c623b408688db009a009c04480b111ee110c13988f906460cb419c88e911ce37e4338824087831ebc7b784050ed600042d2816311da043446d804d004e022405888f70b562b4c7c187ff04e60c8c196833911d2239c6fc8241897612c41e080bf0482036418147ff80021694013810d11b601345d388f51f6e10143b580b111ee23c4266816311da1c9404487ff1ff223740b98c6c95a71694000810d11b62196026880389c211e47cc47af880a1dac00080b10b4a23dc4788027021a236c0268ba711ea13340b188ed0e4a02240fc8be103c240441bb836b06be087c47c88e711d217f43fa8f831f6e3d8447e86311a3610a420f88df11d606141cb8a9b19c612a42c7476b804e169400085d5092e38fc47044978b4a000408688db009a02c447b85e70bca23bc47c84e1092d110e2f2834704e5101600085a502c623b408688db009a02c447b802700ea238c1508ba711e223d43058f590e4a13343e888a50c9a17547d88f830bce2d9c4708e7711f10ffe06181af00f90f0600085a502c623b408688db009a009c04480b111ee072c0e4827b18fe07f47b788e9065a3ef20b1c5a50002043446d804d004e022405888f700ea06ec731876b11e22d5426284e111ea12d47c1816311c601f430583c1045e09f463f84191ede23f42f3829d0e1a19343e48f588783102c1e08d1b08b611847b783230dfa179c14e8fbe82c71694000810d11b6009c0448e63096a058c475827588162daa0b1c5a50002043446d80270112398c2598d1311be01343b588f503763a3c46e8179096237e447484e11f063edc25a84c5016223dc1fd812504ea09f420c88fd02c6039c47942758b4a000408688db0376009c0268e8f11ba022473184b31a26237c09284b11bf223a41fd876b11ea05e4478854f09c23e0c7db84c516aa07340e7824104ea23f420c845b08c20d9c37e88e70b1e0e7c42f87fb070109d62d28001021a236c01380891cc612cc68988df024a12c46fc88e907f601343b588f502f223c42a784e11f063edc26281bb016223dc03a8b7b02c6217c06f8ab5005e04dc13a839f08b60d9c473410d804e022400080b10b4a23dc07b810d06463dcc47682bd080a3dbc199834b067e23a447c88e703fa1044338827f04ee18743d788fd11e2110c028801d1f062fd418c84c90cfa0b8c47988eb045e21942948b5d079e140422d8f6502e606a447a88df07fe2aca221c02701121694000810d064603dc7b988ed057a10147b7833311d207f4208827f069623e419f88e704ee1ebc47884b511fa02fc0618173036a06a4221807d11be0ffc1c647af8d221cd418d82d908b9110e00085a5004e022407b810d1ee623b43b588f51f4a0af419184051ede0ccc47481fd082209dc13f80b111ee133425a8631097602fc06188fd005e06d40d480df11ba01f446f8163045604944754405804e013c200c1f917c1043601380010162169447b81cb039e043447488f1080a23b420088e1009e0ae40fc87f515a60c1c3f98bd71006110c26284e509c223d47c18725032e1ebc21d85d50542087c0f088e28887072c2d28001021a)) (q (ReplayFast.packedGroup 6 0x169446c86dd01aa3db41f488f5022a01d41c743e98c0e232c44e88610e3215342c586cd0c92158c35a861d0df10e3e00085a50f96009c46c841f11c61b743c2845d08be0b0c1588f6f071e23921e5c0270002169446c87d704d210644724075822a1cec00085a50f96009c46c88f1083e238c06a8f6d0c0e16e42d886610dba232c3d38785072a0efc1e783d50d7e239c46e807916aa154c0358c29049e1b44056813911b6113c3898031018e01d447c41158e7600042d287cb004e2364478841f11c616e42d880d5022a0efc1ea84490d7e01e45aa824e822b009c00085a511b21b7406a8f6d11e2181c1cf873b0f96107c4718115037213fc648439f81aa3db444e85a5000214ec29c88f91f061c4c7f0411591e216dc2d585b90b62009c00085a511b21e1446e807900d6095405682c300623dbc7ef8d1e81ab009c00085a511b23d8430c811511da0f5c36e855d11fa1cbc06a88f50ab219d436f40d58cea00042d2811511da009c46c86dd0aba23f43978f6107ae186436f80d5031e157c46e40d58002169401388d9022a1b742ae88fd1ec2186447683d70e5e1b5c35d88eb0dbe152c2bc88f107961e9c06a82b104620fa412981e511ce157c46e86eb00d60e7c38f8c2911f20dd446d43e9804e157c03c40d5804e00042d288d9022a1b742ae88fd1ec2186447683d70e5e1b5c35d86df079603543eb83e911ca08c41348251028611821f4c61907ae1cbc36b86bb0dbe009c20c8631012e118468d8f57003e0fa47b785790b4a00045e688f90e3e1baa5e6c5bb0b5e1694000837511b63e947da88ef0dcb14fc5cb46dd89a223c22aec3cb1ec200042d2811511da0f5c30c802711b221843c286dd11f219a43a0837306ea1b7c7b788db0a9600fc2ae88f50e1a3e940ca858e8abb157446e88f100d6061c05646dd8dc23d8400085a5022a23b41eb8619004e1b7447282b10dca23d43a38b7b00f2095412885b904561b0436b4b7b8e8e15746fc46e58002169438380d5113a218436d86e516f62382372c707039607242f2820b0c9619343e288bf0d461b9467a88f096f700042d2811511da0f2c430802711b20dc446d81951193163440cc56511e51b7638383cb0002169408a88ed004e236444e87d7039a072c3118d5d04d6179420188e106b223a21e5cf610002169408a88ed07ae009c46c889d10c20f2c37e87470e821cbc47a88f911fa136436e86db1032116c16182b11ede23942f28d5c903305cc5bd858f1ed2067c80a88dc8db7169400086da8dbb009c00085a511b2045447683cb0e8e23d426c872f11fa1d0447c88610fae09a4472841711be060c5bd86db8a4623ca1e5cf610002169408a88ed07ae186401388d90fae0f2c13488e50562102c20c84650d821b6c36b85b907d333140a1c14300f109a61f281cd039609a413580810c463da420d88fc87973d8400085a5022a23b41eb802711b21e1422e845f05860ac40b98f6f11ca23c4268838f87d2236c01f80ad191e01ac7b4819f11b903567b080010b4a045447683d70c32009c46c832301aa0e3c47c86690e821b7c36b83cb08ba117c15888e511e20b0c2688f6f07d2236c19f88e7081314045ae43e982e6009c00085a511b21e140d881a511ba237c0358df28797102420a86c0871f03542d28001071e239c1a0834311c2236c1cdc2c3072f014c7d7438f81aa0c8c1eb861903ca19dc5ae8cd90a02052636f86dd0e5e1b0206ac3230c32009c2d2800111d2052447c832b066e0cd447388db11c219dc5ae8e0701aa01e20a4c5a5000223a419183d70c32009c33487410dbe1b5c0a488e706520c9c46d88e100a617ec59b414983ca2d7417d82e9071e094c0a48078822b3d843eb85a5039a072c000811506460e5c474832d065e0cc419288e111b623e447381e30bf6014c3348c1104422394012802d07de3f0c13586b30c461ca447e4397822a0c8c7b080270002169446c8807072e23e43908347067a0d2447088e711b6078c0fd867700a633646d08bfb11d62374472818d07360fa421c43978796186433480010b4a0c8c1cb88e703ca0c0c40c8f6f068a036446d48198bf6140c2de43978646169400083390676238446d81e1072d0f2e19185a500020f744738e8d06720cec19e83250486238446d88f911d20e5e02985fb179904567b08619004e00042d288d9100e045437e87210e1e1c9447c88fd11ea20641ca83dd07960f8417388eb11ba063421983e507d60fa41f38f6911ca23a40fe80f3119104ee2ac86de822b3d8401380010b4a2364403813b022a0e5c2ac86ea9b5703cc6d446eb8a96009c00085a511b2218447a84d91f810e5e01380010b4a23640c6819911ba157447a413b872a0f8421e818d11b904567b08619100e009c2d28001022a10f421d813b11ba0eac1cd88e711d6079433b86dd0d7623f41fb88e5045601e4129413b87ca3d8430c85a500023b5c47583eb072e0fa41f683e71ed2239c47288fd11d219dc7388dab012603cc36e86eb02e204ec0b74ed79ec2186476b86bb0cea1b7276bc3e50b4a000447e83f707e60fe447288e91ed2024c11581fd01e6049c14084bd02e136ae7b08619004e00042d288d9113a1e140f286771ce20c0c18086dd1b560d4c1aa82e306ae3dbc46d86c111f200fc2f2872d11ea136442d8fa51ff63f1a6d5c5a50002) (ReplayFast.packedGroup 6 0x1ce47b688f911fa1b6c5bd8faf11d21a0c5dc832306ca239c33183b70fc92ee62d2800100ea23dc16886a7022a23d437686fd0e8a3db439c88fd0e9623e436d8b7b1f5e23a42fb8e6b03c6239c60988e5065616e25bdc0270002169446c886100ae014c7c188db09aa06542c7858d0a9a15947e346ed8002169403a88f70d4e0b4435ac5f7092d1a9e00085a501aa238c03a88f705a217dc01388d90f9607340e486050b6a18547358f6d11e20d940368eef11cd035600085a500ea23dc16885f70c2e07841f48e6b11f20c8c1b2835911ce23a408a88f501aa1b6c47284970b73072c0e786fd0e8a1ce47b688fd0cc6100c3418d0b0d3d035601380010b4a236403a88f70bee078473a88db0c2e045447a819507d223e416888611792015c7c1853309aa157437e87450b1e03547b6455d8002169403a849711ed045616884e31bd501d601380010b4a236403a82ab05460aa447688e311c204541f4c5fb19e9045600085a5004e236403a82a311c60aa4470829711ca07e415588ed050623e408a88f5077e006c02b8f830bc6086438388fd083218c413f42198b4a000447c81e104e6236c02b8f830a660864735832306b20fa447442198b4a000447c81e104e6236c02b8f830a66007400d81f90b5216ac10c83cb8b4a000447c88f307960f3c17d824d04561bb417443cb8b4a00044738343079623a420883191ae209da1dfc5a50002078413988db03f2087c5f08bb90baa17f419188e91f0614cc1df83e991e60f2e3448bd902b90efe2d480270b4a000438988fb198a2dec03c439f8c0e1c04321427386e21ad208ac0010b4a009c46c80750552238414b88e50546238c15588ed05061b6c38f811502e6063c0ca818311ba236c7b483d506e2357a08ac0010b4a009c46c80750546238c15488e103c20a5c47282ab11da0a0c36e88610b1e152c06a88fb0c320f5c126822b0cea052206ac54d11e101d636e80270002169446c886101aa3db4478807511da1c6c13988f90aba23d40cc811484e709cc19180d51eda00042d2807511da1c6c47886dd004e23644308807073e23d40cc854d087a163c1d68fa511ce0dbc46d439f84e61b7406a8f6d11e2181c44e80010b4a01d4476871b0c921874326802711b20fa40c081931ed2236c65983771c863e0a139c6dd01aa3db447880010b4a01d4476871b004e2364430827311ea06642dc42738dba03547b688f10c0e227400085a500ea23b438d86490c3a193401388d907d20e7c0b9818103263da446d8cb301da3e0c08f85e700a6238203ac0010b4a1f2c01388d911e2107c47180d51eda181c36e889d00ea05cc13986fd0c92303c47c874d0e6a23d447e818f032a060c31188dd11b63da447283d506ea0ac46af427380ea05cc00085a50f96009c46c88f1083e238c06a8f6d0c0e1b746d087010e321c4c47e88f511f20f2c2b7839f0b4212d437c86fb0d7e0efc22f866f0d4e09ca6d0c075000216943e5802711b223c420f88e301aa3db430386dd113a193432485d50c3a303c47c8cf51ede179c477853f1b42236c1ba80550d6616dc5cb4da1804e00042d288d9032a05ec47a8cb31ed133d60f08373058639aa607c6dd113a03547b688f10c0e19342ea8075000216943e5802711b2107c471855d0bca23d4470819503c20b0c735837111b52f3634888fc8f4f0c8c2d28001068e0d2447086b511b51b7601380010b4a1b7446c43e98002169406a807511da3db438d83e90aba23e235ac05317f5157606a8f6d113a23c4303864d073e1e9a1f4c0010b4a18cc06a807511da15744718f6d0e36009c46c889d0f0a14ec1f485d50d6a02ac5e68f830bce23840f08cf51cd60abc4728c0f071e1922607c53b01aa3db400085a500ea23b438d880704ce188c21c88fd075a1ccc60788e699eb201c2d2800106460db421e83ad11cd2f3626e8b5588f2232e237848c8d6b14ec2d2800100621ad447784dd0dd711e424a46b5806214ec01380010b4a23643eb80430082238446d837703c2304411088e5005207ec08f88e9034e388c04088de8abb3db401380010b4a23643e58f6b17f90fa606a8f6d0002169403a88ed0e362274326838f8c0e23c203ac0d51eda009c00085a511b222743e586dd00ea23c420f860711c61ad447a839f07d21bf4380871311fa23e41e5856f04e61754323861d0df61be435386bf077e0e3a139c0270002169446c81cb0392073c35486eb0d6619f434888db06460dcc47988e91ede039401f827287d3009c00085a511b21b7406a8f6d11e2181c35a88f5073e01d444e81cb0392073c32686490baa18742ae88db0f4e23e43a686a90d6619f4191837306ba3dbc47485e7007e23bc1048cb30f760fa446f47a78b4a00042f185e511de238426e847900ae2d7a2aec0270002169446c86dd113a03547b688f10c0e19342ea86b511ea0e7c03a88f30dd623e42ae85e308de23ba375c74d06ea1aca35ac0d51eda23c401380010b4a236436e88610e3216e62a68fc080eb009c00085a511b21b7406a8f6d0b5616dc03a88fd0e0219bc27c88f311f2157606a8f6d113a21842d2800111e2181c79b864d11ea178c47784dd1d9509d6158827487d303845eb830c80eb009c00085a511b21b7406a8f6d10c223c403a86fd0e6a1cec47c88f5022b1b6c5c3407591e20f2c33080270002))) (q (q (ReplayFast.packedGroup 6 0x724271874f0caa125c30e862b0c5e0a0c16588fd11ca238c135806d07ca101c11a8f69072a06b422f438391e2050c2d685b701aa3dbc11e80010b4a01d447b802711b21f2c0e681c9070623ec3a2876b05060b2c471806d046a0e5427e86de870723c40a185ad01aa3dbc11e80010b4a01d447b802711b221842a68495092e1bf439c85850b1e23f42b48173032a3da446d80ed0705125600085a500ea23dc01388d90f960a0c165838d9986238a1c1c09501aa3dbc01380010b4a23643fe87d7039a072c0e785631a2205bc0b488e507ca103420d8123051e09ac47588fd0dc60e0a0a1c0010b4a01d447b802711b221841c688f902861bf43a2874f1eda23d436d849511de17d426f88f108f2153426784910b1e01542aec19511b5125601380010b4a236403a88f702861d3c47a84d5071a23e436d873911fa1d147b686fd10c223c42a688190b09050e2d28001071a23e406a8f6f00ea23dc01388d90f96050c26f8f83008617a42ae82cb0929157606a8f6f047a1a9c00085a500ea23dc26f8f83004e23643e5855d092b1254471455d81aa3dbc11e86a70002169403a88f709c623d408786c108ca1ebc12a85af0ab91ebe0b980270b4a000403c88f103622b2c46d46c18b4a072c0e481cf00020e541e783d711ce3db41a086630ff5114e2d281c9039e000466282551eda0e541e788e706821ffa0a1c5a500020e3447c810f01aa3dbc11e807511ee009c46c87d70f9607340e581c911e21b0432a865f0c3a18bc14182cb11ca238c136826b0102330c03683e51ed223ec11a8143072a19dc22f88e7033e114a360c10f01aa3dbc11e80010b4a01d447b802711b21f5c3e581cd039617542d785f51f06125447182cb0106187431788e5049e0a3c136826b010201e41f28f69033e11361ea845a82871694000838d11f2043c06a8f6f047a01d447b802711b21f2c22685d50b5e17d47c1849511c60b2c1eb8cc508ca050c36f449591e2132c02181cb03920a6c3d788a9094a30fa226c8f1021e03547b7823d0002169403a88f7004e23643eb87cb0f0a07340e586550cbe16f430e862f05060b2c0f388e511c60f4c136826b0f5e01b404083e5093e3da422f8173034a02b4224c03f11b50e3608780d51ede08f400085a500ea23dc01388d90f9607340e485f30e960e346cc82830596238c4788cc300da23ec11a866917e20e541e0c4f50dbd0e3600085a500ea23dc3a585f3021e03547b7823d004e23643e58785039a072426284e311ea23c424b84df05060b2c7c188e30086330c03688fb015a08d4334817303060e5422f8f690dae103420d86c0821f03547b7810f047b00042d2807511ee18543f28f6c821f23c42d28001021e08f447c836911ce01d447b85f3071a009c46c87cb092e0a0c22482cb11c6330c1e088fb11ba19a4220c55f0dbd043e1c680d51ede00042d2807511ee009c46c8031007e010c46d88ef06b617d423c84df0922125408785b3092e0afc32a81ff098200ba11ec38d064603547b780010b4a01d447b81cb0392113447d861508821a9c10787c315c608f42a580010b4a01d447b86150d4e009c46c886111e2125c2fa8f83099615642af88f311ea2374293818f091214446b3423d839203547b7832303960e3400085a500ea23dc22688fb0c2a1104353820f0f862b8c01388d90f96073447884970bea16ac7c186df099611dc1ca83d7094a129c11e88e288a70f0446e44418002169403a88f7089a23ec30a838d064603547b782830882114c16582bf11c623940e581c904121f0c57180010b4a01d447b802711b21f5c3e58785039a23c43d7806d093e12940538c6d08ee01fc04088ef1ed2137c32a861d0c5612f413588fd02de100c3ea444d871a0c8c06a8f6f000216940e581c9089a239c1b3835111b623a45dc828316f608225dcc7e50b4a072c0e480010d4e083c5bdc7bb17ae05760ae88f28fcb00042d2807511ee009c46c87cb0c2e1f92226c38d064603547b780010b4a01d447b802711b21e140e581c9039e198c22688e30c2e0b2c353820f0f7a2c5417a8395074223ac5bd822b11ca0a3c2ae85af0bea09547c1806111e2132c05680a702e60204230840d1ed12dee30b824d0b5e125a353c0010b4a01d447b85d5092d0e361c686a6889b072c0e481cf05360edc634438d8002169403a88f70e9e23d43a588f90db61ce447e87451eda113422a86fd064603547b7802711b21f2c1b3835111b623a401f838d0fcb238c14d86ed998623c21c6c6830002169403a88f70c2e0794126838d0d461a7c2ea85e90cc21fb4477438d804e00042d288d9039607240e788bb11661f045eb820906120a3c1fe838d11c91a9e00085a500ea23dc39c88fd0e9e23d43a588f90e8a3db4226844508aa1bf419180d51ede009c46c81cb0392073c47386630d4e23a41ad88db007e1f9445d88b50f822c5410482f507420a6c47586ed11c51f9636d80010b4a1a7c34088f28ddb009c00085a511b200fc0e581c9117622f43e08c9304120a3c47281fd045623cc13b8f3f01263da2353c0010b4a01d447b87451eda1d2c47c88e70cc61d3c47a86db0e7223f435e86fd0392073c18286830b720b9434f88e5116a2c5417a83b70742238c64188ea81ab00042d2807511ee07240e782d101aa238c353811511ea1bb437e87450e96) (ReplayFast.packedGroup 6 0x1a5c7b683f718162b5437643ed8646169400088f3004e236447a8199054a0d1c19683450672125447c88e911b6239c337854301e2036408e86af0d66015434886fd0e7a3e0c47e8f6d09aa3edc2b2858d10c62b843e6880d0dda238c0f28cd9060623ac1ca83ed0871024e01380010b4a236403a8ab7039607240498f6f054a082424a8031008600fc47788db09be150437540938b4a0004479802711b223d40cc8075180a17dc20288db1f4a1ad417988e701261f5a179c1e31a69024e2d28001080a236c47980e511d218cc47a85f7004e23640cc8fa50d6a024c0718f690ff6239414987ff058e238c605851500ea1f9c0e481cf0dc60bcc17a88f90196198446e88130dfa1c445e686aa902710f44058b4b0b1a16242628bec8fff169400080e511d207ec28c8fa50402009c46c819900ea1f9c55381c9039e39ac5f081e303c200c402b88e711c63e0c37183a909aa122417a84830bda221c441881310ce11b4332806d0e3a3b923fdc1fb0576108c64a4093804e00042d288d911ea0664479840511b63e9435a85f70c661fec47282bb03f21ffc06f80e501c623a47b4835306c2024c21188e711f209fc371862d053e1a4c6b988e28fff009c00085a511b223d40cc88f3080a236c7d286b50bee01d460287d68ff7009c00085a511b223d40cc88f3080a236c7d286b50bee18cc03a87ef180a0a4c7fe88e906a60d8447388f90dc61f5e64d804111de137c45546e38e46009c00085a511b2066403a8b47039a072428d869f0cc2198c2de81e111c60ea421e88090f9a2f6c11b806d0c1e209c44846b580ea2a9c602846708de23c47c184cf008235da202c5f70b4a000447980750fde072c0e78053080a0ddc1af86b511f223a42dd868917920c241f788e4880b00042d288f50bee1a9c029802711b206640e681cb1a82238c14f840511be100447283f501022d42200c2bb08011ad600085a511ea17dc35388f300ea2d1c3f781cb039e0ddc1af88f911d21b6c3448f530d3e0c3418488fd0cc2039c1f283ef0b7a3da447282170c5a3422202c0ed0002169447a85f70d4e014c01388d90332350461388e30336237420283af17bd1a9e2d280010dfa1c8c47c866f06ee150c35942f38392073c1d482f2892b01d455b81cb039217542fa8d1f04190e361638e9a847b16940008323068e0d2419e833111c2236c47388e900a639020a1c0750fce16940e481cf00021ac435483230cc219c433488e71eda0eb417a40d58c5e1ff44724075871a1b8c35388f1004e00042d288d9047a3e0c26580d511da01d447b87850d6a23d427187d7092a02b40a1806b11f223742f987490ab61fae2cc84bd0ca912560b9818d030223747b484778ab615c42cd41438fae0e3447880270002169446c823d1f06132c06a88ed00ea23dc4038785015a0184253806d08ee238c47081e10bee0b1c0a184951db2110a3ebc6a70002169406a88ed00ea23dc01388d905060a4c15288e511c218bc2fb86588d6b169400088f3071a1a9c478802711b208f47c184cb01aa23b403a88f710c21e140cc8fb70ffe23f43eb88f90e463cdc05a88fb10f202b439588e105061ad23ebc7ff11fa08f47c18fb70002169406a88ed004e23640cc88f3071a1b8c35388f1099601d447b88610f0a072c0e785f30cde1cc435986a9092e0c8c33e8691050623a405684ab094e161c288851509061fac186438d8dc623c401380010b4a236411e8f8309960354476807511ee21843eb80310086010447088db0bee1fec5e488e505261ff41c688f503323edc47988190dfa1c8c47c866f118520662c68d530ace23747678f688fff08f47c18fb70002169406a88ed004e23640cc88f10996218438888c88ffb07340e5861d0c5636bc135438d8002169403a88f709c60354476802711b208f47c1804311c200c42fb87fb1792239414986a711e21f2c32a86590e860b1c1c68f6c8fcb0b1c24b47d58c5e239223bc16115ca11da371c51f0d4e23c401380010b4a236411e8f8309960354476807511ee21843c284f709f223cc37185bd0ff63dbc02187d50fca236c271854311ea23e40cc88790e4602d23fdc8f10002169406a88ed004e23643e581e303c2239c471829f00da2f6a3f2c6e30b4a0004479851f11e2009c46c823d1f06132c06a88ed10c21e1402187d511b6150c29e88f911ea12540cc80b510f11f5602182a50996072c0e48193068a02b410484a70f86324c5718d768dc723c401380010b4a236411e8f8309960354476807511ee1e142fb85f31ede23e41528043068e31b42538879015a23d40c9853d11b51a9e47880010b4a0354476807511ee009c46c87cb0c2e18544718f6d053e330a24ac0010b4a0354476807511ee1bf4385871711fa2eac47d423d91e200042d280d511da01d447b802711b221842fa84df08f208f447a8199099e125428f853f11f21c8c2c680b509ee3b344798ac50922236c28a8f6f00620d1415288b6892b00042d2807511ee137c1c1c5f516a908f623c80010b4a01d447b853908de22820a1c0010b4a035447690110692384a087c5a50002149c47940d5804e00042d288d911e2035447a810f099e0e0a087c1430b5a16dc08780010b4a01d447b851f0db6383c47c40d591e2050c2d6810f01aa3dbc11e80010b4a01d447b802711b21f5c3e581cd0396)) (q (ReplayFast.packedGroup 6 0x70e02a81c2838b00042d2809311ee009c46c82a900ea2adc0e581c90bca0e4c105820d11de0c8c1a083350062239c47481c381e204562a08f1a81ab094c15882308127009c00085a511b201d455b81cb0392024c47680d50baa17d42fb85ab0be607147c18f6f11f20a6c02188e3041e0c8c1a5834111b63c7c47340d58002169404988ed01aa23e43a5811511c20b441b98123872e39aa08ac115050600042d2809311da035447c8123004e00042d288d900ea2adc0e581c906460dd42248208824700042d2809311da035447c874b024623d429d8eb0824700042d2809311da045416588e3004e2364478806d01aa23e43a58123050601d455b81cb0392133c0e1826b11b600fc10480ad067e1e0c4738afd1d1219c466188fb09ea2b3a135c0010b4a024c47680d51e0623e20e1c0010b4a024c476802711b2065478188da824700042d2809311da045416588e30506035447c874b004e23642d886150d663db4478853f0a7601b46618f8311ea1f3c26a80431e062e942ae80ac822b00042d2809311da035447c874b004e23640e681cb0386197c04186a70b72185c08a861d11ca3db447188f1098212f4315806d198623f43e787c70f561f4c136826b01020f942018f6911d203cc0b7835d02e205cc0cf81ad08ba048c46e88f5072a153c09b41c38002169404988ed01aa23e43a5802711b201d455b81cb0392137c7c1804303860c8c104829b11c6114e30b84968387009c00085a511b2137c7c18043012623b406a88f900ea2adc0e581c90386239c229861711c60a6c1048f03067e236a229c5a50002024c47680d511f21d2c24b41c3804e00042d288d909be3e0c021809311da035447c874b00ea2adc0e581c91d1219c435584fb1e062d7446d88e30536082419988e903860e5e2da84968387138c013830305fe0f441de8315062e04a423184b3096e05c40e140d58002169404988ed004e236403a87e7156e072c0e480d509c6137c47a8f83072e3dbc1c985e900860a0c14d828f041e238c472832306820cd430b86c111ce23a40f2841108a61ebc22d43978002169404988ed05a20bd43b588fa81ab00042d2809311da035447082d10b723db417ac44500ea1f9c2d281c9039e000473581e303c2239c4718663076e0bd41a1832b11b60e5c47440d581aa009c00085a511b201d455b81cb03920e4c47786db11b600fc1a582088db701547d146a78c5e020a2dcc6151801111603a87ef0b4a0004191837106b2057646d815d11d1035614181150cb2169400080d511ea1b6c32f84450fa912560fe8bf4888b0a0c00085a5012623b401388d9051e0a2447088e303c239ac191835906ca23a42dc88e6822b0a0c00085a5012623b401388d90b6a185c471829b051223844728e6b0c5e346c222808281ab00042d2809311da009c46c874f01aa0a0c32f80830c2e238c14487d481ab00042d2809311da009c46c8075156e035419181151ede0d2c19a88db11d206fc078839311de14e402a811e8727072c0e485e902c3010c106411585a204542da8e6a81ab00042d2809311da1d3c03a87ef156e072c0e780d50a723e0c0b081cb03923e2a06ac0010b4a024c476874f00ea1fbc0e581cf01aa058647082d1022a020c2da862f0c5639ac47288fd06b223a42018f5081ab009c00085a511b201d455b81cb0392082401880431f7223ba049c075156e16940e581c90002024c27180d511c6185c24a83930cbe195414182c71ede12ec35388f9047a058410488ef006211fa353c09309c6125400085a501aa238c30b83930caa197c15a88e505061ff43ec88090c5623f41fb84bd0a7616642ad855909fe23747b68ea307661c14191843487270e4c24ac0270002169446c85f7038a0a947b743938b4a0004049874911f2138c01388d900ea2adc0e581c9047a0e4c7b782a502c20824477803117a10e4e2d2800101261cdc47e81cf03961d2447c80750fde08f47a988e90dfa0354471861709c6009c46c8405058e07844728e6b0cb20a4c1fb835f0c3a236c0c9839281ab024c01380010b4a236414f81c501aa23c414f806d1f11071601380010b4a23642fb84951edd03560e287cd10121f1c3fc87d3004e00042d288d9053e024c27183810d4e035432a46a7804e00042d288d9053e024c37e87430e923db447c83b1047a10f2202c62f15b10e062d28001004e23640c988db03023da4076818d11ba05cc0e681cf0ae202540b7816907ca048c0938d3911d507163e387f9004e00042d288d9053e024c27181cd039e16d42d485b30c2a3db447883b100da07147c184cb080a05cc0c68181032623747b488db01da15c404a816f02d20f940918127070223aa202c7cd10121f1c3e987cf174a024c27180270002169446c80ad015200c403f8fdf1f06010c02088e111b62f2447287fd01023da40d380ed0ae205bc26183e5005a10cc19182208127009c00085a511b223d40cc88f30126181430b861511c63db44788bfd0e3a153426787cf07db2d2c5cc4093804e00042d288d911ea06640e681c901260c8c1f688e10bee101446d832f067623a447381fb03c63ab41108283058e00c447188f11816133c0368db9046910162d2800107da23842fb823d11f219bc191802711b223d40cc80530d4e150c8088d410802392c359828311c62394398873d11fa) (ReplayFast.packedGroup 6 0x1d4553862311fa0f2c020847d11b620d4725809d0d22388c47443cb991e2f9c0558f69094e01fc2ba848308e2130a188c4491eda00042d2816111c202dc47c83e911da07842fd80a302ba051c7c18fb70af2024c47b86dd004e236403a87ef154e072c0e784670b6e0f2c47988f11cd61acc35786070a9a0abc3a9867d17322394348886311d21f6441a83ef1c460c4404e8d74889300042d2816111c202dc47c83e911da07842fd86190cd216f422488e5055e0f2c73544498b4a000405b88f90cd2058447085fb014605740a38f831f6e024c47b86dd11e60f2c35986af0e5219f447e862307ee2aca1e5c5a5000223cc05b88f902ba051c7c18fb702c2238401388d906460ddc35a88da862700042d2816111c202dc47c85fb014605740a38f831f6e024c47b86dd004e236403a8aa711e22f945c688e311f6078430c86690b7a119c281848b0062010446d83771b7502de47880010b4a024c47b81471f06178c38f86991f6e058447086dd004e23645f288e303c20c4c05b828305560a5c47688e5088a07e4139809717f639ac46d801d0b5216ac1e543138002169404988f7028e3e0c2f1871f02ba3edc36e8075154e163c32d858c816f00042d2816111c2009c46c809311ee1c7c36e81471f06178c5f288e303c215e4278815d1f6e01d4553886315c22b745c4880d16ce192c25484ad094a18745f380a9090200c4020807f08e2236c26180b711ca07e413982af17f623b413f8247864633aa05bc3071aba3da42ba88fc814705740a38f831f6e00042d2809311ee1b7401388d9016e236c2a188f90e3e091c18980a311e202d4256886317122d9a189c0010b4a024c47b81471f0602dc46d854311f2178c38f816111c2014c47984fb09f205747db86dd004e236403a8b47154e1124471831311da0aac57888e903f603c4478855d10c6163c2c684a31a6d15762f18add171202a45b3807f094a00bc2388480889300042d2809311ee051c7c180b711b6150c47c85e30e3e1b7401388d9072f2f9447843138002169404988f7028e3e0c2f1816111c201d45a3839b03be099e47488e70d120cac35142478002169404988f7028e3e0c05b88db0a8623e42f1871f11e605747db816111c21b7401388d900ea2a9c24485110b1a218c4788add1f2e2f9472680ad11c623b414b81e104e6239205bc5a5000223cc27d815d028e3e0c7db857902c2238404988f70dba009c46c8075154e03dc02085490bf602dc155872511e2099c1238e73015a128c77c878a848f16d40a38f83004e00042d288d9008223cc0b088e1012623dc36e8075154e301403684a711c6120c28c8c9b06460cec73588e7048e2c92133c8f10002169404988f7016e1c9401388d90556058447081470af203dc2a485fb1f06010447984f909ee05747db86dd1afe16f447381e10676238c0368ee4816f00042d2816111c2051c2bc80f70a923e0c01388d9008205747db809311ee1b7447683e911c60a8c13380b70f9e3d6a05bcb4b174a02dc0564267828e15e407b8549000216940b088e106e617ec7c1802711b2010447984fb09f205747db809311ee01d460286fd0e321c3435588fb11fa1a4447480e502120ca40e2c8e707a62c920aec0010b4a0584470802711b205cc0cc8183032a23b47b48f2711b5051e01380010b4a23640e2853911ea051c0ca854111b5051e00085a5012623dc01388d902c2238402b85fd02ba071429f88f9028e08f44768b3711c60a8c60988e50a7223d438f851f0dba23c403d841f00da1f3c7028b4b174a23742c783070a9615347b488fb033e0f6427d8152828f057400085a5038a14e447a816111c2015c2fe809311ee1b7401388d908f223c418988e5052e051c4768b3711c6107c03687cf174a0c1c7b4809504ce36ac4744307830637ca133c5a5000223c418988e5012623dc36e816111c2015c2fe815d028e23b459b88e30c16071429c88f50a7e23e438f802711b20a5c20f87d1114a192431188fd0f8e1f4c134851f00ea1fbc2ba826702e606540b780ed11b5099e3058297083e1f4445286490f8e1f4c13487cf174a01b40e581cf1c0a02a446e8267033e0c1c06f816e828f00042d2809311ee009c46c88f10626239414b8479038a14e447a853f11f21c7c28f816111c2015c36e80750fde072c0e788cd1ed202546d588e907de051c184431382ba00042d281c50a7223d404988f70a7e23e438f816111c2015c2fe802711b207e46098c11044223b447181e3033201b454e83a911cd057600085a5038a14fc47c816111c201d43f783230626239c1a9836b02b90c4e00085a502c223840e2853f05d623e422283230a820df40fd84f711e614e447a802711b223b40cc809311ee0aac38f851f00ae17f436e847911e2124425a84b71b5203cc18988df19c2159c472858d04fe218c15787cd083e238a0e2c0010b4a058447080570bfa09aa0b0c0010b4a024c47b86dd004e236403a8ab703960724154816111de071446d803f041a08242ea85e506460d1419f88f911da239c29f8e890ce21bf43a6873511ea23f47d2819511e615942c6886315ba1f3405688f1083e01ac47188dd0727036c5ae41c58002169403a8ab7004e236404988f702c2071447741618552072c0e485e702c1071600085a5038a23e4136c5f90a7e0154135c46f172d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c46d8053037e14f40908c5b01b223a419588e6804f04340e280010b4a024c47b80a311f2050c38388fd016e027447a80a911da1d1c0a38f83021e0584470802711b201d46028041066e0d0c47488e7082a078c1e9867708be0c0c0d680c711be04bc081410d838a051c7c185a50002028c47c810f012623dc2f186dd004e236403a8aa7180a043446d80411b99043600085a5015223b405188f9013a23d40b088e100ea1fbc0e581cf00a606fc479853d184e316c06f810d11d1071600085a5012623dc05188f902861c1c47e80b7013a23d405488ed0e8e0584470802711b2071446d805304ae237c75e817711b907160b9818702f623746d28f68828702dc00085a5013a23d405488ed0e8e051c7c180a311f2043c04988f70bc6009c46c8075168e050c46d81c502e6061c0bd88dd1ed20f6422f8413083623a447e83370d061a8a0e4c3d3166907160a38f830002169404988f7014623e42f186dd00ea2a9c087802711b2050c46d8041091202a447680b702c223845a38c0511e6145c28c86a302060d0c06381c4828700042d280a911da051c7c180a311f2043c04988f70bc6027447a816111c201d45a38053037e23cc29e812118b6036413340a98002169404e88f5004e236404988f7014623e439086dd028e3e0c2f1815d11b60584470805304ae237c05488e503f22f8415781428153009c00085a511b2060404988f7014623e439082ab028e3e0c2f186dd11e202040e687db0fba2e944528e470151057600085a5012623dc05188f90e42051c7c1810f0bc6009c46c8075168e3014020834919363eb435140b78002169404988f7028e3e0c05188f9013a23d40b088e1004e23647b68713016e057447682ab0432238c0e488e511e2181c7ee88a311322e943e98237047a010446d81cd1ed2095e0d38f24839b07340e58081177908f600085a502ba23b401388d9012623dc36e80a311f23db438981471f06178c15588f1016e058447086071fba228c5d28237021e027447a8075154e3e5c0568193031a400446d42378002169404988f7004e236415581471f06028c47c810f0bc6058447086dd00ea2a9c01880531f2e236c0c980ac843300042d2809311ee009c46c82ab014623e47b68713028e3e0c2f186dd1ed62f8c5fe41c9800216940ae88ed1eda02dc2d7809311ee028c47c8713028e3e0c08785e302c2238436e8075168e2a9c5fd87a700621a8c244851711e5057600085a5012623dc05188f91eda1c4c0a38f830bc6027447a816111c2009c46c815d05060a8c14b88e311ca08641df415d8002169404988f7014623e47b68713028e3e0c2f1809d11ea058447086dd004e23640e681c902ba23940fc82b717c208644718f6b0c9a226c57e8237194a0e541d288dd11d606e46e5415d816e16bc2d480010b4a024c47b80a311f21c4c0a38f830bc6027447a816111c21b7401388d904ae23c45f2860711c63f741618899049e1f4c03c82690372113205bc0010b4a024c47b80a311f21c4c0a38f830bc6058447086dd004e236405b88ed05ea0b0c0a1c39711c502de00085a5012623dc05188f90e26051c7c1810f0bc6058447086dd00ea2d1c553823d0d46090447381e311e62bc428b88e9091207ec0188220814700042d2809d11ea0584470809311ee17ec29d80a311da050c0ae88fd06221c3c05b8f6c86231cfc5f740b78002169404e88f502c223842fd814302ba23f404988f7016e238c0f08e6b055e2394311802711b2028c47682ab07ee1b741c78b40828700042d280a311da051c7c1816111c2009c46c8075180a0c8c1b0837711d2236c02088f30a52039464d40b78002169405188ed013a23d429d816111c217ec03a87ef0396073c05b873f0cd2050c359867d06460d841bb88e911b62ab418640b78002169404988f7004e236405188ed055605844708f6d1ed60ec45fe87cd101202dc19183771cee10f205bc0010b4a024c47b86dd1ed6009c46c80a311da0aac7b68bfd0fa2229432487c70ff21f3c5d2816111c217ec04e88f502ba23f431180b711ca239c1c081f903c623c4110806d1ac9057629d87331d6102de00085a5012623dc36e8f6b004e23641558f6d17fa1f4445286490f9a20243e387f90762027447a862311ca025c1c08439087a355c1f283f9067623a47b488db01e215c464f40a38002169404e88f502c23acc470409d800216940b088e1012623dc01388d9016e23e4051809d05560a8c47683e911c5028e00085a502c2238405b88f90bf6028c04988f70e4a1c64476815d11f5091e2fd815d86e62fc204ec5a50002091c472809d11c602dc47c80a302ba051c7c18fb70af20584470809311ee1b7401388d9012e23c4278806d083e182c70287cf0fa223745a58ba5114a163405686490ac600c4020861d0986236c01580d717f1091e00085a5013a238c051815d028e3e0c7db809311ee1b7401388d911e201b420f8e050f9e23745d280ad060e00c40208f691d9e236a04ec31108923db400085a502c2238405b88f907d223b40f085fb02ba15e40a3809311ee1b74013866f11e616f430288f109e215345cc886315c22e2440686490c3a027447281f9055e025c13f82471cd5027600085a5012623dc36e8b890c9218743ec8add0626058447080b711f217ec051815d028e3e0c7db802711b2) (ReplayFast.packedGroup 6 0x15bc34b4a8f8c3e1ba2546c2b717c12a2e1ad831895130b547314a87851e2a1602182109507151c2d04a818d120cd45754a7f8a7213745af4a7d8d12343a437c1f710dd29ee64586a094f315c40b44a7786c60472080cac7020129d6345856511a129ce30b8d5094e306542c34a6f86e61cd42314a6d89ba12ec2464a6b8a8e0c42534c1e305fd299e3108c5694cb0a0c0414a63861612744224a618d3a14343524a5f855220020b5c16b097e059a52ec0431cc1296e63386a294b3066405a4a5783da17841084a5595ba2e246824a5388321172528c75b106d293e2728b04949b163c05a84a31579292e211816e94931c1c70a4a478b9e083a522c171033e04a2521c74f09c6168251ec62f147929060208533091128fe2118d8a947b0afc3a78082947700cc64d4a398e420cc43514a37809e36a251ac70b06920fdc5b94a3380a2300a518c1a90592030a517c17f1e6928b60da8eb508c121fe1a4887e908f14fc2fc8b968003000442348418002210241fc001107d169e00085a68ebb00043ae475b80021d6a3abc0010ead1d5600087548007000400148438002210a3acc0010eb12126000884893e700044f949f1800227c24cdc0011335260e0008982930b00044c24a09800228224fac00113e925060008940928700044a149578002255a4ffc00113fd28ae0008a609453000451c49fd800227f24a5c0011295253e000894e940300045004a27800229924e0c0011381275e00089d6939300044e449cf8002273a4c0c001130126fe00089be931700044c549478002251a512c0011491278600089e092fb00044be497b800225ea4afc00112bd281e0008a0692ab00044aa4a2380022a02510c001149d287e0008a6a92eb00044ba4a038002280a4a8c00112a128760008a7c9437000452d4a1980022a2a48bc001122d247e000891e922b000448a49218002248248dc001123524c6000893092670004499492d800224b2495c00112550b7e00082de85c300041704a17800228ea50ac001147d284e0008a369423000451e4969800225a24e2c001138924960008924941f000452049b3800226ca4d7c001135d2466000891892bb00044ae499f8002267a4d3c001134d26ee00089ba936300044d849a1800226824d6c001135924ee000893a934700044d1497f800225fa4d2c001134926a600089a8936f00044db49b9800226e24dac001136928360008a6c941700045414a05800228ca4fdc001152927e60008a7893ef000454849ef800228c24eac00113a927b60008a9893d7000451049e9800228d249ac0011269279e0008a7a93cb000454b49e380022a324efc00114a527760008a0a93b700045374959800225624ecc001152525de000897693a7000451749d180022a3a4e6c00114fd24be000892e9397000451349c7800229a24e1c001143d25960008964937b00044ee49ab800228324cec001142926660008a1c932f000450c49958002284a4c9c0011435264600089e6931f00044de49618002258249fc001127d263600089de931300044ed491d800224724c3c00113dd25e600089ea92e700044f24971800227b24b7c001132125b6000898692d700044ce49678002264a4adc00112b5258e000898892a700044ca494d8002263a49cc001127125260008998928b00044cb493d8002259a49bc00112c524a60008978924f00044b94923800225ba489c00112d523f6000893691f7000450248f9800227da47bc00113f123d6000895291e700044a248f18002244a477c001145123b6000894c91d700044b848e9800229da473c00114e9239600089e291c7000452e48e1800225b246fc00114a923760008a5691b7000450848d98002297a466c00114c52326000898c9187000451248ab800226aa450c001129122460008928910f00044fd48838002290a40cc00114b1204e0008a708fff000450b47fd80022a123fdc00113d11fe60008a2a8fcf000452847dd800229123edc001141d1f660008a468faf000449347d58002271a3e9c00114451f1e0008a4c8f5f00044ec47a7800227323a9c00113951bd600089c28ddb000449e46e38002274236ec00113a51b6e0008a4a8d83000453946b580022a22341c00114cd19a60008a2c8cb7000454345b78002248a2d8c1b700ee03022d2c5c10d3d15ce267806710f115762918cfa88fb1c44267819915651136160862f04f511262ec848910422a9c45d889d1d2911160ca87251ce60aac7eb84ad10c62e247418e4c885b106437d441f8e322e321e5c0971ead0efe1e88026872f137c24641438332050a1c7c54f00d62f9a06ac0d504a90e061e78d9a81df03bc59743138ab606e42d142f58abe2eda134c57502dd099e29e85068167006c0594257882608f62b8816e846f132c03680ac8433038c2b58cba83971d2c0e541cf899e2e1a0e6c6f50df6103c35f41cb86e63aaa0e2c1ad0ae636320b0c1a51e4905760cf8c9c813b03b404e4147833633b20a1c723087504be296858c821f03b4710410d95ba20847cb80ac816f2e3c21e40a98e161a7a051c2bb04e1027604a802e812713ec592407585360822013c19f02a5000603a8b470b4a000404988f702c223840a38f83014623e42f1810f004e1114476872102ba236c1af842d11d1009e2d28001014623e404e88f502c2238405488ed021a)) (q (ReplayFast.packedGroup 6 0x62c666478f83a63bda069c0d30eb61e3a7c7c6870bbe3e3458186a09f1b07bc2ef820e9f1730146d84f89806a0a9456e87c11f1221e42e28d929f1300d41528add0f8221e400782089f0f084c0098db0886729ec2434101820210ca7c2c18915993e0e0c98efc9f0301bc6464f798dfa1e927a3c0390a563d1a7bbc5271eeb1b1c7a146e987ca1ba2666c06f0aa2032465f8ccc9ed3075414c8ce900723da44044f739606317a7b8cc8b170d3dbe0ea8f6a8fdb17d43f642d78cbe18b416b4f6d807203246ca4f6b831200e40648db10f3a3da63e08cda9ecf06f429e85a29ecb0dbc3594f638e4a2e627b0cabb00261e227afc1d719bd01762a0805c9eb706bc5ad4f539a4e217c5cc4f518a4a324c5a58f269e7b17842398529007203940f78cff041d3cae39986969e53176401e82a703de0cb42428ae518bd3a5e3878e969e4f065c2c6851502113c7e1538eff98be3be62e58b3e9ddf131c6e24eeb899230fa774c8bb1dcb2e247424ee3868e371271cc5f31c713b760dd812095eb074c57a823482a3054c0a8819f02553b665a385a48d631ccc34883610d6104de2a881369daf1c842f186a29d831484269858c9d6b15647b14aef8e822bba65ec2871979311614d8c4497031c8c5c0461b86ca186a756c0411dc538562918e149a6700f46994d71868235c25e8c5e717a1327e1558c9e888b13642224eab89a63fda670c18519c138a62998e289bab00dc6ea4b938a5a2e4a3c3c3310f0d2a760c78a9c98071c946014d0b8066342a5aac4d316a92e3e2ef8b8e94ab134452a438f831e0e3a086c4cb02192b5e2678ad69d37148c77f4e798bae3caa739c5db1e79393e0cc8e729c9b148c7754c238a46308a70ec2a31c9d384e0198ec08d8f00f43634dd1806638726e3c03d1ba1216e266885a99ff002467f4be98076371a574c1d317d1101e2b38ae88433101c10c4df989b239323bac3250ee92dfe2968b7e977b133473c4b6786b2384a524c5ff1bf11086076842087f30fe45de4a2f8a4a28ba51fc5d7149102360468a3e8ae700d42b940b3803e02ca0fbc4d316cd028e0fb80a29ccb0cc47a94dfd8a4a37f272dc2911cb538162fb8e0498db17cc636444d81da3992206c091089903be1ad80ee82bb10340ae4e8f836a3a3a0e5c5ff039535fe2fd8d7e9d1b06e47c64c5b80a6316a722c2c31c89053e0da814e982f07f460b4e838eb21dc273cc6071cef15346934df383f237ca723c54100aa0462568c54301b22fe2184c43b15a20c22721c525109a324c2be81089c83064c0c0895c8dd717d42a084df00aa1baa716c5dd0db5388e027821a9c4318ac7af4e158e4610ec4058807101a2d2c5a38eeb0d46127428985888b4b16943524e13882a1cbc161845c8fcb17dc3f24c07809e301a698c72b1a61383e0c58acc8ecf14c40ca8171066e1d9c4304c9d80ce32721e4c2e507920ba26b4c72b1ad1351e1b38d469c0b0b443b541718e2a073a09ec4c1097a05c409e816e95bf185456f4df986ee21ca6f9c2af043d34fe01b8d3e979b1e2c4528785154e17645e64d1b883218c468d4deb812a07125e1c6190e7e2f0a6e6c2ab0066135c2f18ec09b9317743604dc7819a14bc0854db980a639e26d7c5e10d8136a6168837117c1369662b87809b4317442424d9b8a9a1834414478783320a4c1f780ad0f0e050a699c4690a5a17a46994d9980a607ec1af82229b1706540668afa9aef11a42454d7580ae29fa6b9c067174a1d9424d80ac9ae3075c2f48e2d175534ce6998baa9acb01547cc469f8686065434f4d398c561ce40414b718e922dc269bc52b1d5d1a7e019869e985f355c34683f3185d34d63ce8eae90d314c4434469f8a623abc5d7869e9a3f148c7744d1d832a3aba687c62f1985056631081f118ad055e0ab815911a1342e066833b03263722682c33b032636c267ac80919db172c5c48b3e99d70cf46e24cdf8672336e10485c5042531a60ec8c689987185c15a86589977185c2024ca9806632962928ee4993f075c19c80350bb6337a64ec0cd067600cc0c98dc69907033419d8ca91b6131b630a873d0cbd31a61d4823e98cf0cf43918dc4987f1c846e24c2d975e2f8a574c52501c62ba45174c2595d2040a608c039067e075c0f78f9517c515162fc85450919303e081879d0f421da4570849b0946161a605ccdb0879300e30584cd054208fc3e888a51d0910e614383f7087230b45804c018c56020a5fec7ef061d2fbe295846908e600ec2ee8487154636c2112c5fb06ee08925f6c62f17c92fa619c83a905323ca25f2c2cd18492f8e066832901ca041a5efc173018510862108e6480032d4c0004bdb9c6e163a5ecc1bb1db92f4615384c9176e084a5e6c4850b92192a5dec711030a10ea5dcc2cd0b612ede5728484975717a43504b8f8f3a1e843e088bf171b1a8c523c5c1148d2e1e2908d209703039c1f88523030a213c5f44b7b81ce2c5a5b9c2d31b392d560cb852f0e4a21a25a8cb750b192d061d6871d086d1afe16485b087130e2435f4aaf9e7e1e84570817f0ace149468e8aae966b0a140e98208826b158c0b84131826212ac09a4ad98a7e01442fc8c0295ab01dc0a94acb875a1c6c21e4ac38b9a1222556c04d17012a762a7806b15862e6254ccc2309112a5e0ff802e952b0fbc1498b1695270fcc3888b169523) (ReplayFast.packedGroup 6 0x427c3d74bdd8c0e2f7289ac35721f625c2899c7150d4944c64db89e502fe15a455550bf8be642fa897d04d12a5368e20a8da2a25b0f1c174512b8c420a4459f4e0b8c3e382a894c6a30b8e190a893c60b105144963058960839b18ac0e651238c86187c466512185360a3c4c390eb140d447e1df8938a23b2504142893ea23743ac500511997ae0c3a88bc1731b1138963038e249e17175c30f8f0b147d44562eb861f183228fa353c2c10d4d444e38b870b1456418446651118a5a177439182a51499398602181ed1cc22ae454340a18e96114a04fc0a1013e05c43088d26a21f1c24041862b13bd443665789a8a217010c1548abca2130dd41b889d4a20f33144c751058e5e402a881c6771a8d44062ec9100976f17245db51019e1a12044108aa71176227487fc6a30b8e2cfa786c5c90b9a3c3273dc18d1cf543f63108b3ea1f70f6c1814b8b894a128c5c58e84995f108c6574dd9831a376266bc19119ad0e2e6ad838a9cf701ac73d50f98b922e7287bca5b21eb171c5ce50f389ca070484550f18abe141a877c53d08ed11262998448a19719d430a8745219529361a384cf0332010c5618a4ca1db185424b50eb8c5e137c2fa8cc29bc30d2c29885df0cfe3782874cc8b19f1361e2b8855b1b0d314e29885df18a62b5a873c61521cb156473850e38ade137429c909a9f9b01b40e98fcc885b18c421650e18cc61b4286fc6070ccd43760c5896ea1b727e485289e6a1b30aac20f40b7816e193286bc5cb0c8d43561af822090df024443750d396ea3d8a576c3470aba2bb456050d18aca334a867c4bd010543362718a3c9e3b1c5478e50cb8abe38d2855c4cb215543260c78c32a18f0a6c4f050c587ba0f6c3f3898b031e3cda861cdb319f143062b889b6a17f1c7438889d720c21eba85ec20b0f861ef45718afd09021294253823ea177254c2af8a18a1731c6c0c690309b831e2c5e688a51b8142de2ec88d8a16b15bc84584b5039930e62ed868b187142ce17782ed047d42c62548f62a15f19bc2a18506a15b187c4ef50ab831e01ac6194de9899a1c646f450a9832240da853c725214d30f61458c3ca14f1c8451140af8e6e15bc315909f0b4202bc26150a58ade426a851c5591d33186474c50a18c42176c148909ca13f1cdc600509d98ae226459f4bcf979e082a84dc5590e5a166284cc70f189d425e0b9908aa12b189461b509391761e74342852b066e039451f883d021205ec2b65091856e3c22847c60503a216f2846c7071ab92da652184f51b0d1b4e3038a2a871312dc25a873b08322da42ce846104fa1b4c1c4508b98aa13d48435089859e388a843c73b1fd142162b889b2a107189443b508196d63d5a83fc10516ae04e283ec57112fd19462cf8651098541ee1ab8696a0f333e4532c82115c622ec3e186a304221bf45324e55854239527aec6851eb941de0c988b6a0eb14a429588d8a0e7156c464507195ca2a12610c4e7169d2d9e1eb8b6681330264610506f8e1a370a836c621140139ce1488e729b3f1cd46cf506b88e613545855069810a0292833c71f06960aa43518b4715ad419634a86faa0c71ebc1418d38a0c318ac56f430b8a9a0c2a82fc56714c51d46232845b0ea2103c20c8230a0bb1c640e74ee58e323b940e74cb991a2315c2b18cb886171c0c2b2830aa0b718bc4ee50598546263a5d6c4a91759415e1918fa0a0ab2b840b850538322256a6fcc4cf0332176c6fc88631ec541460cc84c70e4a17646fc82ab10c602d4619504f8e4a0a9c7424f9d88e614942ec848910421e744318f9ca09b062c66b504b8be63e6a824c7290d221aaa823c29f046d411626384cf1141410e0ce88aaa0832d2c64981971ea2042424e903f8a2a162281ec19502e1394633a8e50a077157c50550398946163a81bc4cd0a9e3d8a81ac7150fcd2f7e1418bdea06739343d05031815a2eb65d68e84a05f064c15588b6a05b137c2fa84908ba722ec31085d2a057218c5cc50298d161c442b288449dcb3b944315027954e227474250258fb20d24475502399162eaa810d01f12260d2c3ea501f86920d1c4af501b8a4614ac49350198e461c7c3e35017939e1c8c3ea50158d0a177c5754c359c6e3f5a309c7130c251a3640081ef0d1a30d2809c1c1059211927c0c1891f0133f667e8f84a0230ce41094f83854a14a41a28f82990705cc641500d83a21d82802c1871865400e1a48dc4a00314a401d83490bba1a145d8cbb11f093ff620c8b829ff7033c3b04ff9831e15445f34ff7830604ba7f8c67305fd3cce1938f329fdf076403287609fcb2aa45c34fdf8cee3f7a7f0c74b05aa11927efc3d305f93f3e2c68861180a04240038fce9fbb1d2c2f986aa8cf319e45674bff8a4a2ffc6d84fd587a60bea7e6c3b7047d3f0e18e8319082a1a4a7c8c8bb0f863e427e0c5af0b560bfa66dc1d50532336a561c86310c220845a38ac319f53efe33b8a689f7b2be443e4fbb81c20c3a7dcc2a300ca076457d4fb780660a8c0328aba973b2e741084fb5960e003c0564fb3830e018c6464fb180b20ae41114fad802e350a7d5c5f31d63150c7584fa989de3d9a7d3c69107a61aac3568fa58b5e13ec1814fa38826117a7d0c53f0bf21aca7cec7251e4d3e6e34887310d553e665cd85a481d705fc0754f958bbe1e743d087c1117e3e4652386a0999b))) (q (q (ReplayFast.packedGroup 6 0x2a2c13c82e3045d09f6100827d087e1f64512894714424084746829b1dde27848758882887f0a0c21f8b0399ce07941e7844381b601e4221443f8506485c90e911d0c5e025c54f81fd087e255447e893f11e6177c342852300720d2c0ea86a316063e3221fc0350536133c4c38961131a177c291834b032a039472687a1021102ce31780b284fb19ec37580d9243609f43ec8a25128e288444190450536148c57b89e11042079443190c5060509f606c86eb050619ec5ae921d24320bfc7e082fd0b6a0ef424b822f087e09f488ed11d243f0a3c14d898884fb18bc04b827ca43b253c14d87faa433486c8229218a43700d401e88a0a433485c141921905360a144aa88a11282148c6e9862f012e23cc0fe8a9ea433485c4c3893f11ca148c1478dd313122634317809705c6463290bc991053623b25b1c78b09522d8a795cb131e561aca90ac1b50185484e2a980c9030e04e2660cb4b2082347c0038cc0a4230f9421b520f83f6388a7dac4c91b8931867da80ad0b9631843c2520d97123c7a905c1ed2105482682088bc9c1b14ac7a386a3002622f46498db09b4314b401b838e973b0d2c2998e0c8a6b0aa42ed864b113a2adc4518ae3006a0d1c7da8c0d160e2e740c98535002e3682903c5d118bd48160f7868714b53ed601a82a90c96228c44e8ba5156e3ed2224c34b0552135c2998448a407135c01a82a90bb61e143c58bcd156e229400b8cf30c9535de01c84cd0bce14bc6bb4d919a9e364465b4bb381922eca900c5cf20cd408e1a580350bd214cc811917ea3ff014c7544d33898e34ca8a7c2bf229d47f6748820e9a5700d42f084d50a5e34aa6e9c5df066a07bc34386a311761f044108dd3041d47ee2349186a1ff175c3ce87a1171222fc87f4e958bae1e743d08b89117e3a52535c5fb06ee29aa541c1bd150547e61678fae9ab30af46ac51f783f23ec2614c3ab1851397e72f8c689f7f0dac7df50f983de43e4794489f913e43da8fac1e1044947ce52a8862a3e30c9c10951ef8992209a65bc4d3032e32da8f6c1fb06c22f828f5c1e1058a39aa516c27523191bde51686f68daf1b5c35d82e8817306dc05c51e983c245e28f3c17319213a2e693881d11363a2c24251e59b8234fa8f1c5db139147860198be6a3bf20c4326800516723e5a5bec5d9095e349c451881d16f9468e01d8fbca32b468c8ca43c585fe0f1418151dd91f6476e0268ba6a3a32a8c5f44fbb87e610ea606c2a7181a172c8e84e9387e23eea542c1ef066a2a1260cc82115c622ec3e18e92981b0a9c2eb87211832175c3908347181a47428ecc1ef13dd475e01984449a5301e46944a398bae1a1c51c50fd852a43f28eac05723a707846f9489f8b96173c44f51d18e420d1c87b51cf8546076a8e6c6190391472e01c88e0a39322ec51f51c789a2019c8e2c2a906962aea8e1c70722294706305893ea37f00f401d895ea37b22ac0bb88c8a3771ebc6f5899ea373178c6904a8d83f22a328dbcb371be60c8c503829715753f562d48e0711c919de0fc8a9e881f0d940f1867708be3f5420a840f05d146d639787aea36707544c351b1806a00e447e5195a32a251a8d7c195114146b615e8deca357078c1b58e6a94df06a420d8a6e995b32b4350438d8bee0e328d4c979159306141d48ac8a34f0b3447251a581120b0406146718ce20dbc7f34f5f806a0a947af51a38332065c47e51a1850a08328a7c739229d467e0f681d504193f2e2f98fca96230d8c34b43ff89ce02441ff8b10a10719fc84148978c2a225a8cec1bd0185466e5f2807ca3330b2c22951978c1a302a3b2c7650f8608228cac1950332244a8c9c173230d46460ea88a896f319fc3848b78a31f0194622518d882207f47ab518b8c0a349a8c3c4cb230d462610681ed11ed461e01b806715792f6e2638bdaa30b015c816500d80ce132c55e887d050620748068e6aa3071a1c33f89e8a30300cc01d88a09ec3133c7b0517f8a6611a4265848aa2fb131c6bb517b8e2e199a8bcc6190b7945de33f87090d3545d60ea8960a2e707b41478210a2e301dc582516f83da2802746c2a5051e23da127c74f09c617a404d828305360a3c4fe89dd1312132c33f86170916125c41085af1176093c35180790dfe3a34504516d83da0a3452d516b80722084571879d0f86295c47b8f85130939964fe828d0fb91b9e3e18a5686ff0b441b28e6a85bf1e5c6028bd71562201c73286e7086e0dfc16f51698dfa1f9630b87e4a2cf014453f413f8e9e18543b58e8d1e9e16bc2d5813f00f945962b287092029458e0c2858ca2c318146bf515f8f42042a651c1a9194545762698cf0a2b70c9437a4a7b8a6629ea7ccc5d71f32192a7bec71b03123df253dca7b148145660d48462a2af1a14293886b15c62bda034c069188945562f382a70c95454e4108482a2a30d2419e89648dab16a42d586d4a29f18b4041514d8bba38f4350514b8552135c02180a6889311242e890f6a293176c02184d7014e1e143c58ab7114a35ba5f9c2bf17e5451e37e86a6a28b1e7c08450f78bbe43da8a1c7091bc12df65be86429adf0a9c6b745cd89921e743d08821171222fc89486a3094a1734240514182e60422543c1ed150d2f0e1f08bc2986b0d243918c34a27f104c22d513d929226644c383db088544ee31782bb010544e60ca89cea26f) (ReplayFast.packedGroup 6 0x148c2ef803508e62bdc57187c3150a08340f686ee9dc727c48658982949b2b3c4fc86eb219623744b7852d1f8e063c8fd427d888609e4526827d1dc648ae4098a23144a1fec34285df068e07549138b07124e1f1437588bf1032149c351427d91da255449f89470d0a177c0ea827d244e1bac47e4ee3806a3b8c47489871442476403281991df61bac4948345244348946524efb91d200d446c922d08e617846194ee39dc614b4298852311d61bac46e4ee38bbe00d41008ee320422b3c34286a311761f0410981d524422582771c0351e5a177c3758efb1a4648b477181d5245548b626784d511bd48ae2ef80351dc601943c480ad068e1e144418aa715ed3b8e4728ee313c1348e37580350332063c0c189e111061f4c4c589a903aa11cc26a80f11a46122400d801f15c61f0c10681ed11ee108c18c831f05c61a4c117862d05013bee2ef803513221f6446e81d500ca06641a384d50f1129362218279149a204c4a78a230ff61a1401a85df03aa489c49386eb1032149c79687f91b9647ec5134dcb8cf603646c7896701e205cc0bb81171df626c2526c67b149a18142da86152452372c4768955127e252c4ab89390d0a148c2ef81d500e60eec913823f11fa1f3c3758ae3243622848228af69b9719ec52685b5245216cc2d480351b96476450f838f129148a61e8922381b60c0a6e5c0350cf6177c7a084df0dd63b2c28f84fb06060f448628acf0d0a488a567c99103aa372a526ca4d11da255449f86850bbe075491388fd01b22b3a913c34b1e8d2b3e4aa88ed0a4619ec375921b11423cb44798d8f1272489c5678d07098e252a683cd0715ed2b3e33d854b0aa22b3c4ab52278cf6363c49c80f102e605e408b893b1df7006c00f84131f86059c1718128949b19ec01a8a4d130e019491291d91df6036c06c8501129243145678be70aa227ea8ecc8e90a4a148449486eb11b13bee5269225130e019477d85af0b76074401a867b1ff2236426f86eb1d9624a427a8195159e47644fd5225899e287a8ecc98700ca2f9c2a68a1e9ff323a401a867b08e6178426a848918662b8c0ca818f0f8624a44a4820d1b1e4762526cefb03a200d42ef8a4d01b603648628dcb0d0a148c9114a4d8bbe3bec2d785bb03a200d452684df0dd63b2c28f84f51b961a147fc90c524474864491895b071f133c1c750c5832a488a7fcc67b07a20bf434280351e5a177c0a9807b02a20b8c90c893c82a705cc03d81529b97177c01a899111d601941a581950f12133c7e34a4d8bbe3bec0e880350cf6293434285231b9623940328f2d118643147fc88c91b1e2384910c34b032a38327fcc67b031e2f9c2a58551159e28aa6c7c3d11b1e0b8c17e4f2d8bbe0cd49024dcb8a46177c01a847309aa12246e98dc5154e2b8c1a587850f8608340f686ef12c224f449b918f057e10440b9818f08b60f444ad46ef89aa372c81a8173031e060c4b1898512fe0afc2088c171a261bbc2314dcb8cf60f440d882fd1e5a0b8c47c82bf1b953cb61e88d8f05d1293601a867b11ba264429684d500ca374c52688ef05fa0b8c796896f1b1e23ac0ca8ed29e5b13541c78fc69b1f03c40d88d8f022e13d400d801f029a04ac2098f2d165d3bee01a867b0fda3d04474898711b2019423985210bc213546198195031e24a44a480d91df53d062ef8ff90a463d0406d80d9244211cc26a8dc5206a0d2c911c18f12b5488634285df006a2324470818f24330d2c7064f419ff2148c01a867b06060bfc1e983d1077a04a41748f4111ca23245158065031e15445f390c5899e237a7a0c5230bbe11cc26a8dc5069640d40c78f4112b540d601a8489154e1e148c78c3300c6260a7a0c0f102e6063c0c18c2712fe006c7a04ff9806a19ec46e89910a5a13540328a4d0606036c06c896f11d6063c7694a4d87a60f444fc8ff912dd110e33d861703ca110c37e8f19149a3ff681a8f8914461c5c5054f898e461c744fd4a4d85962c0a221c67b0c2e07943f682790886293413e8946949b486c21f8a4d1026288c40c86850bbe0d1c7bbc4731eed29360f2867b03323e24181850301b603642de85d5149a23a446c89491252148426a8063068a3ab2526c199068e29343428e0d11c213546e24a4d906623743b8852d14993e260cc839507b63e2447488d9129211cc29085e109aa018c6194f898332177c1a3843d10122b743e08f890ae6317c26a8fc70b9e2bb4464443f83ca080433d843f0fb2289451088830606135406c90211b89110e0f28ce7079e0b2c221427984f2431490e8ffd218e251c14c893ea18f0a948634ffda23a0a0c90c829b12aa1c5438489571ffa256290cc9870e2a1c244f88ffd13e5431613c86fd050619ec30b81e516063c6481a82a512aa1c8c4a75035944a40d45104f1987ba1b7c280830296070f3c17d824d0716117213cc67b04f20a9414c893f04fa2a2e30b81e50fd909f64768955129e22841a38eef129509e613e82790fb910fe1ed83dd24361f6451289471442220c4c587e70a46135457b818f0aa2341a13cc283160609f41419217243a447413c843f12aa23f449f852300720d2c0ea8b8f1e7e383c49d8939082e0f4478c443f853625ca13cc6eb242e487488e921b12960a0c14d898711ca177c342852308e613546908dd31b8a2b8c4c6820310d603c420881fd0c3a)) (q (ReplayFast.packedGroup 6 0x1f0c6498ae3109a04242bd8b8685af178427382d5063e24a401c91d9024a261c0ea82d7129201bc0648a1f08d2131c8d142d789ce0b5418f8929219606d41e88a1f13f6116c69c8469098e15342099130824b0b5433d861703ca339c1e78b0319b2140c12685bd0462193c044918c805b09e427382010bbe00b409286fd0e461c247fe87d913be185429182d72042244c01c8c0105060b0416688f713c207b40ea820d0f86324c707898b0fbf157c73842d78c2a0494391870913be1bf42ef84e70cf61bac06c8883007a18ac041865505060b0416685af1f8223dc4f0830307920b8c0f681d5072a0f7c509820d131608a43de806f029504967e88124855b244c156898a824b0b5c29186850bbe0804092828305821fb423987df20423dd23f6c6850bbe220c44383470aba07b47b947df8a461a142ef8473007a3cb41ff83470aba10de36388ba87ff01343e980f119ca309c0b98442824b0b5c34285df09ce049421b888311ca0d1c2ae81d5053222ec7a387c111c2082c02681ed07fe221a21bc5230d0a177c1008473086e40843518eef11761b1c377c97305321f7221bc4730a461a142ef80d9026e05cc0d78443068e157477788bb0d8e0a644b94137809a329c08b412585ae148c34285df09ce18cc30b81e5110a049444188c9068e15740c888bd168e324c403813711c20ab601c8acc826f079433d804d01b20f141818cd901e20e545148c27086e068c1f588aa824b079444282330a461a142ef809b040211cc01e812520421a8c77788bb117a209c3e088210d8e324c3ef8487002a005c10781ed055a04dc6d88922826f065c829412583ca221433d804d01b20f141818cd901e20e541ee8c2702e6068c29186850bbe022c05f806108860d1c2ae8eef117a25344d68a0d142e1eac0928136888700f44c587dd0a9e131c68342d78fb20b5c7e888dc85af0e2c4c882cd05ad0e2e296803d068e177c14c8c1922fa3f1a16bc52d068e185c0f2888512de0b5c4758fc708d2131c2a78c3485af06440f2867b009a03641e2830319b203c41ca83dd1422309c4fc81a30aa226bc09283eb086e202c3d58d54805b09e47e8827909ce0b54016867b05ae1bf438a870901061bbc2218a2b07162332221c03d08e6139c16a80830c3a177c69c86a713b6110c4ee46f385aa139c69c86a713e60a144ee46ef8cf627e44f3838b8c2a2b9c3798b8285af139c16a831f0bbe0b5c34285230fda0e2c47288e103aa00e41a59227171e2b341428f3f1192221c45581b507a2357a1c5c5230d0a139c16a831f0bbe00f437781b503520e2c90c892312b6257423484c70a9e159c555438b85aa139c03e808b1a7202fc2bb80210166130c30e838a8fdb0b5c34284e705aa0c7c2ef81730dde239447081d5031605fc91388c911560a141e88d5f110d1bbe01e847309ce0b545828685063e177c33d807d011648a406181d10b6a16bc05986590c3a0e2c9138923126e110e26381ed22ad0e2e1018973050a27f2101c03d08e6177c77784c70406455a16bc4e705aa0c7c4c888dd11d6075401e852d05ae0d2c5c78acd1c5625bc00a90cb1f8e27e42a68bda863f06ec653827c85af14b401e82d509ce05cc653827d11d6062c0bf896f135e0f447e3845b098e104c6e988ee84fb0364556402d84f20b54273867b0c2e07944428ce7079e2c0c3f682fb049a031c28180d90dfa1ce43a285bd0d26193c045827d0d0a0e2c22d8173035215dc2618471005a00ac18f86ef05ae238422188aa85af131c16b46ef8d0a248c4d684438696101a16bc03d0a46374c6838a050aa2258a13ec5df12de237447589e713f23f1c2a8818b0a5a0d2c2638b7884f30804221827d0dfa1bbc51187fb129e09e42ef81d51ffa289458386150e161f0c3fe8ae311520b5c40c48a98bbe204c2938bea84f31bbc13e844304f2204c51187fb129e1a142ef81d500ca00d445488190bea137c375846f1d96249c80d84f5069619e41098a0b0f7a1f1457e88bf1da122a6377894f006a110c3fd806503aa288c2ef881304f2149c5f58aa715c61e143e18a851152084c3fc81ed069628044938c171b961a4c62284c5229d2fae4098473006a293667c8a268ddf09e4221827d0dde1bf41008ffd0c2a29344c38a2112aa476403281990e223bec16b89e4949b185437786fd04021c8c384894713be293416bc5f509be0b5c56f4a4d93c2019401a87d90a46177c916888308e62bdc6198ae3032a1f0c4898a851a451bbe37e867b0dde23b44aa893f0a46177c38a870903aa255c4ac861507a619e46b485011dce16bc315876b0caa0afc26284df1282486c45081ed1a5e2bda377c0350dde261c91291d903aa01945268929032a02b477d878b0bea137c2378ecb15c213d433c89fb0e06279423784df23b2287c23c862b0a9a40b42c3801b17d529368ec86eb01b23fe446c46ef806a177c38a8a4d0dde48bc77185f509be11bc76584f50cf227c44bd81d500ca0d2c3c484cf141919e630a86789dc7148c2ef8035245a3b8c0ea8065015a1e243c2834b154e2bdc470522f832a4314865897a9dc723944b0834b032a34aa377ca4d0a46177c01a86eb01b248b43778063031e02b43c28aa7156e2bdc51588e52206075445485af03da221c15f876a8ddf1bac5268ee303aa1bbc51590cb11911bbe375922d01b2) (ReplayFast.packedGroup 6 0xa9401a88130bbe00b41918527115211a48c38c19031a12fe37e8ffd07fb259c18fc6150fbd052e4a780351026177c191836706a2249c80d87f9029620642fa84df08de3b2c54584f50ff6487433c81d517b63cb450586c51f1d052e40988a900d32b9479e405f80be3f4403440b38dfa1b7c7fe406980be139c2ef802d0646022c03480b30d0a148c18f8031007a00e446f888311c21c8c2ae8355117622f446187c1169607bc0a58c5e863f00b4191805f00d202cc29186850bbe0c7c46f87dd08e61c8c2ae88bb0f822084363848705061bbc00b861703ca22147c6894d139640041aa8922863f00b4191805f00d202cc29184e70bbe0c7c1c586fd0e463ff425f86a71106244c30a87df050611cc8b58cf88717148c3428eef0d4623849048882863f148c342808b09ce177c1918355063e1c8c38488830fa6277c23981ef0c5641e218fc04d0a461a142ef8eef0d46230c45e92051696052e14180c302e606bc0d188c91156153c7f140b38bbe3f1c46e87d9007a14b4263872307162b0c4c88cd7059a185c0f2888512dd01a6273832304020b541b383511a7201a40a580b302d746fc8e5414b80d2148c46f89231396276c23980e522c902ce291814b11c2230c46680e50e12159446a8de1155e0f941fe8173031622ac5148ca702d6049c46440699f8e237447789e7098e00f4296831e80bf00b402f86eb151601a4342846f0bea137c76584f50a3e177c1918479205a00c4059882511fa24fc4a3819705321c8c70648258d0a177c86388250e4606642ae8e0d117625843e08bda904b431c3ee891313c2019c26781951da902ce01880690d0a177c19183510cf2027c88e80b30e2a28344bd89f103aa255c03384cf032a1e22059c5df1e5a296c0f688f8813f0afc059406991da485c567405fa436177c01683230c660bac02f80690d0a148c41286fd0e461c547fe89470fba220c30a922d08d234cc2398af70cce20745538ae3115a1f7c43087c310e2262c5ed818f2156153c04f8b0c904b01a429186850bbe1a8c3c888bb1142237c4418add0ae51e467778dc509aa252a25fc6fd0e46443a034c8ed11ba3f1c88887d880bf0c8c10082eb06ce0d4402f869500d21e4439c862b097e12cc25884b7201610b407a8a96897f18ac8a78d3903fe37d425c84bf0aea3ffa3c8d21b0f22228447088c3119a065407291428f23148c90d814b1296272c4ed922d063f1c246e9414b88e6148c2ef8eef19f21c24571897d13d21f0c79e4069a43623b427988dd1f8e23bc91688af0a5a1a1c6e98f011a6500b601686b5005a2874034814b1fa2286a0a5c6c1107e229c175803d0bd2052c36d83470d0609e6391852308d2131c6a18b931042199c43188bb0a9a209467d414b8bd200f436084e705aa0c7c4ba834b0113148c3418469098e34e46a189e310421c243408f4280d3022414180690bea137c375846f1d962a2c28f86c1108625444ba8979180200d41a5819500ca2aec65280c90e461c544a986db21962862034c08905060bac3608a1b1092210c4a8803d0bd2135452687910db60b2c15f89791406075403280690f1206540c780d10ee211a46ca406980ca075452686db09aa19ec1a5833504f225d433487150e1203646c78a1913c6254c30a83d31ad2063c0348a15074608a40a58782811302242fa84df0dd611bc76584fb182d2a2e33d8a8a982f1b04424884312a225d401a834b032a300460b86db0e460a946528067104d305e4218c01032a0d2c01a867b0b722d7450c89790e2a0a6c0328ca49803133c3b84a4d868e1c8c2f4803d0a46135415281991c350226360852312a2286c01a85e909aa022436d82a503321c8c1a38e1a811319ec52687150e12286404489e2949b13542f480350cf609e45268bdb12f2079467381372452031c06c873912a625d44f1818f0aca21a25edc03503aa3bda526c5230f861f1457188bf190a2e1a13cc4d5109219ec1a5833512ea19a406c8d8f16ba254c4bc829b1b42209a044c61507a619e45c18d690a0210541748fde805b09e40168a230bbe022414182c105aa280451281ed068e317c3e18ae317b6177c40984730a4e00f45264089805a288c13c8089144a2f6c5f5c3470bbe204c34284e708e600f45f586fd0e16020c3fe861d0c5a28040f6828d186d2fae01e88130a4e11cc1a385df0d0a1a8c45d882114990226016827901122f6e7e8881895cf2e3c6d84089805a288c13c84e7063e249c1a580391026406c2ef8685011222ec35186fd01060c6e30e881308e6139c51386a719f2280416bc81b03da315a09bc61703ca2c0a044c02d102611cc511834b0072177c13c87c110423cf424387f9002e0494107808922dd00b613c84e70cf600b48ec82d714422ab409b86fd1ffa1c44041861513ca197c31685af0bea281c78c88d903da0a344c381d506352ab68ec828305820b34503898703da0754509831b91d211cc01e85e1041a1f0c5718cf9143d04de16b8a2123b2139c50988e908e600f42f0813712520d1450f84c719f220843ce88631e4d04de2f0803d11d2036409b8173035e068c4a489b70ace287c23484c70a9e2aaa044c2d509ce02248a7841103fa1a4c13b831b045d0b5e16b8a139fa22362327c3bb19990b5e27382d5063e24a401c91d911d211cc2f082d713de1a3c19980e51e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x16a427d844b035206d477380f500fa00bc126822b03fd1b1647e86c511e5136623c8a1518be172c59f864b1246136401c8e0f129625341e88bea942b11e414182a9053a285401c8e0f199a014404584e117d602fc1e78cf387a201f2666c93f1272036c673457b8a462ab423c85df12ee271c2bd86fd0e2a27dc62988f5182e32160ca8ace98a711bc02884e109222d7c2d484f50391305e14188f5053625c40f28619198a1f7c03c4beb88de19ec02884e109223e945af4acf8072019c7b0457b8072148c34285df0d462abc45d88bd136a1f046498e0f128a2b3c1a8857b13a52b3e0cf83d100721a142ef867b245207447c6922713a60a0c89f4aad88f211bc2ef867b06460d2c19a8977127a1c7c50a815100a2022c270849116be16bc27d922906062d7403e8a97817a113c05f41519246133433d88fd006a019c1c7895b07a2036c91482fd16ba0744171896100f625a430581510c9a157c44d897b15fa0e9411f4a1585520a7447e8961142701442708ce709f62d7a21fc3670ac1080e02f802d0402080c3439021064610fa343d0190d0e284c46f87dd09a630fa509c5230d0a177c35188bb17121f047778f1f110510fe02f802d0406406429185df068e0cd43ee88830f8e00f41ff8947055210fc37381d513c1080e291820306460d9c1a888ad0e3e25dc47180b313a522b629186850bbe1a8c3438871115322f464988bb0f82238446186c5807215ee0728f8d0026041a101c523040615ec36286fd0e2a1c2438f89f713b225dc4e388e307a600e405984c715ee274c41084150f3a117c7078f3f128a067c4da46c58d0e1b1446f887189a63712362c5230d0a177c35188bd192622ec5c48eef2256238444380391c1e2abc36288c9115622841e881a9082e1b5e15e845a8af7080c33d80d90af62d7418281ef109a1bf438a87090e3e27dc4ec83d31a8e3f7c2da86d6909b148c34285df0d4622ec3e08c5f0d0e0a744728fb512e51a1e4e38eef11c5080e29185df0cf60d2c19a857b124623844bb893d099a11cc01e84890e3e2a9c44e912b126e025c0fe8411040633c4373861d03a207548c68cd912c1080e14182030c3a09fa2bdc5230bbe19ec06c857b0dfa1c54384871f13ee27644e388e313a60f4c20a8473007a363c078845d128a09f414190ab11e915ee33d80d916ba148c2ef857b0d0e213446f897308e600f4269848919e2075457185cb1c652136343867b01b22d7429185df109a09f407888c3131a00f4438484d8d0e19ec06c8b5d0a46177c90d884d114224fc438c1d50dcd213690d86870cf603645ae85230bbe0e3c7a081d10dce230c6c788c88dcf13342398cf11d5633ca343c67b01b22d74154829d127e2634078827c8af7036433d89c711c6274c23484c7007a363c078887d128a09f4410854f11ea218c0c78b9880bf204c016805f0dce11e42bd85df11ce3f1c3ec84cd054e2134191805506aa15044778b5f03de138462f88ed0f862e942b9457b8af6239c80c8fc70fb213341538687109b23ac01c853118191a1e07b805501b2150408a80750242037c07681ef0d0e05cc62589ae8dcf15ec2ef88e71f8e1c7c373836706a223ac47780390a621a1c79686c50d460a7447688bd1322014464988239d1e383c4b746e78e3e3f1c2bd84790cf61584475803918ee27fc04b86c511da014427082bd01862d7c05f81b509f62d7403e46c58a621c7c2ef82a92402314a2b0c47908de19ec02a80d90a823b3409085070b5e06c488185608af70c8c1a5833500eb23ac0e188ee80bf0bac03a805f068e1f6202fc2eb00ea0c8c02f40758bbe239c27988dd1f8e1c7c26688af007a14b4234887d10422a9c45d889d2252437c352405f866a0d2c33d88e711ba3f1c47588ef099a00f4296846901b2363c43e8b5d12de2a9c4c880710a9e449a016c05f0d6a017c50e802d064601d42bd846f0dd63f4423c902d00621b0442189510d061b6c4ba8c0100ce1c8c1528199194915ee016832300be287403a82eb0d82286c01e85e9029720fc34186db114e09e203ac36706a201d47e886c108de17d426f8ecb09ea19e423c902d006202264ba866912a21a0c50c80e50ecd01d619186c1143600f42f4807509ce0b54044407594360d9c360835105d60c8c01e8975107e19a44a88683114e1a240728d330ece199a02fc05f005a0c8c511807512aa052c5108a13155a00f42f088e908e6139c8ec8a1f011633e426388210f3a218c1fe89291c1e3c9c4a486fd063e3e221fec8e9009a030c0b981af034625246d389b682974764474832306ce0d4449489ef142602ce072868f007211cc79e87c319262b8c42681090af62bda03ac05f14464764474802d064619ec01a807514420a940cc814b0bea137c375846f1d962a2c49484f5130e07540328f691ed627ec4a4861507be02cc910414b91d2236491684730bc23bf203ac03523b223a4191836706a224a44f7819503de0394084879d0f823cf446c8a8b130e075403a405f805a0c8c02f814b07fa289440985df144e3f4440c84730a4e00f45f58cf905060b0457186e714010ff640985df06460d9c1a8892720361fe401c8813144e3f4440c847310463cf20a5c05f144e017c4a78813005a0c8c033814b144a0a9436288190dd62a2c49387fb2456075437e8ffd1ed60ff2362c05f144a) (ReplayFast.packedGroup 6 0xc26489894700762b5a0e3c5230d0a1f548108cfa804b00b461a8685026a071c01287530fba078c2fb80531d52314c4e582d306621e420e3c0d90cf6272444181e30bee014c1b58a691d5208845e48c5316de0b6c46181e9110e0a0c464833107de0644184413581b200b47fe90171f7e078c2fb805306d62c9475483c8804b10c42ee8473098e148c23484811042218c06c867b1dde0c8c69781e30bee014c5928a691d5208841c68c5316de0f241f1802500520b4c1c28387022e05cc0e38135025d34be77783230bba11cc263852308d2120441088bb10c61f546a98af113021bd40788d230dda01346724d23833247ea218c28318a6405c2184c538bee46aa218ceef0bba11cc263852308d2120441088630faa354c21889811732370c79b854b0f5e275c30a872b1ce130d6291867b06fe1d4c4e48469098e30d44af91bf18a61c5438489d70f5e185486583d30cf235a44c085011dce01c406481d11f79314e2ee8473098e148c23484811042218c40e837f1dde4134191898101b6432c67389d7131e153430680731a4d30d62ee847306fe1d4c263852308d21204410886306ce03642bd8a8900f61bb401b8c3523f642ac0b981831302267c0768f31077d2a26273808b15110dfe0f185f706fd30d62bd8c35050603641b3898f051226fc3178097153e00a408e811709ea05cc33c8f3713ad30d6029804d013e1bb44c78289137d2ab617587a711ce13cc7e388dd03c617dc1bf88af0bba14b423484c70fb21c8c5568e3719ae25bc5b788eb172700ec61a8b930a9a199a5b7c0db03c619ec029836b1d522c948968a68955b1f640f18331204a47fc477402d80be00b435a414b80aa03642a083551dc100b602f802d0296196a134c51b1f9d052e50e871f0bca20fc45386c10a460bac34182690db60a9c1a3814b143611e455689750072065c820841f117a199c70c4aad88de133433d80d90a82359428384e10a96254401a80671c9d052e01e814a84d3287434184cd0e3e1794360852304d2286c21f897500720d2c55789b3012a2ab40ff895100a21384518897916c707543058e7e955b0a0c154895100a21384509c1a9018509a634184cd0e3e17943608523007a11a42458821154e1e7445d889d142625e42bd897506963a6c3518f3f02e61a2434089b30cd2278c04a841301e609a2509c29d01eb182c0fb405f80be288c02f802d13a2176c4748a1f099a03d451082a7214e045446c84790386284c49480390a4a065c7a88d4f11463c7a509c46f11d219ec06c85411aca141c270854b12aa00d46fc41c386460d141968929038627ba08ac2a7099a176c47484730a4200f423486e719e23a5c8288f2903aa187431089e512aa27bc4c38a07084a022c0fe8b6e81eb017c50f802d13a2176c474867b01ea11e421f89290072149408a832306a227bc34781ef01ca2ab44008a130f861eec6498bd7020e042418680c7032a0b6c4aa830100a213842d78b2a955b0c8c01c8479143e23a414182a9053a25544c380510116138451880c3136e115c5578c530e3227ea08ac8e90a4a00e426685db0cf604545098beb12aa019c0ca81ff083e02b437e89fb0f0a1e2c55b88a50896261c0f28c78942723a429283d307a227ec4a488b78316107a0ffc4cd00ce06548f08b6301590456154829d12aa284c4c340f593a213342ed88e90402180c46c84730a4200f42348cf9103a2a9c571889d0f86112c4c381e5079e15ec49480f506460d4479e89ee81eb19ec91483031292140c038854f231616f202fc05f005a07fc4e686850bbe289c07a8a25054e429c1a38eeb103211e408a8927203600e47ae814594b633b445d411588de28941a382a70bbe19ec02a80d90a823b346b285070b5e1314270894f006a04541aa87f903de317c3e187c5174a22946ec8bdd2076259a08ac0d9022a0c0c09080ed028a071a07aca270bbe2ab440c8479087e249c80d8039069603d437e87070e261ff45058c53129e134415480671a460d443fc80e5116e061c0bd89671362036c2af83bf0fbe186403d4d2387a600e469187c3174a02b40b9817b08be106c4d84d238cf62f6c10987fb03a231e630c8f1881eb289c5568819087e249c1a5901b0d0a177c35188bb0f822e2477f88bd192622ec3e08a27155a206421f89270696406c23c82a9053a03d44a78a130ff52ab634285df08e6149c01e84c9237220845538ae3117622743e1844b0ff615ec493834b0d4639cc51f8f3d0e2628043fe87f9141610441588351170515ee1b38f208897075414e860b0407435c10641ff80be00b410185230d0a177c10081ff2032112c2bd90210d4622f46498a15054e0aa414e8291122623dc4a389e10072383c02884e118f201dc4c54a158a461a142ef820120421a8c45d8b890f82317c2e58b3f12461f7401c8197243115ee23c846f0a461a142ef867b01b215046b28507098a152c26c86a3117622f43e08b8916962e642c281730ace391c07689a91e3e26b226cc05506460d1c19a811501e21f4a225d01908f2148c34285df138e1f1c1a38cfb117622f456e857311ea13846b28977007241020ffc5230d0a177c21f8aad0af61c7c35188bb117a1f045c48c9309b20d4407a8c5f0b9607bc59f89ca81eb0d4423c846f040219ec14182a90d8a014404584e109222d7c06180bf0b5e)) (q (ReplayFast.packedGroup 6 0x4cc2fe80570c3613ec5cb413383be10fc23c846f005a009404f85230d0a1c7c2eb867b12be04cc0ff86ed00a2022c270849116be16bc27d824b1dce0c0418182e306461bd43518f0d01ca22ec4598ced1971092e1e983d113ae22dc4c041ff806607fa099c02d03be10fc4af8025099a11e4237809f0a461a1438f85d702660c8c1a886a30dea22f40728b4b209a260412585af03ca263c15186ed00a21384248424b81b60f4429186850d4622cc5eb867b1dce0c0416d830d0ba207c457589bf0ac6159c04b815d133d04ce141802d087e257c26684790c6619ec184898100e2153c82680c90316218442f8c05156a04e4099839517d61bb403c803305460a5c54e8103131e26fc03f815b01be0794662824b133e1d441d180e50de90e8e66c8411231a12f4522430987a2036c5f58ce720b21bb20efc02d004a027c29186850e3e175c17581df104e237c3a988af08e6134c43881e323720c8c4108aa710c622ec44e869b0cce09f43ee90030662248c4e5805301e207ec613821b02e60a0c7b186c91d0909f633d9229129a15445cc818b031e05e4491894b135a03b413e41df805a009404f871f0bae13340ef83a30a920e9c18488e111060d240cb838686131334291871f0bae11cc43891b910422a9c431889d0ece2cfc30f86210612400c1988d2312fa24dc49e886f11f90c262918309078e0ae447b4767899a148c23991b91042218c38f88710646078c14183c720060cc4155893d241e23f21e3c1e3064639ac2d685230cf6244c826833713161f4c06d81fb0a0e388c2a58947032a2e621d3c71f1392408443843a38a461c7c2eb80d90746014c1b58b25074e220c1e3876702e6061408b8aad81da22aa3b3c4cd083e2e2c51583df07ba2324472854f1d0d0f1e141829517c207e444343a786d6014c0f180d9099a148c342871f0bae19ec23991b9103620845538863113a0e9c10d82831d0a182c2548b990b0a05cc2b3811701e203b41e289a0874f036433d836b14d22c9402981e9005207ec0fc8c57184e0ba43108173078e23dc81b898487471334291871f139234bc3ea847310e20aac8dc832306621bb441086f5009a218c07890a919ca26020efc025099a00b404f85230d0a1c7c2eb867b03be15243b381e306ca48a455688c911c201c42a780c903164134430885f168e2ad43518139066e0e544618b2505f614041718a2907460e9c4728a2b0c320522556c67b06ca078c91484cd0a461c7c2398871237220744108aa710c61ed401d8337209a258c0fd8aad15ae422449c4aad8cf60d940f19229050639ac71185a900f224e470382a313051ed6234867b245213344ad80710a9e2ef45be858512f61814305856512c225f43978f188ecf077c26685230e3e19ec4e4895f08e611a443891b9064620744108863209a260406d922919ce16ec4c785070c1601cc2a58d2683bf19ec1b380d903be113e0298b2514d20ef417480f11f5e113c61341df8af60d9c26685230e3e175c4e4898f08e611a4305807323722df4553854d0a9e22744eb89811d0a190c1e981b10506187c8da8464813f1c7c2eb86330cf61e9c04f846f08f217f402b805d09262b1428f84fb09c2186c7e388eb11da1f6401982ab03fd027e3d3871f0bae0bac2798fc711ba22bc266852d08d2027c3ec81df11d640945c941df88d214b426681e30e3e014c1b581db16fe348c19888ed11de03c40fd8ce517c225bc162854f1d0e26420edc283052a086c0fc89fe813f11a426688370f6a078c33d82eb06ca48a44b780710a9e2df4305899103b6077c2bd80c7234623aa012c02d0cf600942378479070a148c04f86dd138e01740f185fd00ae2b144bb84931d52131427084fb13a623d430d80e5066e00cc03387c720ee1d9c14f89f723d225c204fc47908de3f4426f85f50dd62a2c81691850dda3b2c4c7803112be1d4c0338195099e13d404f87d5202e408414f8ca4813f133c0ca8067131e148c04f8679137e275c1448715086315348f0438588f211bc3d3918511cd00960168aad0a46009436e89c711c611cc2ee84c7170e208443188bb070a40643e38eef15e2400c6a9832313a625dc4a280f103f6014c6138ce517c205cc47a828323f50e162638473170e20843ce881d08d2078c33d836524522514038854f1a4e0e144bb803b03160324555851502050e1606c857b220625c430689f6804b148c342802d186a00941c288df0fba248c23985dd0e460d2401d81970d4622ec45e88211926121c00a8db0870b1a1401683851392220c47081e30bee1c8c1a4819708622dbc822804f05a6087c0f48a6296df220c4708431032e0d243918685070e171453182c705a62394450918100e63292531c5f703c639ac1a988c301ca2c5c62583e507de22ac44381f919290e1e29186850d460e1c77a88bc8863065c1a487230bee078c2918685050639ac1a988c301ca10c45318fcf0ba2170c8228a7d17960fbc4434431850617dc2b385651156233431583e3110e0a4c14388a111ca139c5f243e3885234221c3c523071639340038fc4870b148c01684730bba11a42638481104222ec0e381e30bee0e1437e87230e123ff448989df0c2a1f7c01d862b15be125c4c584e7050642ac4a343858bee177423984c70a4611a42408aa71dde0c8c735828305a60c248018d2311f9) (ReplayFast.packedGroup 6 0x14ac1de8957133603240c391c714190ef62ac81c88707279c87189f8870325f4871897a861304fc0e686fd0e0e1c4c1de85df05d60c241a583810d0a14ac1c1876d11be229c23986c70cce3bc21c1c52b069600e41de85df08920e0c87988cd13da132457b8559154e2b8c0e4889d0f86186422589f287070e0c45081d5099211d66448af6889314ac1a583bd0cf60bac26883c7145623342ac83d30db2072435d85b50c323b9c47280c709f6479c7db43c789a2019c2958685069600e42ef84731d5a408c6ea8e7302f6199c0428779114d0ef633d829d05520e0c87989f313da0f3c09dc61902750e0e4ab893f0ab247321c0c309007204fc0e687130e0e1bf42ef82eb1f8e20b44f389f911ba229c87985590a661324234866711da07245ce82a90c0a171c7364309827e073438987070dfa04cc33d88eb124625f44bd88e121e615641e9852711fa1b640e482a923f61aec2da81731dce093627d8c90839b04fc2ef8699049a1a141c08039069614ac35188bb0f82073423c846f0a7213742479167003a0c244a5917317b6297c4fe897313960ac41d143098bbe1a1435188bd192622ec5c487c118ee0ef4099869905060aa44a083a30d8907361c0834b0bbe0934342852b0d4622ec3e08039027e1a641c188df08e611246e283090d8e3cf44a584c5050607344e543838bbe1a1435188bb171204cc34c8fb518ee22a44438383077b3be452d4383812e0a0c15483a3114200745df4381849a1a1409f85df02661a64491838111c211e4237853909ba123424791670b5e00c400f801d003623f415484d1070631dc16d89370a160e9c0f7893d06a23f0c24a82e30d2618c48c643a7a13a30e430e8ff312f90e8e1a8849505b21cec349438389a2019c15485df02661a6433d8323066a48a449e895b1f860b8c0948383015a1e2c452912b0c9624dc30e918c870705cc0bb8a7912b90e062ef81330cf611cc01e8527099211a47da8cf91ba60c8c5538ae3127a22743e1912b089624dc4b0841103ca0f3c158922908b6256c0b981c100e2442c47e424d827e177c09986991f8e20bc475881700720d2c63b89ff012e093446e847508f211bc29c84dd091e459c00e88ed05520e042b78c1e870300e44f386930c3e1a34477835109290b6e2ef889e849b04cc4758039069631dc4ff86990a66132423484491ba6440447688ef050613940e6c1c121e60d440fe8ca71be104fe2ef813305d6073416d8039069614ac12686fd027e11e4237853909ba123417f9167062616a42d788f5128a01e406481871c561e743e0917317b623ec1c08970827f093437e82eb0266073416d852b069600e42ef813f138e238c2348473090e2b8c3e18f3d13a60e0c52b821311f6075416c82b112e10e0e1a8828305b223ec8b9828511ea25c41e7901285b30d4404b841103fa117413b83bd05b104fe12686fd05d604cc0e682db0a560d2c01c85df09c6433409f888703da093c10887c319260c3451586ff119a422c0b981b9159a2322186c5590cf1093e866888709c60a0c14780830496228209fd0cd09c609341758133039a0b6c295834b00721a142ef83090f3a22ec350813f0eda229c33386ff13b6422c0b981b9159a253209fc2eb0266073423990cd049a1bf416d852b069600e434285df0cf633e457187c31e7a04fc52b821311f207541a88989059604da09fc5df19f2206c23490cd09c61bf41418d390106187425e84c118ae093c0f689dd12821bfc0e08f93027e2822126c2eb0266073416d852b069600e434285df0cf61a8c45d87c1061a11e4237853909ba123417f91670b5216bc47a8bdb22e625c447d83cf0562093412a822b00f2036c773430d85d604cc0e682db0a56177c342834b0d4622ec4108039061a271c471847319f10c361758133039a0b6c29585df0d0a0d2c35188bb0f8200e48668309110e22a40f6917306a2296c4508285024a2392184c8210f8211cc2438cf9002e3d344fe42db8d0a177c491897709c61d3c866893703da0bfc470852705b50bfe271830c85b711cc01e8cf910362b8c62b87c30c3a020c14182cb22ea08320e6c5df11ce3f1c47584e3219a00e41a589ff03da0b6c10887c30f8a2b8c45f82ff039a0c2446e830d88f211bc29c8d78861320b4453846922fe4534476866721e61bfc4f342ff8a3e14cc1c188dc839b43344ff81ed0bbe0b6c10887c5117e20b4453874f14b61a9433e867f0cce279c361856f03990b6e86689ff0e9e138c141828f010623b4125c4bd0382378c27a8a4283bf177c60c8e3d14b504ce06c853d06ce3c8a02fc05f139d009634c85790049027e1b281e30cf6036402982ff164a3ebc5d04025805a19ec01286330e3e027c342852303be11bc23c81330ea6078c2fe805700ba0bcc5628b971d52248c30284c509c213ec4e5894b0c36039419b87dd06023a5451d413383be11e4237802d004a027c29186850e3e175c26681330496078c2fe805700ba0bcc5628ea90c0a138416d830103fe3a144a3889d06922d1c7ae43018bae0a0c735821f064607e435188bb1712190c31088f70556250216dc913127a23f451c82ab1dd1092e26685230e3e175c3ea824b12be071c8108197117a324c660424b88de148c33d80d90a8235940a5850709c21bd42a586ed14720664869413383be11bc01286330cf6))) (q (q (ReplayFast.packedGroup 6 0x24dc0b98e41127a0c062b882b581e632ba08dc5dd0a4e132c2398d21154e1e1440d80370d0a019c33d80d90a7a046c3ea86dd09c60ad461980a71bb205cc0ab898108ee267a15ac4e30a7a0a0c149829f213e26fc4c787af0c5e185c38580830cb237142d683230a0e165c762411b8a7a03642ee852708e6348457187c3006e19ec08d8c33150a05cc762832306aa37145438bdb131a274c47c86fd0433138c31782b50105046e29e80370a4e0a0c8638e8d054a1f1c27186170c5e020c32c86fd0b5a374c6e285070fa60c8c2cb80f102350346033805f013e19ec17587a711d6237447387d90bbe00d406c846909960d1c15280d112de37643c28aa7156e360c24240d1854a138c475853d105a1e3401a812d0366156c06885070b3636542d985ad0ae212f40ea89af0cb226440c082b51cc227fa058c2a5099611a401a887d23f6375457181810f862a1c042405f813e009434c881300be289c512868503c602c44e687210432206423c846f0bfa015c7668ac505e63aa4493901b098a138430287f90692253c18080e500ce00cc83b42198e42175c34c805f03c6204c2398eeb0a4e13248dc832306620d2455387f9124e22740fd80f100a6036487e8117043628040b98283057247ec4a740b18d32017c0f188130d0a28942fb81251032149c058894f009e022c1698bcb09ce3aa410f8c531cd6280406187f903d2249c1918173026b0fbc072803b2289049623c846f230902c651288130d3211cc2ee8527006e132c69088210f3a22ec05889270692400c7c284be81631a6402f85f703c628944098053026a3aa457887f8813f19ec09281e306ca48a404f8bc100f204cc0e68201004a0bac10c85d7061a02c424c892311be252c4a6877b0a5600ec23984d700c603240c391b918662c2c41082970f3a3c5c04240b18bae04cc5e0844911fa22842958473099246e4553889d01622564383861f0c8618143058e07127d02c609988fd0a5600ec33d81e306ca48a449c80c9099211cc8dc88210f3a125439d80b10e26255c1e9840e892b05cc0d6810301c624ea058c4c90a5611cc8dc8aa7113a207455a867b03c60d94914893901923ed419b88f3082a02c414182c323823a12058c071170611742318957072a02c2224c5d7026619ec0f183652452019c268844911c2232429580330192061c24a80ad15761e143c58337180a2294461810317ba038c51588ab0e8e0f4c0d68fa2892b0d940f1828305463f54735444989a21a142eb820105d611cc29391b9103a206c4108aa71176227422484950e0e187c51f8d5d0d36190c62b83370c0e07cc33388670f6d125629384d108e646e440e8449154e1e14410803700ce19ec0f1836524520bac2a487130aa212548fd80a702e605ec0c3807f12d6258c4bf868d81e6358a2a8c8bb0d0a175c19b90930d42215c43386668a93149c2688473237220742248aa7113a19ec0f1836524523ed419b849523f63a140c386050c16381c4c1449586ca078c1418297054639ac2d48e0713e626244c6873b05b1112601b846909a2019c099867b03c60d94914895b0892349c2a5855312f61d1c1e981c9060616a406384fb23ce4032224c6050c16381c4b0438385060a5c68d8936861b3f1c41688eb12de237447687b30192061c2998071099211a48d191cf23f5086633d812503c60d94914809f178201e409981cd06fe1a644e388e712ee23d44a288e30a5603240c3803b08d240348fd8bef0b520a0c19b8e0713a625c47d78289003a0e8c47d409f824a0734012809f103107361bf867b08f211bc2fe80570c3613ec249409f804a04941bf89cd0bae204c3428a2706ca078c2398527099246e4571809f124e04fc4a7804f059e2a3410d8a0103d21884435413f8cf6078c1b2922912ce0324513846906fe273404d803700f2061c80691fb0b520a8c70387fa813f0dfc4e684c91026149c23991b9154e22742eb81e30cf6027c06c82831a8e2f745054125804a1a6402f813f0f4e1d4c09286dd061207344e4847908de14e426e848d091e459c2d485af0062007c00e801b0dda134410c86fd0e260ef44eb42198bae04cc4af852b0d0a1a6433d830d0f5e1a4c30f8643114622743d88b470d460c8c19b92290dea26045978bf5030e267c10c89be861b15bc62a81c5098605cc4cf861d0c62190c73789be839b0c242eb813312be14ac01d84c908d2073437690f30f5e1c1c70543098c0a181c4eb824d8e8e0ef20e6c5d70266257c295803b08e633e455387850cf6093437e87070e261ebc4eb855907a60ef436c85b50c321aec4c78ee70546073411b424d8bae04cc4af852b007611cc67c8aa7113a13247da83370dea093439d87470f5e34544eb424d8bae09345ee8e8513ae18141de424d85060a5c16c89be824b1a64012805f027e1e9c3a9813312be14ac34282ff061a27244eb84730076177467c88211176049435186ff0f5e43cc12686ec824b1a64012805f027e1e9c17f89c90bba1d3c3a9813312be14ac3428323066e1bd418486ed011607047c982d5024a33cc232430985fe272401d847319f2206c58c90cd137e09343d786930c4a315c0f48ca1133e05ec10c424d89c6427c845828302e647ea0e6c173049904fe099813f039a1bf43838713061211e4237853909ba12342479167062616a401883810706) (ReplayFast.packedGroup 6 0x257449e81e90ca225f216fc1e30bee268c27182eb09e623b447587e3009e022c1698897179600ec2998c1b1d52087c061909f13f227fc4d788ef230607a40b989e70e2e0fbc070862505be04224d1c05301b214f41b58dba91531d440f187c70fb2220c4a382f30bee138c23985270bba013c16983531796306c10f909f0fa623dc4d481e913be19460738d0287c3078c19182f306920cc4454893d11fa25dc0fd8c0685e71f1c4a385f705a639aa09dc05f01a21d4404f82eb02761db47e388df138e1f74453868508e6149c2ee80370bee0f8410c88bb0f9a20842438467002e004472982f3141a181430b8973053e32621f0c09f0fba034402f832306920cc4454892282771d4433d80670ca2268c52d8a3511ce238c4bb84730a4e177423480370996064c6198dc51c520a7c37e8717019225c44fb894507c204ea51ac06701361d442fb84e314be237447086852302064c2958a6515ae2a142e28a6305760b1c44388e5160e16cc27e84f70fd61cdc3a188cd145628d430683b10026302a3f5c4e30fd52c1e2fb8e5305e628ac30283b1087a302c40580131c752b5e27185f70ea2152438b8a9d89ee394c5154a8591ba14ac0c9809b23021a140f1867b0d4622f45a38c93100e28ec6d8843d01ca031c1ca88c306a60c0a532c5f705260a7c4438cbb11c9297e27185f70bba132c52f8dc50dfa1c2c38b913b14ca384c53cc97d20c225ea532c4e305060a4c84f89dc94bf17742fb88eb1c260a4c14f89ff1976264252dc1e300a6036429e836b023a3b1401481730442086c2fb828311ce238c522c52723f5268e03387510f8e1f6444184e308e6149c2ee8037099633e46e28aa70dfa1e143f2913b13c223dc1448237014e05cc04089a90ae222de2d084f50b3d1d4623c8d748ca30c8c0f1875106920cc445488eb12ee238449e84730a4e17dc27185dd006e132c67c8e6b1d522a9c141801b00421e148fd8dd902e639044ad85710ab61942454c1e300a6036429e811d01e200a44e985f704411d46191806703c61f1c3ec88830bee138c23985270bba00dc2658e6b19f20a0c15d8aa723f623dc3c28173014e01fc04089a90ae21d444898337030e1f4c4c58ea90ab60084328475181b22c82068c05f013e034423c846f0a72137417f8a7f22ce12346b286dd11ce1f1c01888f50baa40844bb8685054a064c706870b0e2e276487189f681a3027c01282eb01a21db43a98fc711be1f7441c88a70bbe00f434284730a4e0d1c10c88bb10421b1c57b82a509b50866351917b0d41034602f809f01a2086446e88e31392220c450868509c6177c1a3808b0ea2238443386fd0e161c5c46686c31456427c30a82cd21ca227e4728f6f1191219e470803911ba14ac04583470bbe138c34286a3117a22a46498f851192205c44382c10c5e07f42d8827f04f608be20e822e902f0d1c2ef916c8ea3036429e81bd009a3b148d280c302320d54443828301be03b446181ed11561b261f88c2b18bd086602f809f0bba11a410c868508e6149c36491bf204233e44108ae30f3a22ec3e186a30dfa1b643d887510faa3e1438b898121ce275a3d8c6fd0f8e23d47c2870b09ca25144ec81b70ab63fa23a8cae30f863cf42ee86850a4e208445d86a30dfa1e7423984e30ea207b43b38f850e161c5c3618213002633fc08580df01c605cc3c6808b0d4e277447c8d6313451e364ab90e712711d9e4a386a711ed1d4640d8e5914c91b6637e9021237e244c4af897711fa138c38586a70d86295c49b46c988d2086429384730d0a177402f809f01b214f436486dd0dda138c0de804d163e469406f802b01e203b44df80af0dea267c0f88d030f5d1b262ee803d19f2208457188bb0f86164435186fd0cfe1c2c38b86c911ea27dc27285591ecd1b2601e853d09c61b0c52b86c51ece1a9c2ac8a088d8b256485289568d87138c141828d213e416c041467f8f8e251c2718fa9011606f4026855b1fd5164629e8323068e112676281bd128d08662ee805f013e1e9c47688e70fb200f404584e5068e086447585330892077c37e870b0e2e1a9c4f389f90ade18ac30a85591ce2130c8b58eb683bf17740ef8c191d2111261a384e501160a0c14c909f1322279c2d8867f0e162ec44b74219868e139404580d90a7a06f40268b1f0186469406f802b01e20b344ff80af11de460c4c883ef0237075461840d180be027c33d809b01a203dc8c090210236237447189c911061a1427185df054a064c70686fd0e2e152451584f50c2a39c436f88c907ba3dac0ea88e4823703dc81085dd099614cc8bf8ae30f86046c6e286fd04321f5436e8e130e16138c1419136843311cc5438bdb1f0623dc4f082190f8d046e3d3882f0fb21dec05840d180be027c33d80d10d0a046c47189c911c2220c27185df006a036429e8347054a103c2a484490a1e142c36181a71156313446180f106aa047400d80210b2218743178c370b2707b4443459189c6130c2c885930a0e16cc2d686548d8714f406c8ec506aa230c0f78c4d162e22ac1f2859781da025411e45498e161c5c25fc8cd214a28aa224c2a5068e036401a85df0cf63cb435188c311762d1c1aa87c1100e2c1c21e81d11dd9103e0b98181031a0c3645584771191046e23985dd0a4e132c6908ae30f86046c489895f20420a945438efd150a)) (q (ReplayFast.packedGroup 6 0x1dac475865f026e27e429786051322153443e807318f503fe2638469007a0da40b981410b22264447581d500e603fc07e8fbc8b2303642a18ec483bf0da416a84e71fc233cc58241418cf615ec0f288eb2452437209dc3690cf6133c01a806700be027c056878b114a034447385db240637a446e8e7d13f103462f9874b0d663e8428f91fb11b9027e04d83690cf60a0c154921711ce1d2c09b405f832a063c4758ec712dd009602f80d10bae04ec0f18751004a077c04f872104aa013c04584e509e6050429a88df11c21a1429586a311762e2487e888703f20ae471180c318360d4c0b981b71156230c5d988c88283017c09d80d10ea200940ef809f04aa13cc272808b009e1c842eb82eb074e1db47e38923114e1a1423985270076400410c894d117622f406d81b71042324c05e8487002a042c083817d01be03944d689cb0ae205a41a9814116490e9e39085d71dd6132423488eb007614cc2e691011f0a0a0c150896f0b62264212ac8a111da3bac4a5409f83be009402f813b0ea2034404f87d90fba251c44184730a4e3ed426484e509e646e437e87070e26244c41089df0fce00ec3ce856f0ab2167c0b981b7159a262a0efc02500be04ec3a881e301a2175c04f832303be0d24198872104aa409449188fd127a07ec71182b9126e43f447084730a4e13244518ae32371095602980d90a7a13cc08e80f111e5077e191802500be04ec3a881e301a2175c04f87d90fba251c44184730a4e132427991b912262a9c19b889d0fa607ec711828305720b1447b8e5713c1009602f813b0ea203442eb867b074e009439082ab03be237c54284d111c2014c06c853d06d604745928a691d8a03c41ca83c902e61b4c05b41df81a200941558721074e04ec0f185d700be00dc26b8dcd187e3f1c47580671b820dac0ef4025874e017c09d875101a2027c01282eb0fb21f7444184730a4e13447da803704aa46e4389835306d620843e9855112250e9e02f813b0ea2027c19183a711060d2419888e111860f1e02980d90a7a3b821d3c32301a2175c02f809f006e135c12a834906621c8415583a7204a248c49e84730a4e019c2348dc11d2e47ec053897d02e6390403f868c874f034412a82ab0276017c02980d90a7a047476280f102e623bc52289ca84ab034426b80370276078c2eb805f013e19ec3ec87dd08e6149c03391b9103a2a9c55a8785113a077c489825523f62f740c387e713160f7c91142558fba026c0f1867b05060a8c73589e10b520e9c181825501b601e21d3c067072a0f6c1ee898b24261f9a0efc05301b214f4090811d02e600a463580ac827703442eb805f013e04ec0ef83a7078e14d434285910f62237c1f0894a8f6314d434287210bae051423c846f0a721374247916700621bb447e8c77054e14ac70689411e1605f44ac80991275051634287210bae272447082a70a5600e40a286a28b2303642c886c988f213746b2459193922284153804d163e037c07880ed118622ac0f786c88a6b237447683e188f2459a1e3c0d1013e017c09d81df074e1c842eb83c70ea63f1c15386851eed0f1e068809f00be04ec0ef83a70e42175c77584c908d21e9c47682a7007a440429988eb01b2013458f80f121f223ba1d3c7d50fba251c27282ad1bce220a156c4e50fb23ed4239852709921bf438387132372277c3f388210ade15643ce8f670b3e05cc0db82ac83bf0c8c81080d90a7a164476281bd0dd904ee06885d700be027c175813b03be1c8415583c7074e1d4c7e388df006a1a1423c84dd1aca248c0c98e0c874f034409d82eb013e017c0ef83c705561c842eb802509a20f8434285350f6211e4237853909ba123c018801d00361f8c285852b12be0e9c63b84d903de24dc0b98e41127a15c452547e389a20aac39085d7181a1a8c4af88bb032629523d8c9c911c2064c26c45358a7a14d4328c47908de137478345358a7a036426882ab0e42175c4e4803518ee0b6c443850b012e13640b98181081e3b1445584b306aa03b40b788c3085207bc84c88cc89b300d4268806705561c842eb8c6087c31c843d3882d11ba214423c846f0a72137424785350036187430f84c30ade279a1e3c2ab0e42175c01b84d7187e3f1c3d3882f00ce370463b91490ef634fc16fc1810109077e3ea87d90fba0aa401a84d103be220c23c84dd1aca244c29582db23861c4c4ef90e30fcd077e26887d90d0a00d415485d708e6149c23481df1ce646e46bd91fb1baa1c4c47b881b13be05cc0ab807f078e15bc4d4891301da312209dc0d100be027c191902101b214f4762817302760d1c19882ab0f4e1d4c37a814b148a272209dc09f20420364191805f0a7a3b140b980d10faa1f643ee82a909b2291444140d180be027c068875102760f8416f89c711ce238c47a868508e6149c2ee84f312ee00ec67c88210f3a22ec3d886a289e7036429e836b037a3b1216fc09f00be034409d88a907c20094271865105be13cc3b6894b1072225c3c6c4db141a1c5c6e2465183c617dc4d184e30ea223744708ad7114214ac02782d31796306c754909f110e22ac46188cd07de038c2b588d489e7138c2ee82df0d0a11cc29384f3007633e4410879d11763e1435186fd0e161c5c3c682d3112e427c4f644f383c617dc4d184e311fa013c1698bcb18363aa410f909f126e) (ReplayFast.packedGroup 6 0xc6c4e687c711ea0da480e814111c625dc01e8469098e17842908af7103a2b8c3e180f90dfa110c4b88e11018e03244a281b524520f44232845f0b5e0bf414186ab10020c544e9444386d219ec0f282c916ba2c0c27d85a91d1103e680e88e30a4200f42638af715c61f0c410886310362074234814112ee0da433d904d128a48a40e881e50b6a25c470880f91a0e370c2a689d913ee1cd43ef40f9a03a238c29084730bc200f40bf80f901fa26d453a80b3042627644e982830e6a15d421386910ded0c6e01685f308620c6c5128883128e00f426385e10a42139c57b8ae30f86110c37e876703da15fc4f081d5234115fe1668452888710c44418521007a131c57b882110c6206c40e867b0be603fc48984e708d241344c583bf13c238442218d071b8615344ef90610fcd110e29084730cf603e407e8a750166277c3e9835720950efe0f282cd0c2e221218dc02d086217cc33d83691e061d2c7ee8e890cfa147c27b84f51b0219e41d28039077e20644a785e1063630821dfc74b0be63a2427a867909ee360428f8431077e22844728a2b09ce0b540ef8d39036a233446483c18e06159432743bf877e00e43a585f31d1213d433c84f71b02147c23484c708e62bdc40e881b0782110c2bf895713e2077c70881b50192266a2bfc039098e2bdc57187c310421e7455385e108d215345558515020600340098829041a181430681ed092e0afc4c444438e9617cc74484f50cf213dc6c084fb0a3e19ec1b48fdd0506125c2da8ff117460c5416c8463223a06a4379870314ea038c4dc43bf83160efa1e0c74b0be63a2428f8039098e2bdc410886309ea19e427b8d81209a0efc683854d12ae266c0da81de877f1d2c2f98e8909ee360427d84f502e605fc0ef893b00f6447a1d2c92711c225844bd803d08d2131c57b813780e618342a68c7a813f00b433d809b006a019c09b86fd013e27343e384cf06d23e8447184690a422bdc40e8aa70f0a0e944bb819523f631141418c1712e227dc0f2854d23162c0a1d2c369006a03642bd85431d8a25c40b98393853608da04fc09b005a17cc218815d013e249c51288190a523a241c984f709ea13ec8fd8d8102f6061c03d89b1077e259a04fc5f302ba10c404f88830a42244c0ca91fb0506114c863415d86de3ac204fc4cf086217cc0338035013e3a24292819509ee13d46c08679072647ec05688e514561e0c3c581d50c1a153457e8ae1047e37f453883bb074a22ac2b188c9145202540ae43938be63a2427b8d8109f60da4141921f092e0b642da8ba2826f019c01a802d0cf604dc4e687c7099e0da41c989770a4a06541e088e308f211bc2fc853f1cfa12345cb8fa10d5e27dc25a84b7003e1cd42a6869717ce0a0c1478d7d11f50f0626780350136341c8fd854d13ee1d0460b4393805a0da44e680350ac215ec76388e312e22514290829b071d04de0338035005a17cc2188137144a2064781874b08d2178426589271d12350c27b881d154e2b8c6c087850f861fec5ed8c4501fa384209bc13707820e4c44144318be60e5e23c846f0a7e0e5a1e0c1370726065429284cf006a341c8fd84430a9a431c3f386170e7a1f7a1c9c1950a4a133c2f980670cf60da43a58fa11d1213dc27a8d810cf20e4c4728a2b053610c21c9c4cf006a341c8fd854d053627c209bc4cf0be600d404f891301b2150c1b78ec50dd621cc0b988830fce14842a68d06813f133c2f98067006a19ec1b48f030e963e844708e8908d2178427b84f51a86360433c881d12c225ec3068e7680eb009447488130f4e027c3ec807511da04dc38e87250e2227e447389e7027717cc2739060826f01d4476901d11ba36bc2638469007a027c3ec813711ce0a9c09d88eb032e0d142978d9082770a9c06c804d0a860dbc762811d02e6068c06f80f1135e23bc0f7832d21ea313209bc07511da407446e8daf098e11a401e809f0fb219ec2f984e701fe23ac0cb83450a5e21f44108ae30f3a218c3e18e2b1fae004c2a6821313f20a0c63640ff81b201342a1836f023a1abc35980f11b7901d604f87d9105a222c2b984cf006a019c3c18785154e2adc03a86fd0e3a1c9438889f911ce279c30a862b0fbe3f2c4b784df0a9e23742348daf1a4e121430885d1232101d604f87d90ae61e2c4528785156e0a940cc8075068a34ac46e847908de17e429f848d09be239c2ed8f1e80eb15cc3c588a50f0a2adc47580d90a860dbc76280ff11ce176c78f9203065a01d446e40ff8a8615cc3c58ae10f0a2adc5538783156a0a9401a8199099e17cc37588731d6223744fc873108d236bc2a689e7090a162c2b485d1135e08340cd80131cf625ba04fc67b06d203fc04f88ed203a050446e88eb007a11a42638daf0a5e04dc43e88e710422a9c571879d113a1f0c707844b12de0e4c4c8409f80be027c09d40ff86d219ec2e686fd1f42237401e80ff013e23b40a0813711d6239c199870d0e3223bc4f38fa713f1034635685a90781027e33d83690dfa3e8446e84c708d200f404f91fb01a214bc2bf88e711d638742bd89908b9b04ec476901d11ba00f42638daf01fe04dc473814111d635dc2978821154e2b8c431889d0f8641342c7844b12de152c4c881b501b60f4456a414186d203642a181bb1d8904de80e88dd098e11a41b4867b0be63c0c3a582d509ce)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xb447e897712b60efc1d283058e7a0c7a17ec469007a131c2f08d431042218c6a9881d15fa148433d80d90a863b140b980b51732370c2a5854d095242bc2d985bb0b5a0c0c1ca828105fa0c1418dc1d5047d0c1633d897101fe24fa17ec283051a0a644c489711a9627ca140c3db07ba266a07cc573033200d41528785180a2adc06880f9026e14941a28acf1b6217140e4c013041103e615280d10ae61e2c57084cf00ce00d40cc867b01b20dbc0e486fd1732152c2a684a9215e03e42dd846f11ca0c0c0ea839515fd07261b7867b1f4205742f988e2826f25dc21888e081f3079433d80d9215e0c0c23783dd145503462908d22813f01d4012867b013e27543ea89cf06d2034436e84cd01f21bf438687191f421ebc4eb89c902a211a48df852112be21f440e813705fa263c039860b1a4e152c2a781c9130216d49144137832a04da07cc075013e273c01289d50faa034436e84cd06d219ec07c86ed203a05044e4895f08d246fc290887d103a2084431904d13021a34914898f0b6a01cc5de89d704731d043ef40f980ea027c4e7802513aa1f5406886dd099a0da433d80f912be14940198195026e272423c846f0bf214fc73e848d172e3e8435789d7096a12dc00f87350c0e3b9434b82a3052e263c4df8b27231904de03384cd06d219ec23491fb10fa0a8c40e898f177a07944eb874118f103e603a809f004a27543ea89cf01a21b741b485610af63b1c4e4898f1302148401b82a3071d03462f984311e061d2c74489c90a3e13dc27a8469098e46fc6c0867910fa263c09b89d6813f19ec016809f0bb6034451284cd01f2251c80e8883007a11a42908d4310422a9c571879d10c622743e1844b13c2079411c86fd0e1a1c644ef87e702a218644898f190fbe0c8c707898a84730794290867b0472244c826898b01b60f6c181832306ae02cc3e9423983ca148433d80d906de0ffc18283c481f3176c33d8035055203e437e870d0e32277c3f38151122614940ca91fb159e415c44141518cf603642a1836f02ba1ab42d78fc10d220f2433640f9899a03e40a8891281f3019c06c854306de3b140b980ad1b8209b444140d1813e176c016867b06d203e4068894f203a050440c8927007a11a426485291a862a9c571889d0f86112c3fd81e5088648a437e874112ce282c03885530c0e2df2068c02d06d2176c33d84cd04721bf438687191f420a04292803905fa034457b88cd1456228437983d303aa0a74305831b0f8a22943238621110e0af4529431b8072176c72d8801110e230c15e82d881a300e41b485db0cf62a9c571889d0f86112c4f989f107a60c6c400898d0d220344824431b85060a4422e841913110bf61b4867b03ca110c63c8956850313342ed834f007a148457b8aa715c622743e1844b0636258422188fc8473133401683690bb61734292803905fa2bdc20586f303aa01cc14e860b1d0a228c44e889b16962adc57e904d1cb608344008239047e07a41138395050240744648887118606d48d6428191422504479847908de17e429f848d012e104425a82808de7239480e893e88170da42ed867b046607941e78b5d24520bec27d85030de62284666840b1cfa062c148841f12ad1bce33d836903ca48a4266901d0886232439a8741209a233451588630daf187c712440b9142250403c84790bf212345cb809705d2375c25a801f1ead0bf601c8525099a0da42ed867b10422a9c5718863113a1f0c826912b089633343468989130606d406d83d105fa1b5c174c41108160ba2346c3690cf6079422192290e6a1d044b590d11335173601685cd0d1a1b4e47e901d11c11a361b48561028222822e6c4cd06d2176c01e84690a42350c40e8821154e2b8c431889d0f86112c18d87b503ca258218dc57b028224fa07cc02d06d2027c2ed867b006a019c26882a901f20c6c37e8fa1103211a46a18aa715c61e1444e87c31a7e112c0b987fb0b2207944939229030e259a18dc2a909a2019c01a802d06d219ec18d89270b9a206423c846f0bf214fc73e848d172e3e843578a0b096612dc00e87350c0e1a5c74288a3174a02b40b9817b1b1226c22e6c2a909a200d401683690bb619ec23484730a5221f48c38cf115c6061c2e587c312ce08340e8922886370aa42688035005a0da42ed856101b215ec2a18ec510321fec0b98dc1231d03e604f82a909a2019c01a802d06d2176c33d80f90dfa1c3438c8fa1063614940ca80ad159e47ec3c2878b066623345158ab7114a230c225904911ca16a42d78f1886371c6437e8369069e148418d434f8cf60da47d08a2b11c20f4c06c815d0b5e0c0a18dc7190dfa0aa42688067006a176c234910b02e616042c88e8b12f6431430287de81f3027c15485db01f2054629281fe81f3027c15484d100ce00d401683690bb6009433d82eb063617340a8851f01f2258447081d50c1617e473e8fa11d0a1abc4bd8735114622742a6869716962e9455b83051732029c5ed8e5b069e060c04287790fed03e6268836901b23b14346817301f105461548035013600b41b485db0cf60e3c346815111c217e429f8df71f411a361b485610cbf3b1c46445cd8552134401a83690bb611a42908af7230e1b9c40e882102e6074443185910f690c6e268867b0af6079491490c512b603e652a854f2055027e016867b013e) (ReplayFast.packedGroup 6 0xad440c81e30bf6102c493852906da39ac167813f129d03460f180f901a204d42fd836d056a102c73588e1050614940cb82f31142013c1698bcb1d5208844718887118607a4392868f065e0f4e07283ef162d0bce0f185fb081623840cb836d1cd60a0c03384cf006602b43c588a505e6238c39291d709523a12179c1e30bf6102c4708033032e0db473582830cf60bcc37e871d153a1aca179c067099e02b43c58ae1071e073c4648305145504d606880f903c6009446c847908de17f402b805d024a2b14754892913a2131427089ef032e1c944aa832f00ce0aac65440d181f2078c23484c708e6148409a85fb06da102c735828301a20bcc1e987250bb234844108aa710c6227474284a90c163f5c4b082c511f90f4e0f188f512ee013c5e5803b1d52088447d887d13a607a440d868f07de0cbc072911885e717ec0f1836d1cd6102c290867b05a623f401d887d10421e7443182f30dfa1c74359895709ee394a179c1971e4e370c19789591f3623ca09ac52108e6131c07c81e3004a04d44e887250bb20d3c6908955154e227487e8a0703f20ae4711832306d624a401d8f9c826b148407c81e3004a17dc1798955009e022c2738bcb05a63aa410f80c3140e39ac8d589ef03d205cc19189290d1e04d2179c5f70a42131c23480f903c60094068803705060a7c43e8e6b2356261c410832312521f943ce88630dfa3c9a07cc1e3004a03e417985fb06da39ac20583d307fe0ad444188e10a4a0b3c22988a0856b17ec15a4453899e0db40f185fb1cd60a0c205867b07d2073491488e511c2232486280330a9e0e3c70e86fd08ce1acc27d861a87ff0f4c3e381cd11c50f4e1bf812511050bce0128a21039a236207cc1e3098e11cc29080f90bf60db4735828307fe0bcc2ec8d2110362a9c44e8de907a6013c1678bcb1d52088447b87d3088b07a4310868f18ad0f4e1b6894712ae024e12383d30125102e1b6805301b2150c6dd42f383c60bcc1bf82cf11e90ffe33d91fb02e606540c7859112b648a448940f9898e11a40f1867b14420d941bf922913a225242ec854f00e2348440e8821177a349c43189fb0c0a182c4c3857b1e3224a437e904c813f01d401288e9102617ec04f87d901f2237415ac46f00ae1b9207cc36d03c617ec735828308d2131c07c88e70e4a176414088ed009e2f2c11089ff005243f456888a311d62b8c01d852f10f90a062ec8725098e0664033803723c903e61b681e30bf639ac141867b05a623b4691851f0a5e2c4c35988eb0e62014c7548696813f0094474836d03c617ec73582830cf60fa41bf81cd24520b3c4c888e711ba25bc476904500e6182c2ec84690a9e00dc7454075804a01d404f80f913aa273c14089c908f211bc2fc853f203a12345cb84311d9a1bb426280310dba257c0cc806705561c942928445175a02b2140c4c708e6148415a86dd0e4a17645c38821154e218c44e90a91302036c1a786ed07fe257c8df8f9d1fae0c8c2a684a905023a14150898e87ff036c2a1836f035e3b121a7c2ab01a10ad62908473098e11a433d85f3056a1bb427380ff12be46fc24188210f3a218c85f8f270646065c6e18f270f5e0cbc7cd86f4856b17cc2908473098e11a40cc80d1006e0a0c149829f090626fc4c788210c2e218c24b8d4b026f1bf46e187ae81f300b407c82b5139a176c1538137103211e423785f90a7e40742468b971d9a253c2628031124e019c0c98345062f02b43c4878500263e2a09bc5db005a00f42348473099204dc7948d43129e1fe44108aa715c60d5c3ce889d0f86112c3fd82fd124e0d142948d6f1f0a1c6c4b380db05010bf61ab80d90a86013477042b581f200b433d85f30862206401e85e108e604dc4a780ff124e0d142948cf910422b8c3ce87c31f0a0c7c4b383bf0ff504de23985e108d200f401682a500ce132c6a18f83154e249c3c280d90a860dbc4478ec481f300b407c813702ba0b8c369836f05690b8e26682a70e4a176c292819700720d146a78d6f2082228a15ac15d026e133433d80d90a863b1415a81730de60754039860b1806413c1ca88a306062d2c2dd8f630a9642ba15ac1e50cf603642a183c5029603c4450804d023905762668573006a1e2c6fc88a50952413a09bc4cd054e1c942ed803d08d211cc2908eab18e6350c79486210b962084553821110c622741918345209e12a4683858502e606142b1859112ba24f415a893681f300b407c815d026e1c74388813b203a10c447a413b91c62284515813b119904de07c82fd026e0d1401c8525155e41043e187f3063e1bcc1718357062e0d1447188a1118617cc0f780e50d1e15fc187873107e6233218fc3450072336a171c2e3062f407454588f485c7079433d88e3114222ac2f98d810c2e0efc166808b09ce140c27b8659078a3fc435784bd062e0b8c18a8e6885fb09b433d88e3114217cc07f415d805a00f423484c70bc214846a1882115c61e7443187c302ba065c1a280b31e4e383c6d886fd0e3a1c4406380130426083c141828d053207a417e828106ae274c2f9845285fb25c44c489f3131a025c317842504fd0a0633d81e505020c0a0aec02d01f20bf437e871d0e22057447e897712f604ec4be415d82ba17cc4fb815113b10bf6234803d098e17846a1882110c6148423d802d1aa60c7c1b782fc863f)) (q (ReplayFast.packedGroup 6 0x16bc91488c9019216a41de8a2b0072176c24d84d1114243cc22188cd11ca187c3808e1111362cfa118c27d0cf60da403a874d1f4214ec75285af2452232403885a9077a28ac303813311c200e42ed823104a723940ea83bb047e1f2c3e88ab7114a112a118c075026619ec1b4874d1f42238429d8ea50b5e48a446480c9007216a41e784431606228403c82b1030e2aec129833304623364461427d80ea14ec752828305520a74179413f80ea14ec2f982ff1d4a220a06ac53b11c63a9c3e3409f80d201d4012867b13aa288446c813308f211bc29c84dd05fe13ac4948ecb13a2255401c85d50b5216bc03384d10552027c05687850f162adc452844b1002261c4f783cf06a23364914807901a9027e0b9817b030e26dc23b894880d301d433d8469013e04fc29d806904fa1f5436e836902661d3475285d909920c248df85a90b5e350c1de9229103a275c4c080710aa6349a13ec0750a7611a401e85e1074609f42648d43154e2b8c3c2889d0f86112c204852905b2019c1ff8d3e8813178401e84690992350c553889d15c61f0c22588210f3a207403a853b08e619ec2248801081227843e983570ac21acc2d484528ac31bf439990ad18e5114e1ab81e5099211a433d86ad1e321a443f389df0c0e187c7364409899201d429d84690cf60da43a68ea50b5216bc1de92290812114c4c189f100e2155e2a98e9c88a701d43a683690a7619ec2218b5d018e140424a8c90881311a403a867b230e05cc0c38c910812260a224c0750a7611a416c918707ff05cc1ff8913087f03641b78ec487ff01d429d867b06d204cc3a689610812324213ec3a30bc200f403a853b08e611a433d87c707fe0da43a68ea50a5216a42d7848724522074571894504fa1f0c06488011c22274c4b88cd9079e110c1588d28874701d41d1852907fe0aa414e82d887ff1f1c099897687470a0c2f0803d00ea14ec2398469090e20745538ae3113a1f0c13e84c908960aa414882d907fe3a944f0894711ee022c27285b107450ffe03a82d908e611a401e85e1090e2b8c3e1881d050616a42d782f313c2251c47b88850747262c03880c90ec2081467f8f3d01be038c3e989a9011b15c404642f38b5e16a403a867b06d21d349148b03127e01f427281c116090b6616c891312c223f43a6844285b314ec06c813306de112213ec53b0cf61f1c1b481330e9a25dc74485a90b5e48a4581894512e2032470840698a7611cc33d85f30e9219c47f38e89122646fc19183570faa14a43e985e100d2121a09fc09f08e611a423d8075004a19ec4ea8a21007a1784099892920ea121c40e8aa715c622743e180b30c062744264844b130e079409f880113de0d445ae92290a0625242de80710c0a1864693855313f504fe03a802505060aa41488955140e13940e090f3194e27941d1861f0d1627bc0f7886a81671f0c271874f219a281c0f680b305060b2c8d9820c816734e404189e50c3a1a2c435409f88d201d4012867b11d21f643d3853b0e9a0da401e8daf1d123f9c2d485af11ce0ef491484c913f225bc30380710aa63a2c141829d1606264203ac075144e01d4012809f0166287c7e388df08f211bc2fc853f203a10c442382b51d9a12344a589c700621d4c49184c503320a942ed8725068a3d4465287c31b2503462f0803d0f82360c36340b3804a287c7e384730a4203444a580b30ea6078c2fd8d4908162f2c14182d3124627f44e3803b0c421c942ec915c816703444a58fc70a42009450f803d0bc202cc4e3872509a62bdc5538ae3113a1f0c6b78345065a248c17e89ca8167178401e80d112963f1c29084730eda214c0128a1f085619ec2f984e701fe248c1a281970166272c1ab904b13b6159438880f90d8e1e7440488631c1e16244a68557077e33a44b940f99cca343c37740d19f8e14842398025143e066426a803701a21d4c0f185fb06da39ac14180f9138e1c942ec8cf11866188403289fd055e25ca07cc0d10ea6009450f836d03c617ec7358283006e0e344b98065157a119c00b8d7f1ca6181450683b115fd034601b8fc708e619ec2f082a51f063bf461989230646019403180d912e625340f290fa813f01d404f80250cf6287c7e387dd11be0da423c846f087e07342fc853f203a10c47d089230ea612344a589c70dfa1cd42928195098a176c1548c5913b5027e012867b143e3f1c3ee84730a420da404f875303c617ec1f4837f2452102c7358973138e25344918283059e1764269806f031600ec619894a813f3f1c2908025143e00f42f0809f1296050449180d1138e134c57b8821154e2b8c431889d0f8603e44b981d5053a396c106880113fa172c4e582bd0c961bf416c40f9804a287c1b48fc703ca110c37e874104fa2832068c025143e05044918fc70be61d2c27382d50afe34e42dc897303be276c50681b50aca1c0c327894c813f178401e8025143e0da47e3852108e619ec26a8af7154e1e1404f8923032a463c4b981e516ba48a4281894d1b02018c4e382a91865027e2f08025143e0da47e3847301b2150c7818ec50af63b1c4e38173055240d203ac02500ea078c04f80d1144617ec1b682b5081639ac40c8927050611a401d852901f2289409a894f05a62f2c8f589cd14021fec2ec84c90c42182c736413588d2064c8c340f9813e01d406880251446) (ReplayFast.packedGroup 6 0x1c6c86d4449868a00ec26485d908d219ec47684730a523ca45e88cfd11e607440ea893906ae24fc06d90fa87ff019c0c98d3e87472a9c55b92070909070e06a80750746257c20486ed006e070a1d1c0af0992176409f846900ea035429d80690cf600f40e183ff081223ac2398f291d2e24f44be83570745102629d81bd087d0ffe01e85d90a7619ec47688fd08e60dbc7948e9711e625641d1c73306a31a4435641c3815e13242ec813f08d201d406a853b00d2019c0e184731a863a5c55387851bb202b40b9843f12fa256c72087330637156c59941c388d201d406a853b0af2009441688eb10a203641b7853723263b12057c13f00ea035429d80690cf6070c01d80af0f4e1b7429485f30e92138c7f381350d520c8c1ab86ed0cfa1bd434b86a701ca15bc4df85a103e20fbc0b99144815f00ec23480d500d219ec2f08345015e239c2398529090e33f457189450f86036c4008213063e274c0e89134862f0d5c87d40af80d20d142f0803b08d201d406a853b0cf617cc3a484e31fce1aa41ab86970ade18ac56f85a10b3219540b9854b0ab6181430b82f3062e1a9c057847106360754039831f1eda1f044cd8963130a20241d88cbc86370d142f0803b1322260c2948cfc862f0d14476893f1ede24e2179c46900ce132c63e41c3827e035403a81c308d201d406a853b007a1784179897711ce03641b78ec502e606cc0de894511ea01c4184c4cb1e250bce03a80d50a7601a433d85f30e92138c3388fe70d520c8c1ab893d0d2e07bc2b7862b15be08442cc865512f61ef42ad86050c2e2bf44ad896100e20ecc18d413f88d201a403a8283027e00ec17982a70bb2132415582a1052a1e9c6a186ed131e26fc23985291042022c27285b10f3a2604064818919fa040c19780df01c61bd4046899e85e719ec03a80d50a760a0c16c813f05e61b7216cc4e305b10bce01d828308d201d406a853b00d219ec2f082a505320d14113808b09ca0b64473897108e614a42d88cfd12890b662f987491fce427c83d86a8844f23d449f84e314e504fe141806900ea04fc15382ab052a257c37691db137d04fe06a8075027e070e4af86710db904fe14180d500d201d4152828d053204fc0e191dd12ed070e06a80750be61d24338857f12c104fe47e867111e903560348075004a23a406a89d50ea223642348473038627442ec84c905b204fc49490750076121c09a8e97103a2a9c4aa89e515fa227404584e5009e15bc1798227064633f44a4855b036e2d6c2cf89870dfa3922179c075004a0b6403480d513aa1d4446c81c313a213242ec88e908e611a409f892900763a5c4f2856f20ea04d44aa84e5090e207455a80c709f6036c84d894913f601c40c4823b8766376a113c1e30cf62c941ca821b130e01cc3058e55047618743108227140e0ae463f421b809e0b141e281fb043504fe16c802500ea03544ea875111b2070c4e885d903c601a433d80d90a7a0dac27989a31d8a25542d68037027e165428342d9804a01d406a89d50ea223640e189d10bb223a4239846903c601a414182ab05420a544aa8987140e022c27284f3009e16c45fd892912920c8c83a803b19f9070e012807501aa27543a888d903c623a403485f7134624a483a81c305060b4c09a89548387009403a80d513aa1d4446c81e30bee268c494803b11d241d4271847308d201a4735909f06460d4c4f289ef0d1603941f981c310fa33e426585c512aa0c3c045804f0fe6030c6499140838723a40728e6b0646206c4108bd70f3a0c3c51d81e912aa013c10f40d5804a23a4034807501aa236423c846f0a72137417f84eb038629fc6b28ecb13a2255401889290baa0a9c118c0670326134418b40d5804a23a4034807508f611a4239803d0bc203544e882a709923ca46a189ef154e2b8c3c2889d0f86112c4c3823112520d1483a8f8314ae33f44aa8a071292022c27282b30b6108c60f2806900ea009433d80d90a7a0d541818ec507b606f44a48dd912a903562f0803d004a23a4239846908f601a403a84e301aa08c4494834520ea121c67e813515c625244aa87c3077e0c7c4c34231804a01d4034846909c603542f0803d11d211cc06c853d0462143409f8955009a06f48d28b1f1d8a281c015832303da02bc61b862513c904fe23488e900ce132c6a18aa70f0a376409f80ac846314f423484e301aa178401e88e908e6121c5538ae30f0a1f0c1188955009a06f48d28ec5140e0c8c52b423188d2132c6ec9187027f25240b981810ab643042cd40d58bc200f4474847308f60a0c152828d053225545038987011616c44a491db12520d1483a8cfc813f20843ce8f8480d301d433d806903c61d4404f853b1d6617ec1b6840b0fb2220c73586b31fce244c239846905061f1c01d85d90992158204fc07500d21d440f180250cf623a451088d906ca2f04099837f08d248a44aa8079125227444a48037030e41d42ec80c91a76403415185a91c0e261a034c07500d2027c09f80d504a62724118888284a711e423784dd0a8908c62ed80750a7619ec1b48b0f02661d34752867d1f4216a42d788dd11c20ef4914803914562324303807104fa0b64118850b04a619ec1b48fa12452232401c85db08862c0c45082b1030e221c05681ed0c42369216cc27d00ea04cc33d83690e9a3e84470853b1d4a))) (q (q (ReplayFast.packedGroup 6 0x20fc445803d0472254c341803d068a383c3d08ae10f3203240cb846900e2153c6468d2703aa184438e904c8473009433d85f301fe25d436083bf12f208e41828a1884730d1438e8ce91ea2202a0f2c03d1a862084571879d0f863e1a0efc5f3004a0a3414c8a031a1e25e20a0c0250d060094016831712a205044ba8a1d0d8214840ef865b0bce00f442491ef03ca0da4174823912a60324234841f1aee286440e87411c22110c4bc423986d2009433d92290d0616d420f823914310ba6012884923de179c33d818b12a6036c5ae868312f211a40398d770c1620745538d27113a160432641e5804a05044ba83690d8219ec141829d052225e450181e508860f3c5ae92290dfa1cd417d80c712a6278c174818b1b86116c43081a9180a3c5c4d941df804a1b042f9874b05aa139c6108e39088631b4341860512f2286431581df08d2131c039854d13c605cc3818f52862f009442186c1007a0c5c36d82a5081611c422486b5077a25d42948193068a114c32d85e71b8e3ab2229c0250d8219ec7f383570cd2039483b80670d050ef6205802508921ad429d884308e20c5c36d82a50d8200f4338843f0cb605cc0d985e712a6018c1de80ad0a161e14553848508d21a0a224c025108611c420583170db60a9441f88a70d8200f433d82eb0bd2149c709845312ea05cc0c680d90a7a1124762895309c60d542ad865b0cd201a4390846715e2322c6a1447189961dc2229c527068e17a4152803d1b8e3bf405685170f0a2d1c10c44498a7a00940b9818d0302254c23b89b28817009418b86db054a210c3608a1d005a1354290819907761e74431840b12ea0dbc2c884490cb6179c39283bd1d82254c2b3819b1365112636085f307fe3ac2205c1990a42135401e83451b62326c00680150a3235b443c43ff8dfa1cc46e189e287772b742b98770862f009442186c10cf60c5c09989750a520eec35a83690a763f9c752865b0baa16bc154922912a6061c1de43bb804a0c5c0998975109200f433d85e906960eec32d91ef05523b4c0b9818702f6254c4d980db0ab60f440a681271dce07440f285b5042625e40a487c51432229438986090c990eee0128317026625d41dd84e3069617a436085291092209c86684cb14063754769808102e6061c4d98d8712a50eee012828f219a280a18bc0251092210c360867b143a00b426a852106d20c5c32d85e705520eec1de895301b63b1c5ae897512f2463c3c28aa71aee209a1decd3b08d21dc21ddc02502e606542c88974862f00b41b48025143a210c01e867b0be63c0c3a589750d66065427b84f51b0219e44bc8a1905361dc416cc06509aa11a4306854d18f909f64c08eb31315099e4af8eb3122505463d387d907d2264209fc3451ed502be0ca8065186501d67d780f31e5e006c0e2869280d303641334025804a01d40348a1f015e094c46f40af80ea00940348a1f0a7619ec05781e30bf60db458989a31cd63f9c35982830dfa1ccc4e386971d5200c402785d91f8e248c4ed894b08e614a430f84d719e102be0348075004a19ec50f8fc70ea614ec239803d0bc202bc4e3813f0fba0a9c0a889230a520d14363879d1f0a253406d855b0a0e119c2dd848715c61f0c400831f13960c5c4b9415180d202bc4e3813f0fba0a9c03a8025143e14ec21f840902e606cc4a5894d00c634fc90186fd0e1e1c6c4ed8151141904fe03480af138e178401e8fc708e601d40128a1f0a7619ec1b481330e9a09f475289230b5216bc29483bd245228344a680d5129643cc22189db12e6187c38081d50c120eec0378c6e81ab135c0319004815f17840348fc708e6126442b8075004a287c29d85790cf617cc3a484e30ce23f9c75286a901f2248c19183570fba19f429489cb0d2e1b1c0f78f3d01ca1b843f887c5109e3a4c2b6406980ea19ec03480d50a76094c057813f11c20b644e481e30bf60db458983111cd63f9c3598a2b0506238c37e87330c0e1a5c7548031009e2284033819309a240c216cc0af00ea03541298069027e238446e853b068a00e416c88e3054e176c11888a1011613941ee88cd0ade1ccc84d85990b4228ac2ad8173119203247be8ac71b610f7646e85db046222841538039068a1c3c30f8c77167e221c451889d19262adc18f821311ca004c1598db10b6206244644231854e00e41a2823085b302bc03a80d504a601a409f88e1068a237429d867b0be61d242718fe705b21aa41ab82830d2e15bc31585990caa156c30b889e827f14ec06c867106de10fc20488e30366232409f89c90607078c2fd840a827f228415584d100ce19ec90d85db1bb21e143c58ab7114a112c47281e506060f745158607217102be03a80d50a7601a433d8469015e078c2fd836d1626268c7f38e6b0d660a0c37e87330d2e3aa4018804f038611242ec84c91b820ffc476813f12b1112647388f5026b14a409a41c388d225dc475897d0bb2132409fc4731d2d02be234807501aa14ec034813f015e176426481c3007611243d384730a523a5c09a87af0dda15bc39984e51eaa16644eb854b0e36181c8ef4449838600ec05784c90bb204fc234807501aa14ec034834507461e1444e83ff0892139423886fd0e1e1c6c22984730a522f4406880130f3a36c40b98eb50b4213ae2b789ec88e313242ec84691e3e2edc8aa44538e1e) (ReplayFast.packedGroup 6 0x14c483343db87de10d21e7c03d098e148455543c98a860dbc78d43c58e4215742668bba877f149c2658dce877b1e6440e81070a3233e21b4c07d03a90d9e234803b0a5217642648e6c86cb1344033847308d2176401b8abf1a7d0c5e2ff831686ab00f47de41c98326019c01c8345099e15cc2928c850f0a2aec2e28ab703910d4e01c85e108e611a42948af9090d0c5e3598dbd0d5d0c16292879d10c63772181c52101920ba60c584c71bbd09e629586850bba00ec23990c284372e7c05641d5859e331a06dc523170e206c41088d110c6037c0978173184d00b606c854106ce3b72012c28d03da317a009c02d0026009450d80db056a1ad206dc025005a004c50d85fd03c6015c754866903aa0cdc360852b01ca11bc3418479039a049456286db0cb6131427089510066019c817402d804a1b8c0128013143600b429f846f0bf23b2c26f865b09c2254415484c503aa00e4360868304a6019c50e8525032a02b43c2878b180a2b8482e8a191cfa1b6c39283451e4d00b60128013143611bc0ea867b0d6a00b429c80db12a61b04295868308f20bfc8b3865b03be254206dc0db1535077e01c80c9030e471a0eac1df03aa078c0098025143625d402b805d0bfa0dac78841df804a004c03741d58026009450d86e312ea0154016809388f229fa037ca1b04da25d2034c5110905004e01281df00de1b8c03485fb03c60db473582831092086c01d867b01261b6c0098951009e2f2c1698ea91406196c33483ef23de0cbc0ea8725032e3d4466e4013804a077c04986db0d0611a403786e300d217ec0f1836d1cd60a0c41f88811086086c294803b0d32064c2388067015a1e146028aa71a86120c2f685190206031c00980c9164a254c1ca83db12f2182c57f4093804a01bc37180690bf6078c1b68e6b0506086c75982cf07d2024c50e8951032a086210dc06900de0094371830312e9046e1a485e3032e3a6a034c1df004a1ad42938069007601bc371811b0436013c04582eb107e2124341865b114e47bc23485e31a86208455388631176227417486db069209e404f887f143a254c33384e5036e2f7414180c285d3078c012867b17820d9450e92290e3e44ba10dc04f0116078c012837f09ce0b4c2fb8bc90db6030c10f8ea902e607a41a48a030cd20fbc34480e52289046e012806f03be1b8c0f1806900761ad4293867b05d620fc4a886830f6611a4033811b0cb6178c6e6917f0db620741b2922912a603240c38761239e34ea08dc1df004a2544341806708d2210c238806f0dc601a401d86b50a4e0dfc36d83490326046c50e84e303ca02b483b87850a3235aa0f2c5f7053e0a4c4bc8cbb1405046e012895106fe1b6c0c983490bee18cc34180671082224c0f180f70e462abc65289b305060a7c1498e6b12f2280c31383530fca07e433480890e56325434489e307ca11f2034c0250d6a01a401281e50db601bc33d86e312ea078c06c836b09e6046c10d8b25143a1c8c01288430cb61a0c4bc82390bc611a403982a10c1620c42a7854d12a60f7c50c4069804a0ba450e802500de19ec371897503c603641b580530a7a268c762811d0b5a17dc0b980f100d20f142a5884312a2196c341897908e200dc2348e1c85d3009435a802503be079436d897505d20bee42189510cb61a0c11c8037055606642f1846900ce3c4a174c02500de1b8c2fb81e30cf603641b5805318a62c94534838d1d52088414183c90052045c0b9821992a21a0c4bc8a19006e0b620f2c06f004a1b8c4ba83650cf6036422741df804a1b020eaca1d0a763caa049c36d0125046e1698c52816f02dc21e84a918e9027e04f848a81ff00f43df406f807a009433d82eb0d8220fc4208849114e1edc18b895101fe139403786db0236196c2f391ef054e077c35a853b081225d4294834503aa1e747c2895301b6156c0db85070b36119c0f2817d2109077e15385e7007a0d1c293872103aa202445d821915e2298428b86671a4233c45538ae3113a1f0c3268c5f0d9607d4132843483ab00f43e088211f5a084a08dc02500de1b6c18b895101fe1394360803d0cf6046c35a853b081217cc3a48fe703be1aa44ba832306ae14a4334869701ca04cc4bc81d505d21e743e0820903d6280c1608bb485d33e14084895302e63022099c6171181046e012806f0db603fc18b8951107e229c360803d05d617a41a38527023625d409989790532075410987c30f8a324c57188bf0432146c28b8d00826700943608527107e229c17583bf12a63e143ce87a1104222fc10c851719f21a0a08dc34709ca009436080d90a7a06f40268ec5163e46941aa80df01da329c501866913660b341fa8689023625e2037c025062e254407f84e5109200f433d81c1026625d417486b50a760da43a68eb51c5e1a0c7f38443062628642a584690cb625e44a9860723de075403780c910e90ba601286c101fe04cc4ba8529062e2544424803d0bd20d2c0a0865b23de092e34190f308d2278c24587070d0236ca0a0c4e50e9e0b54125808281ff009418b89511092210c3608a1d005a14840a086db047203fc2f382a705d225d40cb834503ca11a441342e98e4a0a9c01286c10a860bf421f866902e6068c19689b30ace2d345ac4239898e1dc207fc02d004a050436d865b062e254433d85f301fe25d450e86c10a42)) (q (ReplayFast.packedGroup 6 0x19b21eec4c908d2004c2a187ff132e270444285210e4a176c153803d18ba2cec0b984a91a0d082e02680130a86051c80e808b1392236c50d8819054e0ce42ed84cd0e4a082c46180f118ba0d8c0b981af023a2324063807105670eac05b420b8e4a13342ed801311b60ce40eb82a7013607bc10587750f8a1f0451488a51012413c32590fd16b2182c30e861f110e22ac37988cd08522db20a3d01d011614ec0a382b307ba22a48df84c908d213946a18ae30f86100c4af85290236038c4cf85710676027c0d5859b0ab62602201c1d708050f768df84c908d2004c272899712ca27042ed84730a520d1404f82a71d2e25b44f5855b036e15bc2cd42b38026139429d89c911b6286c47082a703ae0f7409f88cd11921ccc2ad81b70b45051e272853b203a022c02681bd0d96051c75a8c5d017a0a0c03082b3110a056445388a98bb2179c37148a7910a1324234889f007a275c37a83ad0c0e338c41883ef07e60fc42a589bf0f5e267c5918098913f13242348d43154e2b8c44e87c30c9a181c50c8d6f13ad221626484690026265c4e089ab08e63ca2159c2830026026c4e488db1436230c51581d70672176c0f783ad0c0e082c5e787c50de6229415990fd110d21fe3ce851122a5203e0ce8b5a8f931394027808b06ee06f43658ebd017a0b1403e468d832e13ae19d8be888070a9c80841598672456a0a3c4e5037a3ad437e870f0e3613ac54141158f9231a206dc87f022a013c00980db144223644cc84c90d6a176423981471446429c2908b8710422a9c3ce8863113a335c87e8949140e07e415c8be1064605640b981af17d224a20acc0131332022c0278b5b168a227c4c341478026236435a84730bb2132423489990116013c2728147125241d401d80cd0676046c67e83bd01c6252457e89b7036e2d6c7bd8c1b130e0184141860b18d1051e00984e51332022c027853d037a1b2c62d80bd05060b1415c89ef00c2261c503868f03e2182c310880f0fa231a208dc5290676223a06dc87f022a013c009811b11061f6c26485e30a4e1b6c34284732372208445d8147144a1c7c7778b5306460d0c3e9891301e2036c6138567034626a20a3c4c90a4e004c04586db08e646e441088bb0f3a206c34285e30fb6051c489803b019a0d0c0838d3717c628fc06f80e302e61f4c4ef8d631351051e027853d037a1b2c62d82b90fa6056447b411b90fe04542018147110a0cf43468eeb143a046c4ba468d910a0cf43908a1b11c220642eb8197099a0e1a0a3c7210116013c009814706460cf419887ff11b6265c4d584cd0bc61a1423980f101b6309c2b381a31349051e45385e31dd6287474d8173032206144a989b301ae2d6c0a389790cd20a84305868c914f1c844278a1b1032175c34285230d4622ec45e8b89169643f4854888711920ae40d78b5b168a239444fc06103b219e61d48c028807004c201915108061c84427867908d213242f185271dd625d401d888f1a86224e28d8db28cf31c84427840309ca022c0278a1b11c2175c3429075019a1a8c45d88bd1712324c87e88870572306c06188ab02e63cd2201c4e50e42022c027853d037a1b2c62d80bd05060b1415c807d01ae156c75e8c430b360c8c2b1856f1126178c775866912f2280c4f186890c16100c33c48938e42286c46188ab11ca221c46685d70d0a0fc43058621119d223e01d80cd154a350a442c0130ffe236c08d896490ff04543b7c04f0bfa138423c82ad96522b1208ac76f055a21fc51089d51446236435a8725022921fe009887f0faa220c51287db0db61c7c1a08eee90ff004c30186e313922704343c33d1dd5180e39086330bca0d1c42781d710fe286c3438818855b1dbc31986030026215c1568a2113aa23644948999054e179c23484c9007a41d41a281d71b9d0ab681082ad0dc6272477587d4855b40840a28883055a1b6a0a2c5e50e42213c0eb887f028a286a43fc4690a4e00f4132485780261394045804d0a7a06f436580bd10a62c7c09080f106f5214e281850501ae01f412282490b79213e00988db1f6a265a3b7c051011611e453f88650ede28844ea8a2312520b8c35a476f80261384319876f0faa28943ed891320321b6c80d9021142a075c01c882785062e3c06181731a6d1dbe0098721203e11bc80d84910baa07d4371895f1382273c7ae80cd032e13343b741f58e420a9c4008a15108207d44ba4801802628743ff89270d0a075c91341f58f6e07d23f1c28316c51f7e383897c8f7f01c42a78d268f6b00e41a582128ecf120c57085111d8109a6292851304d11bde2b381851d811bbe0d78e668dcb00dc01d88fc8d97022c272919c8d1b1a241e246798c46233a336cbd10a1609921e7c567079d099615384c91b9d07d629184cd0e420d1c2f282a7032e00e47a88e152432353c10888a30d1207d41328b3e8c9f0b348b846278a5201c406487610779186e1ca87411dbd17b603380370bd9184601985e322fd17b623485e30611173626785cc8bd70a2447d4591854a0d1c3c4436f86de16422e6c54f1ea516ee30e8cb28047006c01145b983261c9465245958e12370a2c4cdaf090916063a385458ab23242205c5e5081513ce027804d12bd12663ce847d80c2114e6e78e2b050605cc582444f859232d2224c7410dbd110e41f88810bd510fe1548dce8817) (ReplayFast.packedGroup 6 0x23222ddc2ab0e42004c46d884f06ca0cc40b98c5b1355165e0098943067a095217dc2690c66254450d82ab0bda0bec0c0818d143a16464d98eb912a509a623c805c828b05140fac1f513aa08c62ed86b483eb175c2f286e2828f11e42378ecc828b036c0a3823104d207d42c886230672100c0a288d883eb036c25f859700ce1344685895f03ea24a22cbc0db12aa07d4376459188f211ec11884bf028e29fc018859100ce1344685895f1252075c19c87890e4239042dd8c9e8b23255419e87b084d3036c118814704d2136403384d10c46075c19c8403243623642c8872102e6060464f8c771156187c44388cd0852165c301462393aa1a1c4e444d99142100c37642698462051c23c80550a822d7c53f84c5214e09a44aa89d502ba288a134c4bf067a09a225fc2ab054e1bb2134c68504d2273c376847d878a15740cc84a921a509a6342826909b2253c291855d1a9e483445d426984d205741e9c181031a26c4767896684d3253c0c2819112763b3c49c4231828e1ad44a886e300ce13440eb8403046200d450d89750b2211e402a819914fe28720a3c013132e26644e089430e42175c1a3823102ba213c4b286c90ffd048606b81af0241036e06d8013203a051c3ed888308d213241348a250a420f4c3ea847d122612fc3e9832901ca223c2ec86da897f004c3ed80cd009e17ec80e888308d207ec1b082210db647ac0e891a300e6278223ec0db028e0f4c3ea85fb04d2289480e888309920ddc8fb88f70db647ac75884730c42278437e860b0bb2207c5c343d38026036c80e8147110609a45128521099211a43ed85e703ae00f46a1881d10421e741e98913019a0cfc79f8be30ec2223c6e78be913521f4c03080df052205cc22988f707bb12cc65743d38026036c80e8147110613242f38469007a350c57187c30fb6075c1348a250a42150c02686db1e661f4c0788c5d06c604740d780c7131601c41aa42698026036c80e81471106132423487db0a7609a43ea85fb009e1f2436d89130cde1764239803b0a52120c410879d17c61f4c1b091ed05671acc141856084d3004c27280db203a051c44184c908d21f6c2f381d7007a350c40e882115c61e743e18269122614a4066833f08fa1d82134c013203a220c01e87db03ae14ec02681bd0d96317414191f10fa5051e0a385fb0c460acc134846909920f4c1ee85d912ea287401d8529019a0cec0cb8b5510fe2fa21eec1470bf6188c159826907a61324234866f07ba12fc387871b0e4a1ff45058927023603943fc8361209112fe2648469009e022c08a84bf007614a4066833b0236027c65b80e312ce1fec40789b0897f11cc264892712c22e1c0f08aa71796227487e893687bb11a44ba8a1d0a4a00ec066833b196d0f4e26480130ffe265c4b287250076229c7ce832323d509a61598623028e013c00985fb203a026c46d881911c20f743e884cd0e4a065c19d826903c247ac1628bcb043e0d8444381e907a6230a159c623028e013c2fd808b0a7613941598469017212fc46085d912ea280c01d8529019a0cec14a88cf12f247ac16285b106c2030c4a9866902e60eac7c283ef19a9233e0ec80730c16397a460c6230a761394159808b028e17ec05c84bf099211a4027866f1312230437e871b0d521acc1b086970ade426c4bd88cf14092626264846905060a548f6893711f2233e072811a91830acc26486230a76139404581470bf602e425f81151182013c46781e123d60b1410f83611836030c2d881e902e60c8c23984c908d2262401d852918e6027c3108984931324f449b895d0d1e0fbc5bd48cf88e613242348961131200ec3108c72918311a4027808b12ea00ec294833b0236027c07180e512a626cc334855b036e2c8c6d544bf899211a4009899712ca1764239803b0a523484553889d13ea0a5487e8e970e3627ac85289c28173013c15c8bcb1efe02e406142b38026139429d8623028e407404d88db1436238419d87d1097e0acc2e285c1061a230437981d900e6182c1d48c0a9183004c80e853b09ca0c3446d833b009e17ec8f582c506c2306c46188ab0c930394625430d82e605f40c4830c8567004c80e853b09ca12fc3e888db0c46238419d80cd028e013c045809b0c92045437982c50b6202fc06188c900c205cc15944bf8e1e1c6c25f47d1a03a051c2fd809b052a0a844438e3f0de51926009901d11b6188c470833b1436051c02785fb0116026c32486f303c247ac1628bcb06c2087c0618887118607a40b9868f07a51926250849f0026236c0ec83a918d2302c3e88173114a030c87e82b9110d188e0a385fb203a026c1bb87c923d63ac437e83dd08d2132445391f71182176450e8979140601cc150860b18d21f3c3e884af114a15343248a190c461ca44f148c1914e132408a89790ff6262423990fd16722e1a08ac0730542182c08a864c914f132400987ff132e26f429085d908e60a8430590271a410f7600988db1436206437981d9041701cc33c4147a03a051c10583dd0cda229c2f38402914f19b48df84c90dc6257c4e7833b1f3919b600987ff132e259417189c087bb272450d881905c62382105c20b1152051c026820b07ba13242a184030dc6273c2398521170e208443190a91302035c0d781191886317406f899f0dea159c347883c880711a40eb803d0672)))) (q (q (q (ReplayFast.packedGroup 6 0x134731844f017a01f418984550241036e19f8d94816f036c00980b70fb6251c03384d10db6044451081c30faa17ec15a888308d200dc2ec8d45103a20843ce886304fa28942908bbd0fce0acc4898195019a042c191900c856717ec337854306ee392c75886fd0e52277c34b8dc302e6316a13ec013016e036c4a384d10db6044451081c30faa0ad444185d9006e3514410879d0ee611cc23485fb0cde019c3ed853b04fa244c066852917c600643e981d106c20acc735427d816e036c4a384d10db6044451081c30faa0ad444185d9006e351440e846900ce0ddc0298a6b1d7a1f9c2ab827c8387004c06d80b70222288436d894709a2019c3ed81d70bb60aa401a81c3144a0d94489854304da220c234852106120d546e78173018e229a1b2c525067e32120e1c013016e036c4a3803505521b6c2ed87db03ae044451084d100ce094c29d888308d211cc6a283090ac220740b987611922033c2ad898a822302dc36d801301b6251c26880670fb6175c34281c30faa0444512871f0a460d3c4898269110611a401b88711a8a208445d869b05de0bc47de434f8a4600cc0ca80cd068639348af41118026036c05b81c30faa1b6c2eb894709a21f6c3a88883006e149c6a288210f3a22ec0888913019a0d0c085810717c605ec51f817301be1f4c4d489df012a358a088c013016e036c4a384d10db6175c0e187d50ea2220c01b8d45104222ec29387db00a614f41a78297054623dc4f081e117f637cc19185ad0b563ed451f82410dfa277c3f3856f0ab216740888506869f004c29e80b701b6251c26886db0bae070c3ea8751110600dc6a28aa7113a208445d85270fb617b45ee81730fce316c2ac87d3055f324437e8b52838702dc36d85d70026036c4a384d10fb6075c1a082a9006a084c3e18ae31a8a220c0e18a25043b1c7c29182da8387036c05b80130db6175c4a384d105521f6c0eb80350682084c3e288a517ba1f9c45f847914fe438c02a89df122614ac51f415d806e350a05bc0db016e05742fd82b50386087403384d1055616ec68582af0fa223841a78926855f0aac26880670bf6150c1bb80531d621bf41578469006e0f4c1b28d3f143a1e143c58521154e1d9a1e9c19907a50abe2fd83771d621bf42a1866f1c96014c15a85bb055613440338a1b10320664157878b101a02b4004840303f608840f0867911c9100e4618697064a1ca45658a2a855f229457090b11d09087600989511286253c45084cd0e4a148423985d9022a348449f8aa703c2227487e894103f20abc6f9821d0062014c1918f9d11f9070e0ae82b50c6614ec201806709a20aac26c87d1026a342c470803706ca070c0b9818d0e66256c336c55b1921136615584d100ce14ec15a85fb0cde0ddc0298e4b14d63ac475e86fd0e661a5c0fd80f118b608845fc817303a2078406384d908d2385a26cc2ab097e13440338a1b1456232447283ad0c0e154c57f800b1d0d12fe009899706ca236a201c0130a76057415a85fb12a2250c450847308d213242ec840311fa0cec8c085290236121467e80df0a2a146c07180e5103624e449d88f31562156c04a8571034205bc3588c9107ca256437e8a8e8807254415a88a10bb21324234853b0bf619bc1bb80531c9629ac75e8eb112ae24e437e87330c0e154c038869710620b8e1418d9882bb12fc40f82e300ce13642a1826d101e00c42dd815d08d222a420183090332273a0aeca1b1392057440c45bb802616ec4cb44d989a2019c25f87d10cda342c4af815d124d0b8e40f89510dda13644a7847b0bf20b8c0a386d2903f12fc12984d900ce134440f87d1026a342c4af88e10bb6100a40fc0670a76094c4078031003a006c40f888508d222a4184840302e606344c0859701ae21fc453c3231d89221626880670a76286c4e483390bb605140b98181081e165c45584b3145605bc1d6871b0c0e0f94671481f89a2004c4cb88db0bb211cc1b28469110a3a5c0b9818113d6358c4d2480f80ce203c40f8469006e22a418484030302063444fc99f1d9e260243fc403113e1c6c4eb481f89a2019c50d89c90bb605140c0818d11563b3c464480f8026265c46d888506ca05cc62e44d992a213642ec88a08e7f035c5fb4687830206344bf45978ab21cfc648414583ae0ce40a244d9802613644a142fb83ae051601a8788816f036c0a280b70d0e1ec417d85968f6342dc35a42fb8bae0bea343c0b70baa004c23c846f028e2b1426287d10bae25544cc87b1125102de00980b7101e165c4aa89991252019c26886868b2f165c03384d105561f4409a833d1a163bac47041358026236c09a89648b2f165c4a8480f816e11e423785fd0ea2015c5628b97214e131428f84f9103e203c4aa481f80ce0aac40f81151a16258449391e90332107c4bd481f80261ffc0ff8964901f1f4434280131286253c47e833d022a15740cb893f117a47a45a58f3712ad1f460098951132e25d43d8c0670d0f0aac68540b784d202dc4aa86b511b20aac14083651446188e0c0818d08fb26dc75c8948816f09a417d86850b2e134415580b70b760cf4775847d103116ee155801311b60a043ff40b78556134403386850e42014c29e85bb067a3bac30180b7119206cc06b8c5b1642046446188ab01be311c67a8c4a816f0eac06780b68c0706040c688ab1d72) (ReplayFast.packedGroup 6 0x149c1c089750d0a055c19183410656257c49e81fb087e11540b985ed05060a5c1c18be1126e1a4c00e8bf488ab0d044af832300ce02dc22a87611fde0bbc4b0869b05861c4c23283d712f51156195893d064602dc06782f112b61a6c383871312fa368c4bd443f8dfa1d1c34d83898cc625ea0abc24b070225d423986850a4e037411e81df09a211a40ae8aa70f0a208445d881b01fa019c05b827d1b8a28fc4af86fd12fa0e0c2b785ed014e05cc0ab908b12ba12d46f5900b01e61a521c0c52701ba08f40ef84d108d2057441088bb103a03f403380b7037e14f41c083231d8a031c280876119220bbc37e873b0d361a0434289e2870302dc1b3853d037e149c06e823d03be1344234815d104222ec07e824104fa28644eb8dc5147e316c37e89ed0d2a42d21b3c53d037e160213ec1d7087d092e07e80dd016e236447081bf0a7a092c1a0832b1392316c461424b8496142c29e80b7037e037450d88d901fa08f40ef836704fa27241b880531d8a2a34280888719220a5c37e8f0c86cf092c28580dd1436174429e80b7037e236407e823d03be134406380cf1d8a23241b8855b1392324415486fd21ed092e29e80b7037e037446c80fd047a077c12582af13920d0413e42af8a7a02dc0df80dd11b2286c342823d03be0dc40298c5b1d8a2a344618501110e324414b862103e21bf484e427d89a2019c0eb82a9042636543e284a5114a0acc5ee86fd0a8a28aa125c53d016e06fc06e8a1b11b203f411e81df09a2031c0678ec511920dc41ad855b1392230c64882a903de1cec73c88cc81fb037411e81df09a215e405b8013132e266446d868508d200dc293815d08e620744108aa715c61e743c2889d0f86092c4e0827d12ca0abc1918337135607ec1c484d90aa20e0427c80fd08aa15844b684bf17ba0d9c4e186051c6912fe05b80130aa90d9e00988db132e02dc25f836702f618844d289f501e634422b0c0dd047a077c009899911b600dc268846902ba2a9c3c2889d15c61f0c12589c104fa25942bc82af132e136407e8337135620843ce84730a4e02dc0c380d502060a0c0718075134903f619180b70026032407e896d0bda06e42aac283054611941ea89bc870311a4268815d103a1544410879d0a4e00dc05b838108aa32422a8c4d100ce004c2a585591a4e181c4e144d9816e004c37e87470e76270c68a89ea88ab004c0b981ad0206038c4d243898026158c2b88cc913490e06009833713561344234815d1036149c05b80c901fa03ec4b685ed161a23440dc855b05060a5c03f856313ea3e7c2cd42af89a211a40ae88211176004c4cb84730a4e00dc3428067016e09e451f86a10e2627ac33389c30aa222bc4d5885516ce26f4151860b01aa1554745427d89a202dc00981bf0a7a0dc40298b2d151a3af407689f512da26940bb8c8e8497004c4cb84d1016e0aa42258bdd137a270c33a8747214508f63d885d70bc6286a0efc1df01ba02dc13e823d178225444aa88a111fa11a42648527068609e4447870701be038c4ac8deb127508f613e81df01ba092c0b5823c849702dc37689d50dc627244af90f306861ebc3838278847b09f40ef80dd016e075c2ab82af047a033483a84f509f6092c4aa88d9011613942348454849702dc125849b08d2129426c424b816e0e04125895111420ef43138fbd1c2224e40308b09127d092e1c080b7011643cc0e084e504960e2446683bd0c4e38444b586bf13e5155e1a0833f125108f613e80dd016e0abc83a823d093611a425288d909b3228450d90f3119a187c51f8b9b1a2d08f606e827d055e41d40ef80cd03ae02dc11e895511b2022c2728455877a189c70889490d7e261a11ec0cd03ae0e0422a8951114208f40b98bee88ab02dc87981c109ca092c1c488cd04f2189c37e831312d50e263838a3f222a22ec1418d850ed1092e05b824b14350e0626484550d0a286a157c0b711fa24a44ba88e121e61f7c7da427d83be037405b81bf0a7a04444a88955114211cc26485271a42208445d823d0dda0dc462d8ec511e61404157423d91421324293895108e6348457187c3104222ec34280b703ae486c1a08e730426136451f8941050612cc1c4895883bf037405b8013132e26644a188db08e6175c5e090f3022213242938d21138227ac4b288210696472206ec0b7002611e4237916709ba14e43a88b5f1aca3b2c018801d003617542d5823d09a2077c13e8017094a0e042b089d50dc614ac1a18557062603744c08507030e156469b89d70f4222fc120456189a2019c05b82a9067e0bec73f817302f6061c37e85a1062641f21c0c4dd0a72077c268895f12520aa41a08e7f0e0e1c4c1c0427d83be134403380b7002609f406d89d50dc614ac1a18557062603744c08507030e152c2ac8d3713ae1e7430388348aaf1a1405b86fd0e8e1cec35189d70f5e125636b88ba81b703340eb82a901b509f6033895f1252075c15483411b2a031c06785070ab6256a0efc4d1016e004c4cb899912ca270429581df05520d2c4b6827d05b508f605b801312a225544a186ed11fa0d040eb852b019a304447984d9117622f43e08c931cb6041c24a894101c6104411e893a89b328fc12086c488ab12846ca80190c822f12201caf902b90ace0eb82a9006a39fa13ec6fd0625070e0b9866c822314f40df808b09ca)) (q (ReplayFast.packedGroup 6 0x26ac22289f48257004c0fb901d11b6055c4b2803b01ba1ffc2668d4510421e74431830312da2b8c3e18aa7113a02dc0ff86fd0e321c344e189eb0cd60f642af8b1b025626f42258996825706d4164814f08c2106c09541ff816e004c0fb901d11b6055c4b2803b01ba1ffc2668d4510421e74431830312da06d457187c3154e227440d8525132e11cc225912b137a27d41648e8f00ee007c00e8b05096612d46888d59134a10640718a7513d507de00980dd0ffe055c4b28525099a02dc4cc871f055e07dc4a18067032a07fc15182a904ce26f44e088db08d2184474d881d10420cdc5de88631356270c6e18b6713d507de0098999055e03743ff871f02ae259429284cd016e022c12b88db007635144108aa710c62274826896d036a0ac44e0804f19560b3c5ad84b5137a182c0fb828b0cee27d2158c01301ba1ffc0ab896513321c7c12b834b109d0abe00985d7132d099e0098283052e0a8c15489f5137a27040fc80570bfa078410f4257802603743ff871f02ae259426680b701160144270876f1382179401c834b155e26940d48a3101861f8c4de4157802603743ff84cd016e055c4cc8ec712da153c12b8943031e099c46d84690a4200dc70e89bd07d227042f382a91a75099e009815704da266212bc01301ba1ffc05b815713323b1c4b6854f00e2150c1ba84cd203a06ec02688db184e3b14234852101da031c28089a50ace05e42c3886310be20d455a8bbd0c0a04e430d89c282af004c06e87ff099a02dc38f815711b611a42f1825712860574410886304ce27041b8805304de05844d2426f8ace3fda133c01302ae236c06e87ff099a11a42f18257128605745538785104222ec01b80670a461c7c05b82a91bf6452c2f68b3b135601fc0b98183095203c44d28e270ac6362212bc01302ae236c2f180dd0ffe133412b8b8708e6265a12bc013016e05d44d58689009a06ec0ab88db0bc603743ff85230e3e208445d8dfb0d462704191824b859e077e613802917c105d602681bb01e20d6c61341578026055c4328943006a09a44e0415783be004c432815702ea250a0efc5d5028d05d602a80b700260a5c15489f5138217f41b88c1282af004c06e87ff0e3e21944a180550a82148c266838f12da035c62189a50ace060c8f98d1e81bb02dc06e8eb304a603f40ab81df019a05d423484c9115246fc2948d4510422a9c3ce824b00ce036c12b8173035a040c071899e84af14ec05b874d0b2e32444eb854b0c0e20a2085c5291a8a20843ce8be30dea11a4066888f0216037c071817304de267a125c1df01ba02dc759825301fa055c0ba8529237e13244548d4510421e745f184690a761d34337824b06460cfc35686ed0dc61bd434881c109ca38bc3d785970626152c4eb89810c0e1c040388b7c849714a46a288210f3a2f8c23480cd111e042c06f80e302e632442ad824b0dda1bd44cf808b04ad092e06685291a8a20843ce810b02e6207423481d71b9e1d84313828300c2293c49c41758a7602dc3a68a1b1392176c0b5833f02ea228403384d105520bec0b9818720e632420bac0cd0a761d340e084e51c5e165c2d083130a9628ac2b888c9115601c41dc817502722d5c6d841df82ae02dc06e80fd04a61d34215826712ea23840eb85db007a13246a2881d154e2b8c463889d0f86112c72d8f3312c224dc49e809703fa1044158827706ba117413f822b072a0f541eb863112d2256c4bd897d0d6e154c30387010d9d055e00980b701ba03f4129853b0e9a3acc4cb88db138211cc23484c90bb200f4242881d12ca14a40ab894300ce442c2a891e682af004c05b80dd1d66270412988db08d200f44cb85d9099211cc2428ae30f862a9c44e844b137a207429d81c109ca38bc16485970a962c144e180611d3903f629d874d06ea06fc76285011921037605b80dd047a077c04d84d101fa055c0189181006e00d446c8a1b11c227240df853d06ce0dc41578c5b14562a342e4850b1186198c389888706560a5c7cc415781fa037411e81df09a2019c05b8157019a41d412586b511b211a40ae80db1f7a20844ea81d90f3a261c5f182c313de01d44db80e302f6040a125c01301ba055c83a80fd019a08f40ef84d100ce02dc1a1824b08d205741de888f01b620847f780df0a36038c072879d117634dc35181730dfa1c1c8dd838303f60d6460a8fc30d260c546f58463058626821c1c9e91bd6269a1c0c6e3143219a44bc8b6713c5092e07e81570686037483a80cd047a077c268809b016e0e044e4824b02e606e469b8fb700f21e8447288bf1c8a0904515424b81ba0e044e480fd02ae0d0c83a80cd047a077c05b824b117a324c69b810717c605ec06f88c3115609be04a8256849708f426883431436092c06680b7048228fc51588cd0ade422c25a826f06b210545b3845f11ca0f647db8187119109be50d84d1016e1a544619105085a1bec455888707ca05ec04082970c4209ba1c0c0dd143603f40ab834320ea033411e81df09a2019c05b82a9182247148e188c302f6233445580f31bd5092e34280b70dfa1d1c39d86a314561254466415781ba08f40ef84d100ce02dc125846902ba2074553889d02ae1ad449481bf0a7a0d9c4fd86071a4e152c64886fd0e76190c30f89e482af037411e81df09a2092c234815d104222ec40e80fd016e) (ReplayFast.packedGroup 6 0x1e7445d8241124e00ec5f183431d5e1fe44478a3f02e6037c07187fd136215d46c442418992149c2398d2115c61f0c41088bb0256037405b81bb009a05d43fc832b16a6090437e8a0b033e273c167837103aa3d3c232419f83ae00f4799414f86820c9c2ab817513dd052609580dd016e05242ea819f029e2064450808b143617042ed85c313920dcc02782cf044647b401488c304622384066852501ca0ca420388ab035232ac259816f07ca106c466870d0aca2352118c1bb184d053e0cf8149203a053c2ed8950833f052411e81f50ede25542eb8950829b1794118414981ba02dc0a4814d006200140058009033e07dc0a784cd114227241b985fb059e304c50d8b91110e19bc1f485b50c421bcc305828b0c8e228c44d84af15fa2ef42a5823f14560e54224419f829a002c0028031029204ac06e80b7040200e40cf8819114205ac0dd81751d8e0dd42a18ec5184e230c46485050a02037c07683270a9e22ac2b3817900de1a3c0f7826b0dfa1c643868eb1145623342d486d50dbe1aec1ca87a3145109ae26680b70b163d4c43086070c161fbc51588e5061e1d041648de4833f14fc2fc826a829b052409580dd016e05340fb84cd029e22844e4804f06e617ec1678c1314362e4411191ed110e0fa40e881e911861884379868f00e6182c14586471146227444d8c9310962bf4285823f17c60ed432f88e0829f407415a86ec829b052409580dd016e075c0a6881911421334045814f019a0cfc2928157115606a450d8c11118603cc6c48413097a15d4466870d18ee221c15e8f5882af1494071856702fe28bc60787a109562b846fe414f81ba2064266812b03ae02dc47081bb009a05d476383750a863b1461388c31192031c06f80ed064e01c42a788ab0ace05e4037868f1e6607bc3e187bb0f562d2c5eb81390b162f54187414d8256037405b901d0a7e17e423c894f099a09b447e80cd067e14942378951108e1234608801d003612cc4798f4512b21c342b28aaf17fe445c49d41498256037405b814f019a055c0188005001600e40fb84cd0a4a052445088d91392022c1a1871f059e3ebc50d88c30d2a03945a988bb117a22d45c48c9316962ef45178105209a28ac4558173119232ac5ad84b3096a2394882860b2245052629284cd0256033405b84790292255437683430e3e17f4237895109261a1427c84fb0d4622f445a8c9316962ef4517904d12ae24ec49c91e9033e01ec17a414988f21494266812b019a02dc3b784e113aa0d0c38f846f16be1b8c24884f909ea13ec34285a90d4622f445a8c9316962ef4517904d13ae267c4c083d903520534093814882af053c09580dd016e055c0fb8525055e228446c89c91436013c1a1871f059e1a147d786a3185a230a157c525025611e423782af12aa1bb44a883430e3e17f402b8685155e2b14351893b096e22f46d58c9317c623ca157c525099a04ac05b808b0ede014427089d50dc60d0c38f8685155e1a8c4cf88bb035228c45c480c3131e0a0c72441f7929e20643b789ce82af053c07b812b01ba02dc319833f03ee022c0ab881911b21c7c55788ab0352286c4568c7701e6104c4438d8904cf07f425e8d5883ef04ac19f81d701ba02dc4aa894f0e3e148c2668aaf127602544a88c11171e31dc16d88f31a6e250414180f3082605cc68881fd097a09fa0abc47902560cfc0eb80dd016e022c02884e108de2d7c248851f09f213d42d481f7055e055c37e871904ce27ea0abc0b7155e055c4db860b1462261a157c4cd067e075c38f82af018605cc8198d36855f02dc14182c905b639fc305897883ef02dc51181f70dfa1c4c50582678dbe3d3c54b41f7943a0cfc0eb80f7104e20020abc4cd016e2abc73f89b70506284a0a7c12b01ba02dc31981f7029e00c40ab88191142236447084cd0e3e148c1a081bb02ea230c6fd88bb117a286c5c48b4b03de44ac42688871d1e113c46484b30a9e344c5cc81791155055e09580dd016e11e40ab895511fa253c38f852306821504266846f1aca051c4a884b30b561a1435188bb117a2e245a5912b1282344c49d85671a3e16140bc854b1d9224e20abc4790256037405b808b09c23594493892912ea155c80d84cd0e3e1a1435188bb117a2e245a5912b126e0af40ab80c283ef02dc0fb88a111c227242798257837607fe1b8824a83ef07dc47e82690dd907de23c84e10ede35944af414f8256037405b81d7029e07dc40c88a111b2238438f852302ea230c6fd88bb14361f0479941f78256075c06e80b708f207dc4aa88fd129e1c7c29183411aca254425a84b70d0a31dc16d86a312820a7445d893f0f8209d47c6918d11e507de23c812b01ba02dc045805109c23594493892912ea155c80d871f0d0a0b6c3518283117a030c5a5815782e606a468f856712b9053e06e84c5099a206449384791ac904ae00981ff11b6053c00981ff11b611a406e87ff02ae25940958943032a00cc03381f7016e0c2415182a9137a0fa44e041ff802603743ff815712ca04ac4a181950066019c0fb8525099a02dc29f85f904ce02b43c58ae120ba270c335874115de3e844e08323190a176c4cb412b83ee004c80e88db0256053e2ec89968257004c0ab896503ee407446d803b01ba1ffc26680b71a8a206c09589c106e6013c2fd82cf132e3ebc609822308e6))) (q (q (ReplayFast.packedGroup 6 0x17e47658847114a26c4259801d0c8e3444836406f81ea02dc0ff806f025e005c005801508d209f4763854304da2724464826b048e063c1518a2b1ae6228c6f4412f80de07fc07a8067016e04bc13e8ec706ea09b44e488c90bf609ac0c78eb10c161bf42e6427d92be0ad4470412f80de07fc07a84d100ce04ac05b803702ba148440e8821154e2ef4431878502a6076421f8ec70a8604bc2a7818f0f7e0c2431e858e82a703d401b8067025602dc3b08241018e054c7638543025d054e07a8037013602dc4af843f12f6256c1f482a3046e157c1ec815280df07fc07a84d1025602dc0eb82a9006a09f400a8469094a01bc1578ec704da2324101c18f1ae61f0c4518202855f09f42528469002a119c07a8035055204ac0eb81ff09a202dc470853f0bf2211c765801d003612cc157897b0e3237a415988a3064e35cc49e8173030636244ae42af806a19bc033874117e21aa4191835d0d2e1e240b981831b1a257213ec0f5006a0aa409581d703fe1344033827d00de0abc3c187bd113602b4053820d1e66396c0c185cf0ba2172c0428b3f0efa15f42c1879501d21472157c0f5006a04ac0eb8067016e2ef43b08241018e0abc763826d11910abe337895b12f623842af853f08de141a13ec0f5006a0aa409581d703fe134403380b702ba148413e830910362a9c57183270306063c3c287c3055e452c10684731cb61b9c2e780850afa1df4468879501d107fe07a84d100ce04ac05b80cd0066065409682e908ce005c23484a3060a2b7405680a505060a5c151807f04d627244c789bf0a7e17e44238ecb003e12d45938c97231a267c0ff832902ad0ba609580f5025a06540198525019a134403380b71f72052413589c905621e6442f8be320de07fc7a287ae85632ef43b081d1046109ae15a83e911c908c633789c9131e275c2fc846f22f105260ca80cd09a200cc7dc812d0a4a019c05b815d06122c3440e881b10420a5c5de879d10c62f8c081906f0a32145428d80e307023b0404286370efa315c3dc81f2825f2604123899a825b0aa41b240f5829204b42ec8951029204b42ec85d501ea11a409580dd016e22a450e837307d2013c167824b044614844bc8669005208c44ba80cd00762f8c0a78798825b03d40a484c908d204ac06e80b7025a253c4a8852108e6348440e812f11fa3b1c2a1893900e2033c5de8957048e1bb40eb8354825f0524264812d12a211cc06e894f0a42348457187c31042218c3ce881d01ea11a409580b7019a00ec5f182e9029e23cc49c893f06ba0f541f486ed03ae0cfc7158e5b042605cc4a082831bd904b607a80dd016e04b40978927070601341ba823105ea273a097c0dd025a287404580f502921324234812b016e033401d85291a8a20744108ae3029e1e743e187fb17c60b241f487f9139e075c19f8e2b1cb63ef444781731402018406f80e3160a104468689b0825b03d40a484c9016e04bc1c184f3025a2e1c23986e312ea0fa480381d4825b02dc07a812f070604b41dc800509e605242648469103a206c5de83dd0f7e1814305843f03760dd42a182311d8a00a428082b1088904b622584f304d61bd449e812d07d20da21dcc0b7025e0e0c22580f502921324234812b1a8a207440d844907ba0ee2225c1750496257a224c0f50cde05242648469025602dc03880cf0f7e09045de814f0c0a074421f81bb06ea150c76285030a0216f42fd844593ae263c3a083d71dbd10fe4af83e912c10f761c184f301ea052405b82af08e61a3c1ee8ec706ea08c417a898087bb13cc05b895f06e617ec1678c13044624dc0f48a66877309ac0ff839b83b209021c1c0f502921324234812b016e075c01e8d45103a2a9c571889d0f8609041578e5b08963ccc135835d02ea256c49b8961036a0f548d642af92a63b1c4ba426b927a3b1c4b1424180e23fea097c1490a4203d42648469025602dc00980cd0076351440e881b10422ac43ce886306062f8c097814f03fe0d7412586e31302263c0da8e8f07aa0b2400f801d08ca116c60a86fd0e6a0f94208867d0f5e26fc2b28b0083ff1bd41f4898c829f07640398760825f0524290812b007613246a288210f3a2f8c57187c310c62074066808b01ea11a405b801303ae0cfc7158761111e3cfc109820f02e6018425580df0a2a0a440f484530b0a12cc386812f06ba362460a8691137504be4d38d1111f103d60a4847b047a0524264812b01ba02dc0978955129e254438f879108e60c8c1a0834306562e1c37688fd11e62a9c0fd8053073622745f0893f050603d2097c4c908d204ac05b82410a4204bc35a8473170e2084571879d10c61f0c0ff8929019a00ec1818be3129227bc0da824b13aa075c0a783551cb6223c79f8061140e037c4db83dd08a5092e02791f883ff1ad40dd804d02ea27bc0cf89d52212092a097c2410a421324234812b0e3e04bc01d83431a8a224c447412f84821c7c29084c9016e09ac27982af117622f44108b4b170e1444239812f12ea1b8c0b981fe83bf0dc40ef42af89e604ac05b82af12be25d41678b531f5e24f2157c12b016e06ec0ba82af06460cac61386f505eb00a4158c2cf17c10abe7da86a30d1219a2135c4c9025602dc01e814f1a8a3ed44108975117605d46fd86688483022c26484690256037405b8a23143a149c2398d211042) (ReplayFast.packedGroup 6 0x1fe454806e805700642ea80f5025600ac03f823d03ea11e423780570926147c07789290bae25d2077c4d100ce02dc0668033032a04b455d832306862cdc4c3407f8056006407a84d1025602dc03f8201056a0fa4077812d12ea176413e412d819a00cc0ca8fb881df23942ec897880ff134403388a900de11bc423803100fe257c06681951f7202b4158878280ff134403381d70bb6362c4ba406fa3c6286a015c0190baa03d414b82a3055200ac11e806f03ea015c2eb8a0323a625e2037c9d5140e47544c3402b803218fc07a82a90c760a8c2ea84d100ce04ac05b843f019a149401981951ea6152c2a6802b06e60fa4135900d12f100ae05b88a9088a16d4118401981ea1344033812b01ba02dc0378019144601fc4e7802b08ce002c00a8469103211e402b85fd143a09a42488927203612cc25a84b7068603bc55d91c302f61ff44d88dab0ff21a545f1900b0dfa43fa077c0dd003201fc4e7802b08d220642fe805701ea0a5c1518a0123a61fea015c0dd003201fc4e7806f144603d42688067016e00ac1b88053143a09a454686851032280401b815d0a4e11cc14b8621103630cc62b817303e2309c07887f88057037400c807f139e01bc51180f509a2019c09580b7124e03342958033068628740778abb238605cc0bd87fd136202542ba841b02de037c015801d01e6223c0838695103243fc2fe846f0dfa124425a900a81df006406e812b01ea01bc5118927019a0d0c03f89cf052e0a8c50087fb03c203bc40c80570bfa37ca077ca1d124e00cc26880b702ba2fbc7da88210e0e1e7409687fc80ff03740378019144603d42688067025602dc0eb82a9006a0d0410987890f861f146498ae3174a22946a280a717ba206403f8a0b08f203bc00a84a50566191c37e87070c3a28743fe8621140210640968d65096610b437c86950d764632096c173124e406c0bd81071362037c2ba8d1081df288c26882a9006a075c1a082130f8a22945ee8a0b0f862b8c6a288190f7a019c06d8d95048211bc33a8927018e259c2a090f0803301bc07a84d10032002c00a8469094603bc02e871f0a4604b40a482690a820154371815317160e3c0c1889e82a70064077806f0016005423484a300ba1c7c291812d029211e46b284b7096a12cc13486e301ea134409580b7052e0a8c4df898f04ea344c8c6899f0dea159c700414988d203d426880b7143627241b88053151a221c14b8b8b02e6060c5568c26825b04ac07a84d100de0064005801508d2128c077805d048e148c38f84a508ce25d44af88e100ae17f423c849105d212dc5c5864d030622744ae8b471b562d4c49e405d81ea134403388d913aa11e402e80570bfa24a40ca830515ba02b414b82a3140e474c4c340ef8032129407a84d10256054c06e812b01ea01bc0968161055200642528469002a002c00b84d1016e236435a854100aa080c15780d71291006603780f509a2019c095801901de052413489d50dc61c7c291868505de26042a780cf031e2e64430885f168e2ad4351869b05da04e2177c2ef00de03bc00c814904d2275437186850a461c7c02a8541016e06c406b8c431c8e3b144cf80df0646159c7868aea85df01bc0778019029209a44ea85230e3e11e46b284b7096a12cc37180f509a204ac05b8297054626fc4c782751a2646344cf86f50ace060c5a98b751a3d0526077801908de11e40a4806f01ea134406e8929203625d44af871f00ae17f424984f905d20bbc4ae85670306347c20f886312f62e248f491251d090bbe0a480ef12be006402b85fd05d211bc23c8491096e12d4259806f12521c7c4ba80dd203603d42688067025602dc6d58695127a0cac5a99115116a25f45de910512f50ba607a8297054624dc8e9896081df0064237814900de03d426880670256037405b81d7055205840a3854100aa16ac09780c7019e141c2a582af0e3e148c74f80ef21750abe01a8067129206c46218ec5136e0c8c0c1878882c31344494901b12ea1c7c07740198032052403780f509a2019c09580b71436238446c871f0a4603bc4e4837100a62a3444382970c422cfc4518ba5060e058445540ef855200d41a082da8033052403780f509a2019c09580b7006e0574410877310c622ec07782af05d21c7c13780190dc626cc1b8805302c1006638f852100310ba609580f500ce01bc0a4803709a205743b9882111760abc0778aa70f0a02dc4ea910900a62a345038297060e0c244db81731e490abe290892912ea1c7c00cc68510e21a6c17782f1003103be07a84d102ba2b8c3e18aa70f0a148401b806f00ce04ac05b81d70552373c8a5820d06120d04193855700fe07a40b9818313de26dc07880ef1b1215d4349414980de03d42688067025602dc06685250066065409681491f72091c46c89d5130e17f402b81e1236d091e38f834e83ff05cc76241538e3e0d04159412f806a075c0338d9515f60c8c1a0832702e627bc0788c2680df03d426880670256037405b806f025e273c15a83e910321fec234803702ba0764151860b103a2a9c57e87610f0a08fc06683b702a504be03780f509a2019c09580dd016e075c01a812f124e3b1c13689671032033c2348402825f03d401a82a90256075c06e806f143a134403380b7019a036c19f835308ce1294109878910321f140b9817b0a7e)) (q (ReplayFast.packedGroup 6 0x1bf45f989dc801f005c233801312a2253c4aa8685001e0a0c165922703ce1c547288956801f25544a784a3093634e43b58959001e15943848dfe813301fc013806f08d2126c008800b002e004c46d8a1b13922384450833f01322064271874f049e1e240b9817b030e22ac6c388c88133004c23488db067e126c00a800b002e14941b2815718220a0c14788ab1186221c20981fd192901fe013806f08d20064009865b12ee264c36e88f511c611e403f8099139a094c53f89d1003e007400d852b0d0a30444e9810b050603ea085c013003211a4471853913260cfc24d80110016005c3c49227030e1bf4189894481f70064009828f053623ec4b8841104ee09fc115863105ce1a4c19040998032004c4c9833f0946126c00a800b002e14941b2819502ae0a3c6d889b511f61e8404c8ae113b215942c3407f8032004c4c9833f08d2238c24d80150016005c26e84b5096e2734292836502ae3044141828f053626d44e988fb12e2104c0fe908080df009c2348019002601bc4c98fd111b501be013808b094611a424d80150016005c0378fd10282139c16a8a1b1392238440c8d39067e14940ab88cd182222ac2b288c30352307420980f31b12007c25e8c950106221c37e81ed02aa1612037c02701161294234849b0022005400580170032196c4bb86dd11c60cfc23c84e100a2459c5af89cd0a3e055c60889b513a606a420980f302ce28c40618b85005e049c4b8828303d2283c1ce8bce804f0064009807f004e264c4e08965128603ec46d82ff0bea10c426f87ff133214941a58c8505060a3c037862f13e903ee03380390026265c00c89930a5211cc2658af71036042c1918333069626ac4cc866f0be63e6c7f389eb0ffe29d40ca80fb061208141a9410b8072132c2948af715c61f0c00c801313263cf48b98bdb135627d40a989bc804f01fc095810b08f211bc17f85f50862137c816848d0062007c28f84f509f6003401388fd12ea257c49481d70aae1a140a487bd0f8a090445f895b0d42432c1c4414983ae25d479981611279009e06680270dda273c4ea84cf032a0d0c1a78abb0e2a0a0c3b589d6804f03340eb833f0ec232346ca8799116a0a0c5f181070ed634e4071800f032a0a3c4d887f91402104c64a400f92a2253c4aa895712b2198c8bb400d80c2003c033800d00e201cc25086ed11fa253c49c893f067e055c1ea80271275042e03f812b0292042c47e88e112ea257c01a84730996075c242881d10422b8c12088630f86256c79990cb127a25ec0b083230aae19bc3a585f31f361acc7f3897d0a3e249c2b2870319a5058601a897522e62f6c49b896102a7025c3178a2c821703348c081530dda1b8c4e4852908e6132c7de8cf903b220844c7879d0c2e0b2c085834313aa1d2c2f984968217132c066810b227236c20a9d181019a075c19f80dd0ec243343cc80b7103246bc6d8414980c2003c033800500e201cc25089510dda23f44508939127e351419f852907aa185c1658ae31822223c12887c311e6038c6ad820f127607a40f68c95128104ae00c865b12ee1b7447a80cd03ae00e419f80671b2a1d8414787990f7a23ec6d88f3302e606540bd89d3139a0c044da407f8032004c045807f1326265c4e089651fa2050427382d50072236c3ff8d390a5211cc26389eb19f21594345881b10422a9c468879d10c6038c18189a512da06a48658e310c9e270c0308d9b137901fe045801900fe11e42708ad900a23f445af89d112ee1b7428f8343019a075c01c812b1b2a2f7c646412b8032018403980bf059225c203fc07f0282139c09588e112ea257c49391bf08e6075c2908cf9103a09044ad90cb036a193c1d2412b80fe139c16a8d390282022c095814900ba1b8c4e489d5139e1ebc1a1870904f1017683a80cd09ce075c01c833f01ba1d8402e86a70f7a22d450d88d90dfa2e320a4c0cd05aa139c045806100e238c458289811192254c4a48173067e2fba095c0cd09ce05043a585f317e615fc04480dd0dc627244e7898f237e14a426380f583b23ef206ec0cd03ae00e419f87610f7a083c05b8593143502de29483bc8113139c030807100e638c44c1407f8116006432d89770dba238c23980cd03ae00e419f85290c4e33e41a98c11128a208403084a113a606d43ce888f08a6037c07184b31b1226d2037c0670032004c4c9865d0cb21bf43a2874f0c0a270c3ff854d099e06547a9405d819a14a43b083bd06860cfc4ea402b80762be46a2401981ba00640158a1d0bae17642ed8a2310320ad44e7402b8032175407a84d100ce04ac05b802b002a11a425184a500ba051c11e807f14363b1c1ba826b11923ac4151818f076a04e437e8c631d09017601584a308d20054005801901ea1344033806f04020174077897504fa175c494405d80de080401584a308d2005400584670032175407a809b016e0a0c151826b047a017423c80570bae124c7d7897909f247a4044406f8056128c00a800b003203d4268806700de03bc4ba85db12bd03be0ca88b1060901be00c802b08d201bc23c85d508ce07d429f848d096a211c00d801f01ea02dc141829705460aa431a863f137e10fc3718c9704fe14942e085c3133e0f9420c80e30ace234c3d7402b8032175405b802b028e08f433783750a861abc35987350d2e01fc62d84591b31) (ReplayFast.packedGroup 6 0x330c3538bb900ee16bc2f986fd0ffe0e2c89e4027801e3f440b5809b00160064011802700ba2384493897508e601bc49486850a4e33e44108ae311761f0c36c86a280df004c7e888e112ea11cc489816b09ce19bc2f987491fce14ec09986a90d4e0de44b0867d0d2224dc14c897d03da425202ec00b001e3f440b5802703ae139c02e801108d2129450d8883103201bc46c88670dfa1c2c2a486c3119a13d409f856f119206dc2cf406f9fa2286c273809b0e9204cc35386f3110e07b4574405d819a002c0078fd102d6009c01181d709ce022c059881901ba0174038807300dd03767e884e701361d2409986a70de601cc06e40b38a5202dc3b0806109423e5c5518452804f008c0eb8fd109ce009c48988e112ea11a429084c71b9e319c14c828d1252258449b85f31a1d009e7e884e7019a1494013849b08d2128c50d8883032e36c418287a10f822b840128fd7228e221a013c525019a075c27380271106065c6468f3b00e6128446488e502ae410c32740278a4a03340eb84c71b9e223c01582830a2a009a03fca25193a253a03cc8a1193a220a037c8e517722322013c4c700c212ac58281731555008e19c833f1225003e0058019002625dc4c986dd0f8e003c47a812b00ce064c152849b0289003e00980190cb6264c19d808b0046273400783e111c5003e00984e5007200644c981d7019a11a429483bd0c4e0d4c0a7800e804700e400c80131326075c19d80cd0a4a065c6d8879d0f421f0441088bf041e291c2e88cfb19f2274480e88e2801f12846e3894512e20a0c2d8400b801e004c013806f0dd6002c4e0894311b6019c01a846900461ffc271874f037e14f48668a43062627d42b8896d051e26940bb83088047004c37588db1e062664293899708e6250c265846902ba2a9c3c2882110c6207401a802312da01e42a7818f0f7e42ac8c78d0702e2181414189bd0dfa270c24b85af1989008e00986eb11b63c0c4cc8527132e132c234815d104222ec43190cb0362270c38a854d1b8a37ec1378585064626ac4d28563004603c46c4400b801e01bc375802700fe005c0058011093611a425189c911423c0c46c834101662064271874f037e14f4521824f062615c48de878881671bac78188d90682286c09785231192063c17d8b7905060a3c14d88cd110e239469c862d0e72025c13a841909664634832407f801e01bc37580271e0601fc37686e31392275434284cb02ba149c41088bb0166273c27181bf06ce422c4eb87af0cc63c52059c6ed0996057441088bb103a149c371868508e600dc78e89d7219601e44c080cf048242ac0a781d10506441a03fcf030dd6075c03f8067006a03bc059834102162064271874f0a7a093c1898d95019e2322085c6eb1e0602cc1a0803503ae132c0ae83bf103a208414782411176042c4b390cd1309042e2938341219606c4085866317561a9433e86810d0a1bf44f190b51439042e50490cd141502ce01a86b511b2288c23984cb02ba2b8c05940ef8dd63c0c03f803500ce075c26780ef0a46042c09788c9019e09042a7818f15f6217c2c3828f0ac6159c4438d13115504be3758a1b0a460d0401a81d7219606c4515866301f63e3c45d88c30f820d6c8b9820f0426008c44381e9050618bc6be410b8a460d04267803503ae05741df881d10422b8c141828f0536090445d87c3041e07a407d810b0ed6432c2d78079198a260a085c34114322824777819f012e18bc13d827f08321c246ad89e881f7198c89940ef899e00d403381d700263c0c37586b511b247647de815d018e033c40e8ae312921f0c86581b1033e27ec4f7854d06b603c469381170c1a007c4c38c151f860b2c1ea831508b501fe0eb89511142255490d84730d0a0d042938cf9103a208412088bb12722eac865866312ad01be013800f0032004c4c986dd11ea075c033803500de238c23c80550a8203bc233849b1d9a123c2fc84dd00fe27444e683410f12060c0c789b51d9e2512077c013003223d403788e300aa11e401a80671326075c1368a7f1aca27444e684c5068201fc0978789018e05cc0c18e47013303b44da407f8032004c4c9806f11c609b44e883410cb61a1423c8d65096e12d4259803503ae0a3c14d88fb12e2344c13a89b5141e46344e98f3303de039c1fd8c2a80df00d400c80131326075c23484cb02ba207457182410f86251476389d106820efc1078283051e07a447d80970cb6067c4e980f101f5009e0078019009a2a2436e80271006238a013c01900262a244c981d702ea274c1938111139a01340dd808b08d2131c290803d1a8a373c40e8ae3050609043e18e63168a251410784b500ee07a40f58a9f11f5003e01384a30936004400a800b08ce004c037807f013211e417f85f50862137c246851f001e265c4e0896512861ffc4cc819501de0d2c5bc82831a7227aa007c02708ce01fc04c84df08f201bc2fa848d0a3e10c417f800b001e23f44ba895f124e24a42ab868502921f1445f86a30e121c5453c400f89be128c24d8011002a002c00786ed0dc6273c4ea819501de0d0c5bc9062801f137c2fa849b0022002c00b833f001e042c50e8a230d0a054c10987890f8a061c45f89670d42432c3318a0a82a70a3c88d921c82170cfc251849b002a002c1b2819505060a3c6d88d390f422b842c38b990aca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c4a08c910b36427c317827f0dfa158c374895882570a94644805c81df11a451289470a7a019c02e881d104209043b088bb1316031c2ad81b319223b1437e87490e860c8c51087e70a4e058a010c0930dd6075c0a48469007a131c0108d45103a2a9c57182410f0a1f0c07785731272035c4a8819f18ce23cc4aa80f10a8629da077c0930dd6052401e84c71a8a2b8c3e18aa70f0a2084431846903ae207412080210a42251c4c5806701ae04ac36d8097033e1f4c07881fd005e12c425c80ef050602b46e781730646045a077c62f010609fc07786fd084a05cc6e189de829322844418067054a06642678144804300c42bc809303ae131c2908d45154e2b8c3c287c30292008419c8573042625441418299051a319c49f894112aa185c31785f30cb100860188d4515c61f0c23481d7103a0904010801b003e024c4a386db131604ac0cf80d70c5e1f4c2618153050647ec6e78323068228842a181fe82a7020c13f86f1084615da0a4c031098e351457187c3154e1e14410886308d2075c40e82410a42006c00e801f012612cc25a8149067215cc1078951127207bc63380d711e6255433785f30a860d8c7cd86b31d8a256437e81731b85052601884c71a8a2b8c3e1882110c614840eb89470db6067c3e9812b02920a0c8fd8173030644320a4c01304fe03bc20e842502e6044c17389df063a370c34986fd1f5504ae36d8e8d231103be13f8caf084a26a44ef81830b2a370c51086fd0cde17cc2a183630d65024e0eb80190f8e23d419c8035054a084c3e18ae3174a15cc4e6805d0d92238a011c00f00160064009808b009a008c4c984e70126042c3ff4093802600644c986eb11b600f4273804d0116131c6a28ae30f86265c04980c3234a0a0c16689f5233e26f2049c0130032264c37588db08d205cc0d781a312da26942a783ce8047003c026808b0016004c01180ef007a024c37584e71032042e0de86cb017a0b3403e80d70291024e0268019139a024c47140ef8046003c026808b001603bc37584e70256042c40c8a1b037a1b2c8d280bd059a221c030807d11ca07b42ad8ae91f5218343a18a2a8217002c007802301de04ac19c801309ce075c026846902160a0c16682130f861ef45718afd0482351424f84a118d21d843fd8983018e052675e855b163e3ea409fc0f10e920dea085c469009a022c05f80c3021601840b983ab019e09043b4881d0f523514097c49d1bdd04ae026809b00322894365867f0e92194c42b410b809a022c36580c3035e259a077c02303ae003c026808b001600643e389cd067213940de86cb017a0a0c03082130f861ef45718afd10ca238c2348d450482127c4a28c6900ee25c2011c1d7001e0134045809b001600644328023000e001401e88e31436220c2738339004e01fc06191a5017a0b343f6888711ca01f446c802503da0ea406b85430f822f3c621880901dd01fe19c809b003205cc0d781a3119222ac1d5854f1bde2ad4402843d15820fe438e813b11b1009e19c801911c6139c1418299051a030c472888702e606bc0d1862f0d4e232445586fd0756153c3d283e507d62dac514402390ca075c026808b0046139c0138883067201fc008849b0946129408582130f861ef43d58afd18d2239416680c5018623240b983ab1bdd042e2738283051a030c4438173035e1a9c46486fd075637bc56d8b9880ff219401388830672286c026802309ce075c045809b003201fc14182cd0582084c47287ed110e1ef43e08073029e23640f682411012031c2a18ae91192310c077c60d11560fe409d407f817e030c0308173035e23241d580cf0a9e35346f74027809a219401184e703ae022c23484c70a42351440e882115c6090443187c3004e0ce46e78283051a02fc06181af12a601f44c28c670c5e330c2f983fc804f139c026808b0db6262c0d780c3234a0a0c8c4402380321f1c471833903ae006423484c70a4235146e7881d05060a6412089710dde2512007c00b0026003c01380230faa2704376895f0326033419d80331b621e74410807f139e0bfc02e89c880ff004c005800f004e008c4e087d512be0cec3768033032603346d887a1117e1e7441086e3099e071c6a289d508622722011c01300461f6c4b28943132e0a940e4813505fe1ffa011c023122623f44ba8f5f0f862b8c5d28573124e0bfc470805d88d2132c0ae40238046075c8d8805d01de01e4008849b00fe0bfc512894f0326054c0a2407f9142220c0c982a5028901e603c82ff00fd03be06681d708d214a405b876100ce12846e3894712a2223c141828d1822038c4a088f31276025c31781fd04e10176066802303ae46c4292805d01ba126c25180ef0862042c0cb8db1060a1e8456e8ae10ae63f5c3918954821746c40eb8023019a01740778a21128e1b6c412836521d63a32077c8a111060a941b240dd8a4a03340eb8079086201bc4a3895112aa02ce0cb872315cd01be03381951919017623480b7098e1d846a28067095620844a381970609009e007800b0026022c2738fd1004e1f544e086e312be272423980cd067611a48df852919fa02dc0a78cf91302263c4108bb90c9e1e744e7817317d1009e0078fd10026139c045800b02d6009c3ed8965132e236c1a2847308d214a467e8cf912da2b8c3e18025063e27d44de862f0582) (ReplayFast.packedGroup 6 0x2c0098019012625dc0298993006e23d4045811b0f8e044c32d812b13a20cf42938153139a14f40de86cb017a316c16282b900fa274c47d80d70ab60fbc0f88b1f1ece037c37e8a7c82a7131c633412b8032196c239811b0f8e026401b88f50016024c4bb805306ee17ec2a187c91d6204844e686fd128a131c7f28d528227004c00c811b0f8e026401b88f50016024c4bb80531326131427289cd0cb611cc6338113170d046e00c8099006e23d40058093016e25da04cc00b0032024c4bb80530236026447184790bfa0ab204cc11b0016004c00c809312ee014c4c980990f8e04ac47a805d0996207455a865b027e273429e812f13a20cf46e2870b0e2e276485289f6827f132c00c8013132614846918c6705060a7c4e891f512e104ae00c80990f8e11a408d800b012625dc029808b0cb611cc09589cd0a7a06f436587c9017a316c16282b913a201f44e988fb0a4e1a1406b855b03e2121c58f8b231036037c65c412b8026006432d8993098e319c6a2811393a220841bb85fb0a863ac44318112813311a408d800b0032024c4bb805306e204fc47a806700ba207440d8821117604ac4e68a8d0cb623ec0a489d10d0a054c0b981830132309a0a9c4730a420c24835825904ba315a0a4c0190026264c1f48ec712e225140678fee827f022c5ec411b801600640498977023604de13488e282631c8c5a8855c8237131400580130032024c4bb8053132611ec6a2881d10422ad445d811b11ea13c409587c70cb611cc09789d10d0a33ac29380130a7a019c2628d45154e1e1440e8ab5104211a4259801913261bf438b89f70ab216740b981b3034e0c240528945136a10bc067813102b6057c41e412f80ce0064009899306ee29ac75e89f7128a0eb42a9818d1bdd04ae0098019012625dc29e8993001606fc1b380fd18b627dc4e889d30cc6149c1958b948237218c26280530032004c4c984e5139a02dc3e3865b18ce27441bb85fb0a863ac4089c1210dfa354c4a240b780a6095a04fc1bb03bd024e00c80131326002c066809311ea019c04f88e308f217f402b82ad098a137405b89cd0f8e149419d8d0b1ba20a4c4b891d311f502de009800b0032027c47180570bfa024c47a803300ce264c06684c509ba12cc4e68525032a0ad423789d1172e0d0c1a784f915761bf438a8709050627dc4ec8faf23d21a544b8842d0bd5027e0098019012623d401980671326033400584690a52132c02e802b104207643ce89711a0a1f1c1f4809f13a234744e6409f8032004c4c9803317c6274c1f482c300ea27444da817b1d5d024e00c801313260334005808b0ede013c4718469007614a40498113139a2f043e3833b016e2ad40a78971058a02fc2d880c300c225140b983ab025e027a089c03b08d200640098993019a131c6a2881d1042053c3ce886312e20c0c162894500ee02fa049c0130032002c3b788e30a5200ec234804f0116264c06684c509ca12c46a289cd103a20840a7879d10c625c45f1830313a6251451b8e8f01be046c3e34023887a302c405849f003712a41f6400f8936342a005c00b0032004c007801b0dba1f544e086eb139211a401186ed006e132c02e881d154e1e1404989cf09c6044c4c080cf1bb23fbc141898f0c2e427c6a886e30f5e275419e870b1b89044e007801b0126273c29e80190dba138c37589c900461bb402e88211176035c2ad81b30b363244762856f0dfa1d2419187af13aa149c57940938036003c00c86dd0dd6272401186ed00ba208443184cb006e019c234800b0faa06641848283053e0a4c4c789bf00e3004c00c86dd0c5e14844e086170dc6319c4ea85f31a9604dc32b40238026006c00780190dba1bac4e489c100161f5401289cf098e14840118007000a01c44c081910756153c09c87a90f5a20845709009170d01c6009801b0016003c00c86dd004a273c37589c9098e139c026808b13821f540d780c3234a193c14189bf131e0ea4371847318ce2e1c4ea88210a8642fc62e88090dea05641ed402589ce013404580130215008e009801900361b74273800f009a1bac4e489c100161f542638d45103a2084431802103b2263c16686e3018a319c4c089d5217e354a010cafd0026006436e86eb1392131c273804d011611a44e08241130206bc06191a5017a193c14189bf00c2263c1d48c69046a1814306822913ae271433a855f079a1b8c36f8c670e7a275200dc00f00160064009802300361f6c4c989430dd6019c01a82a511b611a41848173033206040c687ff134a25b427190ee8037008c007800b01261bac90d800b001e008c00d80210026024c37581d700e2228440c8883054a009419c821311921f0c0c680cf1ae501c6005800f0046006c010809303ae0064009846901de0ce4095894f12a211cc012893900e2033c1208d95103a0a0c14c8cf9044e149c4aa40258a7a035c75e855b0366046409f8c908037008404986eb03ae00c400d88a11032220c15284e30a7a0ce410987c30f8220242078d73019e23242ad81b30b3632442b785710dfa233467788aa8037006c00f80310042024c0eb846901de0ce4095894f09c614f44a88473004a33e429389550cde17cc3a48fe70d52044c1b18a910b4100964a8853d09c60ce40eb881d10362b8c1208ab10f8624e4109820f004a291c2ad81b30506)) (q (ReplayFast.packedGroup 6 0x427c0b58dc50dfa1c2c3f289f283eb00ac0058093019203bc09b81550bee071c0ef853d09c6017441088bb099605cc0c0818d18b611f429381eb0dfa2bc46e2866883d705cc2d085a30ae2156c34341df80ba2a9c3c2881d15fa206c01b84cb00ce10ac2fb8a1d144611cc342833d1b8a1bf47fe87e50c2a1fec24b81d9053e0ea411a82bb014e2804130826318ad071e4a88955129e1a1419e852709c614f40e386a31b8a22d424e849f118e077c4ab86150e8615643f541df875a43820e4d0cf0b41071e38587170d89055602985f706ee150c7588db914921d24505894f0ff60eb403384cb006e0f4c0ec860d15fd03be0648137001600ac0298469012617dc0aa806700ba00dc40e81c7039200a4613817306120a0c73581d101de09040d881bf12cd07260e3800b012600ac02981370192055401b85f7166208840e880ee838f002c049802b00a604dc0648155006e132c0a9832306e21b6c51080ef038e37120aac947129e0dc42718e0282a717dc1bb8f031d621d2451240c9826e002c015805308d2024c26380c902a60554033805d006e0664184829f052605ac391833d184505ae2fb89871b5a281a0aac4c712a2319c4aa41538a4204dc015800b012617dc33783770a8636e452483171b32316c14181730432348c239815512ad032629084c7026e024c0058153019200dc4a8816b08e63dc2064c1530a42131c2bc8137005611a400580930bee351440e882110c622ec0b58067031e0c241418d99034a28843e9832b01910696263805308d217dc6d483711cea00a40e885b5184e090424b81a503621bf44bf826f1291032606486fd21da3ff20c7c57902e6060c0c781df064607220efc0530bee309c01480ed166226a20e4c0530bee0dc44d4898b0192035c62186fd1ffa13dc30a8e51042e125a0b5c951128e255470286851e3a255a0a9c521098e04dc005802b00a6024c33783770a863c0c6dc8401062e1b6c4a389e111ee316c2398067006e0a240b98c328263159c0984137801600ac02980930bee022c54484e705a602fc06186cb1b3205cc0d7807d1b72350419187e503c22f9437e8bcb043e187431581e9019204dc50e8a2314021ff42398527210504de2638521026e2e1c23985170cd2280c4f183ef156504de4108c2310c60ff2064c6db144a3bbc510402b88d211ec0058013012617dc015813712ca265c01d852908e6121c410879d10c603244a184cb026a0a7c14989bd13ea1f9430b838d0dfa101419184e31e4e1ffa064c013026e259429484690076265c2398487103a2ad401580930016022c02784e705a602fc061806102e6054c3ff8897036e270c4b680c90475054e169801309ce265c23984c702aa270c30a8c6d16e6266437e9002826f00ac00580930bee04dc372815312ea23f402e84cb103a2bf40b5892709c6069c494833d1b8a1c2c38b8a78834f138c03385f70cde1d2429d8fe70fca1aa41b089610d2e0a7c634862b0c0a19520b5c4cb12ea11cc2908c670332348c0aa8929053e25ec4b0873d0fc9054e2348529019a0cec1de814f02a6069c49f894f02c61f943a1816a834f033402e8aa31a09058e49f894f0e921f920a9c33b098e065c5f48aa31a8904de015800b012617dc045804f09ce0b4c05f80c300c205cc09b897502c624a419e8153124e225c05c909f036e25ec49b897d12b60eb438b83f7019e154c3d2416392ea11cc0b984e718da25ec0aa8927026617ba0aac4c70a9a1c745c38aa9173104de045800b01260b4c00984e7009e030c0b980bf00c200ac21584690bee00ec29480cd067604dc1de8c8d1b62053c0e8879d1cd6087c41081fb19f20df42398a1d026625e2015c4690016004c04985f700561f6c4b2899705a23814091803b0a5211cc4e18999090e20844318155128640f43ff84e30e9e427c24b89eb0b6a1bfc735832304f10556009804f183a2f044d28fed0ffd00ae00580930bee0554372802b122625d447e82d11c0a048c02e897b1252208433185270d0a22ec34d8f1d0dfe249c4be815f89c6427a015c4690126002c066815f02c6069c36d89471442019c265834304f200ac0e3c6fd02c1069e066852908d2002c04985f705a238140b5806700ba132c015882103a207643ce8e6b17c60d643fc898d0e9e1f920b5c52908d225444ab895508e6198c1a186850865058e0af80cd0a5211a42638d45103a20840a7879d17c6058c4a38a21032a34da0b1c00b012617dc168816300ce065409b4163927e23cc1ac838c82bf0334234800b012617dc09186db128e019c0af8a25099600ac3a4816183b21f944f0415f819a14a4234800b012617dc2638d4510421e745f187d3032a05661b0900c82470b441b9874b02450556049800b0116013c27382d3018605cc0aa8159122625d44948bc10496381469c901b124e24f44bd897d098e0cac2a68b7882b3002c027809309ce022c16980bf00c2030c0b985f7019a04dc0ad8bc10db60564510415b819a288c50e815986862fba0aac00b009e024c273808b05a602fc03080c302e611a48f6815512261b6c3e9803b0a520334239832901ca33fc646415587d2403a09bc4c708d2002c01d80cd1a8a00ac41081d10f3a39ac1918be882571c446e1411b92262f8c3e9411392fa370c04cc97d0e0625ea049c00b0032024c4bb81370132) (ReplayFast.packedGroup 6 0x1a6422185c10b86236c066833f080e22ac292803903ae17142ea84e7011238ac3ce87c1041204bc441831f051a23945f68886825f004c05284e70016006434c84430b8a10c446d85d5184238e43178617110e2cd44724089814a139c04a85250016006434c84430b7e170c2e084310baa05cc0cb818b1106232461082d50ed638c431584bd194e28ac09e88cd1b121c0c1f2856511860394469406f814a11a48df84c70a42030407a8089019a01bc37686e300ce065443e8fbd104207643ce8305131e34142a5854d0c2e11143ea406f819a1484234800b03ae0cfc2f0806f12a103d6005895f0bc225d2060c00b002627042f0899681131484263846901ea022406087d50dc6032619d91d110f9030606680a509ce148426384690016075c19f85e11e76055c6468953136601cc0ce864f12f1022605284e70116148400585d518420b5471c80c10c5631b43028617036a022406487af131e275c1e0898081eb002c0b9819701821b6c2f087d48183033405284e701161484263846905aa38e463680c10c0a185c03080c9131e03d437140c9819a131c23481d706a621d42a68a18814b002c2ea8019019202944bb805304d2196c47185dd13a219bc1bb85431c963ac409f89cd01fa1f2475e87330f8e23d44a28697031a019c2658037025e22e46cc413f8032196c00580a512ee032413488e30bba27442348053098e14840ea88f5006e04fc43e87c7029220720eac0130032196c00580a512ee032413488e30bba27442ea83771d621bf42a18053132647ac0908971128a01f403980cf0a9e0ed40ea87c70322045e65f8d52814b006406480131326002c2ea80cd0cb617042e185c5022e238c23c80570ede1d4415a82ad11ea27344e884c5096a12dc0338033032a14941a18d371576101c3ce87970f420a0c4da8add17ae2b846d580a50b2a274c4ec80e507c60c3c12d88fa822f002c00980190cb617142e185c11326033406484690a52177401d89d1022e120c26284c70942132c4e688f51d6614ec02787c7067608146d88c8d0f2e07645eb8971058a306c8f689b51d26274a102c01902e606240be894508ee26d208bc0130032196c00585dd13a200ec29484691326033406485d5103a20840a7879d12e22f8c1f489d30f8e0d8468291eb11e9032600585d500321b740648977028e196c2f088e28193006400989930016175401c833f019a196c2e085c30bbe17844e888e3203a14fc23c846f04a623d42468b97139a019c26284b5003e14940ca8407157626d414182a5051e1f1c64b88fa80570ddc6cc802b0445024e169805306ee17fc2a18d2d1b3200ae18b80290a0a2fe2005c00b0026024c2fb802b0192236c082c47900ae137c15640c98056002c04985f7019204143758a1b038e045c40c84e30a7a180c09888d9067a1a142a482030e6e1d0c4668a2b075a198c34e8b47100e10f46ab82831b32230a101c0670bee1f9447281d9053e0ea460586050c1a1fac2ac8a2a82630ddc3a48eb0822f002c049802b019204140e3809b0dd6286c02985f7208a06640ff88d9067a1a1429187230aba04c445e88ab169603b42ca8cd7039e23344648a2b0e56035c0cd8c430c2a19d408b84f71d7e125a0ffc1c703321bac50d80530bee19bc1bb85431d6236e439884010d5e1bf447288cd110e19f40fbc3a903eb159421c41c78dd6014c2fb82011142022c27382d3017e030c3658d9900c205cc0d781a303ee230c464807d11560c941f883ab019e153c7bc87e48263133c2918130820b0324015800b012617dc0928a1b11c2033419d8105114246040c98d050f42301445f8807038e206427181df11b241d434291130d45077e271866f0e923f9c3f2913b06c2239444388c3075232f20e3c0cd2302228468287a115c2064c19d90450a4a374447287e50dfa0d3c0e788d90e7a28aa082c0c90056024c005812511c20cec06685f70116013c27382d3017e030c0308173020a206444b80b9183606dc84f8a2b110e22ac46488cd026f0eb41fa85530e0a1e92082c08b0016013c04982d309ce030c0b980c900560494470833b019a286c215852501de236434287230aba0e1c45e849d19262d2c81f810481df049447085250116013c16984e7018605cc05f80610676033463691ed1456230c1d6854d0e3a039483f810511921e840ce8ae11fc622aa064c02b0016024c2fb80c900a61bac4418da906e20b445448e051cea3c0c7d781f9071a228451581d10b6a23644618a1b110e23940338663092e1a1419583b70512183437e823f17a61a72064c02b0016024c2fb812511c2220c50d80cd05a238140918a2b11b241d433183430d0a1a8445e8c9316960174019903d1a6e2f8c40c817b118601d4455405d840222840278c1d178222ac51781f68057024c005801308d200ac02981370192250c033805d099600dc553878501de1f6c0e383091bb206640c0896d0ffe3ae44d241c7802617dc14f8293137a36b44fa40ef8026032409b8943006e019c005802b00a611a40498da906e22a34014838d13ea309c4de817305120c22064c137001600ac0298469012617dc06480ef02aa071c02e8037103a077c0fa8323067a0e3475e8987073625220fac09300160324077802b026e05542fb81c703be138c01b84cb00ce014c23481f506120a0c14f829303ca))) (q (q (ReplayFast.packedGroup 6 0x1fe03c86e5004e0034052807f011223f449384e3034e1d2429d87cf0fca07ac5d2904712c1022603f80790dca009c2348019001600341008699001e029429480cd067602246d8879d0f3220840a7887d0996058a044c0a502e6064c0c4894f12721d2429d866c80ff01e4372802708d20064005800d04021a6400780a50baa048c4898947144a14a4066806709961d240b08fbc80f3009c0058019001a080434c800f0b8a170405285d50246004c337804f09ce0b4c8f680210d2e01bc49387f90ffa2894294803b07e61ffc039c0e506521e7c5f1406f8e9214ec354402788d20064005800d04021a6400780a50baa048c00984c70a4201bc4b287db007621f4410879d10c6009c4a18d23053e26f43f2838d0dfa0c8c793402780260034052800b0baa048c3ed81970032080434c800f0b86170402784e705a647b463680211356270c01389ea80df148426384690032002c00682010d32003c05285d5024601bc372887d10421e74431919500e601c447e8d23053e25843f287310e7a044a039c6e508d20064005800d04021a6400780a50baa048c4898947023603340ac406f8a42131c234800b003200341008699001e16fc2e185c1014a1754091808b009e139c1698c6d23da030c0b9802100de01c449e897b013225f41d68565185d01c601d80c880df244c3e987e713be009e072830a804318ac3988082801f20fc70f400d814a002c00686eb001e00844ea80791391008600780a5001a1bac005806f01422362007c0a5001a1bac00585d50a86003c01089cf1392138c07e8749004a1f54376803703d619bc75886a906c61a5c315856f213e19545b882830c0a152c1794021801e00342a180a50dd6002c2ea866f1e0601cc01084e30e923a8c01286a906c61a5c315856f213e19545b885a10506181430b854b02e6009c50d88a1110623942e2921b00ce2ba2013c00b007a178417989508043002c40c85e11439003e052800d0dd63c0c039802713921b8c3ea8469098e148400786ed006e0664691887d05060a7c1498821131e26fc4318070801f02940068f0300e6009c3ea86e30dd627242a184e7001e022485f8021000e01fc4c0854f0756045a03fc0a5001a01cc01386e31e061f5427390bf0a860224026808b001617142e080d7035e04846218c5d01860464191899f0dea0a0c06f8c4a80430294273800d009a1bac4e48521098e11a443e881d1042008443181d91aa6263c7e48980804f029478186eb004e01fc50d88a1110615cc55c8f5e80ff009c0eb80a51e06002c234803d098e14842f088430db625441dd8573054a066403388630f061e1457d83ff15fa090455380c712a6120c2888d670a9612a42a690af18d228642d98ec312f101ce0528013001a1bac06088da804f0294273804d0116026c78185430dd6002c2ea801901ba286c44185c10b8a0ce40398027040e01fc62e80c3017a469446182cd10a6221c472807d188604641f783a91156037c6b0818515261c7409d4027814a1bac02680dd00e63c0c4418a1b03ae022c09788c9019e153c0c883ab004e04e46328cde825f075c05284e7009a150c37580d7035e310c62e91a50c9e22ac461888715922392039c0a509ce022c0308073234e02fa06ec1d7009a0294781800b08d200f42f086db01ba04bc4a980cf0a9e06441d58e5c825f075c05284e7009a150c06b81af188631748d2864f136619a48d48a0281bb0294273808b00c201cc05f82cd12f1022600680a515121f5402681850322227a007c0a509ce0034026808b00c201cc05f82cd131d0036052800b001e04bc00682ff139e28742ef8a22801b04bc00980a509be11e400585d508de123428f902d00623f44007800d1382257c37689d5019a019c0ca84cf068636c455d87a105062b8481e859513ae38843d7400d801e002c044800d12ea177c49440898016004c4cb85df133100362bc812f014a137c23c800b0baa11bc24684fb09ea40b40188fd10112003c0eb8557019a04fc008800d01b904fe05284df08f2002c2ea846f091a147c81680311fa204fc2ef8955032a133c8908aba827f21044a8877b032a133c6d88abb02ae1e74147813d95ba41a2097c089001e002c46c89c90143177c50d4089801e002c03789d500f31774371406f8bd2178435a400f814a002c00c80130d3210c403780890886236c4e488e11032075c19f8039019a1d2429d80a11142019c097888300f20a94007412f8026029427188db019a00e419f81d700161714189824f119208240c380f59ae61f0a050c013014a138c21888db03ae002c00c8699088617140a0813311062394039829915d212943b2408980de029400585d508d246fc06080f50a52033404480a10dda273c371806709961d247de887d03b220844c7879d0c2e341424b82cb0fa90286066852908d2029400581d7067e17844a88a1d00ce327427187490a76323436d8313030e254a044c0c1019a14a423480a509ce02244e786e302821d2409987d50d4e263c4df81d900e60a1c8d1875f093e1f2c6344089814a139c066852908d2002c0eb833f0bc228740a087490a7604cc36d897900e63e0464681c312a501be00980a50862002c2ea806f11b62724470833f00721494066808911424114033819515760a0c152829b11060284472408980260294218800b0032) (ReplayFast.packedGroup 6 0x29400585d5179216d4202800d03f2004c00585d5014a041400c805d1106003c46c8723004e236c0e381990a46286c2e185c100a612c425b810f005e22ac06f905e80d31c8c0cc852305262a541f781430a2a2d3202ec00d004e014c009801900161754052810511b6003c46c8da906e22a247028e75005207e41c68c27114228ac0e8888711ca05cc0df8067076e0a24306823f10321f3c2918b4b02e1009e009801900161754052800d020a236c47080cd00ba4604450806700d2220c6828799004e0a0c1638d0b11ca126c0a740278026006400585d5014a0034082805d1142238446d80cd230201a44418d050f4222fc013881909c6286c2e0800f11b20d0c295909f119a02a43318a2b0c2a1d0c24b40698026006400585d5014a0034082805d1142019c013881909c6236c50d88e1001e23641a1852b05a2381451e874f1a7228ac44387e51b3a233433186ff11ca18142d281d9076e0a245e9823e80bb029400585d5001a041400c80271032138c50d85bf0b861704470800f11b214ac045804f05a62efc60d88970172427c44188ab1456221c46680e307ea15ac38b88d2804f002c00985d5014a0034082801911b6286c2e185c111c2033400788d90686101c455802700ba220c391806923022284822886900ce342c2b2828305262334443862b07c501a604a8013009e139c16980c3017e0674044405d8016004c2ea80a5001a041400c88db1436170447080cd001e23641a1852b1c0a28ac38a86630b4a1a7c45e8c9300b9009e00585d5014a00340828019032e065444188a1009e307200cc00d014a002c234802700a601e403480a10102177450e84e30a7a030404c807f0032019c2658037067a0794056878315ba202406482c700f625e40ec814f0482031c4a9855b1db5032605080a5001a009c03c8069001602042ee8a1d018201fc03380370996138c0298099003207940568add10120cf42ea8d99213e19a44f1870b1f750206050807900d20034013805308d2003c05286b51446138c04c8019018201fc03384cb006e032414182c70576461c0568987140e142428787810f06076458c824108fa02041fa816481930294006802700f201a40078a23018201fc01b805309c6026400c80a1001617546cc909f13de279419283f30192261c1d4829f163a08da064c079014a0034013805300d2003c51184e30132006419280c100fe002c35a85c50b82028423482330fca05ac37e8293152a143c8c340c180a606f401540a180f201a4006802700a602940058173005601fc05085dd143a138c04c8019030206342c840a1814a0034013805302e600ac03f807900d2003c51184e30132188c00c409986e2380a03cc00f0016004c03c4069813201fc01b806700d2131c006802700a6029400585d5014217740608019067a1c8c0648bc914061e1c33481fb21a9032603381d103c225e41d4829f0045030604c807f00d200340138053014a36a41b88e0503f20e34501897905120862050c09900fe00dc0348521098e0034013805308d2003c05286b523f621f4141881d1042218c0d28019053e0a4c0b5409980d21484263800d004e014c052800b0baa022c54484e705a600ac00c8d99017e06bc0d1807d0fca2f9437e861d0c5602642ee86691366278c34483f115650266007800b0d6a27bc4db89e50b86039c8144069801a009c029800f014a05cc015807f0332063a015c08b09ce3492013c00f0016004c03c8069007614a40158469001e003405280cd004e01fc03384cb013200640c98d0b1a0a056c3ce84e3104221f40f24099804e01fc265806700d2033401d8529005611a4007800d014a002c2ea82d10132056c271874f0fca36742da8e6b064636c4646879d03b2208443e8978813301a401580a5001605cc0bd81870142177450e89b30132254a050c00f014a288c4db89490133138c6c3402780d200ac007800d014a002c2ea80130116013c27382d3018602fc0b9802702b606dc044c07d03c20e3410f81fb06f900ae007800b002601a40158079932e17744cc402b898e11a4007800d014a01e403f8195011200ac702801881130654066803b0a42003c00580890bba34dc50c90550f41022601d8521098e11a435a89fb10fa1534410830480ff003c00589510bba255203cc4c708d2003c00680a50116013c27382d3018602fc0b9802700560062034c00f001624a42ee897480571484066803b00e20cec27586b50f3a1c8c410806910d1009e0da807d0fca115c1c64019801e002c7168a20801f0034052800b0baa004c0928123004e236c441800f026207fc40c400f8026029400681250016175409180271106236c00c82010d32003c2e285c10cde09f419d802b1032138c3a4853b1d4644ec1868361110e077c46183ef100e03945fe402b8026029400681250016175409180271106236c100827d0676033434c80190be222043bc800f0b8617040778197080e460445090451b62019c685879d052604f2013c00b003200341008699001e170405285d50246004c337802700a60ddc2a18db9012604c4758840100560c5c37e87310506316c0b9807902a605543ff407988d2004c29091871286251c49f894103ee2562013c019001600341008699001e02942ea812300260494013807900fe1ffc3ed89430e9204d43f2829f1379)) (q (ReplayFast.packedGroup 6 0x2fc0d788e900c225bc29680cf1f790206263800b00be23ac012804f08d201742ec8725022a26440f082c5044a23a45bf852d03b621f41af882111de22ec51c407b80161b0203cc191075632fc66b405f8076017419d80cd01ee0094027800b01161b04044881309ca01e447383a700be23a40ec85fb132202e416285b113fe030c60d91ed12de0a540b989af11de0eac1fa80e1020101e600584e5004a013c045805d0bee0b4c01588970172427c05f8c1b02e606dc4fc89ff13ce01844d7813712dd017e005805d0d82022440984e500760cec06680f7004a013c0458469074e23a42fd80b913fe0a544678991058a16c48f680c3183625bc4778173135e09040708d96804b009402e800b0102017c03c86c111ba23ac4768f5f08f201543e18a7f174a15cc409407980ba075c00580cd00721b044768f5f054a064c07a405f804a002c02f88dd10ca23aa02fc09b004a0204005803900f223747e888e6804b0174040833903ae002c416882f1b5e21443bd86c1004a23b403384cb054a05140588173032606640c0818d0a3e01ec40989af12de239c2718476804b002c360882d10a202046d7805d067200f40eb84690856022c02f88eb009a01ec47384e7004a204c26380a515fa09044b781af0c9e469406180bd132227fc141806107522bd46e78c69045214b4302860d142223a44fc83cd0cde1cf4220407b807a11a400584c9054e2f4413283a30b9222748aa87210e4a14da02fc00b1b5e017419c803d03ae11a4066807b11ce139c044881301321ef402f831f0a66264409988e88133002c273808b03ae0904708896f17722642044c469032e131c297807080f700f423484c9054e2f446ca83a30b9212b43b1405d80ba002c03d808901322374134876f11d600cc4764099811200c40058037007623ac12b88ec8113002c040803d007200d446e88eb10ca23b2040c00b0f4d0176034805d00f6002c36080990f4e38142fb808913f2048c23488e90bba198c04088ed00ce132c05488eb068614cc8bf80a11042076445d899122d21a92054c00b1c0a27e416880890bee014c1b88e751b520e3454685b5005226444ff8497184e0a243a7817305b2204a050c0cd0a663ef2040c00b10662f0404082391025026600586c1013223743758fd10bea137c218846f05fe23ac47688e90aae3b2c40985df0a3e321490b828f21d627fa04cc1d700161b042348daf013223b426580a111d63c0c4748341014a09044b781b1219627e433180a90a3e14b440984e30e9e3022054c87d10422b8c7c840a59b5e1ef440e820f0ba21622050c00b013223b426580671b5e11a40eb86c1019a0cfc8d18d950a5e0a3c40990cd13fd02660058daf08d2075c36084e702822a2440988eb098e14bc066833f10fa3ef441084988113002c2fb810511b9017e2f087bd103a47f202ec00b0026267403d807f00ba002c02f88dd0bfa09a43a882b500ae1dbc475881311d223b406684cf0a6206541a1806715763edc14b899123a627fa02fc00b0d8201ec03f805d040211a426485d9010223b4033808911d6014c1b88a8d13fe0a5c310805f11d2026440983671d7a27e4787896e8133132438f852d1c122cfa02fc07b0016017c0ec81508113002c03d807f00ba132436085d9010223b410080cd0112204c75988e90686184429988210f3a22ec7578107147e05ec06f89e71bd626ba044c00b0d82176426484690a5e0654096848b02a2208469a88e88103002c027824b17820b3c47788130102027c475408188d2002c06683290a5e122c40e8821029e1e74411899080ff002c473407b80161f6202ec05d00f21344033800b0d8220bc3d388dd0ef6176c0eb82a908f201ec475826d00aa23a453f83411026084c3c4871f0f86060c63b8ba5010a029a03dc2a903ae002c36085db09a2019c19f80db0f1212940ca81871cfe204c4b786fd0a721374189407980161b043d388ed11ba14d40eb808b10ca407402884e1102623ac2ab88e9099a1c7c2988b8f05b62f7c757405d80ba019c264846900161b043d385d903ae0aa406d88eb00be23a41a08b7f0746204c44e836717ba27e202fc00b00ce03f4763881312de017c75d405d801601ec47484c90d821e9c476805d11d604440ba881311de1c7c2968dd280bb075c005882f0f261b042f184c908d2033429980790916204c02e881c80f711a400586c10f4e23b42ec81d700f623ac0ba8ec711de25bc79982410f7901ee0eb800b105e1e4c36085d9099211a4066807910260704879805d0a76165c4f3889b13f2187c1cf4079867e03342ec800b0a5e35dc4108ae30f3a1f0c5f48107033e03aa034c00b0026267202ec00b09ca022c009899d1c2209044c886bf12dd009e2a18a488047180429c865d097a29b427e85988033156c0d98c90801f1d0c2ac8fa8801b0d8c1a8400b814a002c2ea8013001a003c00c810511b2236c0138053143616fc02e8883038e0cf403380231032138c29e840f0a92080c39b8743119a28ac33183ad00d2230c6cc81fb06be0a0c163822111ca07448cb4069867a30bc6ab85091db2201a011c00d014a006401380130016175408288db00ba220c0e380670136003c46c833d143617142e08053208a06643918079110e0a4c03488c31b3207ec1af82c7044223940e883a9004501e6006802700a6) (ReplayFast.packedGroup 6 0x13c0458001019e289c5e084e50fba030c3909001036e2532096c01d00021d4c027811901160a0c2fd82b523da237c4e585d908e614a43478be30f3a324c410811b0912289c2628639017221ac0f889fc824700047e34111868614ac3448cb117c503ce19e87dc803b00047e3801d01e604440008771108609b423c8a1f1aca0d0426284dd043a289a088c001055221944a540f38232176c00e800111be3f1c23980f30222287c3428341019e149c51386c701d622ec33180c5141a0d9c3ee411181e600047e384730bb60074088894b09ae048c19c87dd01fa3b1c513894d00c60232091c0010222252c26b80f31f8e11cc415877f0bb600740eb82130f862b8c5d2815d02362bdc0088a270a1a0bec05380fd1ce602140c087dc82230074000811106720c9c3ee81751395044600e804d0a8603cc0008fc708e6176c0eb82130f861f0457188090236289c08881bd0fba01fc62e8a0d13961c6c1d681ef086a1dd41f983f1142e276c4d685750841046e2698b8681e700047e384730bb600740eb828305520a44153894b13fa1f74045817523b6398c4e58a27098a3ccc5728b86811b1484864401d8002248c00e808d029a155c0eb80cd01e6046208bc2f905ee0e8417040f388f600043b88fc7102211ac50f86850a5603cc4a582a91f66489c4a6871f0e421c1c51387dd13b614e426e81b918a903ce295868508f2000402884e101162d7c29c8a270e3e2e3c9138bdf1b61007604681d700021dc47e388430bb6248c50f88df003a41d426b8473055246e457287b4803b00043b888430bb63f1c046855703ae0bac4918a1f11be252c06690750d0a033c2398c111ce6289c4e589fd09ca007436392270f3a1c843838db10fba425c4ed401d83fa1394045800105060a7415389730fba2ea40e084112116007413b8693045634f2046c08d00021dc442185db01e60aa449180f300023f1c0eb80cd067e084c3e18c931b62094c08b40f38a7e17e4000894b08f228ca046c1d705d6000449188df019a0cfc2f387711f8e210c2948c11139602344a582a909ae11d2046c4730a52179c00080f304261b1c3e1879d15c6041c57b80df01c6146c26989ad1ce6289c04689fc81e7022c000828305220a7415389fd12e61f740fe841106ba356413b8631096a08ac4ed82e70d160c6406f801d194e03cc5d48173135a289c2b38c24823300043414117832a289a08ac5251e4d044e2ec8e96821f1a245c041058bbe3062080c525208103d62698f9c81df175c78640eb807a35c2011c4e90045037601f840a81b7135413740cf8e3e21c2064c7071e1503162eb8f5c818307b485040b185363f32054c5ff026102962fd81228143015c1564099865e3a4a044c5e1150d02062ed912a80b70cd47c640198a7a0062016c05b005901fe29d859680f7000450f407989de04ca034c4171945019e277889680c3139c353405f8bee394a02ec5f310e500ae29d8310804b135c6a1400b95423412004c0011245001e4318ec0800b14a47a5400180d2002c0128001000a09a446e4005800a019c00080250402017400588dd11d611e42fe846f00ae0e14066833b032600cc24984d10556147c55d40058016000401288dd0ede23b2000c025000e014c002805d001623b403384cb006e002403f85f700be23a40008813005601840568add101201e40e881d9179226444ff82c70fca366437e88ef07de0cf421d4079804a001c005800511da0004409802b00ce00dc2658053001201fc03080ad15ba20243c1853d00be23a4234805d15f60904063896f164206cc00c89af18b61bf462388ee80c3002c2fb805d053e0a4c4c88dad13fd00ae02e800b03020634015400180160094003800511da017c4748dc9001201fc2fb8037099620dc360846900ba0664391852d10fa47ec41082831176366400088ee80bf002c004807f0bee00dc02e81311b72150c5248813132227e40cc829f05b1002601b84cb00ce002c360846900ba0aac140881300121c845e680ad1bb20604015c96f1d7226ba004c00b00ba0aac3608281102620b4428805301ee23a429b837723f63af40c6896e800f0014234802500ba002c36088ed11d6022426580cd0326204c00381d91322002403f87e50e9223a46e48e288013002c02e86c10112204c00288ed032600dc265806708d217641558dcd1a7e23a43c187850f1637043378ab5154e229438d848513f217245e1864712de12a461440078016017447586c10112204c00288ed0326033401b84cb00ce11a4012800701422bec03f88e9053e1d243f28990800f1324002846900ba002c47588ed019a00ec0c9806705562bea002c02500ba002c027805f000a074400481d900f623ac003899110260b14263822511d20cf46e487230a5a020456188e719ae139c062896e800b017c012804f00ba002c03d88eb000e204c0028325067a23bc47491ed01260b14473820b1321001e005805f11d60094027805d0f92030436588e911ce0b146e48721099204544c840058016017c03d88eb004a013c02e84c700c2001c002808111ce00ac04981af11d225bc391852d0a9e01e2040c4c70016017c4758025009e022c234805d0bb21c9408a899103c20b1411288e90a5a38dc66b8f5b12dd0186263800b00be01ec4758025009e022c234808111ce139c169802b0126)))) (q (q (q (ReplayFast.packedGroup 6 0x48c00080531cea36a41688e0506e207442da81e103f600a40fc8497045a0b9461386fd0e72111c22886bd072200e4486890f1202240c48285230cc60edc66740398246000403d879111bd005e0008a26800b04c40048005002e033400085f3072e048c337801d0eda046446f87dd107214a401d8039144e1d242718fe700de19f4038875303ae178407c821301a21f0c3ce8ae31a0a136c57b4071800217cc1cb88df0076048c294811922760d844fe89cb03e20fbc0394039800217cc1cb88df0076048c29487dd02321a343ce882100721d4c0688af7098a03e201cc0010be60e5c46f868d180a201c0cb81230a520464066866f007202849168dd100e225cc233861709d900e600084e7009e0b4c8f68c6d0042272c50689db07e62d0200bc74b014a033400085f3072e048c33781190ea600e446f852908e6178460889cb06ba1aac7f3867d144e101c4d68413002e02840ca922d1b622a8c57b401785aa4562008c4e705aa34e2005c5f500a221ec27b8a32800b0024000876d11163f1c03d80cd0262046400280170ea6075c01c80b3144e0bfc46f801112e60444050800b1ebd04460008a2702321db441c801d01360b3426d815f1b8a1c2c4ed40b38a5602ca00bc0011f8e0464342852b019a17dc09288df0bba00ec00b8a2709c6019c0508d050f4222fc351870b0e2e276c8308a0c80cf000451381190eda20e400e809b00ce1e3200bc55d175e1a32002c0011f8e01ec08c86850eda235c2958131003a04b4002875303ae00e42ef8017144e433417f89fd11be07b4239820f0f761f1462b88bf0c4a1a8c35086630e4d005e00081191f8e04c403d80050ea614ac2ef8c11139600e40eb80cd002e02840ca8db10f3a3e545c787c10cc2198c38491730f1e083c50689db13fa25cc0f4861907ae18ac20a8d690795005e175800102323f1c098807b000a1d4c29585df1822272c01c81d70d0a033404584e71fa20b5469c88df0d26276c23987090aca101c80a8b8f135a037c7078c1d0352104c4a6801f0642059c09382e6800b00047e381190d0a1dc43f0852b019a38140928a0d11be198c2ee803b0d42044445e88b5000a2c5400b81168263000400e89c682370ea41438c0a81730fcc559403780a60b447d74011867e17a4066801d00020ea414c80370f6a198c3e187bd0c1e004201ac0650069027e29580e50d12234201bc52b195a146c3cd403583b20ea414f823e803b046400e8033019e007401980b900f617ec1008001203a3f1c46f803b08e61764491809f0f920ddc5138eb123ee046c26986fd026227f2019c03300021d4c01a894a806700044a58033006e248c13488de8173007405c80cf80021d4c01c803d1246219446f40b980021dbc100808b003a00c47e388df0076149c491809f016e04b419e8721018a02e45a3853d037a139440380ce82631884638412f83f2025c09841078ade1cb42cf40af8e6a003203ac67523d1007603a801d00021d4a050c001129501d60008fc7015e01d400080a100a60464096810700f619bc1bb85fb0a863ac435786fd025e237c2ec8133144e3af439987c9129a276c4a5818d00c6187c26b821a8267176423986fd0bf60ddc03a800109a614845c38cf11042187c310880913b627f4348872903f23ec44e58a0d12960c940cc8aca825f041c15a807a820f0004057812d0232028402980750e420cf413480b90a7a237c2938dc5018a131426b8b471296201c0de808b019f316c06189cb058a0ae44b989fd07520f6a05cc1190002237c0678a26814302bc000811900120334083812d11be11cc2ec85290142252c68284d71e9102860508009020e02bc096833b0002046446f80f5144e17643b8886d0bf601d4027808b09ca02e44fe8621025e04cc4b981e1058a47b4061821f1836272c0b981e9135a1a3c32441338d3201d400081d9075204cc3048a0d0cca320c03f41338676033432288a3113600460028afd002231a2097c0010dfa1c6c3878a0d1fb2276a096c0010fb9041e15a80a1823202bc000807b00120d0c05081070fba09546e688de820f175c342852b01420d0c06680af00ea00043ee88df0e420314239812f117622f45a382c505721f34002880712e627f40088017075208d4310843504be21da057c0011f8e01d400080af00a60dc454680d513fa287c134811911be18842eb84730a4e02dc4a584d719e21c7c3898a2706ce283206ac37100a619bc2fd85431e0902be03a80011246046405088df08e6176429480d500f60fa47598973144e134c08d88210f3a2f8c4e5824b015e252a06ac5290bb211cc066807500020d0c0678a271782252c26b80d5148235ec4a6882113b6156c0dc879d210e34dc08384b702f6037c0e289ac8143046400085fd056a11e43a8807b0142289c2eb84c509c2091c4a54075803a048c03a809f80021d4c04f894b052e0a8c15589fd12e61f740f08272813f000413488df00a604640918283025a01ec04f87dd052a0cf44fe80cf174e289a04fc053013d04b600083770bf647dc8f589fd051625ca03ac12d0506007400081190ea6248c4a5829705460aac4fe89730fba07e404b83e900f614ac1a1813113b628fc45e8c931a6e2f8c0ca817b1396289c03a89ac826318c4848412d8506007400081190ea6248c096807b068604bc3b788de825f) (ReplayFast.packedGroup 6 0x2a62096c1a30101003e339800e8003000449a412780022492091c0011235048600089148237000448f41198002247208bc001122d04460008932821f00042db410b800223c207fc001112103e6000892e81e7000449540eb80022482069c0011261034600087d6819f000406940cd80021d7205dc0010ead02ce00087548007000400140b180021d62050c00108d9012e000804a808f0004023408780020772040c0011231016e2a1805a80ef000448a85210e4a134c4108b890142004c0b981990322061404088f1122e2464326804d010e0a0c15080bb00ee2472050c0011712208448a85210eaa1ddc39284d300e6004c040864d054e0aac0234081800212944968473090101ee00087250fe2218c45d8d53122e01ec37b891880f7000406b85210e4a03b404a819b00f63b040cc88f1009a310c6138543064624c4062803480f700040cd80ed01ae158c28985150aca05a40b78935024e0f9421389250b6e2bc4498854306de3b14490832305b901ce000872509a600d42ec805d0a4211cc2448821154e218c3c2889d1b863b0449a85630ace246400990fd10b6247c4788429089900161b9800480e314845718b4b1fe9019e00085430a9615342a789330e7e245a032c3f319c5018e3858af280bb00045284051a11a15b40bd8c8e80930d042f282a90a4e010c6e78c731cda074c309402d80020c8c00d89310cde3f9a00dc00106460cf41988349124216dc1e3891480170004270847900a22cac2fe891b0036002c23f892a8037000401683470fad002e0008479001624bc38f8013099a1d6c41b852309c2014459585fd1236175404d847b0eaa1ddc02e87d7054e00d46068685018a01241e288bd032e006a02ec001125a000423c800b125e1c7c00984cd0eb620dc29184e100a22cac2fe891b0baa022c34286a316be22ec45e854117122d2c48a8081209a247c48b82bd242900b6000834b06822454016892080b70ddc090403d8a560d24062403b80020424081833b01a500e65718b4b1de6120201bc4e316d100d6000892c8067132c43c852114b100be0588c810f1d005e2a38e4a802b0d6c7d1401380023a0a007c3570d55002633985f30a863d92002c2cf009e088a000c0050002004c4ca400582620014191800f0be619bc00485431e063ac435787310d2e005400280010ea60ce43ee40158012003c33785f3000a0c8c2a186af0cfa3ac439886fd00ba3c0c7f38017024636e40298c5b080200ba004c00f002a0294002800100120cfc3a94015800a0004004833b0fb9003e0078015006600dc002800101e601ea019c005000201ec1a08752802b0014000807b0656272a007c00500f60d0c0044005800a003c00a8543026217cc175866f1e06005c3a484e301520074751806f003202841b186970c56195430286170232000401987dd0ea625344e5897300c607bc5744015801e00142a181310be61a641368f03006a046409180010fba237c3a985210bc2005405082a5245a066407f40158bc2075c01e81230a4211cc000877110da1f74002808b09ce03e410980d10f861fa44048ae3090e005401c803b087a0be438e86648077013400083a9075625cc7e4894c807301340008173030a064406180bd135a25344298c42806b048c0988005001e3c0c33785430be6014c1bb80271b72392c7588317080219f437e873118ba00be0b9811900021f74506897313fa276c1d681f4801f04c401c800f02310076271804d0116042a007c0050076048c000807b144e1f7434284e305fe14f446f84730a4e17740178753001e028415286c701d622ec33186a3141a1bf438585591fa6276a007c0010eda20e45138005003a026c007878c805f000451382ff11be1774091852708e6138c342800500a617dc03380a1005e016c4ed870b0d4622ec5a387cd100e00d432a84050cb21d0c4fe8283141a0fdc5a140358002181430b803512e5016e2fb8005000214f4271815f0ade1cdc56f82c70576168432a8a0d12e627f40b986050e2e0764032811a805f001400084bb0c56130431789db13fa1c2c84181e903e200bc07889ca8077048c000803b121a242c27182ff0a7a06fc3a783671212422c0e4890f0a4e244414182d10cc61a0407588fe8077048c000807b144e1a1427182ff0a7a06fc3a7836711be0724506852705060b4433180eb0ea500e60918131000200ec02d85f70bea00e402d85f70baa0464273808b000a0134091800100f6033c3a987dd0a461c8c34281d719f6205c45d8b4713fa1f0440382c1234a18bc1078173035e07a44a6827f0756484202dc123000a00040a3805b00e2139c01cc0a10072243448488ff149a241a038c05b023200140a38123000201ec46f87530fba148c34284730bba03e421b8cfa80b700140a3805b023200e6000807b00721c8c3ee405b800a014c0a3808b09ce0b4c05f8d99018606bc0d1807d17ca18ac08c8123000201ec46f87dd139625344d689db08e60eac2b4810e807704c40028a89014200ec2ea85f70bea046401980051512048c000807b245a00e446f87530a461c240eb8af713b62b8c31587c300b602241078213139627f40f48283082a346201dc0051512028401d8119006600140a38a890246000403d922d0072237c3a985230dfa177457b919915c625cc3e18bda807700140a38a8905d6)) (q (ReplayFast.packedGroup 6 0x182c08885fd08de01d408c4007800e1bf439187250e221c74069805d01f200040888521001e048400480270cd6150c0758123001a0ce402182a5021e00d42f08af703de41c2003c05d001e001c007803508e604840098521033200cc06985dd22221224098812310420c8c19e886301d63cdc6a980d9164a04441ef8116806714840cc866f006a003c09080730a8603e42f9803315ee21f409184a3094e0ddc5f382e3062d00ce0cc807301f214844108aa710c61e1401981350246009c08840078a42066409080350062010c0098123000e15942b380010072034c2a183770bf619bc35987310e5203e408885d921b100e601a84730242177402f810f0072051202fc52106622bc461188bd09022d2c81c40398c5617dc04a835f03f6058c11084b103c62b7c0758111067a03ea003c0430246066409080130062148401a858d007221840038b4701f217dc02f80d30d0a2bc45bb810f06460cf40fd8dbf01d5017e2a183770cde019c07883168073010c09181990242004c018803508e614842ee85c101a6211406f8066801f0664020800f01a6055c01a400f80820664290805f0dfa1c94388871d01f2000408885f30cd600e401a8473001e043c072868f0212390c3ce87970fe6208446884890ac6171418783e507ce0fbc093811b0c5a34c2007c6150cd617cc8258691001e0d8435484f509ee3b7c72884970486079a02fc035008206642908473022a2bdc244887d024617542df85d90b8a170423380f900be3d443f980a3021e039404c80b9152a000408d862d057605b2051c52108e6010408a84890bb203e457b812310fa19bc0cc8361209600046e1886300060e3456e88150232411c050405f8cde0c8c197833b021e03ac7cd805f1b02000408881190aca40a41d8843901c6046c317809701450456337819910422a9c3ce8863113a04ac08a800106460d14197833b0246043c07585fb1f361a4407c8b1305563a1427b916082af11cc39183490bba04c2033c1990a8617ec1bb83c917f23ac407580c70a06035c37e8067022e163403583ab197d01de29084730bba1a14244855d008f0d1c02340078e4a01dc003414d809a03dc02e80c309ce004c0a2c0f900f701dc03d40e1808a14a40a68ae50189007601a805d08e6000c40a80b10bc208040f6801d14ae03843e1847115c6042c0628529024201340a240c599f20284243401d806a07b402e84730bc208040188043008a042c0908145003a034c0ab8001018a055407c40c58d0a174c062401d8a7a06f4018805d040210ac01a840918ba043c009868f003a01fc07c81110e3603020a2c53d037a00d402e84730856143c286852701a6102462e810f07de0074665862101f1038601a81ed00ba11cc00188150bc2295c3e18ae3174a2bdc6a1850d0a52149c0508e73186e048406980f90c4a1d2400081550032042c6ec8116812700d41a28347065a0ce409080d3021e03ac29e866f0ce203e404990990001024e399800c811f0d141a4832f0246034c08780818bf614ec35840598cfa1a3c342810f01a60d842fd8fda80730c8c1979049021d001604980f9000a03443928059016208e401a85d90072218c0408b890002005c30f82830c9500e639280b10472013c29081450b1e023c0098d53094612a408b803902b62d6c15081188103024c07c85d908e600140688725016208e4290886310c220845c480770fde120400984a521fa3a14321811b050618742e585c710de05b402dc099021d001604980f9009e14842fd82cf06e6001401a801723da304c0f480d508e61764040810f0236048407085670d1e188467b4059832e016c02c8120830f19bc0378fe706c21a5a00bc001006a19bc2fd804f203a01748f680ff021e1a5c0c380f31d6614ec00b80d10d5e048438783f3064614a407288d50ad6139409f4187806a407407f85d900ba11cc34580b1009e187c2fd870d047214840c380d106e600141f48a8d03d2046461e811a830f016c05c409380ba407407f8521016208e402782d3006a47b4239810f01260484072818500021a5c53a81cb10ba034402d812a830b0b4c273802080b7065c0c8812100b6045a0bfc7c3114605fc06985f9203a004c01a810b09a2188414b846f056a19bc42381230062176c72d908f0c8d05fe45180b10e3e002c085803518020a5c5e3416981a2045c763812082b314ec272813902d1055e385908282ab139c29e81bd0ade3a820a6c345042104a60a6808f08be055c1e183d9025100de0aa8159006d05c60ca906e81f7148c07d8f36810329bc040416f992e02020b6c3e3010101a6034808082d732bc0404169988202020b3cdeb0101059621080808147028c04041639b56020204ec09d01010586689808082bb105c040415b833a02020acc1ad0101055e0b6808082ab15c404041538aea020204ac095010105460b78080829f10a404040ed81da02020a6c1a9010105265908080828f0684040409181223c220a2c56722c5023e0478080827b00fc15481950279005600a80808287113404040a789ae029a09fcc1b010100e6392803911461932081c04101c6043464340cf81c63cfc0bf8dfd067e040c2a780ce827b13443268a551146218c5d28ad2827715943fa40fb96ea03ea09cc1ab010104de18d8080826b066438e81ce826708bc13f41318a4e) (ReplayFast.packedGroup 6 0x3fc23985d9002214840918015023618840f682910052315c44c881b1b6a191a014c01301a6407407f80110246003c07c801502360a4406688490c42017429085d908e602c43b884cd0d1e1a2c087800102ea0d7439a84150242011457b8cf110421c643ce88630222033c0a98128802b004c069805d002a008c01b802880270334424800b01fe00440098122806f017406688490d1e1a2c0878001082207f43188d588053407407f80110246017429080cd1092003c07c85d908e602c43b884cd107a20ec410886115ee12040188045094604842c383750a8606ec08f8ec701da05e408b402380ba037c014812101c60394034815d04ce043a009c013001e03e42ec805d08e6148438f86850182046c00a8023005204841a58045218500a615e808b1cc605d4259810f01ce0582011c00f01f21c7c02e8b6515020d2c08781750241005615e85630aca159c0348001005218c404840118026003c07c80350bb2017423980b104721484002824b016e034c08781210e3e1a1407283370d462d9445d856510422e240008481025e129408d86210c85003e0078123002203cc011810b0ede005400984c701fd008e00880f30162300400ac01101e6003c091837f01d6017400185a70162231405281251c0a004c06980ff0222149c34285dd0e2a153478e8663117a22d45a58071118e04ec25286d10d9a0e8435c4011801e048c1bf80eb00ba000c2d382d10bee1d3c0a08eb30046125c08580d31c0a057c07f85b50d0a004c08884cb08e6012473a8e6b0cc604841918a7a801f000c2d3805d001e03cc0a0810b09c60bfc8668037002603fc08d85e1051e0044069866f1e063f9c09083230a5205ec081401183da178423980430026132c293915719f2189455380010f0a422c0b98a5c801f017400185a70026003c0858a890022048400085250d160054069800b0bbe0d2c38480ff0d4611cc02290e8802b017400185a7001e042c00880010d162a24090852509ce004c2f9874b203a2d3c5f980ff0c3a046c23985e1008a0b5c67c400f8026017400185a70162300400780ff0086148457b8aa70f0a005406985f31e061d2c8cc8121023206541c94015801e03fc009806f00e60d2c00a812080e7000c2d3805d0d0a003c07f80b1180214840218af715c61f0c41088bb0bc211cc319889501121a8c08d8709057e025c31780010c523c240f49156802b000c2d3805d01623004290804315ee2a9c3c285e108e60cd41a0810f01d615ec08c829b215608dc08b817303060f4400a406f8006169c02e8685001e03fc0588c010a42010c57b88211176218c40d85e108e602ec3c986fd0e721a8c6fd80db00020d2c0748a74801f02c4600805d0006169c37585f509be003c09083970a3e00fc0ca80d30696177c342806f0dfa1ce45bb8565000101be00980030b4e2fcc8cc811b02320a3c8b9806d1b6d01ae33e868f0d5e0d8c08740498baa17642ee85e101f2034c0c381228077150c7518b1100dd00ce02e803901a619bc23985e70086135c1548aa715c61e143e1820d042200ec0688007006500ee05987b301621df4009832303a2010c154803b01d6021c914823700da045c0538177010900ee19f83270242043c2a180ae8073179c02184d7055201742938c0d15ee03445538ae3113a1f0c1068211002607441a0834b17ba03ac09081110cf63ce2012c05d01fe11cc2f3804309ae0aa401280d30a4e30346788af701a21bf438f8713154e02c400180f30222227444688150cea15643238e990c0a0464126860b01d60284024402580ba03fc23985e70086135c01c8489004a1484286852901e6048402e84730bce010c26b82a90162004c07e877d094a129c0688647114622745d2884b014e02b40f682de8073017407f84730bce010c26b82a9154e1e1444e8647002612b430380ad022205cc03f80f3000e065404681688067024c079400d80ba064c01980f9055600d4033800d01a600e407f85290082001c2ec847301e61224619853b10422a9c3ce889d0026129c256806b02263a1408b803b00021bf40718136807300cc07c8067001a034c01a80390bb6017a033c4d1002500e601c805f856a048a01cc5f900ba11bc29f8ecb098a00cc07c82ab068a00fc009825301e61494392813d095a16e2019c0b100be03fc23880330071017e05885f508de0e5c069800d098a3004765853901e500e602e803501621df40c98529008211c40038473001a03cc24480d310422a9c337879d0f0a3f9c191810901ca038c087836102460a9400e8085015500ce02e800d01a617cc1cb80ff000e03cc02085290162216401a866f0b8617142e085e11fce048c1918361030e043c37080e519361e5c5eb88d1013215b2007c47909be232a006c035001a03e4013800f0bbe1774091812501fd009e152829f0526048c08c811b0bee04943178cc301fe138c00380f2801f003407c805d006a1a1400983490a56064c0078123007e009c3518105117a2bdc08080ff05fe03ca013c1930692004c01a800d01f2003c091803f00ba14ac38b870b0e46044400080f321c6156427180ff020e040c2398147186601ac08b400f80ba1a14295812501fe01040868473117630cc351806d0dfa1f9408c400d806a004c02e819305561c8401e85d7117629545c4803f00823a145ee812301fe))) (q (q (ReplayFast.packedGroup 6 0xc44480b10c66003c2f880d108e2001c00680f301520482002c0cd0016212407f801101f200142ee85e1002e034c0c28122800b004407c800f01a200540698005024600740048345065a0ce4090810f05fa03aa00ec00b01fe017400a80d3003a03cc29080b104720014091801101f217cc27380cd109211cc3b882cd17ca31b4010861d0c5e0444000811b0a9a1a2c0f6813b169621aa004c01501a60014091801101f20334424808b023200240f481ed03de046c08782c10c5e04cc2064009802a034c0028123002203e400780d10532002c07f805d003a03cc29080b1047219bc2f980cd109211cc3b88003102a0384090804d0a8601ac01180eb167a0bf41e4800902e604b408780df18a1008e14c83a903a642f200ec005024619bc00880f9001e034400580ff0e9201e47f3806102320c8c08d82850039001600880f90be6017400580ff000a06140c380f2802f017400580ff019a21242ee85e10092034c091800501e5005600880f9001e034427380cd1092002c07f805d08e602c43b8808b0a4e1a1400a80010e16008c00b81210692018c45d88b3104233e40188045018602fc09185f700562bac04f80df01c6043c51b815b0976466a015c05d0aca15ac09c80f28047004407c800f01a20054000870b001603fc02e8527019a212423982d30582048c08d83472415005e026801101f2003c068801500021c2c02e80cd10921a1400580ff0a4e139c04580b1018602fc0b981bd035e04b403e80f30ad208e45bb8323068e0e340914015802203e400780d109ce017400580ff019a212405887710116026c05987770c560054141815f0106005c079872b024208e40a6811102e63cdc431886110422d1c03b4015802203e400780d1019a212400580ff00ba11cc0018815002a048400b82d30582048c08d81ed01c1005e00880f9001e03441a4862b00ba0334424868509ce002c07f80b10ee2057c04180f30e5608e40cb855d022222f45a58f36802b004407c862b00ba03344248685001e0344273800b01fe022c026815501e600540a680bf010606bc395811700fa04441d98be515da17dc0914015802203e400780d102aa03cc39180b1001603fc11c805d019a21243428527059a0b4c16081190246046c1a38ce10aba054c0a18165168e0f940938807073210d2008c0cd1092002c07f805d08e602c43b8808b013602cc3bb86330052004406880150242013401180f309ca06f406180bd0506005c29e80d30a4e00ac000856f0b3613f42ad84ff00fa091416282491d0100ae39084c90c3e03240238cf0802f022c01180f309ca0054090804d037a030c141801101a2033400580ff005202c43b884c90a86102400b807f18ba03ac0008111021e0c941d6870f0c0e0192011c0150242004406880cd001603fc014805d016201ec3b8401789ca06f42b78733116d005600880d1019a002c07f802901621dc4264884900ba11cc2948015024600f4069800501e600ac240881b00462f5c00b80590102016c0ac4017819a002c07f802901621dc4264805d0a522124239802b0902008c01e80d3002a048c00880d10002005c3878283189d00ae00580ff002a048c02e803d01a6001407985fb009e004406880cd005202c43b884c9109211cc25284a700a2000400b861f0d161c3c14182c5057230ec3218119023607a444d81f115fa043c1b0802b044204440e88c98807b0054091804f00ba002c07f852900220344066802901621dc4264884908e61a14390803d117622f4459882117122d2c5eb848121fa128c252811b1fae190c15c80f30b96187c2728001027e21bc02d405181621dc425384a300220344047856f09ca0054091866f0a7617ec399808102b23d5435985a1021e05f41f8811106da06dc38d80eb022e0eb406587a48047033442485cb03d20054091804f0022034400580ff005202c43b884c900ba208455388bb113a00f472a80d3023217ec0f082c5043d005602e800b01fe14a400880d1019a00a40588771099221242398003102a0a9c022834501c2303407a85cb01a603cc678853b09ca1c3c38d8001214a0442008c0cd001603fc01480b10ee21324424805d08e600440798bc109ca0704091908b0002187c3458015024214a402284891036208462b81ed03de046c0878023057a20f465385630ad605aa00ac4e501621dc4045817501fa398c08780d305060cd429380c88017407400580d280270334058810b052e017400980f3002a03fc29c847909ba1dc44248b5f04a635d401880d3024614ac1a58c7701921c4c0008037a1c6044200ac015021500a62ec8848802b0174294804108f6004c079800d01a2019c0588859019a1dc4424862108e617640128cf9024620845538eb30f0a2274069908d00a21a14000883d1992037c0b3401380ba019c14b80cd016214940ca87711092188400980ff008211cc2ec8c33095a129c736401380ba003406880b10ee206542928067052e05fc6498b4b174a41740b8811100021cbc33a80130a2a005408480ad064602d47d0871f01a5005602e829700ce02c43b8817f16962e940098567012a14442378479019a21243108525006200fc423812301a6058c38f85d716c2043a009c46f032a14945388d1f0956034c0568031108d004600780f9019a02c43b88849099a017400980d3203a) (ReplayFast.packedGroup 5 0x42c02e80cd01620804004800b01f2019c00880d1002a034c00b80f30ee2212406a83e9056a048408c80ff0a4a065403682a3008211cc61940178022034400a8eb301a5005600880d1001603e400280150e3e1c1c38980f30002044409783670236004c0904015800a042c02e80350d0a0044068800b01f2019c1008009002a03fc2fe826900ae1d4423c81cd024203cc59580eb0a56004c0ca84b50686046c5bb82b703f2159c0b740158022001405887710216017401a868501a2002c07c80670402002405d87b708e6149c00a81210026290408d881b104204bc45d80010d46187c19b81f318ad0056002810b00ba149c01a84730d0a0044068800b01f2019c100800901661fdc07b805306e22a3408d8621052e427432581e903e2228c44e889b17c22b8c5a38afd05861204351869b0232129425390b30699004600580f9002a034c3908010802b0014085800d0242014c00580f900ce0334058837710921dc413480ff000e03cc75e8015022d0046002810b001603e4033802101fe001c079801100360014085805d006a1a1400580f9004203fc2938ed7168e201c033800701e6003409080530556080400480b30eee02c400e8017022e035c75e814906be311c0874021800a042c00682690241006e002810b001a048400580f900ce006c19e833101e603ac0878007029603fa00ec685055610f45a488090a4e1dc40258a54802f0014085800d02420e541d580eb01b20dac5924015802a0014085800d024214f4029800b01f20aac03385fb0cde0ddc5358e4b0d66044439986070aa61a5c74280f1114604743d580c71cf50056002810b001a048400580f90e361c840888a6b01a5002e1008009000a042c02e80cd0162003c2fb80d110920034090812501fe11c400380f3015200b400880d3004e138c34285270016045c00a87e502320ebc5a4870b0e2e00048308110802b003c068800502161bf43a186a302222d1c4038cd0801717dc002810b001e0344006812100a602c409280ff08e2001c07980a901a60334424801100162f2408d84e30a7a00642ad8ebd03661bf43a187370b360dac1af81110002158c075810f075a18946174011800a042c0068121031a060408b80d70291002e0f08119001e03440f180eb075216d40e8800502160034090805300ba02c409280ff08e2001c07984e30016046c3b88027005a17dc34280111b3a195410a84bb0c560274000856b0e1610e2008c005021601b400780d10dfa1d0c605860d0221002e2fb84050b6a2f22004c123019a002406988490bba175c07f812501f10026066800901f200a402f80fe80131a6409180050216)) (q (ReplayFast.packedGroup 4 0x14085805d0006205406688490bb6004409080130002034c13680ff004a010c23980c50b96187c310800a80030334424800902460014085800101fe00942e5803880030014085805d019a212434280130022048400481230bb602c43b882a900ce11e42a0805516be12cc26e84b701e61c7c00a80c90d4603bc00088bb117a03045c48b4b02363a142548b9902e6060c076814f02a10056004812306820cd4075814b021d004e008812100ba147c00980d30a4e148c07f865101e5004e002810b00ba142c00881210012048c06688490bb602c43b882a900ce09b407f8025008614842e5861f01e6000407e873301a20064049811704222ae46ec401180ba004407f80130a4a14ac079825301a5004e00880ff000a042c0048123007e033442480b10ee20aa4033805d002a000400980d30d0a0d2c06e82db01e61c4c01b4013800a004c08d8015000218c4085800d01a2106400880ff08de025c0048123019a21242ed80b10ee20aa429f884704a617e4765801f01e612cc7ab81951b3e107c35d8110802b004407f800502160024091803f019a21242ed80b10ee20aa4033805d002a034c12980f3032a05c438691f2802b0d2c0644011800a042c0048123007e004c066884900ce017423d8529004a2bdc2e5861f001700cc0004009800a) (q (ReplayFast.packedGroup 2 0x484375877101fe132c0218527222211cc06280f3154e04143c286fd1bb2006408b4007800e17e41cb800101f1001e0048123000a042c05880ff008611c400080f9001e17cc068866f001a001c01a812101e617843b8803b0ce21d247f384e30c562b7c0758655064604443028617005e0462000c0090246) (ReplayFast.packedGroup 1 0xc40a80cd01620014085805d0012048c00380d3000203e400780d11092003415283470bbe))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok58896 : (runProg 6 (evenMask 217) (s58896,get4 s58896 0) p58896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1806 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
  have Z4073 := (m.outerC [1, 19, 50] (by decide))
  have Z4090 := (m.outerC [1, 21, 50] (by decide))
  have Z4106 := (m.outerC [1, 22, 50] (by decide))
  have Z4121 := (m.outerC [1, 25, 50] (by decide))
  have Z4135 := (m.outerC [1, 26, 50] (by decide))
  have Z4148 := (m.outerC [1, 28, 50] (by decide))
  have Z4160 := (m.outerC [1, 31, 50] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4181 := (m.outerC [1, 37, 50] (by decide))
  have Z4205 := (m.outerC [1, 42, 50] (by decide))
  have Z4211 := (m.outerC [1, 47, 50] (by decide))
  have Z4221 := (m.outerC [1, 50, 55] (by decide))
  have Z4222 := (m.outerC [1, 50, 59] (by decide))
  have Z4223 := (m.outerC [1, 50, 61] (by decide))
  have Z4224 := (m.outerC [1, 50, 62] (by decide))
  have Z5389 := (m.outerC [19, 37, 50] (by decide))
  have Z5525 := (m.outerC [21, 37, 50] (by decide))
  have Z5841 := (m.outerC [26, 37, 50] (by decide))
  have Z5919 := (m.outerC [28, 37, 50] (by decide))
  have Z5985 := (m.outerC [31, 37, 50] (by decide))
  have Z6040 := (m.outerC [35, 37, 50] (by decide))
  have Z6115 := (m.outerC [37, 47, 50] (by decide))
  have Z6126 := (m.outerC [37, 50, 59] (by decide))
  have Z6127 := (m.outerC [37, 50, 61] (by decide))
  have Z6128 := (m.outerC [37, 50, 62] (by decide))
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
  have Z6311 := (m.outerC [7, 31] (by decide))
  have Z6312 := (m.outerC [7, 35] (by decide))
  have Z6313 := (m.outerC [7, 37] (by decide))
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
  have Z6334 := (m.outerC [11, 37] (by decide))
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
  have Z6354 := (m.outerC [13, 37] (by decide))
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
  have Z6373 := (m.outerC [14, 37] (by decide))
  have Z6376 := (m.outerC [14, 42] (by decide))
  have Z6377 := (m.outerC [14, 47] (by decide))
  have Z6379 := (m.outerC [14, 50] (by decide))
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
  have Z6391 := (m.outerC [19, 37] (by decide))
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
  have Z6408 := (m.outerC [21, 37] (by decide))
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
  have Z6424 := (m.outerC [22, 37] (by decide))
  have Z6427 := (m.outerC [22, 42] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6430 := (m.outerC [22, 50] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6433 := (m.outerC [22, 61] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6437 := (m.outerC [25, 31] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6439 := (m.outerC [25, 37] (by decide))
  have Z6442 := (m.outerC [25, 42] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6445 := (m.outerC [25, 50] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6456 := (m.outerC [26, 42] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6464 := (m.outerC [28, 31] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6466 := (m.outerC [28, 37] (by decide))
  have Z6469 := (m.outerC [28, 42] (by decide))
  have Z6472 := (m.outerC [28, 50] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6484 := (m.outerC [31, 50] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6495 := (m.outerC [35, 50] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6503 := (m.outerC [37, 47] (by decide))
  have Z6505 := (m.outerC [37, 50] (by decide))
  have Z6506 := (m.outerC [37, 55] (by decide))
  have Z6507 := (m.outerC [37, 59] (by decide))
  have Z6508 := (m.outerC [37, 61] (by decide))
  have Z6509 := (m.outerC [37, 62] (by decide))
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
  intro h3 h5 h9 h45 h53 h57 h67 h69 h73 h81 h103 h106 h109 h115 h117 h121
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
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u102 := (R u103 (R u101 Z1908 101) 103)
  have u39 := (R u103 Z1977 103)
  have u41 := Z2083
  have u105 := Z2084
  have u107 := (R u106 (R u105 Z2101 105) 106)
  have u42 := (R u106 Z2117 106)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s58896 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1589,Z2673⟩,⟨⟨Z308,Z3793,Z308,Z308⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1858,Z3005⟩,⟨⟨Z586,(R (R Z5525 u102 102) u115 115),Z586,Z586⟩,Z1358,(R u106 (R u105 Z2150 105) 106),Z3266⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1487,Z2451,Z3392⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3656,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1614,Z2794⟩,⟨⟨Z361,Z3830,Z361,Z361⟩,Z1216,(R u37 Z1928 37),Z3076⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z617,Z617⟩,Z1412,Z2228,Z3282⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1526,Z2486,Z3439⟩⟩,⟨⟨⟨Z159,Z3703,Z159,Z159⟩,⟨Z1129,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1129,Z1129⟩,Z1656,Z2860⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,Z1237,(R u103 (R u101 Z2019 101) 103),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z705,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z705,Z705⟩,Z1428,(R u106 Z2264 106),Z3303⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1548,(R u49 Z2577 49),Z3512⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,⟨Z1160,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1160,Z1160⟩,Z1675,Z2946⟩,⟨⟨Z518,(R (R Z4073 u66 66) u115 115),Z518,Z518⟩,(R (R Z1280 u9 9) u57 57),(R u103 Z2063 103),Z3211⟩,⟨⟨Z742,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z742,Z742⟩,Z1448,(R (R Z2379 u102 102) u109 109),Z3330⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1565,Z2638,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1599,Z2749⟩,⟨⟨(R u67 Z332 67),Z3800,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1204,Z1204⟩,Z1862,Z3009⟩,⟨⟨Z590,(R (R Z6040 u102 102) u115 115),Z590,Z590⟩,Z1382,(R u41 Z2171 41),Z3270⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1501,Z2458,Z3397⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3663,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1618,(R (R Z2811 u39 39) u53 53)⟩,⟨⟨Z377,Z3843,Z377,Z377⟩,Z1220,(R u37 Z1932 37),Z3099⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1416,Z2232,Z3291⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1530,(R u114 (R u113 Z2549 113) 114),Z3455⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3719,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1137,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1137,Z1137⟩,Z1662,Z2864⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,Z1241,Z2042,Z3175⟩,⟨⟨Z715,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z715,Z715⟩,Z1432,(R Z2274 u107 107),Z3307⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1552,(R u49 Z2587 49),Z3528⟩⟩,⟨⟨⟨Z261,Z3764,Z261,Z261⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1744,(R u114 Z2983 114)⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z4135 u66 66) u115 115),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2073,Z3236⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1452,Z2392,Z3334⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1574,Z2648,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1603,(R (R Z2756 u50 50) u53 53)⟩,⟨⟨(R u103 Z336 103),Z3816,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1208,Z1208⟩,Z1886,Z3032⟩,⟨⟨Z603,(R (R Z6128 u102 102) u115 115),Z603,Z603⟩,Z1386,(R u41 Z2181 41),Z3274⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1514,Z2465,Z3418⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1642,(R u103 Z2833 103)⟩,⟨⟨Z388,Z3854,Z388,Z388⟩,Z1229,(R u103 (R u101 Z2004 101) 103),Z3103⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1420,Z2242,Z3295⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1534,(R u114 (R u113 Z2553 113) 114),Z3465⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3725,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1667,Z2875⟩,⟨⟨(R (R Z482 u9 9) u42 42),Z3881,(R (R Z482 u9 9) u42 42),(R (R Z482 u9 9) u42 42)⟩,Z1245,Z2046,Z3184⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z722,Z722⟩,Z1440,Z2345,Z3311⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z883,Z883⟩,Z1557,(R u49 Z2591 49),Z3534⟩⟩,⟨⟨⟨Z265,Z3771,Z265,Z265⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1174,Z1174⟩,Z1784,(R u114 Z2987 114)⟩,⟨⟨(R u67 Z546 67),(R (R (R Z4181 u66 66) u102 102) u115 115),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1323,(R Z2082 u102 102),Z3247⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (R Z6337 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1456,(R u103 Z2417 103),Z3338⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,Z1578,(R Z2654 u50 50),Z3577⟩⟩⟩,⟨⟨⟨⟨Z61,Z3647,Z61,Z61⟩,⟨Z1035,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1035,Z1035⟩,Z1607,(R u114 Z2778 114)⟩,⟨⟨(R u103 Z346 103),Z3826,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,(R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3052⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z613,Z613⟩,Z1407,(R u41 Z2185 41),Z3278⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1521,Z2482,Z3433⟩⟩,⟨⟨⟨Z155,Z3689,Z155,Z155⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1118,Z1118⟩,Z1649,Z2850⟩,⟨⟨Z399,Z3861,Z399,Z399⟩,Z1233,(R u103 (R u101 Z2014 101) 103),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1424,(R u106 Z2260 106),Z3299⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1538,(R u114 (R u113 Z2557 113) 114),Z3501⟩⟩,⟨⟨⟨Z184,Z3753,Z184,Z184⟩,⟨Z1154,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1154,Z1154⟩,Z1671,Z2889⟩,⟨⟨(R u106 Z501 106),(R (R Z3995 u66 66) u115 115),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1249,Z2050,Z3207⟩,⟨⟨Z733,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z733,Z733⟩,Z1444,(R u106 Z2367 106),Z3321⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1561,Z2634,Z3540⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z3787,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R (R Z6532 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1196,Z1196⟩,(R u103 (R u67 Z1817 67) 103),(R u106 Z2991 106)⟩,⟨⟨Z566,(R (R Z4222 u66 66) u115 115),Z566,Z566⟩,Z1333,(R u106 (R u105 Z2146 105) 106),Z3261⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1460,Z2435,Z3382⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1582,(R u114 Z2668 114),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3614,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z994,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z994,Z994⟩,Z1590,(R Z2679 u115 115)⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u39 39),Z3794,(R (R (R Z322 u3 3) u5 5) u39 39),(R (R (R Z322 u3 3) u5 5) u39 39)⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1859,Z3006⟩,⟨⟨Z587,(R (R Z5841 u102 102) u115 115),Z587,Z587⟩,Z1359,(R u106 (R u105 Z2152 105) 106),Z3267⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1492,Z2454,Z3393⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3658,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1615,Z2796⟩,⟨⟨Z365,Z3831,Z365,Z365⟩,Z1217,(R u37 Z1929 37),Z3077⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1413,Z2229,Z3283⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1527,Z2487,Z3451⟩⟩,⟨⟨⟨Z160,Z3704,Z160,Z160⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1657,Z2861⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,Z1238,(R u103 Z2028 103),Z3158⟩,⟨⟨Z712,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z712,Z712⟩,Z1429,(R u106 Z2265 106),Z3304⟩,⟨⟨Z825,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z825,Z825⟩,Z1549,(R u49 Z2578 49),Z3514⟩⟩,⟨⟨⟨Z258,Z3761,Z258,Z258⟩,⟨Z1164,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1164,Z1164⟩,Z1676,Z2959⟩,⟨⟨Z519,(R (R Z4090 u66 66) u115 115),Z519,Z519⟩,Z1281,(R u103 Z2064 103),Z3225⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1449,Z2382,Z3331⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1569,Z2645,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1011,Z1011⟩,Z1600,Z2750⟩,⟨⟨(R u103 (R u67 Z333 67) 103),Z3810,(R u103 (R u67 Z333 67) 103),(R u103 (R u67 Z333 67) 103)⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1205,Z1205⟩,Z1863,Z3016⟩,⟨⟨Z591,(R (R Z6115 u102 102) u115 115),Z591,Z591⟩,Z1383,(R u41 Z2172 41),Z3271⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1503,Z2459,Z3399⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3665,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1625,(R u103 Z2821 103)⟩,⟨⟨Z378,Z3845,Z378,Z378⟩,Z1221,(R u37 Z1933 37),Z3100⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1417,Z2233,Z3292⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1531,(R u114 (R u113 Z2550 113) 114),Z3456⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3721,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1142,Z1142⟩,Z1663,Z2865⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,Z1242,Z2043,Z3176⟩,⟨⟨Z717,(R (R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z717,Z717⟩,Z1433,Z2329,Z3308⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1554,(R u49 Z2588 49),Z3530⟩⟩,⟨⟨⟨Z262,Z3765,Z262,Z262⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1170,Z1170⟩,(R (R (R Z1752 u33 33) u42 42) u50 50),(R u106 Z2984 106)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z4148 u66 66) u115 115),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1307,Z2074,Z3240⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,Z1453,Z2401,Z3335⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z941,Z941⟩,Z1575,(R Z2649 u50 50),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1604,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨(R u67 Z343 67),Z3820,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,Z1887,(R (R (R Z3046 u107 107) u115 115) u121 121)⟩,⟨⟨Z608,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z608,Z608⟩,Z1392,(R u41 Z2182 41),Z3275⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1516,Z2471,Z3424⟩⟩,⟨⟨⟨Z152,Z3674,Z152,Z152⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1646,Z2840⟩,⟨⟨Z394,Z3858,Z394,Z394⟩,Z1230,(R u103 (R u101 Z2005 101) 103),Z3104⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1421,Z2243,Z3296⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z816,Z816⟩,Z1535,(R u114 (R u113 Z2554 113) 114),Z3488⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3742,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1146,Z1146⟩,Z1668,Z2884⟩,⟨⟨(R (R Z484 u9 9) u42 42),Z3883,(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,Z1246,Z2047,Z3194⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1441,Z2349,Z3314⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1558,Z2600,Z3536⟩⟩,⟨⟨⟨Z266,Z3773,Z266,Z266⟩,⟨Z1179,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6529 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u115 115) u117 117) u121 121),Z1179,Z1179⟩,Z1792,(R u106 Z2988 106)⟩,⟨⟨(R u67 Z555 67),(R (R (R Z4205 u66 66) u107 107) u115 115),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1328,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u42 42) u45 45) u57 57),Z3252⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1457,Z2418,Z3339⟩,⟨⟨(R Z957 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z957 u3 3),(R Z957 u3 3)⟩,Z1579,(R u114 Z2665 114),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3652,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1608,(R (R Z2784 u102 102) u117 117)⟩,⟨⟨Z353,Z3827,Z353,Z353⟩,Z1213,(R u37 Z1925 37),Z3073⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,Z1408,(R u41 Z2186 41),Z3279⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1522,Z2483,Z3434⟩⟩,⟨⟨⟨Z156,Z3697,Z156,Z156⟩,⟨Z1119,(R (R (R (R (R (R (R (R (R (R (R (R Z6466 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1119,Z1119⟩,Z1650,Z2853⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,Z1234,(R u103 (R u101 Z2015 101) 103),Z3135⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z698,Z698⟩,Z1425,(R u106 Z2261 106),Z3300⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1539,(R u114 (R u113 Z2558 113) 114),Z3508⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,⟨Z1156,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1156,Z1156⟩,Z1672,Z2890⟩,⟨⟨(R u106 Z504 106),(R (R Z4016 u66 66) u115 115),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1254,(R Z2054 u39 39),Z3208⟩,⟨⟨Z735,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z735,Z735⟩,Z1445,(R u106 Z2368 106),Z3323⟩,⟨⟨(R Z905 u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z905 u50 50),(R Z905 u50 50)⟩,Z1562,Z2635,Z3542⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z3789,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (R Z6533 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1837,(R u114 (R u106 Z2992 106) 114)⟩,⟨⟨Z568,(R (R Z4223 u66 66) u115 115),Z568,Z568⟩,Z1355,(R u106 (R u105 Z2147 105) 106),Z3262⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1461,Z2444,Z3384⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1584,(R u114 Z2669 114),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1000,Z1000⟩,Z1591,Z2734⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u39 39),Z3795,(R (R (R Z326 u3 3) u5 5) u39 39),(R (R (R Z326 u3 3) u5 5) u39 39)⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,Z1860,Z3007⟩,⟨⟨Z588,(R (R Z5919 u102 102) u115 115),Z588,Z588⟩,Z1360,(R u106 (R u105 Z2153 105) 106),Z3268⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1493,Z2456,Z3394⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3660,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1616,Z2805⟩,⟨⟨Z375,Z3832,Z375,Z375⟩,Z1218,(R u37 Z1930 37),Z3078⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (R Z6265 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,Z1414,Z2230,Z3284⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1528,(R u49 Z2498 49),Z3452⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1133,(R (R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1133,Z1133⟩,Z1658,Z2862⟩,⟨⟨Z405,Z3869,Z405,Z405⟩,Z1239,Z2030,Z3169⟩,⟨⟨Z713,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z713,Z713⟩,Z1430,Z2266,Z3305⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1550,(R u49 Z2579 49),Z3515⟩⟩,⟨⟨⟨Z259,Z3762,Z259,Z259⟩,⟨Z1166,(R (R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1166,Z1166⟩,Z1677,(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,⟨⟨Z522,(R (R Z4106 u66 66) u115 115),Z522,Z522⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u103 Z2065 103),Z3228⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1450,Z2388,Z3332⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1572,Z2646,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1601,Z2754⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1206,Z1206⟩,Z1884,Z3017⟩,⟨⟨Z597,(R (R Z6126 u102 102) u115 115),Z597,Z597⟩,Z1384,(R u41 Z2173 41),Z3272⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1507,Z2460,Z3412⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3668,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1629,Z2822⟩,⟨⟨Z379,Z3847,Z379,Z379⟩,Z1225,(R u37 Z1934 37),Z3101⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z671,Z671⟩,Z1418,Z2240,Z3293⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1532,(R u114 (R u113 Z2551 113) 114),Z3458⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3722,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1664,Z2866⟩,⟨⟨Z473,Z3879,Z473,Z473⟩,Z1243,Z2044,Z3179⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1434,Z2343,Z3309⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R (R Z6394 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1555,(R u49 Z2589 49),Z3531⟩⟩,⟨⟨⟨Z263,Z3767,Z263,Z263⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1171,Z1171⟩,(R (R (R Z1756 u33 33) u42 42) u50 50),Z2985⟩,⟨⟨(R u67 Z543 67),(R (R Z4160 u66 66) u115 115),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1320,Z2075,Z3242⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1454,(R (R Z2406 u39 39) u45 45),Z3336⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z943,Z943⟩,Z1576,(R Z2650 u50 50),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,(R (R (R (R (R (R (R (R (R (R (R (R Z6442 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1016,Z1016⟩,Z1605,(R u114 Z2771 114)⟩,⟨⟨(R u103 (R u67 Z344 67) 103),Z3821,(R u103 (R u67 Z344 67) 103),(R u103 (R u67 Z344 67) 103)⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1210,Z1210⟩,Z1888,(R (R (R Z3049 u107 107) u115 115) u121 121)⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z610,Z610⟩,Z1399,(R u41 Z2183 41),Z3276⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z795,Z795⟩,Z1519,Z2476,Z3425⟩⟩,⟨⟨⟨Z153,Z3675,Z153,Z153⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1647,Z2847⟩,⟨⟨Z396,Z3859,Z396,Z396⟩,Z1231,(R u103 (R u101 Z2006 101) 103),Z3105⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z694,Z694⟩,Z1422,(R Z2245 u42 42),Z3297⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1536,(R u114 (R u113 Z2555 113) 114),Z3493⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3747,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1669,Z2887⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,Z1247,Z2048,Z3205⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1442,(R (R Z2352 u42 42) u45 45),Z3317⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z895,Z895⟩,Z1559,Z2628,Z3538⟩⟩,⟨⟨⟨Z267,Z3774,Z267,Z267⟩,⟨Z1185,(R (R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1185,Z1185⟩,(R (R (R Z1806 u3 3) u33 33) u39 39),(R u114 (R u106 Z2989 106) 114)⟩,⟨⟨(R (R Z561 u73 73) u107 107),(R (R Z4211 u66 66) u115 115),(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1329,(R u106 (R u105 Z2144 105) 106),Z3258⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z778,Z778⟩,Z1458,(R u103 Z2428 103),Z3341⟩,⟨⟨(R Z962 u3 3),(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z962 u3 3),(R Z962 u3 3)⟩,Z1580,(R u114 Z2666 114),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3653,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1609,Z2787⟩,⟨⟨Z354,Z3828,Z354,Z354⟩,Z1214,(R u37 Z1926 37),Z3074⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,Z1410,Z2195,Z3280⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1524,Z2484,Z3436⟩⟩,⟨⟨⟨Z157,Z3699,Z157,Z157⟩,⟨Z1120,(R (R (R (R (R (R (R (R (R (R (R (R Z6469 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1120,Z1120⟩,Z1651,Z2855⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,Z1235,(R u103 (R u101 Z2017 101) 103),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨⟨Z699,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z699,Z699⟩,Z1426,(R u106 Z2262 106),Z3301⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1546,(R u114 Z2574 114),Z3509⟩⟩,⟨⟨⟨Z187,Z3758,Z187,Z187⟩,⟨Z1158,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1158,Z1158⟩,Z1673,Z2891⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z4036 u66 66) u115 115),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1255,(R u103 Z2061 103),Z3209⟩,⟨⟨Z737,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z737,Z737⟩,Z1446,Z2371,Z3325⟩,⟨⟨(R Z908 u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1563,Z2636,Z3543⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z3791,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1198,Z1198⟩,Z1853,Z2999⟩,⟨⟨Z577,(R (R Z4224 u66 66) u115 115),Z577,Z577⟩,Z1356,(R u106 (R u105 Z2148 105) 106),Z3264⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1462,Z2445,Z3385⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1585,(R u114 Z2670 114),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1008,Z1008⟩,Z1592,Z2748⟩,⟨⟨(R u67 Z331 67),Z3799,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1203,Z1203⟩,Z1861,Z3008⟩,⟨⟨Z589,(R (R Z5985 u102 102) u115 115),Z589,Z589⟩,Z1381,(R u106 Z2169 106),Z3269⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1498,Z2457,Z3395⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3661,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1617,(R (R Z2810 u39 39) u53 53)⟩,⟨⟨Z376,Z3842,Z376,Z376⟩,Z1219,(R u37 Z1931 37),Z3087⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1415,Z2231,Z3288⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1529,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3454⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3718,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1136,Z1136⟩,Z1661,Z2863⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,Z1240,Z2041,Z3171⟩,⟨⟨Z714,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z714,Z714⟩,Z1431,Z2268,Z3306⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z827,Z827⟩,Z1551,(R u49 Z2586 49),Z3527⟩⟩,⟨⟨⟨Z260,Z3763,Z260,Z260⟩,⟨Z1168,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u115 115) u117 117) u121 121),Z1168,Z1168⟩,Z1731,(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,⟨⟨Z531,(R (R Z4121 u66 66) u115 115),Z531,Z531⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u103 Z2066 103),Z3233⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1451,Z2389,Z3333⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R (R (R (R (R (R (R (R (R (R Z6411 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1573,Z2647,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1013,Z1013⟩,Z1602,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨(R u103 Z335 103),Z3814,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,Z1885,Z3019⟩,⟨⟨Z601,(R (R Z6127 u102 102) u115 115),Z601,Z601⟩,Z1385,(R u41 Z2174 41),Z3273⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1510,Z2461,Z3417⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3670,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1640,(R u103 Z2823 103)⟩,⟨⟨Z387,Z3848,Z387,Z387⟩,Z1228,Z1950,Z3102⟩,⟨⟨Z689,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z689,Z689⟩,Z1419,Z2241,Z3294⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R (R Z6376 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1533,(R u114 (R u113 Z2552 113) 114),Z3460⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3724,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1665,Z2871⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,Z1244,Z2045,Z3182⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1436,Z2344,Z3310⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1556,(R u49 Z2590 49),Z3533⟩⟩,⟨⟨⟨Z264,Z3769,Z264,Z264⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1173,Z1173⟩,(R u114 (R u106 Z1771 106) 114),(R u114 (R u106 Z2986 106) 114)⟩,⟨⟨Z544,(R (R Z4171 u66 66) u115 115),Z544,Z544⟩,Z1322,Z2076,Z3243⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1455,(R u103 Z2416 103),Z3337⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z945,Z945⟩,Z1577,(R Z2651 u50 50),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1026,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1026,Z1026⟩,Z1606,(R u114 Z2773 114)⟩,⟨⟨(R u103 (R u67 Z345 67) 103),Z3823,(R u103 (R u67 Z345 67) 103),(R u103 (R u67 Z345 67) 103)⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1211,Z1211⟩,Z1889,(R (R (R Z3051 u107 107) u115 115) u121 121)⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1402,(R u41 Z2184 41),Z3277⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1520,Z2477,Z3432⟩⟩,⟨⟨⟨Z154,Z3677,Z154,Z154⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1648,Z2849⟩,⟨⟨Z397,Z3860,Z397,Z397⟩,Z1232,(R u103 (R u101 Z2007 101) 103),Z3109⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1423,(R Z2246 u42 42),Z3298⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1537,(R u114 (R u113 Z2556 113) 114),Z3500⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3752,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1670,Z2888⟩,⟨⟨(R u106 Z498 106),Z3887,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1248,Z2049,Z3206⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z729,Z729⟩,Z1443,(R (R Z2354 u42 42) u45 45),Z3319⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z897,Z897⟩,Z1560,Z2633,Z3539⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R (R Z6531 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1195,Z1195⟩,(R (R (R Z1810 u3 3) u33 33) u39 39),(R u114 Z2990 114)⟩,⟨⟨Z565,(R (R Z4221 u66 66) u115 115),Z565,Z565⟩,Z1331,(R u106 (R u105 Z2145 105) 106),Z3260⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1459,(R (R Z2431 u107 107) u109 109),Z3351⟩,⟨⟨Z967,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z967,Z967⟩,Z1581,(R u114 Z2667 114),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3654,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1613,Z2792⟩,⟨⟨Z356,Z3829,Z356,Z356⟩,Z1215,(R u37 Z1927 37),Z3075⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z616,Z616⟩,Z1411,Z2223,Z3281⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1525,Z2485,Z3437⟩⟩,⟨⟨⟨Z158,Z3701,Z158,Z158⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R (R Z6472 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1121,Z1121⟩,Z1655,Z2858⟩,⟨⟨Z402,Z3864,Z402,Z402⟩,Z1236,(R u103 (R u101 Z2018 101) 103),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z702,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z702,Z702⟩,Z1427,(R u106 Z2263 106),Z3302⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1547,(R u49 Z2576 49),Z3510⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3759,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1159,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1159,Z1159⟩,Z1674,Z2892⟩,⟨⟨Z512,(R (R Z4055 u66 66) u115 115),Z512,Z512⟩,(R (R Z1279 u9 9) u57 57),(R u103 Z2062 103),Z3210⟩,⟨⟨Z739,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z739,Z739⟩,Z1447,(R u106 Z2374 106),Z3327⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1564,Z2637,Z3550⟩⟩,⟨⟨⟨Z300,Z3792,Z300,Z300⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,Z1856,Z3004⟩,⟨⟨Z584,(R (R Z5389 u102 102) u115 115),Z584,Z584⟩,Z1357,(R u106 (R u105 Z2149 105) 106),Z3265⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1473,Z2447,Z3390⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R (R Z6427 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1588,Z2672,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p58896 ok58896)
