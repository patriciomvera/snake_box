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
private def s58380 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309863) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 783718697226534946) (lf 12282355879) (lf 12282355879)) (lf 106115557073053) (lf 62129454227529)) (node (node (lf 10671497359) (lf 3342667) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122169894) (lf 1080966172666970146) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 106115557105825) (lf 8892402629997261095088)) (node (node (lf 101715631349911) (lf 3391869) (lf 101715631349911) (lf 101715631349911)) (lf 33538661834773) (lf 62128917192721) (lf 9445872513899808129212)) (node (node (lf 35736342732825) (lf 783705503086952464) (lf 35736342732825) (lf 35736342732825)) (lf 136901614297269) (lf 53332555702301) (lf 9482770506747171700960))) (node (node (node (lf 1237135) (lf 3408175) (lf 1237135) (lf 1237135)) (node (lf 128105521225897) (lf 819749693805658146) (lf 128105521225897) (lf 128105521225897)) (lf 69823350956079) (lf 16712016041)) (node (node (lf 82209907429036952849072140) (lf 3318163) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 26941189333009) (lf 1080973869248479266) (lf 26941189333009) (lf 26941189333009)) (lf 55530505150469) (lf 138555110105268)) (node (node (lf 102815008792731) (lf 95664222879748) (lf 102815008792731) (lf 102815008792731)) (lf 9002857884217955877012) (lf 1810649) (lf 9445881521099734106334)) (node (node (lf 106113677910161) (lf 756688302966587416) (lf 106113677910161) (lf 106113677910161)) (lf 136901614182553) (lf 17114603743) (lf 3490053))) (node (node (node (lf 9740205152083657170948) (lf 3473719) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 90671650296583557193433100) (lf 95663283355682) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 106115691307167) (lf 13429788193594314162220)) (node (node (lf 15944596496389) (lf 3506533) (lf 15944596496389) (lf 15944596496389)) (node (lf 106114751783085) (lf 123152013983778) (lf 106114751783085) (lf 106114751783085)) (lf 1044949476249731208) (lf 113643749955258445950943320)) (node (node (lf 8117414155484147122316) (lf 8264961085922410414108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 135801968418967) (lf 7986733143) (lf 70926889590881)) (node (node (lf 8265006124671624773776) (lf 711654505313452060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 138001528610995) (lf 141302345490593) (lf 3457297))) (node (node (node (lf 42333143965709) (lf 3162439) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 1135006070465789986) (lf 130304812884109) (lf 130304812884109)) (lf 35738356260921) (lf 1958063)) (node (node (lf 10671562903) (lf 3539313) (lf 10671562903) (lf 10671562903)) (lf 132504104607913) (lf 1958097) (lf 9187586568371679461560)) (node (node (lf 8191075032088930599054) (lf 98959536439300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 66524279136281) (lf 66526426767385) (lf 141304358969585)) (node (node (lf 55528357404677) (lf 756691601501470750) (lf 55528357404677) (lf 55528357404677)) (lf 68723839311917) (lf 7047258149) (lf 3244315)))) (node (node (node (node (lf 2483101701) (lf 3424553) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 864783491727163426) (lf 26940786663433) (lf 26940786663433)) (lf 139100905971885) (lf 57731139051561)) (node (node (lf 10671497359) (lf 3490125) (lf 10671497359) (lf 10671497359)) (node (lf 7010555477762724118670) (lf 105558217064482) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 141300197695665) (lf 2007157)) (node (node (lf 101715631349897) (lf 3359103) (lf 101715631349897) (lf 101715631349897)) (lf 93089501971846011145191444) (lf 15101206729) (lf 115457138711704186634747998)) (node (node (lf 53330676293661) (lf 864770297587580944) (lf 53330676293661) (lf 53330676293661)) (lf 101717107875993) (lf 1567320846287601692) (lf 3162371))) (node (node (node (lf 13745036271621) (lf 3522863) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560081976655523119240) (lf 94563771711522) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 34638576082975) (lf 136904835670185)) (node (node (lf 114909770817679) (lf 3473761) (lf 114909770817679) (lf 114909770817679)) (node (lf 62125695688721) (lf 123151745384482) (lf 62125695688721) (lf 62125695688721)) (lf 1646665) (lf 66528440148023)) (node (node (lf 33537051025429) (lf 105559827677188) (lf 33537051025429) (lf 33537051025429)) (lf 93694038668630720082395158) (lf 1810629) (lf 2105473)) (node (node (lf 106113677893785) (lf 819738698689298456) (lf 106113677893785) (lf 106113677893785)) (lf 9150418326558640242840) (lf 139653010940062) (lf 3178761))) (node (node (node (lf 11342651529) (lf 3227961) (lf 11342651529) (lf 11342651529)) (node (lf 95119232770189) (lf 1116988373152940066) (lf 95119232770189) (lf 95119232770189)) (lf 105015911309471) (lf 16913375404)) (node (node (lf 1243022086335823893) (lf 3162479) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 97318524493969) (lf 1144037459110920226) (lf 97318524493969) (lf 97318524493969)) (lf 5436448837) (lf 113643749955258445145505848)) (node (node (lf 86441664234464075638292494) (lf 100062269718582) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 9076653869361651826838) (lf 7986667543) (lf 70926889394241)) (node (node (lf 319523) (lf 810733698323595292) (lf 319523) (lf 319523)) (lf 138001260109979) (lf 141302345375905) (lf 3227925))) (node (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 100060658843682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 70922862534689) (lf 70926083956785)) (node (node (lf 100066162573463) (lf 3252619) (lf 100066162573463) (lf 100066162573463)) (lf 8855301943827497320592) (lf 1958031) (lf 69827377979451)) (node (node (lf 1318945) (lf 109955994894340) (lf 1318945) (lf 1318945)) (lf 31339638497305) (lf 16711950553) (lf 141304358904001)) (node (node (lf 12080971941) (lf 819741997224181790) (lf 12080971941) (lf 12080971941)) (lf 68723570810909) (lf 7852564549) (lf 3440925)))) (node (node (node (node (lf 4630618117) (lf 3162411) (lf 4630618117) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 1008898681950502946) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356244535) (lf 66527500509225)) (node (node (lf 1433743) (lf 3227987) (lf 1433743) (lf 1433743)) (node (lf 8781505959783715618958) (lf 1080969471201902626) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9445602264933595545776) (lf 68727329300533)) (node (node (lf 7969822190145161576596) (lf 3277185) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995749) (lf 15101206673) (lf 115457101795695841518534718)) (node (node (lf 53330676293649) (lf 1008885487810920464) (lf 53330676293649) (lf 53330676293649)) (lf 106115288703129) (lf 16980353181) (lf 3326211))) (node (node (node (lf 40133852209157) (lf 3375413) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 1116987273641295906) (lf 1400875) (lf 1400875)) (lf 69823216607263) (lf 62129722662989)) (node (node (lf 114910844690577) (lf 3162467) (lf 114910844690577) (lf 114910844690577)) (node (lf 35737416605713) (lf 138546787221538) (lf 35737416605713) (lf 35737416605713)) (lf 99135754527523827993837576) (lf 140204444672183)) (node (node (lf 51131384569877) (lf 123152013983748) (lf 51131384569877) (lf 51131384569877)) (lf 93696104730989123407757334) (lf 1613973) (lf 70927023841345)) (node (node (lf 123708011454621) (lf 83567984263192) (lf 123708011454621) (lf 123708011454621)) (lf 67624059232283) (lf 106390194929471084095537232) (lf 3162383))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511141) (lf 864790088797028386) (lf 103915728511141) (lf 103915728511141)) (lf 140200551866527) (lf 201219084509230)) (node (node (lf 12147957909) (lf 3309935) (lf 12147957909) (lf 12147957909)) (node (lf 132503030849681) (lf 139646433263650) (lf 132503030849681) (lf 132503030849681)) (lf 6241755205) (lf 141303956299993)) (node (node (lf 86441664369572064459407374) (lf 139646433263702) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 31339772813353) (lf 66526963769431) (lf 70926084087873)) (node (node (lf 29140078370853) (lf 85767007518748) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 9445746397716005126304) (lf 3375385))) (node (node (node (lf 10470162573) (lf 3457353) (lf 10470162573) (lf 10470162573)) (node (lf 61027123601455) (lf 1080963973643681826) (lf 61027123601455) (lf 61027123601455)) (lf 96718788228421268288241696) (lf 111225898279995991998988336)) (node (node (lf 31338296188949) (lf 3449251) (lf 31338296188949) (lf 31338296188949)) (lf 1378131176279400482) (lf 62127843418185) (lf 16913490106)) (node (node (lf 53328528793629) (lf 136347495186436) (lf 53328528793629) (lf 53328528793629)) (lf 66524816023593) (lf 16711884953) (lf 141304224751809)) (node (node (lf 1324083581899038754) (lf 86867190235166) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115557187757) (lf 2023657) (lf 3359007)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3457325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 89464347826477860678582280) (lf 1134999473395925026) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356211759) (lf 16712081641)) (node (node (lf 26940249612297) (lf 3490135) (lf 26940249612297) (lf 26940249612297)) (node (lf 35737416622125) (lf 109956263641122) (lf 35737416622125) (lf 35737416622125)) (lf 1613893) (lf 16980582645)) (node (node (lf 1269787) (lf 85768618082308) (lf 1269787) (lf 1269787)) (lf 6936804533563976614036) (lf 132505178546321) (lf 141304358953151)) (node (node (lf 123705863954589) (lf 1134986279256342544) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280857) (lf 53332690001951) (lf 3424517))) (node (node (node (lf 40134926016521) (lf 3506485) (lf 40134926016521) (lf 40134926016521)) (node (lf 11678351531) (lf 819750793317302306) (lf 11678351531) (lf 11678351531)) (lf 140200686117051) (lf 62129722466349)) (node (node (lf 7674638256168252850316) (lf 3309923) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62126769446953) (lf 131948912230434) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035209) (lf 2039929)) (node (node (lf 6936696433977169445004) (lf 139646433263620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 135802505339063) (lf 5973401671) (lf 70927023743073)) (node (node (lf 123708011454609) (lf 1080947480969101336) (lf 123708011454609) (lf 123708011454609)) (lf 94905178124557991190806554) (lf 106390194929471083827036192) (lf 3326223))) (node (node (node (lf 15944059559941) (lf 3473729) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304007577741) (lf 1008905279020367906) (lf 130304007577741) (lf 130304007577741)) (lf 140200551768223) (lf 17114734831)) (node (node (lf 30238650343447) (lf 3441009) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766673) (lf 1135043453861691426) (lf 106114751766673) (lf 106114751766673)) (lf 6241755149) (lf 141303956185273)) (node (node (lf 122606352326807) (lf 86863700541444) (lf 122606352326807) (lf 122606352326807)) (lf 35737953558553) (lf 66526426882073) (lf 141304359002361)) (node (node (lf 55528894308389) (lf 1080949679992356892) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 23757357090) (lf 3490073))) (node (node (node (lf 25840603766799) (lf 3195211) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 900822184887795746) (lf 34637770711055) (lf 34637770711055)) (lf 106115691389089) (lf 132506789224625)) (node (node (lf 84628054252200188107210772) (lf 3162491) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12215287987) (lf 62127843418129) (lf 114852675792886373586534460)) (node (node (lf 35736342749201) (lf 702640708988928016) (lf 35736342749201) (lf 35736342749201)) (lf 94300641436780481776877592) (lf 136903761928345) (lf 141303956250849)) (node (node (lf 12282306727) (lf 1116979577059819550) (lf 12282306727) (lf 12282306727)) (lf 139100906021021) (lf 2023591) (lf 3162407))))) (node (node (node (node (node (lf 17314365444) (lf 3326247) (lf 17314365444) (lf 17314365444)) (node (lf 1433767) (lf 810740295393411106) (lf 1433767) (lf 1433767)) (lf 139101174472877) (lf 62129454227497)) (node (node (lf 11745239183) (lf 3391821) (lf 11745239183) (lf 11745239183)) (node (lf 91277957880799342247591950) (lf 1116994970222805026) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 141300197728433) (lf 9445818464107209818288)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (lf 64325524332597) (lf 12396716473473078755400) (lf 9335178535360133824700)) (node (node (lf 53328528777241) (lf 810727101253828624) (lf 53328528777241) (lf 53328528777241)) (lf 106115288719529) (lf 68725987057693) (lf 9482770506747171700928))) (node (node (node (lf 1368215) (lf 3440943) (lf 1368215) (lf 1368215)) (node (lf 128105521160329) (lf 864785690750451746) (lf 128105521160329) (lf 128105521160329)) (lf 69823350956063) (lf 15638012073)) (node (node (lf 82209907429036952849072136) (lf 3375457) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62125695688745) (lf 1117002666804314146) (lf 62125695688745) (lf 62125695688745)) (lf 1638597) (lf 2023543)) (node (node (lf 12483526811) (lf 98962757812228) (lf 12483526811) (lf 12483526811)) (lf 9002857885867424645268) (lf 1777861) (lf 9445881521099197104318)) (node (node (lf 123705863954577) (lf 774702701744504856) (lf 123705863954577) (lf 123705863954577)) (lf 7084382990303170461848) (lf 15101321375) (lf 3514795))) (node (node (node (lf 10268844169) (lf 3506487) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651620) (lf 1008901980485435426) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140200686117039) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526737) (lf 1080987063388209186) (lf 97318524526737) (lf 97318524526737)) (lf 1044953874296242312) (lf 113643749955258445950943288)) (node (node (lf 8117414157133615890572) (lf 94564711579692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7010591510958326464662) (lf 6376054807) (lf 70926889590849)) (node (node (lf 8265006124671624741008) (lf 756690501989842972) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 138001528610987) (lf 141302345474257) (lf 3490065))) (node (node (node (lf 42334217707533) (lf 3211591) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 1144013269854748706) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 35738356228145) (lf 1974385)) (node (node (lf 100615985504407) (lf 3178869) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 1712271) (lf 9445854497302006923448)) (node (node (lf 8191210140627843104910) (lf 100059182284804) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35737953542185) (lf 12691900407449987498056) (lf 141304358969569)) (node (node (lf 55528894275589) (lf 774706000279388190) (lf 55528894275589) (lf 55528894275589)) (lf 68723839311901) (lf 7852630117) (lf 3277083)))) (node (node (node (node (lf 4630585349) (lf 3457321) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 900812289282998306) (lf 31339370061833) (lf 31339370061833)) (lf 139100905971869) (lf 66528037642313)) (node (node (lf 11745239183) (lf 3178833) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 105558888153122) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141300197695649) (lf 68727597867109)) (node (node (lf 119307817394313) (lf 3383707) (lf 119307817394313) (lf 119307817394313)) (lf 93091568025198314593337380) (lf 16174948553) (lf 115457138711704186634616894)) (node (node (lf 35736342700049) (lf 900799095143415824) (lf 35736342700049) (lf 35736342700049)) (lf 136901614297257) (lf 16980386013) (lf 3227907))) (node (node (node (lf 22541129293829) (lf 3162419) (lf 22541129293829) (lf 22541129293829)) (node (lf 8560118005452542083208) (lf 1008900880973791266) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 34638307647519) (lf 1117024664621220008)) (node (node (lf 114910844559503) (lf 3490145) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416605737) (lf 6711509026) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877828) (lf 69826975031351)) (node (node (lf 51129505521685) (lf 109957874253828) (lf 51129505521685) (lf 51129505521685)) (lf 93696104730989123407855654) (lf 2007261) (lf 70927023841401)) (node (node (lf 123705863938201) (lf 837753097467215896) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 1843297) (lf 3178765))) (node (node (node (lf 13490135177) (lf 3309881) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125925) (lf 1135002771930857506) (lf 130303739125925) (lf 130303739125925)) (lf 140200551866551) (lf 1957999)) (node (node (lf 1243022086335799300) (lf 3211631) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 132503030849705) (lf 131948912345122) (lf 132503030849705) (lf 132503030849705)) (lf 6241787981) (lf 113643749955257345633878072)) (node (node (lf 86441664369572614550798358) (lf 105559827857472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9076653868811560468630) (lf 103367511432038939215052822) (lf 70926621089889)) (node (node (lf 352291) (lf 819740897712554012) (lf 352291) (lf 352291)) (lf 9224227824150620029082) (lf 9445746397716005191888) (lf 3277077))) (node (node (node (lf 9887652997286160605188) (lf 3375433) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 100061329932322) (lf 1433647) (lf 1433647)) (lf 70922862469153) (lf 111225898279995991999184976)) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (lf 8855301943827363070096) (lf 130856783577230) (lf 207816154382459)) (node (node (lf 18144022470681) (lf 123151745040388) (lf 18144022470681) (lf 18144022470681)) (lf 66524279119913) (lf 15101272217) (lf 141304358772929)) (node (node (lf 12081004709) (lf 864777994168975390) (lf 12081004709) (lf 12081004709)) (lf 68723570745373) (lf 7852564517) (lf 3473693)))) (node (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582308) (lf 92365687947298) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244527) (lf 13282196226605860028488)) (node (node (lf 11745353871) (lf 3277139) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959233624260750) (lf 1116998268757737506) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9445602264933595545760) (lf 1675407239156768820)) (node (node (lf 7969822186296669536392) (lf 3342721) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 16174948497) (lf 141304358985975)) (node (node (lf 88521357631641) (lf 79171548364816) (lf 88521357631641) (lf 88521357631641)) (lf 136902151184565) (lf 138553499295900) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3391797) (lf 40134925950981) (lf 40134925950981)) (node (lf 32438747504683) (lf 1135001672419213346) (lf 32438747504683) (lf 32438747504683)) (lf 106115691405495) (lf 62129722662957)) (node (node (lf 6493974569610265067656) (lf 3195235) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 62126769446957) (lf 139646433067042) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877768) (lf 16712130743)) (node (node (lf 51131384569869) (lf 131948912345092) (lf 51131384569869) (lf 51131384569869)) (lf 93696104730988573316399126) (lf 2007189) (lf 70927023808625)) (node (node (lf 106113677861009) (lf 83568655351832) (lf 106113677861009) (lf 106113677861009)) (lf 67623924949019) (lf 106389051217826615441096736) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 900818886352863266) (lf 97318390243469) (lf 97318390243469)) (lf 105015642808479) (lf 17114734831)) (node (node (lf 12147990677) (lf 3342703) (lf 12147990677) (lf 12147990677)) (node (lf 106114751766697) (lf 1117024657037197346) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 141303956299961)) (node (node (lf 88521357615255) (lf 79167119032324) (lf 88521357615255) (lf 88521357615255)) (lf 31339772813337) (lf 53332287348761) (lf 116061638510497148659695712)) (node (node (lf 24741763391493) (lf 85767678607388) (lf 24741763391493) (lf 24741763391493)) (lf 35738222026781) (lf 9445746397715736690848) (lf 3408153))) (node (node (node (lf 11543904397) (lf 3490121) (lf 11543904397) (lf 11543904397)) (node (lf 61026184060943) (lf 1116992771199516706) (lf 61026184060943) (lf 61026184060943)) (lf 96718788228421268288176160) (lf 111225898279995991730552880)) (node (node (lf 48930482233365) (lf 3473785) (lf 48930482233365) (lf 48930482233365)) (lf 1378133375302656034) (lf 44535388905489) (lf 17047707834)) (node (node (lf 18144022437905) (lf 138546786877444) (lf 18144022437905) (lf 18144022437905)) (lf 66524816023577) (lf 136904298930377) (lf 141304224686305)) (node (node (lf 1324087980348203042) (lf 1008893184392314910) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115557187741) (lf 1908903) (lf 3440927)))) (node (node (node (node (lf 1171593) (lf 3506477) (lf 1171593) (lf 1171593)) (node (lf 89464347826477860678565896) (lf 1144006672784883746) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356211743) (lf 16175145161)) (node (node (lf 82208726765350394861289480) (lf 3178841) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 26941189365777) (lf 109956934729762) (lf 26941189365777) (lf 26941189365777)) (lf 55530505183301) (lf 139104933028021)) (node (node (lf 32437673631771) (lf 86868129726468) (lf 32437673631771) (lf 32437673631771)) (lf 9002857885867424759972) (lf 132506252353681) (lf 141304358756543)) (node (node (lf 88521357598865) (lf 1143993478645301264) (lf 88521357598865) (lf 88521357598865)) (lf 106115288604825) (lf 69825498701855) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3522869) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483657899) (lf 864786790262095906) (lf 12483657899) (lf 12483657899)) (lf 106115691372719) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 3391845) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62125695639569) (lf 136347495612450) (lf 62125695639569) (lf 62125695639569)) (lf 128107668906121) (lf 70926621139061)) (node (node (lf 8117288054694580748428) (lf 684626313969074192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 135802102669463) (lf 7986683991) (lf 70927023743041)) (node (node (lf 7084274890716363292816) (lf 1116976278524936216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559979) (lf 106390194929469984315408416) (lf 3375377))) (node (node (node (lf 24740152582149) (lf 3506497) (lf 24740152582149) (lf 24740152582149)) (node (lf 103915460010125) (lf 98962757812258) (lf 103915460010125) (lf 103915460010125)) (lf 9371810785588751548574) (lf 16175194287)) (node (node (lf 47830836387863) (lf 3457393) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 1144050653250650146) (lf 132504104607917) (lf 132504104607917)) (lf 7315496973) (lf 9445854497302812360920)) (node (node (lf 122608365609119) (lf 92361661366276) (lf 122608365609119) (lf 122608365609119)) (lf 66524816023607) (lf 66526963769417) (lf 141304359002353)) (node (node (lf 55528088969221) (lf 1116978477548191772) (lf 55528088969221) (lf 55528088969221)) (lf 35738221977629) (lf 7315726437) (lf 3522841))) (node (node (node (lf 148436083146767) (lf 3244363) (lf 148436083146767) (lf 148436083146767)) (node (lf 61027123585063) (lf 102259682132002) (lf 61027123585063) (lf 61027123585063)) (lf 106115691323553) (lf 141303419117745)) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12483723443) (lf 62128917192777) (lf 9445872513900345131228)) (node (node (lf 53328528793617) (lf 711647908243685392) (lf 53328528793617) (lf 53328528793617)) (lf 106115288719541) (lf 1117015867454455960) (lf 141303956250817)) (node (node (lf 12282306727) (lf 1134993975837736990) (lf 12282306727) (lf 12282306727)) (lf 106115557138605) (lf 135255904026790) (lf 3211559))))) (node (node (node (node (node (lf 872488965) (lf 3375401) (lf 872488965) (lf 872488965)) (node (lf 1499303) (lf 819747494782369826) (lf 1499303) (lf 1499303)) (lf 139101174472861) (lf 66527500738633)) (node (node (lf 1187983) (lf 3440973) (lf 1187983) (lf 1187983)) (node (lf 105015240155279) (lf 1144016568389681186) (lf 105015240155279) (lf 105015240155279)) (lf 141300197728417) (lf 9445818464106941382832)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 64325255864341) (lf 12396644407632368042000) (lf 9445872510601273245884)) (node (node (lf 35736342732817) (lf 819734300642787344) (lf 35736342732817) (lf 35736342732817)) (lf 106115288719513) (lf 68725718491165) (lf 9482770506747171569856))) (node (node (node (lf 91269532598408) (lf 3457327) (lf 91269532598408) (lf 91269532598408)) (node (lf 6789194545579406164104) (lf 900814488306286626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34638576148527) (lf 136905372803273)) (node (node (lf 82209907429036952849055752) (lf 3408225) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737416622097) (lf 1135017065582231586) (lf 35737416622097) (lf 35737416622097)) (lf 21878079559) (lf 69827109511255)) (node (node (lf 12483543195) (lf 100062269456388) (lf 12483543195) (lf 12483543195)) (lf 1499191) (lf 2007257) (lf 9445881518900173848766)) (node (node (lf 123708011454623) (lf 783709901133463576) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433594024) (lf 140202833862815) (lf 3522821))) (node (node (node (lf 11342585993) (lf 3522871) (lf 11342585993) (lf 11342585993)) (node (lf 90673421184014633310388236) (lf 95664222879778) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 140200686117023) (lf 16913400045)) (node (node (lf 29138736029701) (lf 3178857) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030849709) (lf 1117015860944044066) (lf 132503030849709) (lf 132503030849709)) (lf 1044953874766045320) (lf 113643749955258445950812216)) (node (node (lf 1302559) (lf 9371765740242601426990) (lf 1302559) (lf 1302559)) (lf 9076653869361651925158) (lf 7986667591) (lf 70926889525345)) (node (node (lf 8265006124671490523280) (lf 774704900767760412) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 138001528610971) (lf 141302345474209) (lf 3522833))) (node (node (node (lf 42333143932933) (lf 3227975) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709976289488486564) (lf 864791188308672546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 35738222010401) (lf 70926084186161)) (node (node (lf 12282175639) (lf 3342709) (lf 12282175639) (lf 12282175639)) (lf 132504104607889) (lf 1958111) (lf 9445854496202495295672)) (node (node (lf 8191210140627843072142) (lf 102258473975812) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35737953542169) (lf 12691792317210438467608) (lf 141304358969537)) (node (node (lf 99517413531813) (lf 783713199668346910) (lf 99517413531813) (lf 99517413531813)) (lf 33538661785629) (lf 7315693637) (lf 3375389)))) (node (node (node (node (lf 1409392645) (lf 3506473) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 92364077334562) (lf 57728186064937) (lf 57728186064937)) (lf 139100905906333) (lf 66528037642281)) (node (node (lf 11745353871) (lf 3162451) (lf 11745353871) (lf 11745353871)) (node (lf 8781442908838841073806) (lf 1008911876090232866) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 141300197630113) (lf 68727597867061)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93091568007182266614972436) (lf 14027399313) (lf 115457138711704186097745982)) (node (node (lf 53328528744465) (lf 79169937752080) (lf 53328528744465) (lf 53328528744465)) (lf 136901614297241) (lf 15101304989) (lf 3260675))) (node (node (node (lf 40133315338245) (lf 3227955) (lf 40133315338245) (lf 40133315338245)) (node (lf 8560118009301034123400) (lf 94564711235618) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823216672815) (lf 1941613)) (node (node (lf 88520417976457) (lf 3514795) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941055115281) (lf 131948912148514) (lf 26941055115281) (lf 26941055115281)) (lf 99135164195684672269221896) (lf 1684415537923153974)) (node (node (lf 33537319477261) (lf 6711508996) (lf 33537319477261) (lf 33537319477261)) (lf 93696104730989123407855638) (lf 1810581) (lf 70927023841393)) (node (node (lf 106113677893777) (lf 864774695634092056) (lf 106113677893777) (lf 106113677893777)) (lf 33539064487963) (lf 70925010329693) (lf 3244301))) (node (node (node (lf 13490266249) (lf 3391803) (lf 13490266249) (lf 13490266249)) (node (lf 103915460059277) (lf 1144009971319816226) (lf 103915460059277) (lf 103915460059277)) (lf 105015911243935) (lf 69826572574767)) (node (node (lf 99516339658901) (lf 3244399) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783057) (lf 136347495727138) (lf 106114751783057) (lf 106114751783057)) (lf 7315529805) (lf 141303956300021)) (node (node (lf 86441664369572614550798350) (lf 109957874368584) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1515577) (lf 1777753) (lf 70926621089857)) (node (node (lf 417827) (lf 864776894657347612) (lf 417827) (lf 417827)) (lf 1548349) (lf 8302034753247350751392) (lf 3293461))) (node (node (node (lf 9887797121271134814221) (lf 3408201) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 61026184060967) (lf 1008906378532012066) (lf 61026184060967) (lf 61026184060967)) (lf 96716463925156082222497824) (lf 111225898279995991999184944)) (node (node (lf 18143619768341) (lf 3408249) (lf 18143619768341) (lf 18143619768341)) (lf 1466419) (lf 1712209) (lf 207816020156474)) (node (node (lf 18144022470673) (lf 6711164932) (lf 18144022470673) (lf 18144022470673)) (lf 66524279119897) (lf 16711885001) (lf 141304224751857)) (node (node (lf 1368103) (lf 900806791724810270) (lf 1368103) (lf 1368103)) (lf 95509714830349899919622172) (lf 107598678076773038304034852) (lf 3490077)))) (node (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 89464347790445215167578120) (lf 1080956277062172706) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244511) (lf 13282196226605860028456)) (node (node (lf 1187857) (lf 3342675) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1135012667535654946) (lf 1450033) (lf 1450033)) (lf 9445602264933595480224) (lf 1675405039932047412)) (node (node (lf 7969822190145161576584) (lf 79171548217348) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 134702322573477) (lf 132506252353737) (lf 141304358985951)) (node (node (lf 88521357631633) (lf 1080943082922590224) (lf 88521357631633) (lf 88521357631633)) (lf 101716973658265) (lf 1826911) (lf 3391749))) (node (node (node (lf 22541666230281) (lf 3424565) (lf 22541666230281) (lf 22541666230281)) (node (lf 1342104577880973346) (lf 1144008871808172066) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 106115691405487) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 3228003) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 62125695672337) (lf 123151745466402) (lf 62125695672337) (lf 62125695672337)) (lf 99135754527527676485861384) (lf 17114783927)) (node (node (lf 85837127663781805736280076) (lf 136347495727108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 101717107957911) (lf 1098999269854576788) (lf 70927023808609)) (node (node (lf 123705863905425) (lf 1008889885857431576) (lf 123705863905425) (lf 123705863905425)) (lf 94902964506261946789871642) (lf 106390194929471084095537184) (lf 3244303))) (node (node (node (lf 900812294652559497) (lf 3408193) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 130304007577765) (lf 98961147199522) (lf 130304007577765) (lf 130304007577765)) (lf 140200551833775) (lf 1974511)) (node (node (lf 98966516727957) (lf 3375473) (lf 98966516727957) (lf 98966516727957)) (node (lf 97318390276241) (lf 1135039055815114786) (lf 97318390276241) (lf 97318390276241)) (lf 5167947789) (lf 136905775325369)) (node (node (lf 122606352326811) (lf 83565165608964) (lf 122606352326811) (lf 122606352326811)) (lf 66524279136309) (lf 66526426882121) (lf 116061638510497148659695680)) (node (node (lf 55528357437477) (lf 1008892084880687132) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 9445746396616225063072) (lf 3424537))) (node (node (node (lf 11544002701) (lf 3539273) (lf 11544002701) (lf 11544002701)) (node (lf 25841409253391) (lf 1135007169977434146) (lf 25841409253391) (lf 25841409253391)) (lf 96718788228421268019740704) (lf 111225898279994892218925104)) (node (node (lf 84626873552489231146975240) (lf 3506553) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1378133375436873762) (lf 62128917192781) (lf 2072701)) (node (node (lf 35736342749209) (lf 139646432722948) (lf 35736342749209) (lf 35736342749209)) (lf 66524279021593) (lf 123709622395033) (lf 141304224686273)) (node (node (lf 11745435815) (lf 86868129759262) (lf 11745435815) (lf 11745435815)) (lf 103916399665325) (lf 2023663) (lf 3473695)))) (node (node (node (node (lf 1237129) (lf 3522861) (lf 1237129) (lf 1237129)) (node (lf 128104447385737) (lf 783720896249823266) (lf 128104447385737) (lf 128104447385737)) (lf 69823350956087) (lf 16175145129)) (node (node (lf 82209907356971112272592904) (lf 3178845) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62125695688749) (lf 1008916274136809506) (lf 62125695688749) (lf 62125695688749)) (lf 42336097181701) (lf 16712114357)) (node (node (lf 155033153011739) (lf 92365687947268) (lf 155033153011739) (lf 155033153011739)) (lf 9002857885867424759956) (lf 1080987069898621072) (lf 140204578889951)) (node (node (lf 106113677910169) (lf 702645107035439128) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184553) (lf 69825364418591) (lf 3457285))) (node (node (node (lf 9740061028098951421956) (lf 3359031) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12483674283) (lf 900815587817930786) (lf 12483674283) (lf 12483674283)) (lf 106115691372703) (lf 59930162339885)) (node (node (lf 7674638256168252833928) (lf 3424613) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446929) (lf 138546787303458) (lf 62126769446929) (lf 62126769446929)) (lf 1044953874766045380) (lf 70926621122617)) (node (node (lf 8117414157133615939732) (lf 79171548790800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642841239) (lf 5973401623) (lf 70927023611969)) (node (node (lf 8264866511433774596240) (lf 1134990677302853656) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911276715) (lf 123710025212065) (lf 3408145))) (node (node (node (lf 42332338626565) (lf 3522881) (lf 42332338626565) (lf 42332338626565)) (node (lf 130304812884133) (lf 1080962874132037666) (lf 130304812884133) (lf 130304812884133)) (lf 9371806279240076607646) (lf 2089199)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833297) (lf 1144052852273938466) (lf 132503030833297) (lf 132503030833297)) (lf 100344827939109294114897932) (lf 9445854497302812360888)) (node (node (lf 122608365592731) (lf 94560953057284) (lf 122608365592731) (lf 122608365592731)) (lf 31339772715033) (lf 53332287234073) (lf 141304359002337)) (node (node (lf 29140078338053) (lf 1134992876326109212) (lf 29140078338053) (lf 29140078338053)) (lf 68723839311925) (lf 7852597349) (lf 3162395))) (node (node (node (lf 148437156888591) (lf 3260747) (lf 148437156888591) (lf 148437156888591)) (node (lf 61026049777679) (lf 1008908577555300386) (lf 61026049777679) (lf 61026049777679)) (lf 141300197744801) (lf 9445818464107210014928)) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12483739827) (lf 53331750363153) (lf 9445872513900345131196)) (node (node (lf 53330676293663) (lf 756683904920076304) (lf 53330676293663) (lf 53330676293663)) (lf 101717107974313) (lf 1810525) (lf 141303956119745)) (node (node (lf 1384615) (lf 1144001175226695710) (lf 1384615) (lf 1384615)) (lf 106115557138589) (lf 1908841) (lf 3227943))))) (node (node (node (node (node (lf 1409359877) (lf 3408169) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 837761893560287266) (lf 1384489) (lf 1384489)) (lf 103915996946589) (lf 66527500738601)) (node (node (lf 96217938927759) (lf 3457357) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 900825483422728226) (lf 131404458762415) (lf 131404458762415)) (lf 106115288670369) (lf 9445818463007429755056)) (node (node (lf 88520954912905) (lf 3473789) (lf 88520954912905) (lf 88520954912905)) (lf 64325524299797) (lf 12396716473473078755344) (lf 2089087)) (node (node (lf 53328528777233) (lf 837748699420704784) (lf 53328528777233) (lf 53328528777233)) (lf 136902151184567) (lf 1567320846489067548) (lf 9482770506746634698944))) (node (node (node (lf 1122313) (lf 3506479) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 94563100622882) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 34638576148511) (lf 136905372803241)) (node (node (lf 114908697059469) (lf 3440993) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446959) (lf 1144024264971190306) (lf 62126769446959) (lf 62126769446959)) (lf 21878194247) (lf 69827109511223)) (node (node (lf 1286173) (lf 102261292744708) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 1777813) (lf 9408965512754617893054)) (node (node (lf 88521223381137) (lf 810731499300339736) (lf 88521223381137) (lf 88521223381137)) (lf 9150449853405433594008) (lf 17114587295) (lf 3547567))) (node (node (node (lf 13490069641) (lf 3178809) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307602444) (lf 1080959575597105186) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 105015911309487) (lf 16108069036)) (node (node (lf 29139004465157) (lf 3178861) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783081) (lf 1135030259721961506) (lf 106114751783081) (lf 106114751783081)) (lf 2703436) (lf 113643491687329514818043960)) (node (node (lf 86440483642843358226989070) (lf 864791189114060854) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 9076626847213796245654) (lf 5839052823) (lf 70926889525313)) (node (node (lf 303139) (lf 783712100156719132) (lf 303139) (lf 303139)) (lf 138001260109995) (lf 141302345441489) (lf 3178773))) (node (node (node (lf 42334217674757) (lf 3260743) (lf 42334217674757) (lf 42334217674757)) (node (lf 8707709976289488486540) (lf 900819985864507426) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 70922862567481) (lf 62129722499121)) (node (node (lf 12282224791) (lf 3162487) (lf 12282224791) (lf 12282224791)) (lf 7084346957107568115856) (lf 1826959) (lf 2056315)) (node (node (lf 8191210140077751713934) (lf 105557411512324) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524816023605) (lf 15101272265) (lf 141304358904033)) (node (node (lf 11544101029) (lf 810734797835223070) (lf 11544101029) (lf 11544101029)) (lf 68723570810925) (lf 7315693605) (lf 3391773)))) (node (node (node (node (lf 2483134469) (lf 3522857) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 92364748423202) (lf 57728185999369) (lf 57728185999369)) (lf 1564735) (lf 62129453998121)) (node (node (lf 1302671) (lf 3195219) (lf 1302671) (lf 1302671)) (node (lf 8781505959783715651726) (lf 105559827677218) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7121298999747529801888) (lf 66528306044981)) (node (node (lf 7969714099905612644488) (lf 3244417) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93091568025198314593222676) (lf 16175079633) (lf 115457138711701987074490430)) (node (node (lf 53330676293657) (lf 79170608840720) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703145) (lf 139103322218653) (lf 3293443))) (node (node (node (lf 22541666164741) (lf 3277107) (lf 22541666164741) (lf 22541666164741)) (node (lf 8560118009301034107016) (lf 1080958476085461026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823216672799) (lf 68727060930661)) (node (node (lf 97317584773257) (lf 3539297) (lf 97317584773257) (lf 97317584773257)) (node (lf 62125695672361) (lf 136347495530530) (lf 62125695672361) (lf 62125695672361)) (lf 99135754491495030974873608) (lf 17114800375)) (node (node (lf 33537050976269) (lf 6711590916) (lf 33537050976269) (lf 33537050976269)) (lf 93696104703966975552176150) (lf 2007237) (lf 70927023841377)) (node (node (lf 123705863938193) (lf 900803493189926936) (lf 123705863938193) (lf 123705863938193)) (lf 67624059232307) (lf 70925010313249) (lf 3326221))) (node (node (node (lf 92919001391241) (lf 3326269) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125901) (lf 819754091852234786) (lf 130303739125901) (lf 130303739125901)) (lf 140200551866543) (lf 201218144985134)) (node (node (lf 10537345173) (lf 3285391) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607919) (lf 138546787418146) (lf 132504104607919) (lf 132504104607919)) (lf 5436448781) (lf 136905775554745)) (node (node (lf 86441664369572614550765582) (lf 123152013983830) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35737953558581) (lf 53332287348809) (lf 70926620958785)) (node (node (lf 1351717) (lf 900805692213182492) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 9445746397716005191840) (lf 3326229))) (node (node (node (lf 95118293082253) (lf 3424585) (lf 95118293082253) (lf 95118293082253)) (node (lf 34637904994319) (lf 100062269456418) (lf 34637904994319) (lf 34637904994319)) (lf 96718788228421268288241712) (lf 111225344864161882050265136)) (node (node (lf 31337759301653) (lf 3424633) (lf 31337759301653) (lf 31337759301653)) (lf 32439284441139) (lf 53331750395977) (lf 140204713140411)) (node (node (lf 35736342749213) (lf 131948911804420) (lf 35736342749213) (lf 35736342749213)) (lf 35737953443865) (lf 14564270233) (lf 141304224751841)) (node (node (lf 30239724216359) (lf 86866519146526) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187765) (lf 1958121) (lf 3522845)))) (node (node (node (node (lf 4630814725) (lf 3440941) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 1116985074618007586) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823350956091) (lf 13282196222757233557544)) (node (node (lf 26939175854089) (lf 3359063) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365801) (lf 1144019866924613666) (lf 26941189365801) (lf 26941189365801)) (lf 9445602263833815416992) (lf 1675407238955302964)) (node (node (lf 7969822190145161560200) (lf 83569594793988) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 134702322458773) (lf 123709085524113) (lf 141304358953183)) (node (node (lf 106113677910173) (lf 1116971880478425104) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 69825498701911) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 3473717) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082665643) (lf 810743593928343586) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405471) (lf 68727060930605)) (node (node (lf 7674638247921714299016) (lf 3260771) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416572945) (lf 6711590946) (lf 35737416572945) (lf 35737416572945)) (lf 128106595131529) (lf 139654621749430)) (node (node (lf 85837127663781805736230924) (lf 138546787418116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015777091735) (lf 6376071255) (lf 70927023808577)) (node (node (lf 123708011454617) (lf 83569594875928) (lf 123708011454617) (lf 123708011454617)) (lf 94905178124558541550665770) (lf 106390194929471084095471648) (lf 3293455))) (node (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 98961818288162) (lf 130304812916909) (lf 130304812916909)) (lf 140200551833759) (lf 16175194287)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 1144046255204073506) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 141303956283577)) (node (node (lf 105014166282391) (lf 85764188897284) (lf 105014166282391) (lf 105014166282391)) (lf 35737953558569) (lf 48934106505241) (lf 116061638510497148122693696)) (node (node (lf 29139809902597) (lf 85768618131484) (lf 29139809902597) (lf 29139809902597)) (lf 68723570860085) (lf 827427) (lf 3473689))) (node (node (node (lf 1171471) (lf 3162443) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 1144014369366392866) (lf 61027123585067) (lf 61027123585067)) (lf 96718788228420168508112928) (lf 141303419314353)) (node (node (lf 84628054144109948558278664) (lf 3539321) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 102816619602099) (lf 53331750395921) (lf 70926889558109)) (node (node (lf 53328528793625) (lf 684626310479413264) (lf 53328528793625) (lf 53328528793625)) (lf 94298575369917379513745432) (lf 136904298930329) (lf 141304224555201)) (node (node (lf 11745435815) (lf 1080950779503984670) (lf 11745435815) (lf 11745435815)) (lf 103916399665309) (lf 1958055) (lf 3490079)))) (node (node (node (node (lf 1368201) (lf 3359023) (lf 1368201) (lf 1368201)) (node (lf 101716705222793) (lf 810742494416699426) (lf 101716705222793) (lf 101716705222793)) (lf 35738356146207) (lf 16712016073)) (node (node (lf 82209907429028706310520840) (lf 3162463) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35737416622121) (lf 109957874253858) (lf 35737416622121) (lf 35737416622121)) (lf 55530236715013) (lf 16980549813)) (node (node (lf 155035032059931) (lf 94564711235588) (lf 155035032059931) (lf 155035032059931)) (lf 9002839869819446395028) (lf 2768982) (lf 140204310257855)) (node (node (lf 123705863954585) (lf 711652306290196504) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184537) (lf 1576329145255452702) (lf 3482023))) (node (node (node (lf 9740205143287027277828) (lf 3424567) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1417261) (lf 95662612267042) (lf 1417261) (lf 1417261)) (lf 140200686117047) (lf 68726792233005)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 139646433148962) (lf 97318524526761) (lf 97318524526761)) (lf 972891882211803272) (lf 70926621024313)) (node (node (lf 8117414157133615939724) (lf 83569595301912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 135802505322675) (lf 6376054855) (lf 70926889590897)) (node (node (lf 8265006124671624773784) (lf 1143997876691812376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 105015911276699) (lf 123710025179297) (lf 3440913))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 1116991671687872546) (lf 130303739076749) (lf 130303739076749)) (lf 1581121) (lf 17114718383)) (node (node (lf 47832447049751) (lf 3506545) (lf 47832447049751) (lf 47832447049751)) (lf 106114751733905) (lf 1827025) (lf 9445854497302812229816)) (node (node (lf 7010483411371519295630) (lf 95660598902788) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 66524279136297) (lf 66526963769369) (lf 141304359002305)) (node (node (lf 55528894341157) (lf 1144000075715067932) (lf 55528894341157) (lf 55528894341157)) (lf 35738221912093) (lf 7047258181) (lf 3195163))) (node (node (node (lf 148437157003279) (lf 3293515) (lf 148437157003279) (lf 148437157003279)) (node (lf 91276186993368266130636814) (lf 102261292744738) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 106115557171377) (lf 9445818464107210014896)) (node (node (lf 84628054252200188107194376) (lf 3244411) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1482805) (lf 62127843385361) (lf 9445872513900345000124)) (node (node (lf 18143888220177) (lf 774698303697993744) (lf 18143888220177) (lf 18143888220177)) (lf 101717107974297) (lf 68725987057741) (lf 141303419248833)) (node (node (lf 12282355879) (lf 774711497837576226) (lf 12282355879) (lf 12282355879)) (lf 139101174472885) (lf 66528037642341) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p58380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc82676c7d701f933ae3488cce91df180424d84f10c6219d446c879b10de23bc2558ce98a8a1b22673c6ab19393396574821a99c702fc18e4ce1805e0314590cb210435325639d8423192a11d266fcc17043533765a8880699b707d41464b1196221f52480c6f9120211da590cae901e920ce5dc883292032c844804cd981ae0cc266bc4dd0f7a3356481888299a72bec4754cd181060b0c05b4ccf8cea17b465888d6999b07441ec830e99971dbc36f47ed90b61fb409b4cc980de02ca663c8331206201a662cb590431202e46e880a99870864004821299830e3465fc0e5022932f620e895099771dac2d085d29737133433949099736242265cc77f0ba932de20d8c9c996b18bc3488cb3843617b44038cb1920622ea5b9cb7308dd32be0508005014532b620d835b08e932ae39486da99531dbc2c785d4994f177410d4ca585de0f3c184832d106320f441847c38f86086c3d1880c9947215442b87970f361e5440480190bbe086a650c0e10326043a64fc67517ba16da64ecb9f0661326e0a5812908d932662578c97960a0292647cc8f042132563878c9395f6214a648c41b0661323e1988c8d907a201260bc809182e091a645cb130435322608685270229321e310839d045932162d384ea99071b242a085b89903168c2b38c7f8b1a173263ec1a118a931ee1cb81e5045d31e60d180ba98ef1abc2fd4c7581ca30e2639c34716de31c621982fa98df0b645b04c6d858e31ae0fa822c98d3303c3654c6781ae0092632c61b18bd318e171822c98c31e6c3ea4c5f8a16131262ec50d09892e662b88b9898b7103c1484c59965616e262bc7290b71315617285130175314e072802498a30ef417e4c4f83ea0892626c43b01d1312e32a868098931a743704c4781ae044a622c3a10225310e16b82289883192c2fd4c3f8d3214d261ecb090b711c9e2ca8726987717cc1124c3988760d225f4cbe904fd30de40a8244986b22ec2f64c338cb61a12618c6af08b530be35985fa985b23dc10987a7101d1fc63e084748fcb1fc448587e498571dfc3424c298fe2309e48588a2984b139c2e94c23848a308633a8815902a307e48188d6983b0f7c23b8b230481306e28684be983323ac41ec90b1079200e21982f706891e4e3c98802982f23c440b4c138596304a3fbc7a30fed30561648c1383ea08a2608c6c9181f1e9c47b4c0d8a121312605c08518130b7c603c1b90a2202ea602c41f04fd1fb63d187ec98072fac33a4c01880a050a5ffc6c917fb1f6445688f497f71f0c45688de976f2edc2384bf98dde1c823f9c7f317ef23c441f4bf58a2206e404580ba97531f0c5d4847297e702845f8c7a30f852fbe191831f07de0bf2430c8fb10c12fb6394847497d72e8c46c4be9903e1eea5d3cba704fd2f9e35486c697cb1d3c3654be397b621625f0c5bb17bf19d45eec8a917b7237446d4bd9871607ec310822a97af0b7c1c1822497ab022c33084ea97a7020c0ff8024904b1e7c412481f9216207a5e8c43f06912f3e1c2810c921b1e9c4864bcd840a00925e5c1b7070a04525e4c8ed0d952f1e1ff875f09212f160d9810c978713ec3a58bbd977a16e25e0c43f0e492efe2cd85b8977b1b245ddcba3114d2ee648188ec851f08dc1474bad975a1fc25dbc7a710b92ed634d832297671d2c33a4bb18aa21d2c59c4baf8cea23863d388e0975b242c4754b6d87f60c8a0a4cb6d02912eae20d875108e92ea63d1885a96772cec23a4ba7904a23743fa4ba590b622ae45688aa974723c44774b81904a2e0423a4ba18166138c05e4b9f88ea2dee5bd883c970706d45c14b9981a22e625cec81f1737242c46a4b998732045a574cae910152e5e25a8b958cea2e4e43788f111b12e46205869b0e09246e00085d712352e3e170822c971b10f41a44b8b8c462e262608b878a461312145c435058208dc1454b8581c201245c1c56b021d1f063e08b8191ba21625bfc90b0fe12df606f841b029e11d43f88b7b9216214a5bcc13b02860fcc0924b77849208ea5bac18907b611c41878b7390aa2dc6481883296df07e41a44b6d8fe2242c3dd4b6b8d3a1df42b486de96d3127402e84b5160a02725b3c09d160a12ca5b2c1b102852d8e1b8802b04352d8605e801b01712d7e589847696bb085c5adc6c916b3202c5abc8dd11e52d560f2804503fa020c11482250bde0df41ca828d0522009412780e902ae02ca5a9c2b1014a091c3de8b51920620525a7c05b169b029400c87bd1697240c3ca4b49912e152a5a3c817168b2c0410d4b438d4a1b225a0c1fb04592cfe1ad8b3d8d521b2259dcb1111dd2ce6364854b11d62cde4858896966b07ec1154b3387fe1dd437f4b3189622cbe4068b2d915a21ca57ecafd0e1d2cae3d388ae9653194c3ad867c964f23743e04b2585322b7c2398b23902a2c864818854963f0ffc3ba8704963b0f7c1234b1b818203fa58cc61b09892c5e10d8b1588ea2c4e4048b1191e2215a587caf30b712c3602684c0961716ec584c7c111ba22a2583c7730ba92c164378b0391e21efa580c8f110111f9e48187e695ff0f243794afd91462bee485890890331e7c40c4af98b6a2bde3ea88f1114d2bd625a8af3914e2bc6478886e95df1a1c2f7868295db03ec575c87115d323743eb4ae7851a2b961488ae3886a08ea570c2bd0ce92b7e1e882330485) (q (ReplayFast.packedGroup 6 0x357a5d5c17d17552d8e15b8b62999b0d8c6664c75870a31d256fc29915bd2e160cf8b849cb70b4c72d4bd380862f4a2bac1b50ae936861c78da09bff0e446ff4d7985b235e2732c5091b2d241e1c5890698fb022463e4bf5859a2fd2401c37b100530560228c149817011460541f3839207ca0f8c1c903e12dae1c98b6a9253175c494491d8bae24724dbc5d7136d398e67b80fe9cc336342dd4b9d973a0a0272fcdad0d8d387e02d8e1f048939763d384b4983f3974335488389ba19d460f88829cbb237c59684b49cb707941fd82689cb30d2472bcc71068d395645585ba917f22fc2f64c3b987608ba6f0c6811bc21a12729c5990b6539461018024967b0d7c59e4bd381ca2f4a727c6a91779393603c80a09c97031c09b4e498c6a19d2723c77b0d092ffe5ff80fc9c8b111424a49098c9a1c3c484867097f72fec0524e438b02390607b85430b652c0e58180fc90df018405248098f7e23c4404886f0436005c25a4e3f801e004471ec21b165e12d271dc62f0ce938e600a800d160938de5818e1899930b546644e3597d619b22bac5170aea1732719c5530b322be657c80fc9c6333dc70c4e2f840217ea716c68f167e21d643a85ec8fb322b43ec80fc9c5703f42a486c89c53165c2dc4e2795ee37023cec79d0031389610286b30691388e1158e218046044a70fc81b17e2029270ec3cd02812cd61be8b349c37155c07e4e1981fe14f407a4855909a2152055ce17015608b268bc2f7064122be4578d1701fd385e0fc80249c2b0b5c6ee4e138b0216ca708c3cd0285383e28d80b8909b240c4264e0d8d6630e2705c0a3099e026a704c0a51c0f13542564e0598d21f6a701c8070435324e23a8c930e191f5605287bf11e21f5440480f50026086a6d0c2d31b4138061cf877b0c321b8a6ffc1a9019a04426fec44502c937ee42c847499a71b24669870a9bf311d4649870a9bef187417082269beb10f40b24df38efe17423dbc8a10f6d37c607e8547095937be2b486e29bdb23c443784ac9bd716940b24de989fa16ca6f3c607196537961c183489bc7115c0b2483591e220d26f0c7750c91377e200813e9bbb18746edc1fd04593766154864d0ce5375e21d84330479375604182909ba70e346d44dd1883a0d3c2384dcf89de06246e04dcd89e6126c6e5ccd7014937263a881911b8f19d45a4c4db0149242e4858b489b8b012c2624c3d8b2e30f26e1c3ff06452f0e2ad8bc29b8316dc29b85ba989f0afc6274dbf893a36f625a8dbb8a7212ba6dcc4ff014936de3a68cac9b6b1d8c3924db3805a13fc02c8b05960a02923cfc79f10b136c62b784be992f325c2594daf8a7e12aa6d6cb57096936ae324867c9b531acc3714da7896a369659782149b470b8c3424da183ca089a483c6b303f60d1a443c6f909ba221c4834cb18bda32c44364d9f85ba1922582cb0509693676481888309b9366e10285fa96d313cc0168b68942724745094acd959a26de0008934923b000448e4917936e000448b4a8f951e24a600089289ab70f3c6ad4897852a08a22a5c54b112e16d244cc8990a952bf62cb8afd0b71366614a822c9b2f023c6944d9585c602ea41fc83f11e2208a6c9c1931ad1341e32d8d069b2307d46834d8f81f2001c07e4d8d96120292613c54b0b72225e61388969b170bbc19647e582fa1f942dc4d898966002c2554d8782ea11d26c2c4cb0b71360e0fa809105213606399866a9aff1c3c484866c9afb2bac07e4b3782ea036c59b4d7b8662306660c86c89af306b405e4b3781fa152c59b87d09aef2bac2584d75965e12ca6b9c74f0d9121ce40688ad10e635c625884c909652f8631a857f17c135be21184749adb0aac1f084769a7b15fc31d8d3d0b7535ae16a8c7a9ad3033408648db8836037c0a7479f8f3e236c33a40878592021a592c3d11649359e2dc8ba5974a11d26b2c18907b62edc2dc4d638bb619c2043c0870165358642d8474976f2edc4574b239646091a6afc41903de0a7c1088b1308d9357610d8ae901fd356e42984709a4b0f6c0618d249ab316042dd4d578c0618c433a4c8f83de0a5c6474d55991a08426a9c5490d8d35463548d4f8d9217743624d4b8c0e352a6a6c5e30d81352e347836b0d95352602f82409a8f348407d479b8f361f5407e4d4583662e826a1c40304d12ee62a085b091771d2c6674875977222ea3d3c7a710e922fe46e88be9a8303fc581c0a516061f5269fcd2f01fd34f64548d3b89ba221e3cf8886969700645a5886c9a7303840864d37907a1f4269ac8a50b651f96614814e826b109c2cc81710236037c09a87e5029534ce68782169a6301e40a74d2f95d612d2696c085017534ae1ff84969a53168c2754d2797fa1b1a049c09302c902f603780bc9a4b0c3c68f80f89a470b7c05d4d21861e347e5b887d28f2f05bc1ed84768f2b1e5c3ca80189a3b13b405b4d1b8042007405d47a38f4621cc258487191ba21c268cc6071a2923de47b80fd1a2f1e9c3ed4d158d1e1b1a689c0e71719344635e86749a1f2ba407e4ce599ca03f2686c18b01f9342e20e833099ab137466a88069a131104683c0930521341645687d89a071a94680c68b0d8133fe2ea84df0b9d33f61548cfb80f2028a67cc4b30bbe12b267bc01916961f4a67ac4dd19aa21b25abcb5710e133ce46c867499e32cbc10d4cef879a) (ReplayFast.packedGroup 6 0x12c27c0ce950d913dfe4058bdb0bcd3cd60608f349efb036c07e4f7b81ca2f2a7bcc6e50be21b7a7bbc0650182398a7bac06501823dce2c088c89ee318b47b7c68911653db62bf87411b813dae1018f698886197c1484f1589f63c527b3c5531e16320c3ed84b30a8e03f27b2c387087a039c7124f6384060a42676c35d01ba33b27b0c02119113d7e06d80f89ebb15b41ce822d0bf2130c29786e09eb70b7c1ce86211eb301146ed4f578fae03da7aac69d06453cb679685349973145465c4f538c622eca7a8c38303f2344a7a7c68f11e13d3660b82109e9703846444cd59c06086c0958cd49e9317c43724f47824204f26ddc6091b763cca7a2ced704553d0e0db8eea9e832f742dc4b0f8b2e2c3a75bc2ad1d6d387e0e98e1e9e7f02943de87c5116623846884f3d8c421abc3714f3b81a2044a79cc77b0c321b8c2fa867e9e6f2fec33a4f3581b603da799c60909692c1601686051609335e66b809c9e6316345b24f2f814a1efc5788dbc9d9b16147664f2d8d121b1a795c2bb0056076c30187c29e531b94793c52f09793c9610c85e104213c8e34788b29e373c6c10b4f21873e1df40db86e50a56175278fc44305213c763e2859918b13c6e2f586c69e2b1d2c78a4c578b2e315a78cc39b00923b5278bc2db00e52d1e0e98b4704893c566418d890a7e15145de4f1396a2091a73dce3f1e1639ea404ce3f10120292788c2ad0435320e5788871114e23cc6414f0f8e8a1622786c53f0b713c2e5958c0f19052db61c781e516d93c263a585b89e0f2c9c67e4f0586460c841bd82fc9e07029458187c50a863162780c38f1da93bfe07281129dfb1a643824c638c3a318a77dc0451a453be634f85349d9f18647674ef788161c1277ac49f1c051f0e3e180a49de7033c6504ef18ade012c2614eef819e14d2746c55b0e963a32776c39f0ae2033c0d48eeb8222007408b4ee98d3a3b9e35986e09ce310343824e3983160dcc2b08e3901fe3a3c3eb80111ce13b962b581ab019e045a771c0c716993b8639d841d1bf10fce1f984050de13b7e062836d01fd3b76169848d03d63b6e34e86e49db308ac1168ed785a607aa57acaf50b653b561708ddc9da71b8c29286dc997f0e2465f4ed1809208b2767c7790dc92e6e5cd866c9c1f0b947074ecd8c6a1cfc4414e818e6e3a02765c4b516ae1b2a764caeb1d213b1e03b80249d5b2fc40514ddf8a2e3ab2142c285004924160378dde817b069c05e46f9920a1be2762cebf04353b0e1d0822a9d830e8470a4ebf975e203a75ec34f17553aee25a8b930cdd08be117801f044d3ae63ba8d2a9d6f016c0e982449d6b20944544b2588262c92759c043036602ea758c0790542028a757c57d0b7522be45785b89d5b014405a4eab8c7219ba754c0630c72372a753c3a10dc13a9620287049d47011c28c4ea185ca06b405c48cf8c3e233a74fcbeb0d85380e3ca8e029d3b18cc0f088b09d3706e43be85d49ad3069c6b44e99921a1f6a74bc6cb1d2b2d6410d4e938ad23a0a748c02f01fd3a3e01883731a7d3a3657a85b09d1702040ca80b48bcf086c2f386749d1310cc0924e87811a00926c0c60d1b013a1646286149d070e743be86e298e3389463889069d03108c6494e7f896a2d5c5f24e7d869a377273dc7c5014939e632387028af3187c025857909851bee37d86ff081a191a73bc13d027610340394e7580ce074c3ca47e98f221fa2739c7bd014939c659380a49cdf145c02384be9cdb013445c46258a2a1de4312867c9cd7006c00f828c9cd30ab410a4dc983c218f44784d5d8a2a186c25e4c358e9a19d2481c0d901f523f62f6881d048d09a6037840704d123ee3a686ca91f3036407e48f18f3222c228cc61b0a321302474c0630c7a3672473c487064523760c882b70149233e2b684bc91931e4443c48c38ee20ffc37e48c186de0ae40c78d5c917b0ae410d48b98ada18a426148b7800a002426e88b091430af46e448518eea125a001c8510005213e428884e8f9f21443e747b990a21ee23d7c8510f5d204e428881290f7228443d478f91421e3a3e6c8a10f99224e467889290ef233c43b478d919e1e323ffc8cf0ffd219e4678866912323a4448488591d222123c5c8e90f15212647488488ffb23a43fe47c991d21f22416c8e9105921964748864911f23f4447488191fa2202263c8fd098d1f7e47e87de911b23ec446487f91f621fa3d0c8fb0f411e2647d8788916b23ec47c48ad91f6239a44fc8fb1191217e47d889e8ff323ec3fc47dd91f61f723d8c8fb0f6120ae47d882a902323ec40845ed90be17b244cc8ad1131137645684dc8f3322b43cc479d91ba1e7244ac8f111291e4647887909167240c61a45ed918617b2458c8c10bd9225645e85ec8bb322e42ec4893916e1762448c8b50bb1223e45985d8911b22c42ec451f912a147a444c8930a3d2216448851e9103223c28f487f911a147a26ec88909b921e644284dc898f21e4263487d9102131a43dc87f098d21de43e84c68f4b21ec26347a190ee131a00cc7a500311e663d080188f231e6400c40038f22000a3c7c78f00051e363c680028f171e2c00147898f12000a4fac91b13e92d5616a8b549c67036c7194e67857e31aa5f0c4f517c1328e0ed8ca299c30da46704ca588223292477c55511dd373e2c08dce9787182c5e14d5f86ae))) (q (q (ReplayFast.packedGroup 6 0x4498812f122e010c7f08fdd1152202c02b8fe3125602ac48e8fb985723f52055c5d7025e245c09680011262010c7f08fdd1152202c5ed88a7174624bc7f380571fc624ac595885d0ea207f4055860b136e0e84116822b052a0b5423b891f03d60f7c5cc81a7123102ae0fe8fe70bae000402b8fe3125604b449880431fc21d447dc80ab124a2cfc4db83a1045a08ac16a80b1173207aa055c04301ca0e240554fe78bae000402b8fe3125604b449880431fc21d442fe8fb91fca24743108935167e249407283891c2e02a46444fe58392071c15c82129f7304b42eb8001126213ec3a880571f723ef67de86749fc7010c0e481c70a1a15bc2628fb9171617f4109891c9fc3175c000854d125e153c2a8892b136e1eae30f8c5c825f04b42eb8001126204bc2a9892e825f175c00081c9038e3f74454880b025e247415c82131faa3eac2fe860d125626dc286856d0989197e1648290825f07f47ee8b2b10ba229c630812d0bae000449887510cbe11d423b840f025e246c20f8423124224e404182c91f460a42097c1fd008a015c2eb80010102009406b80e701f224940978419123224840ca80868cbf07f402285d7000204b44988fdd125e229c5fb8c6101d61d4402b80950392073414a82a70566248404180250166035c07c87ab01ce055c4928d91065e1aac32f47ab88be175c0008931123606fc2cc812700d61eac3d687dd0f92032c7ef840f08460a4432fc65f12713f7e595885d11462dfc238814b079e047a7eec12d0bae000449887511fb724b47ecc4cf09b216ea7ebc2a70ea207240e685d70002009406b80e7124a10645cf83289703072c0e48b8105013f560e481c70c1e084a7e3c60f0392071c1518fc70429369e01d8da698b331643ed4fd390b211ca654c56919513f46090813e9f97085c7e3c80d165a24b47dbc4cf09aa12d27d9c8e10cdd383e2b4869d1d9d1f663218aee825b144402b85d7000204b449987d91f6e248448e80830cae0b445b080b7037206d40d18027008e24a448b891b12563e9464dc1690392071c2eb800109d61704497868501b6155c2fe8d3295d32ba410b47d98bae0004096893300ae02143ec892918df06e470747d980ae175c000812d1266021420a85110caa13ac2d1891b125e31bc05a8027008e010c7d28fab1256245c406855702ea036c3ec4c6f80ae175c000812d1266021420a85110caa13ac2d1891b0b4224e4218892f0b2a24b40b481b5035e245c48c80db00d2247c16e8fb3016e203440580271f4a34143fb8859193603d220ac511052a2d8405b81b9008a24a414f891c825b02147e3880b10b2201440f880716a231bc0d1891b035e24642eb81b5122e05a402b8511025a24a47dc80011f7a24b4034891f1f9e3edc490891d04063f2c1b7892707a610527e7c1cb0392107c1408fcd8c96193427585a112713f2e33082c319a208dc73544158396071c2eb8001048611b448f840f082a0b0c1448fc9846e249a7e3cc6f035e24642eb81b5122e015c288812d12523ee400080851f663f1648f8fc380d224b27e0c74d06e611d2637c0570a2204b44948fb918de3eac7d4c085016931be02b8511025a24a47dc81cb0392201440f8c6f123a01147db8faf016a246c03b8c0498df203c47080570a2204b44948fb90002175c63789371f7a3ea4394876f126a183433a84cf12593ea64078511025a24a400085d718de24dc2c58207181e198c2eb80011f4217542e88935125e15342b3874d0c1a0dc459f862b0d92249435182051f2d04b600085d718de24dc7de851100ae072c0e381b90eee2d8414a82df05b2247448f8fc11f4217547d48935125e159c2b58527101a201c49589171a0a2d4401d837504860f345b28919025a04bc70c4fc18b1e3efe496806912313ea60e481c70bae00047d085d5126a159c2b5860d1256245c01d821498df144402b85d700023efc48f8fa9125206e46374fa980ae14447dc87470bae00047df891f1f7a24b404284cf1f522d8405a82d5008e3eac48e892b101e183c5d74fa98bae05a40da81af122e24641f18fb3101621642398fa908ed3ee615c82a71f713ece2888fab016e0b547d9891c9f7f3ef428880570396071c7df892905660f84121881716023eac496808500d202d40d789189f7f3ef428880570392071c2eb800103722d8414a82df123a24b404284cf09aa02d401380471256183c10a880d101e2cb447084b50cea15343968cbb12713ef626d892c9f770b943bf8aee9f7324747dbc0450bae00047d689209f6b0f8c23b4fb386de3ec60e481c70bae00041088213007617f4495856709893ebe04081a301693eb604182c9016d3eae0e481c7004e01147d28211123924b62eb800112593ea61a685d7036a068c48d891708460dcc1b78939136e24743b185691e793e9e040891a9f4b175c0228043123a0dbc48b49198bae000448c4fa38bae000432f89209273175c00089389f4315a43b785d49f3f05d46874f9d8d523e6e06e832e9c4f030c2c08e2701f13e660e581c70c7209127cbc4e50bf53e5606f86a906653e4e1488293058208ea7c8c58b0ad2172a611c2b50396071c31c806318452d061c18b409f1f1da432985130d093e36202840300e93e2e2a981771ef93e26250806703c200627c3c63b0d1622ca7c2c80d1f07341459680fb0a8e) (ReplayFast.packedGroup 6 0x114023801f003a010c48e892b122e15741ba835d136e24943598c3912423f1c49986190caa17ea574c0ab1252175c000805715d224cc2898ff295d301a41a680ab1252175c00080571f8624d47ea891706ea0db448e892305be30ec7df8ae89fab175c0008935069a06cc64481b30bae000401080e50166249416f835f12393f0e09685d7000224c47f08069069a02ac4948f5b123a3f0c16689211faa1434058892b1f8e245c6448b9901ca248c7fcc35112493fde7b2891a9fab021400085d7015624a47e182cd12423d6c48e812d12623f8402b80b503663f5448b4fc3810a3f0a7eacff512563f1e01d8fc69f8702ac4948f5b123a04b42eb800112623f840348057016602dc0d9850d122e24ac1ae803b1f8e2494490820508763ea6330829095d3079448f4069815624a42eb805715d2245c0d9804300d224745afc2df174101a600085d715d2245c02180ab1252015c0d98069125614347d440698002175c5748917008602ac4948057036604b44988ba1052a0b9416c8933123e13ec3078fd5101e238449680ab125204b42eb80011262136c034867512321d2c77689b695d302ac494812d0bae000449880570392071c5af891f05b204bc4998fc3010a2e8405b850d12563fdc48e803b0c1e2ba47de4ff78bae00047e18057015624a45af891f05b2021405b850d12562e840d6891902d224b409689311fc204bc49981fd1eb6009449a80d70e96182c7ec88a71f9731845d180f90d9602fc061868916da248a7e1c5d70002015c0968931015624a45af891f025e24cc0e481c7004e0114023891d125615743078fca825f0b640e481c70bae00042898b611f8624740978027008e24ac7de87d71016085c2fe8611136e1dec7f8c6550d0904be16c8513025d3f0e2898045025d2d7e5af891d1f7f02140558929008a0b7c02b8fbf01652d7e2eb80011f862d7c01d892b0a1a02147f84ff58ada187c2624ff180ae02ac49480b51f7f06b47df4b5f80ae3f0c7f8812d0bae00044988fe1015624a40e481c7042220346828b2d1f7a3fd4286892b010a2d7a7fac0571f513ef62eb800103423ef27f9c2e5025d3fc62eb8001055e0a5c49989211f8b144c7f64fc3815624a40e481c70bae0004013804712563f0c4068211042e0a5415782970bfa18444998921136e144c32b8e469f8704b42eb80011262011c495855d0036009c5968b5f9f8602ac49485d70002015c48c892d1f6e183c49983b58a263a82055c12d0bae00044988057015624cc28983b5004e0114023801b003e010c7d2891d1256245c2ae818f16be2464683880d11563f1448f82ab1fde24b427584cf09b216542d94fef8bae000432586530cae24e4490873d1fd310845c04fc5876a3e942eb8043122e04b40008931008e24ac0138057015624cc00d801f008a24745af89191a0e2034682851305ba2d840ca8fbd92363a2e7c5892e9a0f144c22f81c9038e175c0008211042e0a5414f82ab0bfa18445b08921123e26dc0ca865705220a3434285fb046e1d84359845a96bf04b42eb800112620ed40218917031e011c495855d008a24747d2801f0036009c05589330a26117c02b81c9038e049c7de8b5f123e0b745b0892d0caa3f6427588a91016084414f81bf02b6341c4904b5f9f4a0aac1ef8b5f1f550ed62eb8001015624cc289812d1262015c7458fbd076a246c04080b705ba3f127dec5d700021d3c3a4873d136e24dc49c86191652190c7e243b58002175c02b80ab1266144c7f68921083e04b44988e8b0312072c0e68fbd069a3f8c48e829f06e20d8c1ab836f136e248c4928917040a0394359834705ee249c1e9811b08e621541da4fe383fa318a7dec0010bae015c05589330a263fb4490812d12623a2c0c48fe11fc63ef448e4fe3883e0a7c7f184749d1700042eb8057015624cc289812d12622464745891b02fa3fa27f6c08305a202da7f4cfed1fd2247448c812d0bae00044988fe1015624cc2898057010a24b405b80b51fb20a541688195034e2cac490891b122e217420f836f08e93fb67f4891d123204b42eb800112623f8405589330a26015c0e481cd0e521d3c39e89b71272186435786530d0a0b444968921010a133c26c85fb016a13ac10281a70b2a249448b85b3125e0d5c06e8419114e3fae5fb83289fd3175c00080ab1266144c02b8fbd85c604be04280b6815704b42eb80011262015c0558169031e06240be89171236010c04080e1016602d414a84ed0a1a24ac097891d1b2707f4012412f92321d44307812f1f72203c4708fbc825f175c000834d06c6364c49140ab825a175c00089310ea202ac1a68fa51fc204bc48e82b906de0dc41b18357122e26dc4918925040a03943598e25068e35a420782f71232249c1e984731fc7216c4558fda825f04b42eb8001126202ac7d28fe1069a07f40978fdd045a0b244908fe3136e021401280d71fce3fa42fd865d0ea2072c0e4893908420a04496882711563f627f4c1cb039207342eb80010d461abc3598939124a1084140883f06653f9e325864d0bf61abc49c4fe38002175c055834d1f4a07f47ee822d04560b540f5891f06e60d6c48b892501ca35a47df4fdd9f4a175c0008621126a0dcc1ad8917124a03940428e16825f0d342eb8001052a0acc7ac8225123e18840f2893506ce248a055c12d0bae)) (q (ReplayFast.packedGroup 6 0x144c288850d126624c4495829d0e96408c3058025123e035c07080e700de245c492891916b2060c19488299e162112055c1fd008a0a5409489290bae000441489330a26318c30e8c550caa02aa414c5d7000204a44948c0b12624054811892d008a07f401281451eb624d414a81c9039a0a743a5891f16e6332448c81710b0216ec4538bf7125e16647ca892501ca245c5ac882896e705142eb80011eb624d40228169036606b448b891916b220a42cc892e96b3175c000834d06da105461d48298bae245c81180d703fa01140008fc301d2030c5eb841583ca248a14cc5d70002103c218842b1272249435a8de4825302144148129053e247414a81fd008a175c00082a7126618741148299123e2d644988511082a097c6254b07810231e2414c41f1f4e2dca094c085187220a4486882317ee04a47d285d700022d644988511160e13ac32586550bea17dc2f7865d1266009449c873b203e246c1a685d7000224bc2ce870f0d4a1aac4db89250ad2039437089170d3a0d944914b07925a30e4414890d11c204a42eb800116b224c42ca85a1125e24e458389330c9a1cec5cd870f0bfa1a8c35590191f2d2c1e7d2834d160d30e60948fa5069a175c0008b59126214440e581c904fe01dc694891b1f9e24cc583cc391fc62472094c5d700022d644988511039607240428b07122e2dcc808891b02ea04a4140864b1f9e24cc818847510b2202c7d58fb1123a07f480550318a2213ac2d089390bae000439487370e6226dc49b86190ad21a6480086850db602bc35985f9203703a401241298bae2c1c48b8001125e404448d80db02ea02145b98b59126214444138823104a34143fb8b0110b23eac7d8846d123a2e2c495855701f204a40a585950b3a406a817c65d127104a605f83cd023204a448c81af0b1a04f2808c08516e6175c5838917000224bc5ac89310a2234a44118bf7203e404481789249a53072c0e482810c9634a2817c0850bae00044978b591262168c0d18de3127214442eb800102c2059422481230b1a17342e8854d0ad2159c394893512561a945e680451f5624744078deb8c2230426f1c5a51bc52dce2eb800116b224c42078419083e1084492891b1272039c0d18dea960f02142eb800116b224c40da8b07081e106420f8421124a246c49c80e71bd52c1e2eb800116b224c42b581b5008614440e381cd160e246c0708b83017e033c068852d1232248c2ea83db0e522dcc1844b07810a010c2eb800116b224c428881b5017602d42b5892f00d2072c0e3902d108220644128fcf12660b7448f807504820f842c68b07126d40b60e481cd0bae00048158bcd124a037c194502b839207342eb800101ae0394804502982ea036c0a75009865224925acc5d7000240240b481891232063c48b817d1236020407090291256010c8118c89019e24bc1a6810f0ae224d43a780250392071c2eb800103fa081448e8925053e18441098b59167d40a6021850d004a17cc813c56f0989402680490158bae0004812892b008e13b449684f520294096277892ca047175c0008fe1008e010c495855d122d40262eb8001201224ba810c3291a6e03e280cc205124940262eb80012012247402281fd1fc240644998751010a009481085b90b32246c7eb80e701c224941ac8916a043402448e804503fa175c000901912660a9c3a88fe1010a009449680691152229c40c8bf71f32247c16a901f1236359c7eec34d1fba3d6280fc0d7039207342eb800101ce0384492891708320d64194501d808a3f842dc85950b2e406e49c865d09d54066804891d03fa0114289900b98c60b8c30e900aa02f18b434050118392073420c80dd0651402e04286550176009427585fb02020cee0ac833b01d140262eb8001053e40247f0900b125614347fa89352022405649990138c362e1c28c501186e21d3c3068f0b101e3f92805c29f20123f842eb8001201624cc3a8860f010a24b48068fb906de0d5c48b8925201f03945e6500d901a203c45588e10b76135c33a500b853e01a40e581c9038e175c00085131872402c39487490e7a1d3c49b8939136e1a6430c86af0db62ca42b8862d0c86245c48f803b048a3374108500b98720214289865509d6165414f90091fc2175c00085b911522cac405885d201611d420c89249873175c000834d06c60dc41b78357124626dc48b89250ae230e2805c29f20123f840e481c70bae359c48d8211042600ec3088917136e066c2b88cc0a013175c0008027008e010c7d28fab1256245c406854f1a0a2cb445580fd0a86151c2d984ad200f13444965005901a203c59688ab11c219d426b84d31b5f36bc2d84d67883e16646b350038b4213aa7eac58b1fa940062c585d49fff047c3ef88ca9adb1d241b7818f1ad93ff62d085d09ff715a47674ff3839607240e38297042a20344038b2d16a2091426684d309693ba677488169f2316847c84fd58a2215a43b18fc78b42172a729c1771ca5205640a86709cab3e6427a85811caa206a7e1cc5901f131a6634880e9b4f07240e3860f0aba369a5cec1cb03922e743384d1f9a3e03fa7dfc2dd01793ba641a830a987318647744c2982e2046c57bc59b091630a40a54ae9910a1e92100c2011871122e39c8bbe825b03e457b8fd88157122c3424069825a175c0008931015624a4034834d15d2) (ReplayFast.packedGroup 6 0x3afe32b808305a2080c148828d0176056c7238aef049e01d411d81af1cab113c2d44e4782b6170438d85a89c8b144c6f2c0472025369e2b384bc9a532b947354c2197ee229a5d9c7590dde1bfa5b9c2d916bf01bc5d04b598c162eca130c0d9065104a61728e46815713d480640a98b0216da053c0690bae00044908129125202ac130804503fa3d6c16f893516e613b428985110a1a24cc498892b0c16408c0538169036606b405489171232009406b892d0e96175c00085811caa16ec48f88a716b23f2a053c5d7000204a449482611eb624d45b9851312661444498874b20461434495860b09da0b7c0fe804500d2029c059892d004a2d7c48c8cc9123e3e6431c8c2096bf035c49685d70b022d7c0c18171122e038448d4b5f925a07240e685d700022f842dd89371152229c7c68bdb17ee19cc32689390ebe125c24a834d0706103c80440a7808a029c5af4b73825224a41308b73010a3bea5b9c5d7000204a449482611eb624d416f804502d206e40d981ad034224c448b89191236408c5b985fd0bde1874311893312561d2c27d8085016e34a4454887117b619d4275892d00ea165449784d316b22f0c2a284aa9a53175c000901d125d2dce16f8045039207342eb80011eb22d041a6838f124a248c06c842b01864082130c1291252175c000891d04c22dcc499882985ca144c04280bb105202dc0d6807496e7247413085d700022dcc49885111a6634a46d3892b09e224b26d3c2610a2234cc0948929037207240e385d70002159c7fa89351b4e084c6bc834d06be245c61c81149b4f04a449480690bae00044038b51010a02ec16c83f1123d34ce2eb80010c1e18346994d2984c234a44964d798392071c2eb8001042a084c01d83751a6724ac7fa89b69a531444094892900d2175c0008085180e3f3416c891f1f3218e47d9881c96e724741308129125207240e385d70002408c042892d202a2dcc49a860d0e9634a4699821306be24945e6837501ca245a699c0690bae0004403900d16a205a47cc80bb05b2247a694c5d7000224745b989350e96183480a892d0392071c286892b1a52245c01d8da7042a134c75f4d298bae00045b98935202a24b48118261025224a40d9874b0c1a07240e385d7000224bc8028213069a0d7c6448c3981ca24925b9d015125a408c1308129125207240e381cd0bae00045b9892b0c1e30e426f84e11a52245c0d9839f19122e6406b80e101ca248c48d892506a210ac1098c8d991a0ca2694c60f0392071c2eb80010076369c10a84d109a6203440788ab11c219bc33a892f0c9a1ca4729893912361abc63cc4450e4930e62eb800104c22dcc495860f202a24b40429023025224a403481c9038e30e448b803b1b4e08547f984d1101a247c59688ab05b212cc05d892f02d2312e29f85b2987302140d98eb3016a0b64776807496e714347fa4261825224a403481c9038e175c0008027008e24ac13082e505b224cc48f860f042a201c5a883f19f3224b2130c5d70002011c495801b004e04a449480690392071c13089330c1e08544038805101e2d4440f88e107e224c428881b9039607242eb8001125a13c47cc891f1f9a19bc1408b9b0c6a103c3948937080612521f8c1c9038e009c2eb8001008e24ac13089330c1e085440788e1101a22ac5968043122e04a44948069204613ec25984b5125a3fcc26884d3123e19d439487390e8a24e449b892f080614fc72985b3123605a472242618bae010c48b8001008e24ac00d8027025224a4289826112620fc432a84eb125a1a14340812f0eea192448c806f07690fc62eb800104c224c42898043122e009c09489290392071c2fe85ef042a203468283f116c2408c28985d70086245c00080471256006c0138129125201a4275892d025e3fcc48c806f123d098628985d70086245c00080471256006c0138129125201a40e481c71f761dfc496865509d61a142d085fd0c3224bc49c8215126a155c40783750d4a3fcc607891f0d92190c3958936815700042eb8921025224a40e481c7052a0214055891d052e0a8c48f89330a263acc48b8829004e011c49580ad16c224b40378655123213ac09789311f761dfc2d182610d0a246c49784970bfa05ac06d8557069a34ca097c5950a2607240e385d70002408c81281830b0216cc454880b025e17f430c821706ea24d2097d0250bae000434287290ef624d449783750c223d9a056c01d003e175c00081b9015a24c4097834d06d20dd41ae8923136e24941fd877b0d66389430c86dd068e375c18a82629053175c2898eb3122e000405d8d7902d206e40d08919126224b480a90230caa160427585950b66229c63083f11f1e16a21f8c5d7000206e449886190c3624d4495837500763ef2055c295025224a42eb8001008a07f47ad89350156103c414891b053210c4215842901ae24e449289270d6a2d041c180e517ae200c30e8623125e245c0f58923126624ac2b08b5907e2123c2488169037206b439489311232166427d80c31f8520a62eb8001025224a47ad893503fa011414a81c9039a068477d80b3125e13b428985110a1a24cc498892b053a1d2c811860b004a247c06b80e101ce01bc48b892512322d64354818310520cba055c5d7000204a44948f5b126a07f4022829503920734055891b03423bec059892f09da)))) (q (q (q (ReplayFast.packedGroup 6 0x29e16080a69fbb0e741174fd5907a0cba7e7c52b19fd3f3627c892c9f97103c0e581c904fe0a0403c864d1236111449c4fbd886610fc3794fb98e0a1c0c3af86f29f67246c7d8c0e71c2d3eb6614892c9f570f2409243f587ea0bf27d3c7770e09090e31b83e704853e963778722998f0c2c66382109f3b06147da4f998c7e34ca1f5c1cb038e017c1f5824082c704840b14f8d8b1614d27b3c73f0ce93afe2bf85ba9a67072c0e38d329cab0e743724e0d914e1efc0c68d879fb202926bcc58d0a69356e2c185b69a931cbc2d84d3380c6091262dc40102851a1e34384e10cfd30a60318f98982b072c0e383df1a9130260e581c700be0f941204bd78e7e0fc634686ca851f07240e68f9c84c315c408b41bf8c1a0dc47f240ad8176069c03a40a7886a0a3a034c0ad014e01a42eb80010106080c49981bf123a0fc402380431256245c13089291f4a0ae47dc880710162d4442c892d17ae19847cc8925123e0b0c148840f08aa114c49c891b0e76361a5ebc261125206fc48e80ad0bae000449983f1008e24ac7d28fb9100a20f44038b510572010c48b80a70406020c03481c9039a24b43308f99123e0b0c148840f17a70ca45dfc0dd125d09860df891d015a175c000893307e2011c495860f0086245c00e8027014e080c04181c9038e0734166871b042e201441e86611a120a4448d840f08760984492471b8bae00041a6835d06ea249470689b687e32efc27685d70002029c04183f112521c6c498902304060b347b48939015a24cc33080251a120a4414680d71236103c21a892704762f4c5b98c2912312f4e00085d707e224a4053808304060b343308291086a249c2078d091236009406b8bbf09da1c6c49890231ed224e4056893302d206b457b811b12312efe053808307e224a438d8203059a3da405d81a10b522f5238dcbbf014d0fc605385d700022f4c498851107e2198438d4bd3837e247405685d7000224cc15c8bd72046305469983f102d2302460a81bf123a02b42eb8001126634cc15c80a71fca35e45e94c15a04606fc48e80ad0bae000449982b917ae029c0e481c709da1434495860f182a08547f2803b17a70d5c48b8bd3124930562eb8001125a40144974c09925a405480643f1837e247405685d7000224cc69982b9014e020c05d82c3123e0fc440b8b011fca35e41b18371122e248c5cc89b687e306fc48e80ad0bae000449982b900d20fc238dc1bf123a02b42eb800112660ae45eb80a70406020c0348169035e06d448c891706de3ec438d880b123e21641618c5b08e92f5e05685d7000224cc5eb89b7181224a43a887470e7624c449b8fd51271302605685d7000224cc053820301060b347b489390e72301c4984bd7815a175c0008933014e020c3a6874b125224c45dfc2cd180d06fe05685d7000224cc0538083008a06fc4948f5b126a2efc3a58c0912612efe05685d7000224cc2cd892b037e24a47ad89350c16356c05382c9008a07240e68bbf18da2d041a6839b124a245c49786a901ba30641974bbf97ae175c00081bf12523d6c49a8d5b014e0b240228203010607240e685ef004a0a441468d0901ae103c21d8443086a246c492893916ee08ec3538cd101660ccc276851102d2210c49888ab177d2f5e0df8929014e0b2402282030106305461d8bd70bde0e6c0128d0901d106fe6ad80a70592011405685d7000224cc1018083039207340df8c15187617f42f78621069a0094148893501ae0cdc207874d124a0ca44228c0f167e24ba0dfcd5b0bae00042cd892b015a24cc0df87511262144472a4d5b8bae00042cd892b014e0b2402280831fc224c428880bb036a245c683c557125d166e02281f78a1a2e2a0dfc0a70592011405685d7000224cc10180830392073449686611b0613c4012828d081e035c6838ebf126207dc059816902ae06fc49c8455089e2494493823b0652079441e8d5b124506fe48d81690bae000449880d708be02b449980a704d602542cd848b0fca229c03e8bf70f6a1ecc81587c90fbe245c0df8fc3024e3f7c06541f7815a175c0008933014e01a41248b77123e113422781f71f32246c49c881b02fa22ac2454e55814e0b2404182030cc20a3475f8045004a360c7d680bb17aa2ddc0ab8e549d7f029c1648045010614447d680bb049206bc03a4e8b8d4a24e2683c0a705923f7266ec3fb04752b8e2048bb483ef08fc053808b0cc20a5415782b3123a24a40fb865f15c60a3264dc7510ce9307659585b2815b02b428980a7008a3eb475f8bd49053114c148471b8396071c1558c1c815b02b448e415b8d9204be2a4892e815b029c32b808305a2080c148828d0a26175c000892d17aa3914495815b12523acc21a8829122e08ec01380ad16c201bc12789191f7604bc498415b8bae0004722892b0a26029c5ea865701060b44101829108be1c6c05c80b702b6009c0218fa51236245c64d8931037e341c4068d051d151c6e2eb80011c8a24ac28980a717aa195c04182d104060a4414680691d7e009c0218fa5122e3374394871b12723d9c403880f16a2303c7c686810bfa186449a85610d921a944974f8d8396071c2eb80010c5a093c48f82ab04893d9e0e481c70bae00041088217055617f448f824f0d0133760e581c9038e175c0008aef0d0a18b412785fd123e085c1558cdd0489) (ReplayFast.packedGroup 6 0x3b542f789330552248421d8d82904b05144124c1183fa0f2c2eb8001123e0ad414d8933124218745c78c13071e07aa412c5d7000210540fe83cb104a24cc1548921180b024480d4825882a0a540fe808d125218745c78655073a17ec07486b7004a1da42718684882b0a540fe808d12520f2c2eb80011e320e6c499822d056a0aa42fe85f10bde1884311891f124226dc4958c750516342449289271236109c048824b8bae00040128f69205624e449788450e661a9c2aa8c10811b0f2c2eb800108be023448b81fd0092412448d8fd7082a0e841ca8389136e248c2c78295057a0ac41528e091266247c490861d0122304c1468d830bf6092c11b86870e32116a2c7c3cb2092246c0bc85d700022094236847507b60f74394874d0e9e1cdc48c8937126624c449c81ab0b1e168428785d0904b412448d83cb0bae000442c8857104a2fdc602902b1242024401244158bae023448b81fd0092412448d8fd70796000449a904b082a24648268933195230144908091004a0394815892517ee3b9442b8bab126132a62eb8001104620945fb8859205611d401287470ea21d342718937126226dc0d58ca8a09b175c04689170092412c49a81fd2092246c7eb892d079600046ee8e150596247c4908063180a2fcc411802517ee40aa825c3cb0bae000414a82bd1bba24ca20ac5d7011a245c0fe80492092246c7eb8935125a0f2c0308bf3004a40ac41e88531082209440c8001182a3014236891f12420f6c20a8c4e97e724b41e585d7000201dc04884e312422e2c1528c051256209c2798bf2a093038420b4fd78bae00047eb841b07122492823c1c9039a037c0a787f30651067e2eb8001081e107420d84191272246c49080e10b4a067c049504597ee3f2281bc41b123540a62ad85b89d0f03847434fd7881e175c0008423083624e449286b501ca2dba7e4c1c9039a175c0008e27865204bc19549358796175c00081790322246c81b893085f313ac2e08684811b0f2c17c818b0bae000404685fd0c4218743118935126624ac2b082bd0e9a13fc0ad8be31259056e1e585d700021f5c479815b1a192f8e59388711f6e0292414c65d0bf50ec62eb80011051023604681fd0796062c2eb8001076224942fd865d12722f8c414c73d105224c25f1ce090c96175c000866117c538261e585d700020af415289330cae24825f1cfe9124120a63948737136e0e2c6f7441197c611da1d8c5d7000224bc06e808d03fa0f2c17c81c9039a175c00085fb07620ca44218d051a1a15342a98557126224ac0268c0c8763106420e9044843f1cdc362408d8bae000435185f5011a249410f892f07960be40e481cd0bae000406e832f1086341468685530aae24c4732892a843f175c000892503fa0f2c17c818b01d607240e6891b01b2106c19788431a0a1fdc686892f01d214dc2ab814f125601dc0268024811b17d435181fd07960be40c585d700021acc35a8935125e24e42ac8737082224cc414808d1236036c2ce84231a1a11d423887d1052a0ac41528b7f15f6247c490902902961c2c03b83b11f920a32046c5f503fa0f2c2eb800101ce023410f48298bae000420889330d6624d42ac85f503fa0f2c17c818b10b2216c59388711a0a343406b854701b6246c48a808d854a24840468828922b07f41e585d70002023c012804d125624b42798e0890530b2c41444118bae000435989350d6a24e439b85590d4607f41e582f903160af420889151a1a036c48d821f10ae2e8c364860b1256013420bc08f0049087e2eb80010d6624d435a89390e6e17d40fe847708ea103c20b8421124e24840468291057e009448f821f07b20d0c17b8922922b0f2c15e85d700021acc49a86b512721cdc35187db18c2303c42b86c908ea182c21184211256246c490804d011a3ec2208c3cb057a062c06b80e71a1a246c630842310ae3f021e5c0690bae000448a42f9804e07240e685d70002062c01b81fd1256188c5c584ed0a16138c2708509126600942fd89310ea2035c351892f0aa60be442d885711562fdc2dc832f0b323ecc49242f98aa61a8c2eb800112661d4415e892d03fa062c23b8475079a103c17c8923079616e46e085970b3215f42bf8939123624dc35a8fd70d3e249449084111b06249c15f86ef1cf10f2e0e481cd0bae000445488a710322fdc614832f123e24940f28b3485f30f342a986a3039207342eb800105fe389c1ee83cf123224dc49382f90b723f0c453830717ee2e8c362832f136e1acc49242f98b2e166449c891b0d6a1bbc09082f90795104e2098417208b3e8c49c50438d8a0c1c23b5041856e084281fc169092540f65938e4ca077065c0a15039817e03fa81bc19f1e9530160e581c900f2301281ac0dd1a1940ce40c8faca0633f6426d88a917b62d62811cc231259408640d8fac9fb722ac5f88fdb01493ab675688269c9b05ec7265011857607240e3860f2021407e02580e5203b15bc79d5019831a00d4051501580960452809c1c9038e1844808c039042940362b886e4a0171634804c5a30b99401616b86869be300e415b84f30392071c0c5836f014a084426a880d1a0a2cb46f84ff3888a1bca68fcd1f0619331e0e481c7039a0ab41f38cc69f333e644964d338c5a34cc4964c198d5230641474fe385a608ba7f0c63512593f7e3be839f0dc9)) (q (ReplayFast.packedGroup 6 0x103c21e8925161624cc1548fcb10462fdc7d6812f06511cb604689290142006c00e85d70092245c1e5842502e6246c12589390002013449581fd058e34242fa85ef0cae3a4c7a88933125e26dc49285590c161ccc60c44258bae0004050804d1256012448b808d1252009c6fe893307963f348188d070c4226dc2b082230bde17c42fe81fd0036007421289390e5a07240e68fb3124234246c182011236103c49280d90d4e0cac69bcd3701f93ece212893907960aa41418dd9123623540d285a31f660592818c3cb0bae000414a82d3123e304c5f880a51fe3018c4964d07811a24a40fe80a1004e006c00e85d7000201344958dfd12660f2c7e6842512721cb468385f509ca19847498921136e0aa4141860b123637640d2816511aa3ece40f8fca9a0f023449481fd0142009c2eb8001009a24ac02489171f6624847358d091b06246c2078dd7124a03647e488431a0a341c07e4fb3879602342eb80010142009c6fe89331f9a007400d81fd12520aa4141891b034a168c0b2840f087a3f2c492904510453e8e1c182009bfb24a4585c61d05c2143c3bf8ff08e5b24a42eb80010e521cb4499861d05c2143c7f8472d8e5224a41e585d700023f3421289390e661cb44db89370c420e742b486990dc910962eb80010496246c1418921082b0b1c7b442838796072c0e482a900f233f414c8be8849706942d28dfc8143023449485d700020a0c2fe85f10bde188430e8623136e24cc49580a112363d447d98925122e158481987290e961ccc826893081433e8c1e5808d0bae0004141861d12663f34311892b0c4226dc2fe824b124210540fe89290396072403c8b0b12320284498892d084a245c2b0803701462f8c3dd87d7103e03f413f80d7053102861e5874b0ab624b482390310141411e3a585d700021f14785892e961700042eb824b12420f2c03c8fa3050618744998fcd0c4624ac31089b7082a411c498874b0ab624b4030858116160282823c0010bae092c49083cb00f23e8c04682830c3a24cc7e685ef0be217f420a8929208e24b403080a10f761f1440f88e11f96376449c876b0b421c92823c0010bae092c49083cb00f23e8c04682830c3a24cc7e68623125618844db85ef0be2105449487290e6624e48238917006e028c3dd85a1103e3f2c39250478002175c141861d126618844db873f126e1ca41258921079601e47d1808d12520e6c0db892f191215ac2c580e50b9e24942ca842b208d3e8e04689290796413c48d816d1f462462827c3cb011a175c00082830c3a24cc311892b0c4226dc2f785f10bfa24a47a889251f66245c2b0818d126240cc3948733209b24e42d28c78a067175c0008c19125d3ece0fe90489f470f2c2eb800102e605ec48b8931084b0e6c77242838002175c1258921082a07f404689290796109417082d31266247c7e682831f66245c1cd8f4b12363e8c0b6817b12323b944984f4b833a3d2a7d9c4150002175c0468929084a0b8449982d3123e4084420828303fa3ecc60289251f5a40be35185faa04340cc1e54fb3882a00042eb824b12420234494842505c224cc169891f05060f2c7e681fd1f453eb60e481cd0bae00045df832e9f47304c5f883cb039207342eb8001125a17ec0318c290d46028440b807700f22fdc012891b01ae039c654c32f1249304e81083ca980b07f41e5883f82e6246c073841690432fc41e585d7000224a417089331f9a0b4c48f892d00c6028403b80791f650a0e2eb8001011a24a421282d3123e0b84499824b124210540fe83cb0396072432585f5107e24941c18d13123601e44108282907f0f2c04685d7000224a421282e112660b4c48f824b12421054213882190422d447d644258002175c1258921082a07f40468929190e08b45a089b70736249448b8425084e208c5fb828f125d109e32581cb03920a04216902e884b07f4114808d125208b41c781eb0bae0004491839b122e2d044928c87136e092c4908415079630142128fc9107e210c42280791a0a303c48d85fb004a24bc35b86a301ae15642228c13123210040cb84950e521d7c362868d126d109660281fd04520234494822d071e07ac2eb800112460e6c48b8b41124a321c4db824b12420f2c2078427084a10b448d8927127224bc2ac80dd051e210c68285a702c62464609c0c302fe03e20b1c19702c530160fe8229011a24a4116838f03d6175c0008b41124a092c490841500ee20fc213808f123520fe0e581c91f9220fc13f424b83fa023449485d700020b1c3308d09104a092c4998f191809092e046892903fa0b1c64389b70bae00043308825124a07240e68d830122103c22180251272035c39986a7065e211460786b70bf617f431186c9125615841258916904b0b1c0fe8383168210ec2f88b6f00420a4220ac1fd011a24a42eb8001052a209448d84151242198468444158bae00041e582a9126619542eb800107960aa4499808d125207f414a8825123632a4116839d136e30446098925082a245c0e481cd0bf61a8c496808f004a035c49786b7065e169c3b4884309d619fc45584ed0a1e190c4988937031a3db2654c29503fa0f2c2eb80010bde1874684893305522482609c1fd07062d042f88d12884f175c0008427085e10ac493893912423e8c1454825852a023449483cb0bae000441283831682) (ReplayFast.packedGroup 6 0xf2a396c0db0b3a34c223dc6b51272175c000892f0796072c0e4840f087a10ec48d892101b6167414d8079174e053a140c2411252175c0008287123e012448b801d004e07f4046834d0796072c0e485fb1ea22dbc7d1864b1236103c490817305360a0403c882717e2104e705892c8763090449483450bae0004143891f009a24ac0248917003a009c0fe808d069a0f2c0e581c90c423d943598e251a0e246c2fd8fa3081e24c40b9864b124213f414d828100f23ab2120c5d700020a1c48f8049122e00740fe808d069a0f2c0e581c706e6062c1ac8365056226dc49289230c421acc4838e2505ee17ec20789270cba0f4449c83b108e6216440c8ff104810a1e2eb8001009a24ac0248917003a009c0fe808d069a0f2c0e581c9082624a41b9818b06b20d944db8925124618843598e2503ca17ec20782270c963824143865d05ae248449c893305020ec427f8827173a24b45f88b488827175c0248917003a009c0fe808d069a0f2c000834503ca36846fb85f10c4224cc4db8fcd06c224947a88fa3123624840b98282868b175c0248917003a02341a6800112460d4c1b6892518e226da097c1fd011a0d342eb8001068a24a4097892508260b4c5f9822d190e248c2f889b706da245c0728c728827175c000812f124a0d1449481fd011a0d34209892303d608ac61d8bd90be226dc1b6891701ca043423d8b6e88270d1449485d70002247c0978925079602341a68ed512663f3410382ff082626dc274891706ee03944238113021a15bc0db892b1262182c3a58c230f4113a660289291822175c000891f079602341a68ed512663f340fe892d1852018c40d8bf1014a00dc4958623045a31b4410892088270d144948c110bae000448f812f124a0f2c046834d1daa24cc0fe86211eca321c6fe8c6d1236245c49081731042304a097c3cb068a175c000808d069a24a476a89331f9a07f4209891706c20d4c4db89230c42321c5f98c6d1a0e0a5448f892112623f9c496872d025d104e1e583450bae0004046834d12523b544998fcd0826044c086856f0ae206dc49589b71262182c1aa874b12462fcc811891e88270d14494808d069a175c000802101c224bc48d8413136e0d5449184e917e70b4c572c1e5187513a65f985ef0bae0004046834d1daa24cc0fe891f182213a449082c715ca336a274c1c9039a13a25f9c5d7000202341aa8923069a3b5449981fd039207341168c6d1b420a54490891f09d3408421588411f29104e1a2892903fa02341a68621190e15c41308edd04550d160fe808d069a0f2c0e481cd0bae000482584e912322fcc4db862104560d144928359069e245c491857103ca044c48f80d701c2305448d88170d3a3f5c5fb86e10d460cca1a2c08d069a07f45f989b70c4208ac1e584e91232061482585d700021acc6fe891706ca34cc491872903ca247c60a83df10322164239840f068a0bdc2fd8413124d37f6046834d0ae23bfa5f9c4e91232175c0468373122e00041ad892501ca0f2c0c281fd179a24b4824806117e6246a274c08d069a412c0fe81cb0392175c000892d09d226dc1b9835b122e249449a904901ca246c089810d004a3f5c2a681ab00ee02445f989311242133c26c874f0b761b3675a827e89d307f404685d70002188427485fb0d6624941a789230d3a37f439486cc9bfb1884046834d0bae34cc806891689d302341a681fd045608b422f80690bae000432a84e90cc2009417481e512460d941a78c39122d1b3649683cb0bae00046fe892b09e6128c0fe808d069a1884116845f0d5e1acc36886cd127224bc4928535083a0d642c68591122e24c43c390490226165c2a782cb1236035c3f28079124137f6046834d03fa1884115892d20960f2c0e481cd0bae00045c584e10a16138c2fd8933004a1a8c35786b301ae24e4492841d069e0ccc491884103ca2064614891e9a671884046834d0bae00041ac8365124a248c359869d0db9341e046834d0ad21df476d49158ef609ca411cd330cfd205627b8ebe884b1c8439284390de109ce1ce8ed284df1acc749412f985218e440a40a18a1e30aa046c08d12520f2c2eb800103fa0284013801b0092013448b892b025e24c40c6855d084a24cc170826f1242195c73582911046103c6eb80fd124a1f4441e8fc884df175c000842512661874050804d1256012448b812f126215741e5818d09fa007401381fd0caa24b42fd86a3183224e441488431a0e2494359892f136e165c39a85b91152229c593887118c203f47c58547123612b448a84d5013a09bc1398afc9a0f10b47e448298796063460c89390bae000468288ab01fa341c39a89b70d6620a269bc0dd1249341e2eb80010b72150c4974c198bae000435a86af124a26dc49780dd1a6e0a3a414cbbf1249208e00d85d70002342473582911236375c06c8924884b023449480a1004e0f2c2eb8049122e00040978931031a013449584fd2062157400d81fd03920734396842512423da433089391a1239ac6c1891b081e375c2458925114e03647f5472d8e961ce44db89390c421abc41444258142009c1e585d70092245c000812f12620634026892b09fa0aa4496855d1c1a318457880fd125e3c0c2a38e06825f175c0508049122e007400d808d12520f2c0e481cd000210940b4817312361cb449085a302ca))) (q (q (ReplayFast.packedGroup 6 0xda44978557096615142a3832f01fa24940b98ff6826b15c41cf86df0d321a241cf85710bae0004491805f123a071c0e689371dda14cc48c811307d203947fc830a825f017c48e83cb05763f342eb80010e521dc433a8fe1126d02362eb80011246017c48e83cb011a04bc48b8571073e028409a8e0105061b8c370893312561ca43be85331f9a00e4808893104c2203449781690a9e3f6a09ac39f0ae2017c48e83cb0392071c0e685d700021a8c359892f124a3bb41a88919026a3f7c37289310e521dec3b88187126624dc7e683e90b063704453883517ee0c2419780bf188d04d602f891d06a215c40e481c7039a175c00086890a661a64089893701ae0fa41978831061502861cf85710bae0004491805f123a0f2c14a82bb054224cc4908e010cae3ce449786b301420a2c68486431dda24944988927123624b449b89190afe0f5c0308134825f017c48e83cb0bae0004075812f052a0aec15089331242195c68480910bf6009435980e8825f175c000892300be24741b483cb006a02340e481c7039a0844403880516e220f4120812f02d205fc0b9818d1232246c49884010ad21df436d86890d320c2c1868937017e0f5c2958f47124d04be2eb80011246017c48e83690392071c1e580350422201441e8241050624ac4068d05025e24c43be8115070e249449780dd1c3504be02f891d079600d40e481c706d208444068bf1082601dc09742839fea090e27085fa825f341402f891d06d20f2c01a855d18ce03f2046c05f123a0f2c0e481c70bae000448f82ad011a0d341cf8387122e249401a8211101a201c4028d0516a220f40978241048624dc34c86db0a9a15a4498818d177e03f2121c1c9038e017c48e83cb055a00d4108880716a23e62046c3cb00be24742eb8001123e0ab404682430e521dec3b88765025e24cc49b8939103a3f3431b88e10ce2192c32689210503024457342438796017c48e82ad0bae000408a89170ae2374c37289250d121a642978351126e130c66380391255045602f891d079607240e3803506d20844402883d048502361e5805f123a0ab40e481c70bae023408a8917006a0844403880516a220f409782439da609060e481cd0bae000435186b3125e3e6c492412f8796017c48e82ad0396071c2eb80010ef61dc44998243126d045604683cb00be247415685d7000215c408a8261125e14c42998eed1de23f7c3728919125624c43948187181213f401c854f1fb6206a08ac5710796017c48e82ad038e07340d4848d12321b941f28c090d123ba2046c05f123a175c000836906a2245c49280e50ae2374c246811480bf02341a681fd050224a402f89b70c4204bc1a28f45190d04be2eb80010506249402f89b70c420a044948241124204bc05f81fd0796341c6d08931123e0a1448b818d050e009c026892b108e15743df8c61177e03da143c3cb0bae000402f89b7050224a43108d0712620a1448b818d025e07f4046834d1daa321c4998fcd206200dc495853111710a16068812e8507017c4db8281125204bc0fe85d707622f6464382d303d613a4189891701ca241a02fc281125200042eb8241124204bc0fe808d069a0f2c0e581c9125e149c141892500be248c1a2836d1daa245c49980e519123f341548bcb02d20674498891b0aa21d2c2cc807905321b342dc405f8bae00041418925025e14b429982811252090449083cb0396071c06880d3122e24640bf8285004e0134143892b123e211c14d805f0f7a2fc45a88c13048a0fac499862d163e24da142c281125202341a68bf309d10a0e097808d0bae00045a442818002175c097808d050226dc1b9836710450a06097808d069a175c000862105022494359853305050a06046812f0bae00041ac834f1045090609781fd011a0d342eb8001050224a41208427057e0a1411581eb062e24941ac8b9c862f2e9c4db812f011a0d340fe828112520904142822b084e0afc0f583170d660a0a5d3c12f011a0d340fe828112520904142822b084e0afc0f585d706e62e760688916850b0a044948427048207f4046834d0bae00042f88621136e0dcc1ad8917124a03941428b6e884f090409781fd011a0d342eb8001045a30ec2f88621136e0dcc1b3835b122e248c49280e506260d1a140c2c7025e07f404685d700020a042138825190e24944db8b4986c20d54411c91701a2248a213c2c703fa0a1c1884281858e04bc0fe808d069a175c00085f50bde08b4140822f00920d144928317122e0d844db82838a4e1b82097c1fd0bae00040978287048224a41418921058e1984188c01b1a510a0e1e585d7025e012448b8001048224a41a2808d050624941b089b70c42341c498818d050e247c026892b004e0a6c42387bb0f7a2fc440f8b511826109c49982e10ef6208a141c12f048224a42eb8049122e007401381fd079600041888f511f460a0448d89210c3a05cc4998fcd05050c4609782411252175c0008049122e007400d83cb062205a40b9818d123624c423dc43d0b460592188c5f50bae0004097804d1256012448b83b1136e15841208929068a0a1c48f801d0036009c0fe808d069a0f2c23d834305ee3e4c490829b108e1f145f88b2b182624cc6fb82e116160c4418a8491126215ec25185350e5213f4757484787960a6c496882189e6018c05244138826) (ReplayFast.packedGroup 6 0x175c00085f50d66090473289251082246c08a880b125208443be829505761a14499483f80be24741e585d7000217ec36d864b0caa197433087290efa24cc49c892112520aec7f444278bae0004491805f123a245c1b48069011a015400f80271262109c4db88318796063402f891d0392071c2eb8001125e154c418893305761404108880d1a0a22ac07e8f8b01ba150c48d89250b723d943a889289063175c000892f0aa6187c1e5892d0caa13dc2fd8829848220a442144278796175c48b800100be01a40468055003e006c48e86b9084e0aec499861b07ad109e2eb8001079624c40c68923125e157c02f891d06d2023401381c9038e08444068805101e202c68288ab107a303c42c80ff01fa3e2c14780c30a92150c48d89251232109c494874f2085109e2eb80011262023400e801f003610f40cb815f02420bec1a586b512721cd41f2c5b50b72132c49643d780be24741e585d700020a5415b82a11252248432b8f6905220a0e2fd843b0d6d023602f891d0bae000404689b712460f5c49882830bfa1844306892b1266142c5c4428380be24741b583cb0392071c2eb800107ca085c109803500720aec48b892b1266186c14143e5901e201441e805f123a0dac0e481cd0bae00044978427126620743a78735125224e41f289170d9a2494354832f0656035c06f840f12360674411c08f0b4e0592366c2050d6a039436643e58ca6154402f891d06d60f2c2eb8001006a0f94147818d1256249460c861b1b3520762eb8001125e15444078c0f101a341402f891d07961b242a4881d122e00d40c680fc903b175c000892f0aa2303c36486a9124a081435289390d46109c49983cb01ca1b3449481911e1613b4812892b0c36409a366c38517a1109e2eb8001125e154460783cb0a021d2c78586c902d206440bd8187031a1aa4494891b1232245c49280e1019e2f3a1ebc05f123a02344db85d70002248c1b583cb0392071c21389370d1a24bc2c783d712660aec39f8213101e303c5eb85f78a761b0a1ebc08d136e163c2eb80011246109c49b868d00be24741b583cb0392071c0e6850f0bee331c48f8217100e2dc418583cd07d20f741eb89191252249c2c6877f03620b6c2ea8495092e15ac21983a88bef143c02f891d0796175c00080350072245c495856b1631163e02f891d0bae00042fe86111256159c6064427811a26dc2eb80011246109c02f891d06d60f2c0e481c70bae00042c5892f09d224ac2b38509098a17f42f7861b1266399415d891b04262034402880f1a0a20f4607858f122e00d42ac86cc8b1f071c02f891d06d6175c0008427125e13a449585090ace13142fe81c90796186c49982bb0426201441e85ef1cca246c2f9858b0bee1ddc3ae89291272108c2c746cd8bae18dc80085f702d23df448b46378e521d7474586c88bef172c80085a109ce06dc49c902d084624a2274c05f123a0f2c0e481c70c2200e42aa8217101a2cb418b84b4884f017c48e836b079607240e381cd0bae000424c8285125618441f28039042e245c4038b710b1615ac49783eb0d1214d405f80cf061224641ed8929036e1ddc67f43eb8aaa071c02f891d03920f2c01c8611042e203c607880d165a1b1c36586a50a8a1ca449c84b309da3f1a1f2c05f123a0dac2eb800107630a6449742858ace0a1214cc55900be24741e580350392071c2eb80010c22085c40688051a0a2cb441e828f124a0a64259831789e624b214cc20500be24741e580350a8e20fc07e42878ad614d2142c509097d0a0e2b78c5e826b017c48e83cb0392071c15b8d55050d045602f891d079607240e381cd056e106c6468210811b175c0008923011a008c10282030bf217dc2f98925124204544948135122e15c41cf8298826b24a409a840f085610b448d89390eca169c39241358392071c02f891d06a20f2c15080350422201441e81cd0bae00045e9411580be24741e580010bae023410189210542248c102892506a217cc2fc80230392071c22f8419026a245c1d1818b006a04541088729162904d620c805f123a0f2c15081c9038e07342eb8001026a24ac01c8211100a20f471341358ae2017c48e83cb0542175c0008ff5098613b4285892f126624b429785310a121b6c08789310e5205a45c084750c9a216c49c88ab0eb237042bf8936811b175c000892300be24741e5808d12520d8c15b8135122e0c5c01c892b0c3e3fd414282830a1620f435786b31266214c49c89252092107439d891b02f211d21a2c1c9039a14f429d832e862f017c48e83630392071c1e582b70422201441e83130bae00044068bf1062e24941c689351d8e104a18bc05f123a0d8c0e481c707960adc1088805107a07342eb80011c4e175c000841908362484743891a8627175c00080e501c240ac81b892485331b842998112850f07240e6841d0d560caa142c5d70002187c14186af0d6624e4492841d1f9104d602f891d0bae0004491808d12520d8c0e481c707960adc01a8211100a20f4120880d17e224bc09a82831256155c6f8892c826b07240e3805f123a0f2c15b8035042220345f88d050316175c000861f1256104c2ab807718ce3432046c5d70002248c02f891d079607240e6808d0bfa17c430c861f126624ac7e68039202220344038805101e34145968b71107a23840978135122e)) (q (ReplayFast.packedGroup 6 0x35742948cb8903b017c48e83cb0392071c15d860d0e6616de5ad821287cb0f5c00e801b0bae24a414289170666083c2b3850900be24741e581c9038e00040b9817f123624641258939125e042435287290efe24cc15d860d0426203c60785590d910f5e2eb8929050a245c0e3805f123a0ccc0e483cb006a083c2c78217101a34142b38509098a17bc2eb8001125e1564732891b02e63df2142c20f0ace02340258391036e0a1429881168667083c2b3805f123a175c000837506e20d7c48b8929124a012c7bd420f8bae00041078930851f0ff481d420f811a017c48e83cb0392071c2eb8001125e083c299853101a2149c48b8035031a154c41889b706ea0a3c5a48332841f175c000892f011a017c48e83cb0392071c10786890d3a149429789b70aa2207448b803506ea0a3c4238333842e24cc2fe850b0979083e2eb8001125e023402f891d079607240e683d70a9a15442a9853d0a6e14ec4db89170c3e012c5cc839916323fd40b481130dca1b8480f893309da038439486af124a0aec496891b127210bc1998841108620f45938bdb1156214c2db84d90afe135c05289370cea1dc41078bab12510f5e2eb8001125e017c48e83cb0392071c58a89b7103a245c01a818d06ea2d24499861b051e08441508921040602441eb428f80be24741ba83cb031a00d404685d7000220344028d05115620f407e8f8b051e035c2a1891b124a08141f2874f0e6a24a449c843d06f630641a44b4980be24741e581c9038e183415d85010e96084c785880e903b017c48e85d70002012c2b78b19126620741a6835f1872044a58cc56f0096319240ec05f123a0f2c0e481c70c1a0aec3a5881d04252c5604681c9039a175c000861f0ada20c448b804b17320e647fa816902261b84276850b01ae039407086a30d5e24cc492891b127210bc2458c21066520c62b6861f011a017c48e83cb0bae000401a8b1512520e4c37085f90d6620c41ae8924962b017c48e83cb006a175c000892f0392071c15b836f042220c440682051a0a40d449249358a9203f2491c3fb05b6125a48fc58100c23982423c05f123a0f2c0e481c70c1a0aec3a58c69042918de04684278d3a0e4c5b585690efa3d22212c65308490e361df82fc868f038c5c6430b8352316a0cfc77d021316340d885d4820f164460040a18d5e1b6a046c08d004e017c48e81c9038e175c0008923003a109c08389b70ae218dc1a38931123e085c403880b16e2216405085f10c3224cc42389290616067c49b858b0ede1b7c0848cfe833f017c48e83cb057615c40e381cd0bae00041ee8747061211dc23780bf02d2067c088838d12490c2e0e381cd0bae0004344869906160f7449b4847873e06dc3be81110a661b7a050c91f0bae00041a389310c6e109c0468923020e26dc2b8804b1256007400f8027014212dc494839f1fbe06dc2998110896f071c02f891d0392085c40788e1100a20f42eb8001125e15c41e58847126613fc25b85d70002192c2fa86730e521d1c36d8699126d211e2b885d700021de46e98846923f175c0008347126218dc213808d1246041c4db8571009624ac013805f123a07240e385fd0c1e028449982110a1e1de44028f211ba620f44948847924a067c7e44347868e18de04685d70002248c2138107136e007400f805f123a0d341a88363124a24a426ac6b307d7395c71243478bae0004497808d1246109c08389b7009624ac00f802700be24741e581c9038e0d1c2fe860f12660284108880d11560fac49481911fde12de2fd86af0d6624e409a892487d7175c000892f0a9e15c41e5839f1c023bb43bd86af12321b9449c81870d32165c6f48583126d028604685d70002248c2138107136e007c02f891d07960adc15689290142247a1a3c5d700020234213804b1256153c1e584fd1246041c4db801d003e009c02f891d0392071c0e68217101a20145968bf1107a12d425985450a8e0cbc492892d071a1acc26a8e25068e237417d84331251041e2eb8001009624ac013805f123a0f2c0e481c7039a0dac3088217101a20144078b2d107a303c083893109fa156c259892f0a8a151c3648d73065e1cd41f54107838e017c48e836b0392009c2eb8001009624ac3088217101e303c402883d101a2cb40e68107125e13b42878555096624cc2a285470d920cbc3a6873307d7249449486cd1271041e0e3805f123a0dac0e480270bae0004025892b0c22085c4038b71039a041c2c6858b123224dc34683e90615041e02f891d06d6175c000804b125624bc27484990aaa15ac0e381c9004e184410b880f181e0fac344868d0a6a24dc08386370ba9109e046801f0036175c0008923004e017c48e80690392071c48b805506d2109c2b38509108e26dc49a85fd0c3612dc10b8933101a203c6828c0f125e15645eb89370c6e162c2ea816901fe03f405f85491e5924d642389b70a12159c02f891d06d207240e385d70002369c49a85fb0a5224bc2ac8f970caa19742e5893312721ca430686a516b924d602f891d06d217d4483c9b700be24741e581c9038e175c0008e65123624bc0b980db0ab203f43eb880b042e084445cc60d07ae24ca423c5090ace017c48e83690bae000430f88cf107f24bc2978529107e1acc69b8846907f3e5c41f81690b99211e30f850900be24741e581c9038e) (ReplayFast.packedGroup 6 0x17c48e815b1256083c130860f1266195430889b70bfa04bc1e580390392071c3bc850f0d0a0a541088805107a090413f420f8bae00040ad892b062e0f2a0dfc1bf12361534097805f123a0f2c2eb800102b624ac01c81c9038e24bc10789170ae215ac4db89310c2213a427e817b0b32085c40688ab200e16ca107c5d7000224bc2a6812f00be24741e5815b125600e403480eb02e6036c02a80fd05321f444db883d0ad20a141208313126106fe2a6812f00be24741e585d70002056c4958039037e245c107856912620634142892f062609043598843124a3414199c0dd01f90c4e2eb8001125e165c02f891d02b624ac1e584fd031a098430789330bfa04bc01c81c9038e0c4c13f85b90ef622a4494880b20810c4e04685d700021ca4397873d126e24a434d83930db90a162eb800100be24740ad892b0a9a0f2c2b4893109fa0634130860f126617f449c86af0ec209fe097805f123a0f2c2eb800102b624ac01c808d0392071c497869d0dba0e4c1c08929124a0adc06e8d0f04210986097805f123a0f2c2eb800102b624ac01c81c9038e085c4068d05165a03f42598547125d083e02f806902b606fc02a85d7122e04bc000892b03970ec44db41bf8a9a04bc02f891d0796175c000815b125600e404681c9038e15c42b589b71262184427e8217101a2cb425981bf0e521d3c3a08735125224dc49c819d07fe11141c88492837f071c02f891d025e07241e585d70002056c49580390c22085c4078c0f0d921514497412f80be24741e585d70002056c4958039037e245c09789210542072c2a685710ad626dc498861106e20d7c80984fd1252249440686cd165a22ac49c84b5096624bc39a853f200e16c20e5c5d7037e245c0e5891b01c20d34046805f123a0004066891904c205a40ce892906ae0dc449289b71c4a1acc2078457089224e449383d3041d0986046834d0bae06fc48b81cb1236038414240cd819a064c08841cb80be24741e580010bae04bc49082a1037e245c1a6815b125600e4046807904c2072c209816902f605b44988919019a0f520e5c2610002175c0978921079601e402f891d05420d340ad892b039607243dd87bf103e2c0413f9013081e10ac4db8e251249098600085d7025e24841e5807900be247415081bf122e0d340ad892b007202340e581c9003a039449280d106be10ac4db827f04c2209c0b48332825f175c0df8917069a023402f891d079600041a2891b025e05a40bc816d1252246418980cd124a0d7c4db857104c200746ff4345876e0d1449443d58ad604421dbc5d7037e245c070834d00be2474000835706e224944db84531c490d162eb81bf122e03841a6808d00be2474000819d062624941af89b70ae20a160688110825f175c000815b12560f2c142893109fa04ba142c5d7037e245c02f891d00020a1449481b7062624941af8637136d0cce5f884128627080c2eb81bf122e0d340728c75087617d41898f9300363222142c5d7037e245c1a6808d00be2474000835706e224944db80e50ae21acc712840f08aa111c49c8927041e0f5449b869b1995083e02f891d07960adc04681cb039a175c000820f0d3624dc3748731076e2154239420f80be24741e582b70bae00040ad892b007207240e386e10dbe17f43948215162611ca097c2030bae06fc48b834d011a017c48e8001041e04bc4948357124a039417b8447068504be1078203011a017c48e85d700020fbc21a8313124a0d7c09789b70bea0a1414581e68627175c0df8917069a023407282f706850a162eb81bf122e0d3404680d11ea9083e2eb81bf122e0d34046805f123a0004107892505fa0d7c1ab89b71252034434e831d063e0fec0f3412f8bae06fc48b805f123a0d7c4db857106ae24a41a683cb0002056c495808d1c0224cc808860f101e2384097869d0dbd092e3a28be0841f16ac10185d7037e245c1a6808d00be2474072820f12520dc44db85710d66389422a893904961b8437185fb0d36195c3c3424b80be24741e582b70bae00040ad892b007207240e385fd0c320854499880d101e22ac5f888e1091622842a78ae8841f080c63a843b0bea02447c941bf8bae00040ad892b011a017c48e83cb06ea0dbc1ae89b7125224941028f650d66200c48d892702e618dc49884fd041e248438d8021037d083e02f891d0796175c000815b125600e40e581c9054201e42148be91d6106fe102843b0cc23e4a0adc05f123a175c000820f0a12159c0ad89b70c3e3fd40258917037e0d341b7835d125224943be8da8837f175c107850902b626dc7fa804b122e007c01388cf0c3e159c000883e82b7092c19985d702b606fc48b805f123a000458c8933041e012c2c78fe5100a20f4189808d203a24bc1bf8345124906fe2eb80010ab224ba0adc3330d72083c2b385090bae00040ad89330c362c642628917004e006c00f8655120d056e1258333011a017c48e85d7000218343a681bf100a203c41e8c0f02b6245c0258313125e407459f837f1249056e02f891d037e202c3a6860d079600d40ad424b87ca0f5c00f801b00be24741e585d712520a1448b803506661ae40e481c7000224bc2ac824b1236036c07e87d71016085c10885fd1171092e2eb8929050a245c000892f0ab20f5c00e801b0666083c2b3824b034a24e4352881d1266))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4446478f80021e3a3c6c0010f191e260008788800700040014891800222423c5c0010f15176600085d8846b000411a4a35800228d2519c0011465277600089dc938b00044e249c78002271a525c001149528de0008a36930300044c049838002260a4ccc0011331275e00089d6948b00045224a6380022b3a52dc00114b529060008a4094c3000454f4a5f80022a9252ec00114f128fe0008a3e931b00044c64a5980022aaa52bc001158126460008990948700045214a5580022aa2501c001140528660008a18941700045054a11800228424e1c001138528060008a00939b00044e6498980022622529c0011519288e0008a22937f00044df49bd800226f24d0c001134129260008a48932f00044cb4a5180022b12527c001152529360008aae92af00044ab495f8002257a4aac00112a92586000896092b700044ad4971800225c24b6c00112d925ce000897292d700044b542f380020bca178c00105e10bd600082f4948f000453d4a3d800229fa51dc001150526ae00089aa947300045424a078002281a518c00114f9261e000898692cb00044b24a2f80022a024f8c00113e125660008958933f00044cf49e1800227824f4c00113d127f600089fc93e700044f949e38002278a4f7c00113dd25ee000897a93cb00044f249c1800227024f3c00113cd27ae00089ea93f300044fc49fb800227ea4fbc00113ed28b60008ab0945700045634a29800229d2513c00115b128960008abc9443000456a4a1f800229ca50bc001142d28760008adc943700045314a15800229da4bac00112e9283e0008abe941b000456d4a0980022a5a502c00115a127fe0008a4c93db0004559499b8002266a4efc00115ad276e0008aca93b3000453749938002264a4dcc001137127560008a7093a7000456949d180022b0a4b7c00112dd273e0008a689397000455649c9800229824d3c001134d26ee0008a1e936f000452749b58002295a4d9c00114bd26c60008a54935f000452e49ad800228a24d4c00113fd268e00089a292ff00044bf49a5800228824cec00114392576000895c932b0004518498f8002289a4c5c001145926160008a2e92fb00044e94979800227224bbc00113bd25a600089d492cf00044ce49638002272a4a9c00113a124e60008978926f00044ed493380022762498c001135124be00089a4925b00044dd492b800226d2494c0011361249e00089ac924b00044bb49218002291a48ec0011471246e0008a3a923300044ca49078002261245cc00112a522860008a6a90ab00044c74847800226ca41fc001156d20c60008aba9053000455c48278002289240fc0011541207600089ae8e37000454c46e980022a6a31bc00114a5175e0008aa28b1f000455344e98002273a25bc00114cd112600089ec885300044c54413800225a21f2c00114790f5e0008a8687ab000454e43d380022ad21e5c00114b10ede0008ac8876300045154345800229b2197c00115290c5e0008a8886270004528429980022a2a142c00112cd09fe0008a0884c30004532424180022a42107c001143507360008a0e8397000450641c9800228120e3c00112f906fe0008a1482b700044b14135835e01bc05c412f83121d4464f4115878e0f04149408d89ee017446e40698aa235ca02fc2d10cb60a32000c1bf136e01a406b812f00be24741e585d70002056c4958039125e02342ab854f122e24c407280e10c6e249448d8115125102360df89b700d2035c107812f00be24741e585d70002056c49580390392071c0468917026a098407e85fd0fae1f44405883d0422090415b831304fe24a43be8930826b06fc4db83cb0bae00040c6818b126218dc494408d8bae000449781bf136e01a406b812f00be24741e5815b125600e404681c9038e07342b8839901ca04d44928217062e20142a28fd4837f01a400e80d7025e017c48e83cb0bae00040ad892b007207240e381cd0c22085c402883d125e0a642aa8917062e03942a28ca880d3175c000815b125601a40df89b70aaa24ba0dfc069037e04bc02f891d0796175c000815b125600e404681c9038e24bc34e85570a9e245c498839901a2383c31b8135022604444998929042e007c0d582bb096e202c48c85f110b21b7c394876f1f3a24da034c08d0bae01a448b81cb136e0e640df820f025e017c48e83cb0002056c49580390392071c49780d1022205a41428931026a085c18b880d0a7e2cb445584b5200e37a209ac08d0d3a175c000892f025e017c48e83cb02b624ac01c85fd0c1e1b9437089330ec21acc3bd8939124a04d44944317841e04bc02f891d0796175c000815b125600e40e481c71aea085a142c169011a0e64107812f00be24741e585d70002056c4958039038e383c0d5893312320aec30787c300c224b20e5c5d700d2245c0df820f025e017c48e83cb0002056c4958039011a07240e381cd0c22085c4068805165a22ac5f8883d096a12cc49780d10a8a151c29f832f124a24b41bf8fb709a204440b485b3014a24c415b81b7125101a6097805f0796175c000815b125601a40758055050a06340c58931125218dc0e5428580be24742eb800102b624ac10782610c2226dc09783cb00720a1449888290627175c000805f123a056c495820f04c2183c4998611136e17f413f83130ec224e2142c5d70002) (ReplayFast.packedGroup 6 0x1b92790c7511b813c566a080130f853c2e06981409e131dbc3724f0399ea36ea77dc74d11dd3ba60d38cc89dbb18ec34888b29db736744528dc09da71f5c70c4ec78aa634144558eac9d83229c5d18d4e9d7f132c2da4eb58ada3abe34c80a09d5b063c2dc854301f93aa601d8f329c771d1471d4e9f8e5e38a2747c1b3022d3536302874b18262d642a08d4c9d17050c0a08197024939fe20081ad0271395e01c8f329cab1a2c54b4e53869a03f2728c6a51a9d38fe3a6860b0d9138e62a784fb0b7138de2c58fa0910f18d43a388869c671dc472a4e2f8c1233c467c4cd580ca33525b5c55916d530560ec8c149b5b18246d64d758aa235d2665c60d199531ce0158c72987300cc61c4c4786d6311a560c03115812d6e3028b5a979f07645e74ad18c1e2b4253ac73314e9359e0be8d66960b127c5824e278ac23a3a2f3c6030bcd387e2ad8e7e95e714f45794a9586d62a52632c1d918c930460188c10975305e45d44c0580523012457c4fb115d2a1e27c8a868b8f16842e345b78c1a16da48fc187123d2f8e2798be29c1b13dc7064e1b8056387a70bc5511e29383e1728f8e9c17180c7bf4e098aa23c2a641c5511905381e15a8ea89b9300a471c4d2580ce372264fc0331c7d22de00588b698eb06046924b81806231d2589c031193d07460e88b808e5b146c589443188621cb26ffc61f1eb937f62b68f2899c3075c6704ca5869e32926d4c4f51b51358e1c18d6295ab108c56a4d1986d6346253cc2af14f1299e2fa8a6685d7154c175408d80560232188c01f06212d6627d8b589be315c47904de78aa6394a02fc08b00bd0d1e1c2834697e70e3c5f94163886e058a5b9c1ad16e5245631389149bbf146c7dd4cbf809232fa482c1ad1209376e0da8dde9b8f13442c44db98f161e923cfc79f08e936b625384b09b5318d42bf8d9c83bf077c1ec88fc9b4f15bc025810e95e7150c2a38af29b3715c40688c4496f711d45bd832a8697062c0bc899e85f7181454740e38d6a115c071834906960dfc17d4d858d6638ba6bdc045044935d63a7847510b6215c42e88ab17463c2c36484cb0a8216d26b1c43f0ebe0b4c2484d558c3a40126a9c5db0bc62f92631c04518c534de0c18b1a8f37157c0c68d2f06c21e6c4534d338c420e7416980491bb52f4e02e8bd29a630e446e14d2f8e82205263ac56118e934a60168db89a430d9c687c55b0d1e39fa683c601095d332e2fb802b06d60aec7bf88f2998f316c41c47098e761c22662c2bd005213fc3058e389953181441f4c9f818a157407f4c8d80923b02643c609107d31d624f86051a5e3b7a639c1d7056e2d3261cc49d0ab6184461c4c71809207e41c4822c98d306340628b4c98cb1a3c6f34c5f893a12d262ec0e52029316e02e8bf10f3213240524c4783ae184474a8aca987336b45654c29974621e2611c85919591b161b6818d0d8930862ac8ede97530a94726841f1751306634888f08d8b00a436244258ed21092362c55f1dbe2ff43624c158c0e1a3c34286810e5218b443a8d4a982715447844c11893e078c06285570f2a21b467c4c0985c21a12602c0c506ca062c71b4c0186ca062c70c4be990322f2e0ee8bca97c30b143404bd78aa63c0a5e9c0c506ca00a40c58e3095e716e45798cf897a303141b28d211c312f3e1b18609056e1f0a5e5c3d9048d2dd6063841b16e92d160f183630572180c33a8ccf11b2002c5a24bc581f6152468c4bbf8c0e1b1a5d3c871096115ce30f857309792e7607b87d70fb61e7459584c909a216ca591cb2308ed2e061b183d905563d3241dc83b061d2dae34788b30fa623b45aecd5301f52d6e1b5868f11662d262aa886d11da12c42a286c6965f21b42a28ac8962b03141a980dd01f52c4e17186550ef21a1256ec16901752b6e02b8295016d0c36003800906192b661aa86cb0d1e000256bc1b31df52b4615c84f115a2086a56ac73d02fa11d2569c2dd02692b4659784ae959f020c7284acb8c221b1a1f5c0e50d6608141f54ac98a9e36222fbc68f0c0e0dac2fb8d4a958f0b540f54ac587b6031c18748af831e15743a888ae95872eec2dc4ac18aba180424f8d3e957f0f743a48470957b0b6409a4abb8fae3e2a55ccf8b0fb62cac0bb85990aa6361471947ab8ada011c3d54ab780862f1255ac419054a3272559c41d0e7a3272558c2031d0d2abe1c28342955b0b9475945778aee174a555c6a906be2ce2554c6a91af52a9e5ab86c68dc71d843714aa58e521a1a551c6a50e6e2ce2550c18d0b652a7e16c81e6953b0dcc0c080fc9537039c0fc834295331cd46a8454b8a96132c6134a978d8614ec3654a959a96076474a45b786d60abc0e885b695273a7c33a4a91887e1242546c1ef198a1b22545c7f306592a263fe87b4950f2c9c5ed8dc68583102416084430ebe0e442484a8585ca23ea541c78d11112a0610186570bf529fe2888b608e4b143c27545c789d6171c392416782ce065c0914a7d8096330253dc2031a1112ce01b8561096529e630186330cdd29de6b1867294eb17fc3528b3894e700a46864a718e9a0d6c3644a6f808a385a536c623009a08aa535c04718b929a60d082d901750bae0bb8f5e85270a4c148823705d5299e2f886490cfd29962f8868491f7144c34143f3835a0fcc24a489386e623ea000c0011125223e000888e911b)) (q (ReplayFast.packedGroup 6 0x41ec197514781a215ac1ca81b51dd545161be8322970b03445c2514393be41ec51051418b163cb2821c41903a6323a805c16902f20614224900b09d1337602e802920cd0fbe0b9843085130fec82141ff86f6024421d81ff09220a241f78cdc9e8703442b583911e8544fe0148bae9b2311646c84aad8a260214556513d809603442b7837f1dfd44ee2a48fc2a273074c89bc6391d8944d60d080baa2670abc31c8b58975f13d402e818d21fe2ebc0524f15831a00bc02e8f148f3703743cd50eba1ce43aa898c2cf223d44be1e487029cf70dc43a786110066154427e82b7032239ea788c02b03a63c42674c551101a203c5968c0f19d22b2255bc0d1156d44b61fe80d3064544ae1ba8f5ca2530bdc091491f89ee247a893c18d030e259a892c3752235448e3a48a26a2433144248511f8cb60c4288ec02b006610a25d7c7c509ae2eba6c7c8f51a0a363a88dc5591eba1b2400988f51a0a386288cc08d06e2064470487c4a22f16542dc5115896a2d5c44951138ab600b448f4e5f86ea158472f4ff980ba2ba2339c02b057619cc46f88d917e22c047fc4c5f805e13d4307855d18bd2dee0f78b7a987313bc61c4577836a15da6eac2cd1ba944461a68fb4a21f0aec015805d21f1443654388a8a21710743f8510986a2086a69fcaf11c1a1e9243dc4f110f5322e27d818f1a7d1e5e0eb8c8b0f2d441e4e182b9139944165f884dd014a15f4881c16919fd440639d8474a1ff00a47304b93910619d40028b931f6d43f61ae89ce92070e1c24b43f586ba240a18fc31f07ea0c8a87dc73d083a11d287cc1d706a2432a87bc3c10de543d60d780baa00b106c80250f3831e3a42878ccc912cd43be399858ea1db259c0b6899ea1d700bc40e50e989f2017415d83751a81439e0198031134143963058d88a1c700b440e50e183ea2b9a21cc43905f9437e03390dd8c720a7444150db805600bc49250d996e626a286bc2bb0542248286ac36706b626da869c3d91abd02b604182d10175022e289808b015a3fb2868c40b0641433e02b8d9ca19b06d405d50cb8f32203410850c9831a064449350c780b2380a862c43b03fe3e4a861c32306420dfc17e50c18d461b0285fc7b5105a0bca85ec2d7045d42ee0e780189e2b13dc78a50b98ac2127485bc4f3096942d65698994a167248c4ca50b191da1b02857c06f16c142b6170838f045d42ae1d782f2a1530f3423850a788362782852c7db01fd428e1a781c8a1430d4413044b38ac212ca832d06512593ed63a381811f6912ce55384b2a13f1d94139509d887a247284dc871095942661b98367134d30ce15d84ff0072027a386c2cf18651bc63dd8afb0e19114622886f0973f10745cf832ca12f10f4247509587fa125a849c29b14853d9e31a8f66a1231d04365508f9bea25ea66cc40f19b1423614f899ca1170d54363508986aa0982049c453012521be0c2886e98a3375c6285087818603d2842c51103723ff2841c5910a6942062b5900aa0ff23d44559028a0fb1864831507b8b4214242b3906a8823104433a50798e6a1b2283bc7291b8141d63958696992f13cc64b507387b22d4a838c29d140141be2b88534a0db05ec4f54c97830e018464b4e4989ea1d1472450538312414a60bcc17042541ae2c5875d0b953c7e1638f1ea0d31ccc6ec4ffd997614843b58ffc9d570acc755506783162c0a832c36f149d418e28981289ac7100c6b150618b02259a82fc7391c51417603f809ca0b71d2c1ba82bb0d922e8c70648158e8a2052358c6b10b1d2c265848dc09ab3060c6ac46b18eb21ac436e505989de13dc2145057915634140c78ec701fa132c2a185b4a0ab164c29a505389ea16047904add852a2b72828c597184d413e2be80bf209b1a2429a504b86e60dc44d046298c52014c115504783c2016c31988f0a08b03043ca50438372410616c8496a0770fec0f283189aef35dc7bd4f098d323c2281bc61f1bf940d60628b6aa0670d8c10d50318c1238f2816c63303c2333a5f7c69d17dd40ae0638794a04f05ec81446e38d5e1b8a812c69d063d408e0ee902180b61e5280fc1ad092d214617288509f8716e44538c6101fa001c7e150158ef6186436e4b1f8d3e2c7a62cc55318b23862809c50b1bf9404633a8bdd97ba304a806c3ff06352d3e0f082b5169d401e02c8136a00b03641985001856a016c0ee8b4c9bf7382c6fd4ff996c6003c0524b7b88322dea45ec02f03b622f27fbc3750f853fc61b08d50926b24d46a74fef818205fc02c8e6291ef156406e836111ee35427f5c2bd1b653fa640c82469fcf1dbc7bc45158ef214546fe4f3d8ec63cf27f2c6af0db93f8600b8dbc9fbf146c7964fdb887a124a7ebc56d0c3e1b9261ec73d18793f564798d189f9b20346828d369f97180c15d8e029f930a5c0f94d4b9586352a7e3c80d1f7707cc10b4fb381961e343e54fad8c1a1f5c3ed880b117e303c10d86650d953e8e31688be9f430bbc1844bbf8d162efa7cecc611c313e6e43884aa9f330ae423b8e0b10b13e5610d80131c313e3e20381429f03178c54b4f7f8fae40d27bec79516913dee0c08b1a9ebf33c46de4b21831600d4590432983de10641944f5d805e15647c04f5590662b1277bc69f1ded3d365758cf89e9316442058f0a9e8f15ec29a4f39805e03047014f2d836a15ac2ea4f298732) (ReplayFast.packedGroup 6 0xa6415b87e1105213e43188ff9108e0dbc0c58f2a9ff315a402e869d01a20e647758f7902d206ac3b78dcb12fa161451247e18d3a0f4c2b48e8105320adc02e88850fc221fc44d86b90caa186428787791ff61b6c1a6838107321a8c35788a1108e283c20e818b1ff21ba42b18d5d1cca398c29489f10182172c06c859501fa1f446308b7f107a215c0a5832d08da0eb408f4ff9990e219a47cc88110c6129c25084f711f20a6415b8191011a1efc3e28b2715e2238442c8b670dd23fe44148603193718c464d4ff98ada195430c8b190a16211c262836f003e17ec35986af114243ec5074b67990e12ba47cc4f703b6017443f88e309421ae417f88f910520aec301863116ce211c0c680a51b961ef42bf869311652d9e1c984f700ba03442b88eed1dd625f40b485811b9523e61c984f71102218c253805d0f66128434e86190ef6405437290130d6615342b886e911423ccc4238c871ff20d74438818d16ce1f5c47c807e9d030e4c3be8f78997b1acc3578cbd129138be42a802b03990b06160883f094221fc4238855039a20c444e805d03b60dd43038e2f10520aec27c86311e56086c79c8cb3031a2034345858709b938be0e68607108e0dd40ed885500ba220446584a10cc619547178299056e062c5b18f3910ce1f0c406880f12fa1ba427684f7099a2fc42f683d301361a24345858d1cca01dc51289f109d61dcc205907b0dfe01e42ca8a0f0dce193c7404e2f8caa220443184a7039a181c423837503b6215402e84a123a20f4c287877f23b21ba402a84f30ac238bc14a82a10d0a29042f9809114f607fc80d51d98efe143c32a861b0ace1a1408482951e7225f28e8c60706ea157c0c68f15052a0a845208203012229ec14682911ed227c46eb8a0f11421cd435391d099ab1ddc2c58cfe91cf0ffc4734c978646121c08342c1907e21fc3e384a101d60bfc42a81cd106201740ed860705821ba489e8b19114220a41af82bb09f218c47958fcb19aa0322160c60703b601744408863094e21fc3e384a101d60bfc27984af10da21c45968795115220340648b6305323d0c1e9855b0b02061c64b88e91a5e16ec15089ad144a1cd452082c1141d475e34f91d58b160a1a09dc13b027a101c03951d3810a129c01284b101ae35f28e8c0d91b1f363c6a7517d89f60ae4307855d06de00cc8be4ef583b600cc77a51cf8c0e076c019849f22ee156c71e51cd86ea00bc30381db093e3aa471e8871165a0a8c479880d1a9e085c35381f2a3971c0c3738cd2a3931a2481651c786de22f28e2c045008626828e1c86d10e21e543eb91c180ae46f671e8e91052a46f28dfc297196546f60b48b60a37707bc66151b9a372284c2ff8a16a37318343018acc9a5b0b6469651b7855e40b26bdc1e505aa35ea8dac40b028546ce15a8b049887079462151b18c5a22ca810c18b1c4d3a760f090209c4f18147134d5b896a2cb474e47d580561f5264cc7451ab5219e44291711112219c57484a700ba32627fcc2a1110a45c424f888910ce00ac2ae818d1b5a2bc43df8ff90149184e44688c50c2546be1ae81f2a35b1a2445851ab92d205b44f94be18cae2f828d4c7371add469e15d8e3ca34b05d44bd51a3884626fa8d0c79d11e223cc31686cb0e522bba8cfc375124d46762f980249cbb00c42788e5d1f1145a63008b951b793886068839503ca0b548b482250a4a3882868c69f01a643428cdc3bf02490c6e30082bd1e5d0c6618d853306313b261b7803309de063c7648f32a16f182485b519980ca3ce28cbc5691af1465601984ef0a9e2bd279dc57107323cea8c9c02100460a3228bc517036a346c5c14c038e9a01a427a8c02a32318ec34588751cab1d0c72a518f8aaa13cc71e518d8fa621b407d85471ae1462e0c68bd6a00f163437d4fe9872e189c85e41d383a6401c1568fe90fd539062a987d7115239028c4c3fd225a079c16c806f04cd390e2a780c11c85407e1fe901ea17b079485e4e43830613bc721518786fa03a28c2c2c90106336a6a2c2df1a89460e2a88ac910d621c448588a901ae40a40b48c889d1f03442b783911d1d46063948cfe8a37146c33e4d7981a635e2874c02f018205fc8744d618ea2063c7638d60a2ff0dcc305818f1c2d37b614a80ba8fdb419c3df85471bd911de208847709ae1fb28b3d167096945f664580131c7945ee2c28dca9f1f034c2c681af00de3e3a88dc3710e6e1a9488d51798d4a3d72404c03310113f86019880b10e23f8410d517789de1e927cac0331b7a21c459687d7101a3e528bac86d15e2367446c85af0ce945ce5ab8dbca2e313cc3d2516f964e02343d2463f80b613f424e863f0afe372a803c0c102fe401a0aec31d09260efc0ae8124850f0344143410d809204327cec2b9005e0dbc7ce516d8b422872694c05d031634a28b0c569036a45828b5c49d00ba13cc6e54f2f89e63cba8b4c04505aa0c7c0fc82249f3b01740c584f91f39459e43887d71ef545962848572a2c716146ce516181a20e647754e23872e012406885711c45457e06985710732069c7754f9d814a1f0c3df80131f3945761c080d10ae2010c77f515b851643128acc43b086a0bf28abc17f12d145562a9913ea2a718fc2bf8cf4a2a30e4c068857103663baa8a7c0d10ae23baa8a6c4211bf1452e02480d10ad63bfa8a4c73f1412))) (q (q (ReplayFast.packedGroup 6 0x6a41bc85990fba46542eb83e5104e0d7c10180910516431425b47dd8afa15fc2c089dd138a190c58f4695855a0a8414a839101a22c6432a8eeb0d2a15341bc85990fba175c1f2882710960d7c25b484b81ca0814644801b22b51f7610682ad09ee076c2508e5715ea21b443884d7115222cc2dc87290d7a42ca1bcc9f913ca278c1af820301220a2c86289e8823b0e440688b191e86195433981db094205a4775854d0a4a0de41ea84f30c12395c596880d023a40c410b8f11052a0a840f683b114861f361fd809105221ec68ac831c823b3d0c58c837907aa13cc33984a1072203440b48eeb0a9a395c57887bf14a2195402e835f068a03941028c8900360ee404f811d13e601e4521915b226104761c881691e860de4528835f068a0394644801b040a2c641ea84f3028a10f408e815f155e049c89443b9840a0a841568a4322b60ec21bcc39101a205a477585210a4a153458c86550ce6076c25084f7030e05ec47c811d206213a41fe912d02760c740f3844905e30ff4147812104a609d684b82fc823b0e440688eeb0a42149408e89c113f20ff409d835f063a049417b89e8823b0e440688eeb0a42149458c8673023a13a42eb83fd225a0a3c1af81e704a6425c25b411d87220384644801f011e195447c80d11dd61534075845f00ba076c25082ff0c12395c436886b10e22bc4596884d0f2a2bec47987bf101a032404f82150f8e1f3445a882b0f621f74425807f023a07bc13e827504f20de41788a39171a10f41dc85f102ca1ca435e84df236219f251cc39101a23bac290852512c60ff4375c13b02420bf418e43b987220384644801f011e0344775854d0d9a2e3421e86a302ca2abc680859505ee1c3c51c86eb077123e61c880d11dd61484292829505420ab447c8a7b133a271c1fd813b063a123c090843d05f923e61c880d11dd6148429289c113ca278c8968b79040602443eac24905191a5653d899d14920fec1af909d091d19ce50982c11326017433987d513b60aec27c88f9151e1a5448b836f03163e7405285fd0c1e1efc5938a6118c22c0442c856d1c32004c1088ae314ae1424262801b1b8e0e044ec81ef148a198473284eb13ea168420d91011409371e2b6869d1fae1b8439487630d6611d4502841d13b12b8e0c5875117ad1a5647c8a8f09f20bfc44688e30d721a5434e805d073215c48a78f7915c6295c2e281ab0ede0a1c4eb8a63093216141f1888695c713e415d805d0732453c0b480a50f8a2cac3de80d101d623e4547888d0f8e227417f90531e4203242bf8dc7169a39d453181cf15c6262a47cc4f905761a7402e839311f2245c2138a57031a154c05287bf0f8a2bc45958c5f20be298450287651fad23e61c9869d00ba15c47a1914f1dda3de452b816913ae1ca4052858116111f56339869d0d720b044c9805d111e232c33186550c3223e454782b71ff2245c1b7818b23a2295c2b4850f0ef23fec6cb867d0d0a1b6c1c089f50d4617e435789d90836036c502859d0faa13cc5308573098a14a4298801b19fe06ec8ec873114c64776321840b03ce0b9c37f8321022a1bca8ecc475193a214c0f78afb0c9e1c3a3eacb030faa155c30951d183160dbc15b805d09ee02342a98d4116061efc78a80150a8e2bc425686129ff3186434e8891073215c458c914f1ff63de43718a6102d2295c3948a0509e6153c8b788a91c5123e630c869d07261dec80a8ffb0dca1acc3578a570a9a149c2b889d917de281427b891701ba0d740f38597031a0b6c7e186870e5e190c53146738582264c56688f914ae3fe454782b706e247444ed84f90c1a1d347ce89170ad647644048673150e29843258859227a399423a91db93b2106c4fa51d98c1a3e7448b80d109f20dc415b8169030a05e477589d713ea0dfc65089d900961aa453085551fc223cc53851d186e20adc44788630caa143c6cb89f502f2202453084a51632186c2b38917098a156400f801b217717ec27586a30b2a2cda404c55509e618444044ff98582264c47c8a57159a01747a1891706ea15647fc89db057613e485d89f501b605cc58150bb959a23e452b8f43122e156487489d70362034c1fe858d027a168c09090bb14c2446628485670b9942ee2ac90e913ae0ff4069860d09f20aec1ba849d2172463c57881cf11b23c147b3869f14c53fe61608f43122e264c02e86550a1e1dfc7fc8d9713ea036c0b980fd16061f5c2798b2714c2026c30d80790e1a29127fcc65513260a541508685148a186c2f9809114f63a060ff8055203523e6566805d111a1f1c17f84f70aa223e44ed82bb0c1a1d2c89f891f122e275c0648e8122322a3a740c0d1072206a41fe8eeb0ade14945308323093a073c717cb4b1b7923e627b8acd00ba23e454782b706e2064473d874f14c22f5c58c891691f31954566855109ee01747178917031a0dd447c80a517ae350458187bf0e6a004c06b80db01ba2c04502821113ea27640f6837b0d6a2e3247cc375052a0a8447c8a45114e29ec6308f8b13e938be1c880eb0caa13dc02e888d0f8e0bfc5668b1901a215445308611093a12d443887a7115223e47978169030e3bac4eb80c90a4a42ec89648f98aa213dc14a82a1148a080c0488a7b1ed227d4502817b0fc31cd471442c19c5e0b0434e883f094221540e6805d03b623e41e985691d02) (ReplayFast.packedGroup 6 0x1740ed84a11632128c3e68809177e3a0479783d706e246443e18a5f09ee1a7c8ea83d4977f034458c81690ff22a6410d880d165a2c7c2798dbc963f19541eb83d502f20ee42244a99869a3bac2b58a5306e229423fcc16901a203ac02e82ff09ee06440c3817b149e0f5c4e689eb1b7a463c070886d10d62bc4596834d06be3224088879515f61efc4068261003e1484064809f042a04ec3e381210ff2038c0f98a0904fa09e435285970e6a1c3a404cb190f9a195402e84a1052a0adc15082ad149e0f5c48d8a2309e636f42aa820301220a44146886d10e208dc45488f310122a643aa8a530a1e13ac2d08a090d4a1b245df8729065e190c3414755894236f443888a9149e15547b687e119060cbc50487290d3e102432184590e0a15f43aa4a998caa0244101829116320f5c2aa84a301a2076c250834d06be098422a8a090fc2294c287856b09d63bac72385bd0d063dc4143480981222c641eb855501a219540b488091532294c28783b90ad613ac77585a106fe116a54cc17b13d6114c22c826115322822404c169069a0d7c77582610ad6114c106d06d14a5047632a8673058204741068b1f1872370c6e3880914a23a043bf85671aba3c5c29785290a620b6c67f81e7090e120419148098caa017433981db09420b0430388090ab2380c10d87c31e7202fc406880709da13346828bf1116603f404d868901ae152406e80771eba1ca477c82db00e6079c7fc861b0cfa19241ff832306f6121c08389629ff301545e684b69df33c5c34280552339371e6e18655125a24ac6e388090a1e1dfc40e8f170ace357424385290ba9370e32a834d1b8e0dd4528850f0efe370c740c05d09421f3479785d69b8f195402e84a1125a24ac303850f0efe3cbc40e8dc38c363c5c2b38d5d0cfa0b6c297853103ce370c3244c39963e083408e86550ce60b0414a82a1055a244c4268dc71d02036c77c8a511872292277cc9130caa01740ed84a10c0e156473180fd017e03043eb87db101621c46078217216e07b477c861b1e2e17ec39486a31a9d3be641383e507aa13a414581b10b1a049409d4e81922619544f98c3913c9371e4898655125624bc61cc77f0406024478b8e80963f083408e805d0ce6076c25082c109ee30e45a680a5017e1eec3df87c516fe31845788b2b1b76371c3e185db0c0e372c496857d0afe16047c58a27126e27e458f828f0c8601ca6e3c0bf09ee16ac32a834d1b8e0dd41ae8553018224dc2eb8a1f07fa186c28582051df217ec4fc86b50b52283427584310122292277cc08f032e10f424984eb0e52445a6e3c655125a20747b689bd0d3e0ffc3ba83231e2e0b6c0f34c3989ee16ac106811d0caa017433981db09420b0414a82a1055a213461c81451b8e2ae47c585530e521f5c3ed8e6310e22cac05f8dbb1bce15f42bf8f17094615ec77c8a5e9e2f186c28586849b8f195449789a3040602441458f69218a16a407484eb004a142c02a4c398caa0a84156884d052a13dc02e81db094230e42a98e630182371c4fc89e513c6080c048828b1ed243144fe89e90e6a23da6e3c5530caa128453d899d1492271c1fd81971b8e34f447b8a4b123a1dd41bd84969b8f1ca439a8495088a27fa61cc379133d2136426837506ba29244ca8a1f04062e36048915a909b24b449789a306be080c048828b218a24c2106c11d0ce6076c25082c102d208344268b8d187205cc0b6892d1256259c303850f0efe16348c785d50ace207261ccb8d109a05a40ed84a1109605fc61c89f313f22704287877f0c0e16342ea918f0ace112261cc65503b6128404783b914a225a4303855901a6463c10d83d5101e186c2858c0f09d6169c1db86a51eba2efc3948a2b0d0a3c5c0834b8d8caa0a5415082ad187205cc0b6892b125e268c5c689669873244c32a884b02fe27cc4f289e313822e36287877f0406024414683fb01a63cc412786829227195453d83b9148521360b4834d109a05cc0b6892b12ce1dfc06983fd1e62248c039484d8caa212c1ba89f907722942425c6551256267c1dcc50f1b2d08360b4811d0caa19cc0ed84a1058213dc0c6818702f624b44b3899f0c0e1544047820d06f238f410d881d101e142c60784eb0b4e26fc352907886f30a541508a7b125d083604783fd01a60d341af893101ce10f40af848f02420b6c03981e71d1614ac782411d8caa017433984a105823d0c58c80d1072204743e6820d07aa29442798dbb1e5e1554438829505420ab45b488f314860ec403b82031ed20a441fd83b9076e45641a286a5063a0d7c3448aca841b2c643e6805d03b613dc10683790f851f3630486070bad0de610684f71632017414a82a1055a0de40ce81a90fba1d542eb83e50892154410180911ed216642c785b30d4a1cd47604755894218246dd919510da16642a08d9d13f2178c61c4379855a0a8414a839101a22c6432a8eeb0a4a0de41f2882704061f3234ac3fb0f610de61c880d11dd61534156829509ee12846dd886d10e222a41bc85990b7216cc39490950fb90de6304839101a23bac2a68b69054213dc22f86550cc6017425088f900fe16043dc91951b3a370448985970a82178c31d8c390ea9083627b8b1900ba128410680a50f7e1f145788b2b1b76175c2a8835f096e1b343f0858e841b2c6432a84a105420ab41068695033a)) (q (ReplayFast.packedGroup 6 0xb6c1fd868509220c7427182fd004a10dc07440ed8ce60b0408e80ed02be419425d885f125a293c4e98aaf8c063e7242fc4b900ba076c2508607231e1f0c27b84f913a226e4120881f2322446c8a144bba0ca1fe4496818b149d057e25c805d02be217c25d84b900ba076c2508607231e1f0c10d84ed09ee13e440589d10482207c42c856b232244f40258a2113aa131483d85ef13be365c39b8cad13ed217e42f8a4f1d020d5c89e8a1e90bf0174250860706e20d7c79783d7227a09820afc0d10972076c250816902be1fe452789d3030a06440bc86030c6224dc52889f9196616342b580e10d1214d46d384a28ff312e40ed84a10c0e463c10d880f11c21aec27c86311ece19d43a687330e960f5c1978a0920f6294a35dc1690482207c0c2819102f2320225cc2b7057609020afc16901a2076c250834d15323bac0c8856f04821f3415d87f881db047402e86730582057c07686bb097212ee4e984f91e5512e61608673023a057c07686bb00ba076c250860709721f0c79784ed09ee13e4266881f13a226e465985671e721a2c4998a210eee042225cc2c10ce604740af80ed0d7601740ed84a1052a0aec15088f91372248419288f70ab2080c048866114f63da407487291cc61adc4ef8025018217ec39a8055126612ec25c810913a11aee02e81db09420d3435d892d13a60d7415d84f90c0618c450f8b4d014a372c05f80c10f7a1f142be8937116623841fe86890cea0c8c18e86f703ce0bdc5138e8b04be3ee235dc05d03b61284303837506be26e447c84f90c623cfa076c05d03b612845578f5301da24b44e9818d02e613e430186311f9629444fc821b01e6203c71e88e10bae19bc3258e6481db3d4c0b481db0942181c65d918f01da13e44dc881f0b3f05cc0bf8c8081db181c0ed8f530436203c470880d17e2128402e8e03017e20148c78cbb02d2027c03b8f6102e605fc2ac80ed213a32043188f671966137433a85870e661aec44e886110be12942cf890a990327444fb89330a12320284ec60703b6086c40788e10942207c1ea84e9089218c47b383fd0b1a168c6598a5f1e62058c3448fb900e63ea612f8f049ec3017425089b91256207431885670cea1ca48824f53852a0aec15089b9124205cc3308a7b13ed32ee30381db09ee06344dc82bb0c621d2c7624aaf82d22abc65d892d14a20d740b98a1f13f2023c2d180e71be932ee02e81db0942181c1ba835f137224ac47c84f90c620bc46dd881d0a12159c65d89bf0e66333c33a868b11be26f43bb9104955f0d340b4805d03b6128427b818d030e05ec49689b912ce267c303835f057618c43a580d307fa24c44418ccf087a15f4344848f051e0c8c129807282bf047402e867309420b047a1815f155e274452882bb09f2180c7958f2f06be0f5489e8344955f0e44068805d03b6128427b8d110c0e15445578f2b0f860a5415082ad11f224844c2832504060244330828b1ed20fec17e89df063a1cd434f8d3d1441344627b805d0942274c15d86311d02372c2b785811dd606a449b4aaf89ee0174303855106be23e40528b050f8a238459587e1147244f47a989d4947312dc366858e91f30a5415d82a113aa24841028755887602447d4415f872203447a1811d0ce6076c25082c102d23bac2b787cd02be274452883d5057613e43188dbd231e0bc64368af111662364688415f858219cc068839102d23bac2b787cd0a9a04740ed84a109ee061c0bd875502be0bc41af918f0436207c407874b181e3542178c0d107223bac2908525126e27e41fe813b225a0bc418e415f872220247a180d11dd615bc28e854d0ce612840af81230c9627dc22486311d75202600d8f6082bf3d0c27581230b521b344f4412381a20e4477585210a4a038451c8205087a2abc0af82f7024644b4178c2f103cd1d5615d82a111f21984490411d80ba19cc0ed84a10582198c32a811d10121d547b8906520f242544968a4f14a23a0428783b90ace357430d89f9098a14bc294853101b6007c00d85fb09d61a8c2ca85a1141a1adc21183252166132c266909d0bba445c33e8cff03761e4c3988a270c86102c03981e70dfe3c2c57f83208f27108c23a885910b6214c40587f715f63c94218870f03e6193c3c988d2a22f19541dc89f90b42283421185950e521dcc2e08475144e216c65189010fee03041e6814b126e046409e509d8caa086c79c880d101624dc3fb909ca167195402e8b4d014a03043dd8b27126e2dfc84ec859029611d423681190e520f3478586850cfa096403950959ee2195402e81db0c0e1f0c10d84ed101a202c6828bf110b2026c03b84eb212a156407e80db177e446c84b83b90b4227f284bc9f30b4e0eda5dfc655177d4256493892b109616848d489bea0f3419402e81db09ee02943df8b0104363c942fe860703da17ec4968a4f0aa62c0c5eb80dd0e7a41b650f86b5141941968328ff986e2467a7b8d0c91b8e212c0c58c389b8f05e40b989268eab202432a805d03b6128414a82b705420ab452789271236288c2ac837504060244148828d046e30e473180bf01822734203875514a6143c1dc858d09d604940a0813b1b87093c72386828eab195404882030522293c303805d0b5613dc3aa83d70c36142c78b868115021c643218784987319540c68173177f294c1dc89ea9013) (ReplayFast.packedGroup 6 0x24944cb84a10b56060c277857b127236f4069886d1f0e26640e9c69f210503be33986070152076c25082c11e86264407789190c6213d43a581d302d206a449c841780ca099e2c08eda83a73d0c4c884f50c620e44068860703b61284775856f0a4a10a46de886d15e23e1c46c899916b20ffc14a82a3063a123c8ac898081df0b047a189910722034433984a1163210a42778dbd10da3e1c4cc83ff0eea03b434f8d31063a06a40f3807105b6190c890826681db1dd41c880d11dd61494698892303cd02a633984a105820174076869d015203bc25c81d3090a12ec20b88ad0ada187c3f9824113a226e41b784310e521d8c4ef85cb13aa037420e86ab08ea216c6518d050182343429b87df0f6d172e1c08ee68863187c2b68509098a006c00f88cf0a5209044dc836f090a12e434e8fd70db617542e583810d4617d435785950b4627544ef81bb13ee037420e81270fbe1cc451086fb1dee1b9c3798647075610c4802832d03de0bb449090d1046e09541464431908621143fb890d0862052c3888fff0c9d27ee8828dcb1086161c196889d10560bca3efc41d08ea37e48ec885b10ae232c3fb8bf70fbe052c19683b3023d1fce02e84f917f61fca456c81d103e2abc1eb4417858219cc250805d015203bc25c80ed03a6121425d869d09ee02943df87c518c22c0447084170ada1fcc12089b90aa60dbc5eb8b030e5203747eb838113a91fce02e86030c623cac33a834d0f271ca47bc448582d243246e38485094614a429187cf0696062c3c9892a8f9f294c4f587938a124022242d0c90d3a12140c2818b12ce465c4954485a1921a744938a5302fe15a46bc89cc83a712e434e805d09420e642b8914f1ef205a425d81d304ae121430f913d009613142e484ed13a20d141ab8f2a890b128c1ea85c5050d095e1eb8a530c3e012c60641d38ae21a741cc8f790e52453c0b480d101d612e435c805d03b6128417f84f7169a02943e28b27165621646e0857d09ae15fc2c085350192128c3e7861f227a012c47286e11e761a4c35780e10bda180c12089d513be27dc1ab8ad481df02a4076869d00ba19cc25082c10cc6195430c80ef1ee2121437b885f097621842b6850b119e13142948531003e006c2fd84eb0d461acc3578595115a074c3bc83b90c4a3c5c2ea81bb1612095c162864304b20954785832102320bb4545879316f61cc44fd8a4b0fe628a25bdca1513fa27fc3f9c0dd0836052c3f983288f272dec3c980dd173d1e4e3c989e896f728545bd89fe951709845048bbf01ba10bc48d8a8b08612c2603981e70c92102c8688f4911a31bfc408c3c905f9074e456865501da02a4160867301de1bdc250805d1ee2121425d88610a1618642b684c5003613ac2ca801f0bf61abc35986a3119e14c4294869d10be198c0ed8a530b520d141db814501ba1edc39487311e2e19f4515862d0c8601cc17383b104d62044265815512d20f7c0e941558816050c0aa8f48902301745a68dcb16a6386c060858707a2227440882348f6f107423a91d9193a216446881ef164e1edc03f809a915b195407680a9058219cc07786f7094201747b884850976218428586190ada131400d84eb0b2a007c2fd86af0d661a8c46785310a521a7442f8663124e24ac4258931137e1de41dc862501be106c78b85d50376049c456873123ba26f2456c2ff08ea476465188cd0f920322430c6190caa1a74251805507aa15a428787791ff60ee46bc86db070203a40dd85f9184a009242fc34d1ff6294c1b7892a8def12147b886190caa017425084f7014a1efc3e28b2718c22bc45808b2b10b236ec20b856d0a16131400f801b0bf613ac35986af0b2a16b4809834d0d5a154c5818bd701ba098439e8a148d5b249c49890fb137d16b6394876d1b8216e42bf85531379105e02a881d07ae154c1b78d0d1f163c9406b844903da105a242cf710c3219542508295056e0a8415689271236288c10180911b0a0a441468a8104c208dc35780dd06ba282422d8145177e13dc2a9859701fa3f0c3eb872910e23c5c6dd83d681df186434e805d09420e642b88b1901a2453c7fd8f790dc6128c0b487290a6a15f407782b7090a0f5425dc6091e5d121627b8b09011903be25083d714a628243048597232902a6076869d0d72017433981db09420b0417f8393084e0474054848509760aec27c86030c623cac5a680a51e5e372c3dd87bd0f8a22cc4708b2b0cea1ca437b8fd71ef21a4c1ea881d0a9a238c82f85ad06ba03bc43088ad0d5a129448544bb8d3a0e4c213848500ba076c25089d1137213dc2a984bb014a1efc3e28af1165636ec40f8fd70e521d9471489de8977017415688f921ae2614192835d0406198414583fb1cc60bf4671448580ba076c2508f5302be13e43018631090a086c406880f165a13744708dbb0cea1ca42d78fd707a9121627c805d090a3f5c39487710cea220c46f879901e224ac2bf89bc890b13e402e819d12560f540788e2e833b13e402e818d103a45d46de415f93a206344dc40a9884e0e4c34e805d0ae203448a78eed1ef205a40ce87290ee212142c98323063a14d40f384a30c3e44f402586e105fa13142fa85f9051613b486b80a50f8a23845958d5713a224cc4fb8599015104761c9869d0caa18643bd901520263de42fc86b30a4e15c45f7805503ce)))) (q (q (q (ReplayFast.packedGroup 6 0xeac13f82bd030a05e40c5874d138627844d0867501a6038446f8da7165a36f450543ab858202a40668a110ce6071c07681bf0bfe18c427c81691e8626840b9817f13c2270c04785a301a616340b1828f00e6048c1d588df165a42e488c8a0a87570ff406986751ece1ca450c8ef70d3e3ea2091c29505522a2c50040cd82d2071c0c8818d030e05ec13f89a113862784068839107fa038404780cd0246149429083250dd503b60768a11163627840bc817304fe3d0c4d040ed82d2017425084f70322063413f89a101da2c6450c8a0b0c7615fc3028cf51b7903be15b83710f8502a633982c1015203bc4c483ab132e1a745cf8c0d132215a42b989190c0618c415c85c5124a0dbc45e880d101e202c68288e110b2386406089391af2128c30f8509098a172c00d89070b92192c2fa8cab0cd917262848e6509d625ec2d0841b2202266a2e2c5690d3a0e6406889231ef217242e285350946187c6e24573858202a433980ef13120eac4cb8c0d132215a45cf869d03b6198c32a86191636143c3bc8ffb0b9625ec36d86850cfa0d341cc89070d461abc14a892501ba266c2ce8c25085215cc29485d50376049c58487df0c861cc44cc4c258c12155c6724c0d858202a433980ef13120eac4cb869d03b6128460689190c0618c415c84f50ea219d446f88d9165a2c046dd821b08520d5c2b6861f0b96241a606c2c1015203bc4c486730756265c5cf869d0caa1864606892506de154c612856d0a16172c2628907003e006c06e85fb09d603f435785950fb6266c595873d1d7e38a2612c9250aa60dbc0ed84a10852015430484ef1b7a40c4438829f0fae260407e82030122319a606c6190d3a12841cc857101a22c6437184290946266c30485350b2e15f48ca4b9f8d3a05a4491892502ea06040c7897b127226442d180d30b1a15a429a85cd0a12128a58dc6550771248e1cc914e8757076c250860706e246444cc83ab1246246431882b90e9a086c477880f101610a447088590cea19b423a84f50c962644732907b12f6108c4cd492387560dc430381db094246444cc869f0caa1f544c8850f0b161dcc1dc897b116a24942ac80db01fa1f5c405821b052a0aac577864312fd22d658c84a3050d1f5632a84a10aa21d3c22184291632186c49288f720ae241c47a8205205e01a2221c4ef190636f21d5c3710c0e076c250919113320bfc0b48443123218c415c874d043623bc402880f08522bec47086750cda13b426784f50c96380c4c880bf0ace162c83d8e650b9a266c4bd85950d4a05d40b784230e1624e40648e770f8e049445a83ab0dd9110e32a8443124a05d40c7897b07722642221c65506e2181c0ed84a12322266434f8b190852128c22191d51321110e2aa80d102d20dc430381db094246444cc869f0e9e05f40c484ef19d225ec49c9031042e023c20585911cee0a5414f82ab03da050c090898112fe1f5486140ef815219cc25082c101de1a741c98427023a264448c84f50c62057449285531246110c214856d0c3e3f5c2e587290eca241c4cd80dd06ba1b7e2cb8fc2888702a407782c10ce6128408e8919084e264427a863102ba249449185530c060e4c34e8c5f10e21f5c4548e4320be24e44cd80d307fa44b4357876503ce1b7c2908443049626645c88aaf9766097c7454443852a0a8c24884431301248e213899107261a740b4818302ee24e44bd80d307fa44b47b2831d03ce0bf421b8121091e094c09c415d884e26441c9869d0ae2453c7768f7902d224e4394841681df02a433981db09420b044cb860701de24941ba855902ba24643188923173e2abc4c885090ace303410d8cb3101a1a2c682899916361ddc0848938981b0a5415182af130225fc10180910cc20a2c7b490c51336241c5fdc73311ed2abe1ba84f50e962ae4704897b101e2abc10d4b9f923218c42ac83750c0e076c2508169173e26442848ffd13361a943998f5d1a9e0a8c1578aaf11e623b44c0897f12f622fc7c382030cc20a2c0b5868913321bcc49c8777200d2e7e1ba817709ea1d2c5bdc97b1d8a2abe14a82a313022a2e3308a7a924702a4160815d1232265c07789250ab20dd4339860703b61284214862b09e238f414a82a3055e26044bf820301221ede330828b1ed2148e2fd90c50d6d057616080a9132e03bc49283750ce6181c0ed84a10caa05743db861b0a1622b429189910efe159c78b8109052a466449c48ad8a4a3c9a291c50b0c3619542ac83750c0e076c29184c5097a007c00d85291159148e285861b0caa15641ba860703b6148c29084c1003e006c456c5fb09d61a8c4568f170cfa0a5416d8f5d0c921cd4599871d133522b625087290eea353c4cc8f8711d91ede32a8997124a15641ba860703b6128421484311322143c3bf83b912f6036c07e87d70fa6202c4388f8704363edc4cc82951cc6162c34180bf0182190c49c807303622de2218c4a3085224944cb84a10b5613bc2bd8dbd10da21c47c387d7115226647218e190d3e24e405f908282bb195416080a9132e03bc492855906ea19cc30381db094205744c88177086225ec285808f09d6169c4cd86a50e6a44ac6a7829511da3c5c7c38775133105760b48655124a143c3bf83b912f605ac49c80d307fa16345bc8109027637cc039852502ba139c16d837b01d23be2218c4a30852) (ReplayFast.packedGroup 6 0x5a4508802101c2008c77884c50dc21ca41d581c10a5213843578edb04fe083c3c382bd08160c8c18e81e705fa0474338864d140208dc146811504aa1c0a08ec8df11aa1fdc57d83ac819b0b0408d8a130152071c01489a1005a282c58c81bf0c6213e489e81c90ade002400580270d5217fc066827f057a1d341ad8c030cea46445088bdb1432142442c907b098a083c2f7841d1cca11d40bc89e0819b0b0408d8a130152071c01489a1005a282c58c81bf0c6213e42b780d1001600147a1839114223bac3a580cd03523b6c2c089c2823702a400582c1005e00cc01589250852264c89e8b190ade241c48c86030c62046c08e89970d3a0e642e2861f1ef22644370872909ea1abc0ae899b131210741ab82b90f3d047608d82c1015200ac4c9802f124a00cc2148b19123218c4301913d120e15bc004800b004e0bfc1af86a9023a262415c91910e9a300c4cc899120f614244cd84c5083a17bc23a8e6510b6215c429897b0fee2fdc57d80df196e167446d814b065a1c2c0f7807d076642fa08ec11b058202a40158993005e2494019842916322464318856f01a2002c0028f4307222644775874b09ea06a476d85811271046e16080a90056264c0178925006610a458c89190c62180c89e89070ade0344004800b004e05a44918eeb1b4e265c1a683910042038401186a9131225ec15c91910e9a05f40b7841b1332264449c869f0b1641ec2058509028604ec4cd84c500e604942ce85ef1afe19344c08237051a0a4c12980ed877e0c82054c2c10ce6128405481c700ba03b434e837f023609fc08e81bf09f218c415e831b014a372c50587bb0f8a2c9c2b6861f16fe2bec47088590b9607241d689a106b22b8c50886eb0e521cec36d86af041d1bae33884750c96106c73289e0875b1a7430f856d0b9607242be827f073203442e2804b0dc23de45088f3b0d461abc39487870b02035c070820f138627842cb841d0816052c385832302321b9c0f38f0b04be1c0a08ec0a90582046c13f837f01da1a740e3805d0ce6128417f86550c3204744d086eb142215a458d850f0ef23fec2e589e10db61a1433e834d0392036c35186af052a18b4107859d075a13cc43084bd0a5233fc0dd8b090c860b1450c8a010e6201e45be43ad883602948828dcb0f761efc421885b16fe3184196847508da052c07a873102620eb44fd46eb9342186434e805d09ee154c3758a01054a02943df8af10eaa12b4505856d0b96072406e835920cd1d5627b805d014a1f1459589a10aa6186429f85470b5a16e4833873d069a3f9410746eb8aa6186432a8a811b0a1abc0e4820f01ba0d642e4c73d0dbd047634e805d09420e642b88b190b8a3de45058a110e521db4279854f0b91046e1bf80a901da1a7416081c700ba19cc2508393084e047450881bf09ee18c41d589a10aa6046c0528dcb0f8a15f42bf8581165628644e1905f0ee20ffc5c880d3225a083c55786468237154c27b8295056a0aa409189a9140227841fd820301221984145829101b63da4503840f22b2083c57b831d0236034c4e143ab8ae23bb47bc89c30e52099a1bfc0ed0152071c0b480cd12462844213848481db02a40e3805d0ce6285c076837f037e13e431885ff075609fc15e874d1e6d0eae05482c1142e19cc1bf81bf0bfe18c40e384f901da017425083ab13421bac50887550f6e02943e288e10cea3d9c3998a1920f6083a3dbc295056a0aa44d48a0104060244330828b1ed243141078bfb03911d5650b89a10ab206fc0e3805d141618ac7978b69052a0ad415480771352280410187b68dd715642ff874b11ee2ebc0e48295055208143aa8a00875719cc05482c106fe06fc31881c709f2285c076805d09423d0c0688391142215443a58d3d1db628642be85810d3e0ffc69889c3063a079c0d4830b0276097c8978fb886ff02a41608a1701da071c3398655075609fc2b98a111636143c4f0837f1342412c2ac80db1a1a1f5c3ed8871181e16f4505861b0ace131400f801b0bf613ac35185a11a9e1cdc10745bd8c0a42e21bfc27f0ae628442878b1b0caa017425080d1163215ac50584f30c0a3cbc2aa8dbd16d20a5415282b110e201dc50089a911e613ac1018291051a168411b820f08b61a9439b80e506fe1b0408886890b7a22d22b9c65500ba128427b85510e9e34f450c857314162c6430d850b1342412c5eb829505621a0432189a88ae71d3c2a884f700ba12843028f2f1b7a2da42218295054a21c403b835b140222a40e4820305221f8422ac455041d0eae32a80a9142e0eac5088b1b0a1e3d0c3bf85731416186c2b38f170cfa22b425e82db0a5214c40f3864911ce33fa2b9c2c1015226842ac89e10caa03b40e3805d0ce612843028f2f16d20a5403b80791df228040ff80e88757195405482c1142e03b40e3805d0ce6128427b855107561bac2b9861b0a163c5c33e88ad052a0b6c31680a500e6079c32489a91b961ef41ff8e9d0b0202fc64b89c28ae7285c50586050ae51bae25087290eea172669e8a188ae7268450b85510b56282c251857b217221c43eb88a91c8634bc21cc9c31432074e06981d28757154427b805d0942034458c8391141618147978dbd052a21c44548d2f0fc22864107869f07fe2f1c3668439063903b605482c1038e19cc250816901da06fc27c86310bfe)) (q (ReplayFast.packedGroup 6 0x2a41c7805d03fa07941fd82d31b422fcc53683190bfa17c42f78027003a006c0ae81bd00e2396c131862d0c8a31445b7829109221ca43bb8315075a1284797881f22aa0f521d6c5d9159a276c52b89d714c221ec889431580ba0eb425083c7062a1c9e27b8266878f24cc15489c6875b276c1548a44837b2fcc00e802703fa36842f785f10bfa0e3c1fd81e5063229b4169912d0d3e19141328c5116de123c24882fd03621ca43c083c70e4e06f20aecbf3004e07f46d085fd071e0794536805d122e057440e84a11e5d06f60de8a57062b294447b8344837b017427b85530b7222a443881bd094234f46de8a5e837b2b3485c8a6082cf124c1bf811d01520e3c0fe861d0caa37dc1708b0b1daa36842fd8027003a006c026911f00e60eb418a81bd068611f43248a670d021da426f86b702ce0bdc54d447d87fe1dd42484343887a111435b43158af6128c32a85fb00ba034c0e9864914ce1a04394876908fa13b435b8343062a14d42be87b7014a1efc3e28af11656370447e47b78ce61edc2508a670e5201744d58edb0aa218f44ca49ab89ee128402e8a670e5234f4525829b14650eb617081fd0c3a36841c78ed5223e013401386550bf62c2c02e8eb90c92299c340872909da04e41d680a50f7e1f145788b2b0eaa23f64958a5714a216f41ea47559b8215fc2c089dc875b0eb433987550f6f424c1d84755894201742c08dc1114a3674474863b146519ce4c5829b14890eb64e2829b138d04e630e81fd0caa17ec1708da1071e3ae453387690d6e034c1fe83ad02723a24247449386fe0474054838f00ba07f406880491e323d0c5f9904900e6191c24981a90ce61d5427c87b714ae29444b484a10bfe3b34515869f07fe26741ea856f11f926762aa8b0491fb188c261822d0a52123438247b789f201740fe87b70b02239c25086311b3a3b6c3de874b0e7232bc4fc8a0d00f2197452480771e3d239e2c084f900ba2b344c585510e9618e448f800b1db51ede4eb8937138218c42a885ff0e9616647a086748eab276c4e989d113ee24cc4c284a10aa213dc2c0859911d234d2339c04903fa0a543aa822d00ee008404885fd0c46044c339854d056a2da441344939e3201245f9864703fa41247a180d1071e01744048eeb0a9a15bc292852116f2124c3aa87b709f2239c52b8a51160a0f52473c4f900ba160447387df07fe1c143948e611b82002c01688a514c223a441348e789f2017431a87451db6002c73047df80ba298c5138b0514bd1ede02e89db13a6274440f84f716091d560fe8295045a17bc57386eb8ce60ad4154899c8ce7261414d8920892701744b4893313ae24dc4e284e909ee46ca1bfc0a902d20dfc3aa8493077e43b40b9817f13810efe1c780d30b1a0ff4798813b00e60494169903b077e123a249c0a906fe19cc37587550f6e05a408e838f00ba023c2d1879f00e21f7c473817f1266275c49b89c509f218c42ac85ff11fa26ac2498441087a11144e3896312ee1aa41b087331bb22fac6a749ab8bfe12843948777135640b247ec9d703c212841e683ff11fa26ae34589dc91cf01744968917137217fc250863109f2259c4d181e110a6239c2498441088a10dc49789bf135641a41198c3691cf1ca43bb8861910616144de4853922e078425083cd07fe23f434589bc8fbf0e3c0f283fb05a6098c18c8c51091d1e7e06983fd1e621e7c16980728f6f0dfc0b480a9071e07f414a815d02e605fc3db82b505521f7c4e089e313ca034c048866119b60a2c7c98c5120751f7e054808f0b461e7c54589c68f3f0e3c3cf47b781520e3c4fb8933011e168c3cfc0d307fa3cc40b1848f00e610f417e903a82bb0a541c781fd13720ad415489a302ba24ba3aac0a906fe19cc3758169071e24ac52889d102e605fc4f9896907fa1d543cf87290e66124c22283b68f3f034c52b85ff0c6213e4250802901520e3c02e81fd110619d42be88df051e2cb403985bd03ca29b41ea4755852a0aa4247844114851bae0b4838f161624ac0b9817f13e625a41fe83ac8ce70dfc0b480a9071e01742d584f7031a061c0bd892d122e259c4cf84a101a60ff41d6815f0c6217fc3a58673110615f42bf828f137a01cc34f8b6c8ce70a54154848f088224ba1d6c1fd0c3a195417085fb092e123c3b4843d0d6d0dfe0b480a9071e07f406880491e863bac5f990490a4201cc5bc91ab04eb061c0bd89c0823b02a4418883f0942046c08e83d316163d0c41488470bfe00a413a88670dd20b0602682938a122e2a13ac38f03fa0a5415a82a9135a29040aec1e507f602443308cdb05163e4c6288318823b046c41f84a101520e3c02e81fd09ee047442380290abe057441485ff0e9644fc69e8295056a0aa451289ad14821a7c0f280910cc2336c1458f9318a240320aec83f09420e3c0fe861d05c23b546d0804d135a447c3748a4119520a6c433411d89ee20fc250805d015207f406880491e322fcc8248829135a01cc31885ff0e960ad4441857d0b0225f40d48b78823702a41c78169019a0f4c7a1884702e605fc4f8897d011e168c069858d07fa058c0a1807305a609d481d40cd82d206340bd884713e203440248d38815302a40058005004e0b0408d8a13038e00a401689a11416034489e8b190ade06fc27c8631019a285c34e83991246171479d861f1ef2) (ReplayFast.packedGroup 6 0x28ec6e48185125626f44b3858b236928ee864816900ba249c5118a53065e05fc31e82470b1638444e6499d89e6128419f8dbd15e2236443888f30fae155402e81fd03ca12cc797829511ce0af415289b912420dcc330829101fa036c229c0dd13ee114c4ea48e780ba0cfc2508f2f052a07942798dbd10e21f5c436855503fa249c12086310552246c330829111ce27ac06d80fd01ee02fc00980c1116627343448407069a0c8a473c6611b22114c5048bfb04c112ce19f855509e60f1c2598dc9137218c461a44b39b8e43240b4892713d6294c120817f0b4605843188f67139a048433a832f0e6643445048de305f90f1e1e382bd031626e21e3c2951b8e43240b4892713d6294c12085a30552246c3308d910126282413087331fe10cfe27982991052211c15e8dc8829b2b3454789db14c2331448b412b823a017405481fd0c3a0d0425083c7067e310c039812b1ee2124c3c088e7092604ac7b881fd0c3a310c1e38341029a3dc4250861d03fa19542fd86a300ba1e0440e83d7104e15641b981e10c7a0ac43ef84ed09ee0f5458d844901b603f46c787d70e522c9c342809b059601e41f2414d8c3a07f432a85fb0d4612a401685bd052a37741a684b2825707f430e8c43078e0d0432a85fb00ba0e5406890491632377411582950596073c095899d132a175c52789f9149218f401684f31b9a107c03c882116a615f43dd83cd07be2dfc49b8ee51e16294408c85990299267606885bd07ae209c22483e50c7a01e44ce8caf09da13dc1ea89fb8ad6044c01080e509d6168435b499d894601743de87c516a22cac12383df07c213a452f8ee503a60f542a684f70e9e16642dc45bd80ba13cc4ce412b963205a408b854d0a4215ac2de89ab0256293c0c88a5093570f5c0c88b1e825718f40b484a100ba00b42798605096a21b45a8879511d2091c09583cd028609d44b445bd944606441d8433f815204741e3834109420174013804d00923dc42de8073067e239e4ca85d7125a293c0f0863d056213cc2ab8b4d16a60dfc05f83cd07a20f841a683591476289c50f82f70d3e0c7219fc5bd00923dc4026801b004e0f1c1a084a10c3a07f432a85fb0d460cfc40e83d7104e15641b981e10c7a1f7c27684f709d60f542d185a10892163c06d87ed8e6e363a3efc05d1cc6030427482b11b962d4c833857d079a0f4406d8f0b14ba0484224433f8b7a01247b8804d0036009c1e38341094218740fe86550bf61a8c02e84f30c0a15544ce84b5052a21b4259834d045e073c7c38795017e1e7c1b9836101820cbc5118261139a1a7c205829b063a246c19f82908f3f249c15889a28b7b01247b8804d004e0f1c1a084a10c3a07f432a85fb0d46017485e82d7069a0df435b85bd0bae24b450f84f30aae037407e87d70fa621c46de84ad0bb614fc6ce86bf0e521d9c7e18a508d7f0b5c32a861d0d0a3554287864314a218fe2bf8a268b7b3dc432a84b3103a0f5c25b88f70e521d3c342850f07a912ce25184a10caa017427986050aaa12d4436887111e6353c36387290d12178c2f586851b3a1e54287857d017e3d1a1e3c341094218740fe86550bf61a8c4188299078e310c4d682b10966211c7b8858709261ba22c3c05d09e6158458244b3a0922c644f886e902f200b46548866878f220443184a710fe2274250805d004e013402486e9108e13cc6548561204216f41b99167002621b443884b31f0e23cc2f18d730b0e36721a0c61d03fa20fc5668a8f0682310c4c583c71ee2245c1b9855906fe2984249c50b17150dfe01482b100ba13cc24e837e878f07f430e8c4313160ac444687c7107e017417f80eb072a412458c8ddd045627d453082cb039e05e401684f3093a20847978a45169a2c9c20f80c910b20f7c23986bf08d90d0644787b30ff62a3c41f861d03fa19542fd86a300ba081c013804d009229847b8891709e612742aa8373068227641be90bd13160ac41bfc7ed10410d0606e80fd20ce1f5c3e882a5164e20f40f8809d200a01fa0b3c0290c1642e20aec5a30f3d0476054838f03fa04741bf849302ce05740398315078e27ec3ef88e70c462e2c636850909be1384271863f0bf6009434f83ff06820c74293853109850d061a080e90d6e0bf41a1875f1f49239e250805d11fa1e044d547df93f6245c4ed89d70052239c3ef829314ad27ee02e8027009a1f7c25088fd13573cbc40e881f09d2209c27c80c1169d23f647e85ff0c02175a47ec9d30c0a207a3efc05d159a276c53087b7893a182c79743c783fa0c54323838f01a60ff479887b7078e31b411688fd0c7e041c2c887de8c7f128402e863f171613b44d580a5005224b44dc892b134624bc4de874b0bfe15fc86e49ab8f8a23844d58a5113a228ac2ff8f6693571f1459587bd094201744d58da9137a289c2a9874b0bfe44fa4d5c9d31eda288231fc7810c7d23f61fe80d31e62017448b8acd13b6295c2a9874b09f243fc2be857f0286298c3efc48d1ded0f1e013804d094615ec0e983c70c7f128431f85db0fbe29442ff89d08fbf017427b8dcb0afe26f42a987de8f6f17f431184a30af6074c1e384a10c7e1e0601490e28c7f0174797881f07aa209c52f84f90afe381a1e3c91700520eb652b898b14c218fc5314315852a1bac3308280837b276c15a898a82bb059c249837f023a))) (q (q (ReplayFast.packedGroup 6 0x26442ab80dd0e7a165c2778fc2850f117c27982870a9e1f041bf89a5146a03742e447c189521e043cf89a310421f04356428792560ec42ab837e80a702a4024867b0256264c05480490cf604ac30e839503fa08ac0e78ddd0596014c251904901a219542fd84a110aa10a44bd8981132e107c3028b3b120e0d6c8c888b5133205a40be869f1dd626442908286967721542aa80a903fa0124824897b01a20e5435180e50d6a2f34089899b00ee15ac39b859d132213bc3f28547230522d60548053009219ec0958429132e18140fe904912f60e546ee82cb1302107c42a84a10c3a08ac0e78295232235d44cc89910d3e162c45a467b83fa41241ca8ddd0caa18742fd869d0ae217143578d9b1ef216a4010867b09d52c2616e86430d01299e27a87451a7924d630182b90ea202ac46148e789e236ea461c603238d1f3e2bf91948ce70dcc3a6893480a7014c249444f9b962d4c2be8e1c833b18840fe8da1067e0c540af84a10276109c34e805d07a626b442386e909ee18f4014856d1b9638cc2bf8a2482bf00b4227411b825602a431081fd1b4204ec19f8315072e0534636822b039e0eb41168073084e1a740b4811b02be06741a58e6d1fae14a429884830286449c8ab892a833b12a4016819c875b191c213869d00ba20fc52b898b122e276c52284f70aa600a40c68639014a1ef43e28b511656091440a905f0466298c5028a3d0dde230a0a6c0a903fa04ac3108da1067e0c54323813b084e081c013804d029a12841d6844f103a207c1ea882709f22d3c70380c10afa15fc30ac4e914be1dc477b444f8942191c213805d09e602943de8b51089e3cbc2ed85e10c0245ac4c289d10afa15fc1238a210b7b0f343b88efc889f1284414860110cd0eb6054820703fa04ac3108da1027601340a68027067e0c5403984270236057c0ce834b903a06341ea419d8c6213e40b484a100ba18046de819d10da1e9c49583b116a223a47c4817f03c2091c2be80bf1c2225a219fc69d072e24543bd82e10d5e3de4533847d0a42149c1ff8b3321ee0c720a6c027084e1ae452b898b122e298427b818d093a0534323831513b60eb4703877107fe15f477e414d893a2234462883f004e017433191310c2a19cc797413b8d3a18841cb81fd009215c4491822d091a3de2095c11d00ba02a40fe812b043a113c09d814d06960cfc41889d3125a13e415e8aaf0052175c052862317161f1428484e1165629442fd855315c6417c1ac906c867f01740fe833f0b7a1f3c27c86310bfe1d3415e867511be23644558bf11746029401487810c462e2c28484e1125617ec2a887e1167e26fc35a89308f9f07f44dc881f0ab20dcc3118b8b0a12138427189d10bf600943a786a301ae363a2dec05d1052211c27c86310bfe1d3415e80291e6d0cfe250802d09e6181419f85bd0aaa36f4557834d06fa21c44dc8f7f13a90d2e0a681fd0532293c49382410ab217fc1a583d70c462e2c28484e109c6294c2fd80250e9644fc35180d7052a363c389c34d04590d2e12085ff0532249c2ac80290b0e2da415a807711ce288a0a6c05d107e2b3454789db122e05341b984f9057a00a45c58ae30a12295a09dc44f043a04ac08e80a921921c4c09d818b0696211c49689b91256023c7d8874d057a24c41ad88ef0526207209dc11d089e1c4c2508dc7219205a410e812b01520a645278927048227ac52980290ab205fc27c85ff011e3ec44e6826101a6163435483610276048417e8b0911e621c46de83d70ace1f3a584c2410bfe1b1c6a7868b0e520cbc8688ef703ca191a389ca8f0316245a227c21d0256047402e80a903fa0e540689049089e128437587b71062274c52784f90c622abc2eb8623171615bc536913d1de21424270811703ca14bc2948a510bf6070432387511db61adc2bf8a271dee102c3898702955f128402e802d06351ede1ca80d103fa412437585bd0f6e2abc57b8b09171644f42768509163e18c42ff874d0cea237c46c8bdb11562e8c42c8b3b195a0d145b6c59918252cee4f489f30aa22cfa58fc9f713aa27441ad841b0e9e154459d8d509613412447e881f089213e4318874d0cea237c5ed8bf110b232bc656807718a612da57bc1fd052a0af41168623103d2abe41486e913e213e431885ff0e9a0af489e867511422f6c61147b78b7a07f414c83d7048227ac3118b8b09f218c42ff822d0a120a54529874b0b3240422dec4a100ba00b430287b714760c6c2de8295056230ec54dc1e5130928ee0168829133b0af443347b7853209042de82b5052a2b9451146eb82d2045c2b5820d096706440bc89f2819b03341e9444f843a02a40fe9049072a04ac08e8207107e223c5668a8f13b627d43fd82bd0e9a05e41118a610c4629b489e901d045a07944ec80d705d21aa41ad8cb7078f09ac0f8422380ba00b43db421d8256047402e80a9004e0134024814d0942087441889d30bae24b4527818b0635087609580a9009a0474024814d11fa009c02e821d103e20741eb84f90c621d3415e818b1e6d087609580a9009a0474024814d11fa128400d801d004e01740fe833f133a01cc1e38f2f052a1bac3308cdb052208ec1dd844f077a111c35b85fb0446087418c43c7933a13cc250833f1b7a2bc446c887111e621b45a8855500ba05a486483c70966073c7c38795017e) (ReplayFast.packedGroup 6 0x26544fc82ab01b630922e4c0530272017c1d7821f0942021432a851309d6165425490e70af617245088a170c0a1f063a784428b9312a425185570942076c3048f770b7e3b242779195017e36ec2be84d70a6a3dbc43645bf894229444b49191089b074c515434180a60b7409c805f075e087c04286550a2613ac58d85a115a611343c28341004e00bc05d8a0b0b7e17223c2c0530a9a15642eb85c98c3629aa226c3af21ce155c1a043af88be41948258a16868312841a08f7b1eee1f6c0ed85eb0bc2303c1078a170d4a1b1a1a0c937138225dc143c0db0d4a1fb210fc05f08be014c09c8a13122e2b34832821f16360a1c0ba89f4843f2b342ac888d11c6014c09c8a13005e117c04286550a2613ac17f8a570e9e415c55c885b11ea27d42d38a050d4a087c03486970c221bd46b68a610f0a262c16e8f16850f1564447886300a604e4509802f010a195428984eb0b2a2c6c2d089f5140a036c352873701fa2cdc3ed8deb0949017e029869d00be245c0578a57031e014c3d5805f14c21a740578a5709de245c04286550a2613ac30c879f13b2037424e85570272284c1b780330b2a03f43eb87db10e22cac25685ad0a8a1a1416e82d11316410c52240af8c32144c32a8779015e0b74342405f80a6021432a851309d618643cf87ab02721284143816900be063c0c489a1103a24c44b381db006618242a784ef06ae38f42188295215e268a02fc28702d2186402985130caa017c16e868516c21de4037892b046306044b4405f80a604e4143834121ce021432a851309d618643cf869d015e0ec41a2837f142224ac0f0863d00ce0aac06e860902ea086c5a39097100a08c4355841d107a0cc464781ed00be290a1a0c69d00a61eac2898085103a0f540ba8181163602bc56989c0850f128402980850caa144c27586190f3e04e42ca828705ba2c24342872906820ebc873854f09de16b457988a910e236ec4d085f91f850ebe02980850caa144c27586190f3e1eac09c85951416207425b8a5f06de00bc2a980dd0afe2be21a0c053010a195428984eb0c320a1c16e86850ef21d842d487290f3e1eac09c8595068a0dfc1db8a1112560f5406e86ab083a076c0198557184a03f414f87d118c2290c41e8afb10ae080c148844d065a1c2c23883af14610a1e2508053010a195428984eb0c321e7c34e8139015e0a1c1a090e70a9e13bc2e489a1134624c41ab84308b93128402980850caa144c27586190f3e04e42fc85c90f822a042fd81ed0faa10c40ed908d206110c60f084308fab17e40e48a0101ba106407e87d70fa221c441e8cf90a8a0cc23e0c4a100a61eac25186190272144c32a86d50da61a1433e82950c92074c3e089a903b640c23e0c4a103c2019c8188e630182270a2fcc36f06b20722057c0850caa144c27586190f3e15a458d877901d21b6c28d86850bf2192401280af1c6d1e7e10286b31f2d17260f384a10b9226a44d2867b9b7603746be45c989421a740f080671cc602fc060902506460bf41fb89c308630aac818434180a604e40f384a10d3a1eac505881d104e076c017836f0aa618f403382ab1cc602fc06084e906820c8419182ed070212dc06e80fd0fae1f444058819107a3c94122832903da08c402f83e48683019c1e6840b16461d2452f42878d3a014c3d5845f0272284449583d50762076c42f802f0aae18241558c250436151c4394139810a195428984eb03fa18741718c631f2e1a141cb837d0e2e1ada029c0a900a604e40248f190cf604ac4c4413980a602a430e81fd050e04e449e894b0256368419f4139850e014c054885502720a640ce812a850f014c0548139050e264c547814d1e0104e6054861d03fa05a41a0811b16163684492899100e60cfc0c1813912710d060298f7113110a1e25080530152124c32a81fd0c3a17ec143812b132e249421489890c0a15640188b0b215a26440e784ef086236f41b08871120e22a435a87e113350a1e02980a9092619540fe861d0bf60e5c34e8fe90d661abc7fd8073067e09845048a5313120f5c4938a2301ba165c27b854f00ba1e040f0863d173a02fc06089cd06821ca43978f79065e148414343418d3a3fec52984a11a7a3b6c197857d0eda0a1e7a4840b11a20c72029c0a9092619540fe861d0bf6014c1438341127a24fc4a6812b031600b41cb869d197a3fa435986af1ff6250c4a48951129e0ac41ac873d0fe220821a0c28700a602a4249865503fa18742fd88551102221442386e902561e042798863072e1a747f486af094e3fec4d68a0f07a60ac439e855d1a7e33e2143c05308be02a4249865503fa18742fd879f0b92264c1a08a61072e1a747f486b30d5e3fec143479f80a6117c7b88925031e05d44c88b1b12f5172625080530152124c32a81fd0c3a17ec35185c90256265c49284290c0a0dcc2ac80310faa264458d850f12f6036c6c780fd0e6e1f5c3e8899b10e22dfc35a85a10962241c275853f00ee236a2e4c4a100a602a4249865503fa18742fd83970d3a3fa435986af1ff601cc143881d08520f5441384b7005213dc2a981e10c7a0d643ef4493809a124a143c28706fe17244928359120d17262a784a90f0213cc3cf8359134a285415885c88f3f13cc25487810a9e117c3cf89a3137e172661e882086ff24ac1ac8344850f0a1c49289071336)) (q (ReplayFast.packedGroup 6 0x15c5a58dba8fbf014c2898de50f9a076c2ab84a10946021432a87850fbe074c43988b505ca3154188893d0fda28ac51988d1149524f652889951492234627782971c7922d62508a4f0fda0cba439c2dd215d1f7e02985131bca1f340ed84a1139a24dc17287ed16c227743eec0750c7f1dd43ec45c9894205a402985131bca04e4042865509d6186483e879f04fe0f5c5298261005e076c3048557030613bc1ae8e3d139a0a545b086810d0a01bc3b68648878303b410f816900be014c2898de5094604e432a8a13151e298452b802f05ca41f424e818309de2d842bd8acd13ae015c0e9861100de298c6de9153131503b610f816900be014c2898de5010a19542758b1b0b4202bc1e0863f0b92076c3ea802f01da0f5c2eb84490b1e0b9462a828706f6036c0b586a5096e13a42178ad3104e0c4464783e48fab014c057834d050e41922e4cb1b02d2014c09c8513010a09fc4f082e51bbe1dfc0b589c308bb034c2c68ad307fa079c3ea864881db128458d80530a26379409c808503b61f343c280ed08ba1fb4069858d15a6079c3ee869f0ee617223eec0530c92377c19747858aae0194060867b8f2a463222ec0530a2637943e681db094203b422e89cd0fda377c32189dc8c7f2c6c0b480530a26021454789f505ca377c3bf816b13ae034c2c68ad302120ff409e86490a4a1bfc24a83c50249087e02f80530a2637942518139010a19542758595043e268440e8917124e127c304907d078224ac2bd9195087315fc1f9c5810fbe26f21e0c0530caa017c493907d125a0b9409c89a1122e076c2898de5103a1824873849f010a13ac2d081b91bbe1dfc6378287069a1fb44de869f0b162ccc1ff86430de612540f383c100e9087e02f80530a263794042865509d6165410f83f30af610e433d878509421f341ba85d714a218fc3e7c581232910e602985131bca087c02f83f30af6128c09c80850caa13ac2ca8a131416284450b84a121ce155c277860515ea15fc2c084388f0b0fcc02985131bca128c017867b0942076c3e687cf0f0a175c1ea8f7709d2074c52f87410d163e1c4768a968f9f0fcc02985131bca19ec3e681db094200bc25186550aae3ddc31f87cf0fba074c32487ed14560cbc221885f8e522a123f6c68b1f0e2d223eec0530a26021432a89cd12d201d44e282e509de02dc7ca8311052e271a3e7c0530a26379425180850caa13ac2ca823f0fba074c0378ea114a61f3c19747dd80a6021432a851309d616544e689690fba465231fc0530a26379425180850caa13ac2ca8a51126e46540e9863e8cf700bc02985131bca128c042865509d616545308a57159a12742ab84ef0c222bd42bf858114c6074c4eb43f380a6144c6f28139010a1954275861920fa1e7c13f8a8f07ae294c130802f0942155c277835d0cf5087e02f8053027202bc10f834d050e419413f428785ca06e46ef877f1d720a24324421f80a602bc02f821f09422c6c2898de5027202141f983d70f0a282c2eb82e50372377c3bf8c6f03b600bc02b8f771cc60a1c22e80bf03ce19242c683fd0fab04f4868919b09290fce02980af00be087c04286550a2613ac2d08b1b0272439c2ab87d5142e2784107827f01b61a941728ddf0efe31bc6c7872b14321a7c2c586431666079c03a83f30de60f061e090d08fab155c10f84a1163616ac02981db1eee03b4143845d035e16343ea80db01ba2efc4f482e50efe0dec80f47d581a6014c09c81e70c12076c2ab84a10a2603f461287d7052a21c46dd84b1099a151445f8d8f0d121ca457786490b934344205813d1f561bfa22ec053010a273403a8c6e850f087c02980850caa144c27585a116362b4c4e689c112ee377c06d86a50c86363c39589dc81db014c04286550a2613ac2d08b1b0272293c49b82e503721dfc60380d307fa16340848ad3203e125409e852503ce0c441bd80ed08b902be34e80ae843f014c04286550a2613ac2d08b1b1bca04e417f8a13151e223453089f5140a00bc172907d0efe238c2ab80db0d0a2b342fe83750d4a03f43ed8c0f0d8e41d4364405f80a6144c6f284a30272017c10f83af09420a1c2e489a1103a24b40ed8609232226f43ea892b0af606243efc1d312cd1f562e4821f00be24b402985131bca207409c89a10c120ebc25081db232226f434f8555050e021432a84eb0b2a16ac2d0858b0ee6212c4df816f08461a9439b896719a6102c37386fe8b930a1c029813900be0ebc10f85131bca128c0c78175030217242bd8a511422181c0ed85be8b93014c2898de50272021432a84eb1636168422489e113f227f44e081db0c121a9439b8ad31eba0aac4f14287843e1284029813900be0ebc2898de5050e268440e892d0c12439c2e487c112551726143821f00a604e44d081db0a26379440e860900be0ebc250892d232226f434f8555010a195427585950b5616842c58773109626fc21186a50e6e334c6a786e717461bfc42b90a8850f087c25080530272017c1d785131bca128c14385c90af61e1450585d703b600bc3e691911eee0d0652f81d309d10a1e10f805f00a6144c6f28139010a19542758b1b0b420d041438a0b0bae163c413802f0f9a0aac88d4287875e439c2ab87d5142e2784143820e8fab155c3ea87df0556278c1438a348fbf18240ed911b184a036c4fe47d583b6) (ReplayFast.packedGroup 6 0x128402980330c1209ec10c821f13720604499427b806600040ed84a100a614e42ab8ad11371087e0198053043226e47bb893284330ae402fc4f11c79000610380a9010a014c4ed888f0572218c3fd805f159a18341b8874d043e298425280470002143452b85510156245c2b7913d098a27642f785f30d5229c4275802511ea165406b88988157154427a874d06e2183415c818f005e3b1c6ba91250156086446f86a903e609ec5cd4001808e014c4ed8acd0e9a0004417888d11c6021422f82ff0a22159c73784c50a5217bc2f98e6509d600944fa85950b42035c50286a51546108c2ac8917227a3cb44ec87830dea1a5c54b88eb174620f457d8857065a1c2c855846e843f014c4ed860d111a238c17f849d09e200cc7f08dbd11e62bc454b88d902733d9c34b405f80a6276c10380a90f56298424e84f10066183c6de88711152017c52b917d20a6245c8af89d680bf014c4ed820701521eac530860f006613c424e84a30d3a45842b489171af20dbc2ab916713ad014e029805f155a0ca409c821f053104e619480530272073210fc32900a6021432a851309d6017c057821f0086379441f86e907a620c425087cd006613bc2ad83711c3e10c434589ad0b922892194c053010a017c021900f0caa144c27580af043e2ab46f28139078205a405d829506522a3c13f83d7149e294c13084a103b600cc2aa84ef06be40c2194c05300be010c0428513078205a405a80bb05ba01d409c81e7015a403c32a84eb015e087c6f283291426282c5088a17039228044d484a10a9e05f4302874f0d520d6c6a8841903c227848c888eb2092286441e81ed21a20bb4195432980a6021402f8043201e195428984eb015e087c194845d86e20d5c50f432980a6021432a851309d6017c057821f1bca11743e681db00860f040b480b501760b7403a812700ae0a54056900f0652175c1ea83e5096e15443a781ef185a354222ec053010a144c02f8043078205a405d8295015a403c32a84eb015e087c6f28a6114ae2b344ec8a450066153c30883710e9e1aa454643c180a6021402f8043201e195428984eb015e087c5568de5027216541e0845d1416284450b827f0392153c277874f06b641fc6a8445d8782128402980850caa144c275805f015e087c556804301d637942ca82ff03b61f3422e83d7149e294c019855509de46546dd84d709b216044368871139a22cc3ca88a9034e03242dc80bb0f921af414a91ce88bb014c04286550a2613ac02f80af043e010c22e85b5069a0dc41ab8d6901ca287a2dac05300be010c042851308ba069c05a805701760a5409c887303ce02b409383c10caa13ac057821f1bca1f340ed84a10652175c1ea882707ca1d3c8c88d750c7a2c9452f841914ba434417b84b68653014c09c81e7010a195428984eb00be02bc10f8de50f9a076c25080d101d6128c17f80331dea086c064880d100e20143e38b2d16a220f44158dbb09de133452883b10b7e290c12385550a4a2b7c1e684b114620bcc190854705ee0ca41a2445d8782014c04286550a2613ac02f80af043e37943e684a10b2a11741b885d714a21f3c49b445d8782014c04286550a2613ac02f80af043e37943e681db0942010c2ca845d0bae0f5427485510e9e46442c0806514be16d42e488a9104e206431e82ab163911761e08053010a195428984eb00be02bc10f8de50f9a076c25085950066117403286770f9e014c04286550a2613ac02f80af043e37943e681db0942010c52883b12322172451546778c7a0aac1ef8cde8b93144c16e8643017623ec0cd875b0b5111761e084a100a6021432a851309d6017c057821f126e1f044b443c180a6021432a851309d6017c057821f155a379409c8a1314c2295c5478acd093a00cc30883710f81087e2b889230c320e64371819b0b5102be0688043010a19542759161170606d42d080e50046346c05a86b705ba17ec03a86770b1a3cb202fc0530a26379409c865500be211c05783c102d2087c44286e9039a0f4c0c7818302ee0a644be89f105ca41f44398a7b106226b45208375052e473a1e0c0af00be211c02985131bca128c09c80850caa13ac2ca82ff043e128443f88810dd207341e988e310c6321c87381db0aba13bc6d68af510da135c2bf8581116628944be869303a61ae42bd421f80be20fa076c2dd10e61a140ca80d98ec216a2057c05f108e014c09c8513010a2c6c057816913e205d40b5829912fa0b946ef877f08b902be02980af1636017c2898de50272021441f84a111021ba40e689f11062218c3fd8c8721ce076c3ea85611b5a3ddc4388b2d12fa1f5c4068ad301fa086c10b89ad01b23f2202fc0530a26379425181390caa017c10f816901da0f044d0881d122e249c49581db0c12127c87382e520fa13bc5b0892d0af636ec4368f87137a074c3ee43c181da087c0b4805f00a6144c6f284a30272021432a83c1094217242bd87df07ae282c2eb83d505ca315401781db0f9a0dd40c18177003e13a422481d310e6342452f882707ca18ec34591be8fbf014c2898de501da017c10f83c10b9215ec2508169094604e487387df1422285c0c184ef0c0a270c6de81d310e621b450c89a903c23e1a3efc0530272439c2898de501da017c10f83c10b9215ec250816903b61f7c078906506ea0b945288b6109de)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x24844c285510e9e1aa434f82030cc23a1c14684090d9227dc11b88f50b3205f48618b77115634742dc427b840e02a40428043201e03cc0008329066a014c13d89d113aa15443a786a90d9223cc4058cc303da412458f817d13ed09ee10380a9010a010c80780f300020ca419a86310a6e14342b7827b098a17cc82489f3078227a229bc0010e9a23bc31880f306520cd425b83d507831aa4601427b8e9a0004318820701520214021900f01e60ca419a856f098a12fc2f785f30a5e14a427580250b2a035c13d8345058713d40be901084f7051407985a90e0e16543a680010c62076c19483350942464410380a9010a025402986a9180628ac1618169017609ec05a42c3883611d464e8b7d10b207bc03e8bdb0f722e6c469865084f709643e087050e2a1c0a079c00106520cd40ed84a1040e02a4042845f00a614441e0827b01e6010c0688b83036a15ac0708023017602d414a85370c620b0c3a691910b7e39bc262852f0a5217bc79685750b2a16843c1867704b21f0486183210e06045438589e513fa108435287ce8e17081c054808500020ca419a80f301a2144402181b5017602d433b856b078209ec0ed84a1058646442df8e6f0a5e117c2948f2d00a615d42d087830f820c8426285ef1706008c86182590e0604542ca85370e9a18c414a900f0e16285448e86a508461f3e3268d7e8e17081c054808500020ca419a80f301a2144402181b5017602d433b856b078209ec0ed84a1058646442df8e6f0a5e117c2948f2d00a615d42d087830f820c8426285ef1706008c86182590e06045437382ed0b2a14dc3a6829501ae1aa420d8697065a330c42281ef121a1c2c4ff47c18812102c03a425984b2191a237c84108dd1a5e402880b107a11be42c832d08de0bb4677467784a6079a2dfc4a323ae297a161c0010a6e18c410380a9010a1444194833501e6010c0da80bb052a02d40688b8300460384807856b078209ec22f80530bae287c4fc8e6f098a106c29785290bde3cb42ba87290b2a168450687830d5635fc32682c3149114de10380a9010a14440008329066a03cc02181b501760a5405a80d11706008c07080d7201e15ac1e0827b03b6128402989d3103e27544fb91911cde1314354841b144214bc29485ef1e5a1ca429b8cc303de2484161c2c303ce191c03a840b21a2430c29ec1150e0514de14a82070152014c402880b107a2164198832d08de07bc17683cd12420c8416181e6866b014c301860713a503ce19483c104f6081c05485110002076c2508085012a16fc31882b901e6009c017881d125a159c73784c50e9a464429785310bde17cc4de8e6509d6009483d899f0b2a035c07489bf064a1a942118d7f0c9a24bc29b816902de02ec4b382c30816079c8688335064514de23a885910b6202c3fb8cc3029e07cc544807c81e716fc15c80010c620ca41e0827b040e02a428881db0942014c659821b0d12201c4028afb0cee153429b853b0a7a03cc40e892d008e39bc262874d232214a42f789bd1cca41ec4cf89bf02de108c4b3870b1f1e102c3738e7881e70ca41e0827b040e02a4288800103b612842ac817501e6175c4fc8795008e015c7d7453d8cee153419483c10002076c2df82b90436202c42c880d1a0a09ec10380a90a22128429e881d125a011c262874d232217bc23a89bd1cca41ec8d1899e8a7b14f42a68329078209ec10380a90a2202142ac80f50bae03040238e6f098a24dc29485ef035e399427585d513f216843948d6f141919de19483c10002076c2df82b90436203c607880d1a0a081c0548511010a19dc02385671cde131429485ef0be6399427580250b42035c34b80fd02d205d42ea89f913fa1ca48bc4697925a26fc3a68b428cef0ca41e0800103b616fc15c821b101e303c470880d1a0a09ec10380a90a22175c40e874d0ce62e6c0ba864b1b2e11222dfc329078209ec10380a90a2200040ed84a1010a014c4e989b9103e46442ac80470ace2884262907b0bde17cc4ef8e65004a1a9439b89f701ae05d46c743c18b56081c054845f075e03440da8a9884f700043048033040e02a4288832903b61284042805304f6010c0da900f01760a5410d880d101e2cb460788e713a627542aa87ed167e2884394914084f70004304803309520ca40ed84a1040e02a4029821f04f6034c0d7858d1f1e08640f38647130a274c31e82ab0fda32cc51086890816434477b813d0e061d7457f43298002128410380a90f561a7425183290cee18242df83570d2e03442b8892322ba14d40b4819b068a27a42be83c08d2f19dc2df836f0002182401983290942014c4dc892b0c620ae427888e70ea22e5233bc329040e02a43d5800100a6207c1ea86030c620ae427a87510cea237c46c88ab1602414c46184e922be20722dfc329040e02a43d584a30d3a00040ed84a10066182419580d10ae2248c29a8169033615f422985b595a214e410c445380a627444fb83c18b324652195c0010c1200cc0ed84a1040e02a4042805304f608644dc89d1031e13bc6dd8f9510e20a5414f87d712423e2c07e82030cc2114c1484329840e02a43d584a30d3a0004250805322c215a46bc821f069a0dbc7bc89b9103a259c394876f0c0618c415c84f100ca218210fc00103b61284029821f103e207427486030572466210fc00103b6) (ReplayFast.packedGroup 6 0x6fc25083970c421a742e285691ef23c242e589b90e5228844ea8359067a246402e818b00520ebc02684a3103e35e42ab84f31266459c2f08f76875f014c4ed863b03fa08b41158295039e07944c283e116450cf60fe85c5010a144402287ab004a128c1d7421d8272087401383c1067a02a4225804d072e188434e856909463de478485cb1af21ca4230846f0a6f0a5415e82b3045e07944bf446f89e2127423389171326275c4ec855700ba062c06083591a8111865308429103a297c27484a10c6201740c582bd09f245ea19ec21d008a0cf210ec13908be014c10e80a903fa112c1cb86210d3a17142b48f79045a08ac37085cb0e520a540e781e50bea0ba4048802501d2365c73284ed0b86128c29a80bf08c212742328467122e264c02e818b1699119e318916888cb00b4018892488c32984214881d094201740c587811699112e0958996843b04e40008053010a144410e833d03fa2e2c01284a3075e2b3449685d711fa1284318803109e2155c25a886d15e22d4446c844b069a35ec4ca81e100ce0acc12384670ce9112e2888b8b0bae00c4566805311fa128427884b515e2236443887d7010a07f401280d722ce24dc0d78cc901fa26540ba8eab13f2192c6cb43af8c421a746b585690b9635e407480751f5d0cf60008139043a284c4d08a17094218c43d5869d0ad2128c5058d79006218042788557138612d4032916710da36741a685851ef21dbc50c421d8b8a451c50b41398002014c35c8139037e0ca4022821c8653014c0958918843b04e402980850a22087439b89df049b1974801421d843a014c09c89b9000206fc2888b8b103e00c435c89db11fa07f4042802501ae0dcc2ac84a1049a3ec44fb817501fa363c3eb8545174d093610e8053027226e400081bf0a222e2c40f80310d72276c47e81fd010a00942ac89d501d21aa47f88b071b2e23cc47582c90c9619744388afb1242277c6b884190a7e1c3a09cc21d0e9a04e415e82b3049a009c19480a9132624944bf804d03ca12842ff855906e610a42788dbd22ce21c449c88f301a6101c4498b3f0d1245144834329849a006c013813905660a540008511238a011c022855906e6282c50989a9093a1804278813522ce270a126c13905660a9c15e82950e9a087435c8001049a02a413d8993124a26044bf81e5093a00c4300855509e236f4627887106fa23cc59f8906849b02142888b07016e02ec0d78075043e28040fe8d7b230e009210fc08504061984567828d052203a41268249067a0cdc18c41398e9a087435c80010272087c8258373008a0ca210fc6b9043e02a4095804d132623bc214421f808e011450988ef141504e610e86b902720dcc10f83298256249210fc21d02720dcc48b85ff0c6212841ad8931209607f41a6874d010a14446bd8a6f1f622e2c4d180d7133e20740f080670aaa13c45c982f10cea15f46c488df11ae14fc3fb8b51048e0f34230846507be052c4b3811901a606bc09e41398e9a1ae409c812b04f623bc4c94139843a000417f8511043e284c44689171716238c2ac8a61093a00c4278860b1b7a21c457888f311b204e4449421f8a2202143a6821d094218c42ff88ef043e0ca40fe8b8b004a128c40e84b701ae15641be8fb11af61124413817503c2019c5918d8f23220f7c1e886a30d4a297c2748a5d0b1e074c225865d0b8d0ca62888085043a000450581c91342159c2628bcd01ce15642f780d713c213ac0ba85a11b1e1a94107421f8e9a23bc2ff86310a22021410e8325043e07f45c58025103a03a42ac8d971fe2192c71a421f8d5208740008a0b1342159c262855901ba17bc6c78e6502ea278210ec6b90002117c0298329078208740df91470f6e246210ec3c1043e087414a82bd05660eba1e0c043009202a21d7c32b015225fc1ca8ae48657021428890cc843f15ac06886b9069a0d6c77581b5015204ac48380491dfd087600086b9065217fc3a688ef043e012c021821d08510ca650991470256264a10fc74d01a21ae4000827b010a451c5c1900f01ae0724354821f01c2429a13dc0a902560a4c214421f8ad6034422f8053010a14440da9147170602ec05a8a0b004619dc12c8e6f098a14bc29485ef08de3cb42ba8bdb0b422e6c10787830c9a1f0450080f3a18614f4190400180a6000419480f304f6087c49689d314a20b0e2a9845c843f03cc13d820706520ebc1958001066a076c25080a923220b0c02384a3043e297c2bd81d2858703cc13d820706520ebc195800103b61284054805305860ae414f82ab1372274440f8921130a063c01785590a1a33447bb806f12650b0e103832904f60ebc0798001066a076c02982c31372274401785590e9e086c82b880c858709ec0798001040e02a404283c10a761aa429b8bcd0586039c4f9845d133d0b0e1e085490a7615043a680010c62081c194827b075e03cc19a85bf058624aa2dfc02f1f3e22f229bc931068a11760c7893487831d340008631040e0ca413d83af01e60cd40ed8c031eba24aa13dc329040e02a40428043201e117410380a9010a010c80780f300020ca419a805304f6274c50f8a510c620ae427a87510cea23645ed8b0110b2330c5d581ed209227e213dc20701520214021900f01a203cc0008329066a076c2508053232209ec14a82b9053e0aac4e889d51442)) (q (ReplayFast.packedGroup 6 0x2744250804503ee207c11889b900620ebc4e983970c423d64164892103fa35ec4c2863d00ce08ac0e786470d3a063c2a784ef010a009476d8d3d164a15f42c08a21145e0f2449943af831e1d3c3028373088508c6029813902a6274400081bf008a07dc40f854f09de02140fe89db0162412480789d311fa27dc4ea874f0b3205f45618b3e82a704e411880a902a6009c1e0804d075e22444c98a57122e298415e84f903221d442a78d29093a34fc3e284ad165614fc71c43af82a6009c11880a9027212841d784f107e61a6c2258467072e188429b43f382a60f0411881390d7204ac4c8917f12490ebe25082310152054c02683c1004e04e4214881d07aa017409582bd09f20644052855315c60e5c310869d0f8a299c1ac8b2b14be12dc82f86b082a708c405481fd0272000422f8053075e112c1cb86210d3a08b4115829503ca01cc32382e904d602443308d85004a17ec06b86a30d5e054c447899314ae276450287fb032207c45598359122e03448248b990ae207047bc878706ff16441f9415384620ebc22580a903fa18840298397045a117c11581e505d219842fd86af01220a5409c869b0942054c25484f10a3a119c2758465209216a20a9c631094208c41d7844b015207f43108053072e08b422f822b03ca0ba433085fb0d5e024401280d71b0a01cc14a81390d360fdc074837f09ea054c0c7855308420d644838a1500ba00a422acd8d20bd10862a9818f1f86165c66e899a82a71a7405483970272117c0298925103a01742428e6d1fae1c9c29485310f0e259c2058f4902a6050a1bfc99112560dfc1a283b700ba062c27c8029221602921fbc231075e112c05481fd0c42014c1cb822d08be08ac0f282e90cc217ec357864700e61a7409c80d120922e642b884610382130c7bc85290f0e0fce2058f49063a3eac38143af846202a40fe81390d721d340958993132218c42ff84f5075e10a48bf8925209225ec2cc817d1826385c45488a306b621c45ed8b7f120e2b245ac900f0a8e118c03b814e875f04e435c812b132215444c980a903fa188c5c584e109c617ec01286a301ae0ebc4928373031e363a1d7c0a91716138c31181390d7204ac4c881fd01a2403c1ca90490ade3bac483822d12f605a41ad829505ef106c6ba4231827200040428231004e007c02291c5008e284c5088a0b094218c427a87510a9e063c30084671b7a307c14a82a710e2192c50087d711520a4422a8eac846304e41d7846f03fa07dc118869b07e622442ec891714c22b3452b88ff10f612741cb86210d3a063c6bd8f590456262c14a82c9039e019c31c8a451db62c942be857f0b0228f43768a6313ae0fdc5d980d3063a281417b859708421934649835913b10fce09c846f04621a6c0fe84a107e613c430085c70062155c6de88710fae22a4233829505661b44756834d1af608b431089948da329441d8862118f51a6e394873b0e8e1d441db8a2b14a21abc34d85f9872e188436e45c787e618042788631094208c423781f7094607f41d7813900a624b449583970c421a743a8854f1af63d643238295172619d42be857f0b02237c46a89bd12ce2cb457d840b1dfa074c56487030da21d6429f85450dce17ec4df864b0e110fce31884a10462021423781fd004a07dc1d7813900a620742eb83d50aa60e5c310869d09ea1d440c78d7b1eb208ac32388270592073c03383e51db6299c592857d0b02297c52e84e90793102c069831d0e060bdc1e480e9032a04f2118c46f03ee0ebc09c8231122e29848bf8a56846311bc0fb83af02721ae42bd808503fa009406b84a30b8e0fcc1598231069a0dcc6bd89a2846308c41d7846f03ee128c09c86b90af602140fe802501ae171c1f982b3054e0a5427885550bfe12843a68e170762290c49581e51af62d54018826906fa23dc8b3894084630ebc23781f7094604e435c857b010a07f401280d70b8e0fcc1598169046245fc0c490f1134508c60b48085076224ac664823087e713c42aa85ff0c6212843a6813911de119c5c9867506e6001446b892b1b520fca2e3c74d027220741ea818f0aa60dcc27a83e11b1d11be1d780850272000450989a114221284318818f0aa613d43a8846f142e1eac50590e70c02119c6de8c1f15e60a5415388710c9628043eb88a904060a4407e8455a0be11542fc446f82720004508875109ea0ebc4d08553031e284c318904b0bfe0f846018d8f054e035c5678a0087c3154c2a0913a875f021409c8053201e0ebc0fe8e21209207dc1f080b1132a0acc56685d711fa18e423740b183fa41241ca80850c421a745cc85711d4e3d642fa86af0162170e2d484ea88df13c409c89f914a216640be875117be38e2230c6310942128c06881390bae0f5422488270d3a15c427a875102fa019c29a857d1db50f8609c8461056618e41f08a6113b2295c30586a906b6300a230c1390762269441389e30d520d6c2cc817d17850f862ff86310e9a04e41f084f111de19d41ad88df068a27a445584178b3205f471c43e182720f5422484b7083605f41ad8d74875f04e40008a131422128431884f50ea20ebc50b8b9922be05a420b89c2875f04e40008a110ea2284c3188085201e07242ff85510d520d6c59f8c0311ea0a5415988ab1352414c4e1821d834e2d7a09cc00100a604e410e89db13a6) (ReplayFast.packedGroup 6 0xa5487a89cc8273040c31884a1000204e434e87ab141620741eb81db005e0e4c21383d509ea0ef47ba84e88273040c042800100a604e412f87290e961d1439c8a4f142e175c4968a27141a076c286802f0aa6197427585950b4e27e406d817707760b645b980b7126e015c0608b9c87770ffc34f81e70c8e1bf438286ef0a5a3c1212fc1390206021412f83bb142e175c496850d0aa60f2414a82a3055e02ec05b8a49132a087e0d0821e8793285c017833503b613d431884a10cea333c76288df0d120d344558d59126e0ef65b981e722590eee27a81030c6217fc18f850d09c2282c40e81db005e0dd455c8ec508920a541518a7b07c90c7e27a81030c621284042831f052a02ec05b8169034206b402b8edb00ea160410f89c30546271a18fc5510bfe13d40818631094219d446f88d911562e8c18f89a11ab23fc44e181c916e60dec0f389a9239244b218fc4f50bfe18c433a88d91602235c08184a1010a076c6678f870d120e3418f80bb016e05a40d6805720c23b6a1c6c02f06ea086a18fc2d9059a08e4029864709ea268c49789bd00ce214c86f857d0b021c144b384892311097e09c84f5020618c425080850002249c13f83d7149e00bc1ba85530c1a076c2868ab913d63b1414a80bb02d206547bb89cc827304e4394825f063e1ccc39f838d07aa42142c7438d8bfe040c042850d0476284449583b71456076c01783750ab21974275909701b60e343eb880b0436085c14a82a303da3da4521438d810a014c07d80fd018205a44b480bb016a164412c8ef684bf000452983d7149e1ccc8a441398206021409c831f04be0a546038a1107aa0a8c157850d14860ec405b866114f6087a18fc5d70476294212fc1030c6217fc12f90850476163c505881d0d4a076c895425f8942284449581db225600bc1ba85590a921a943548cb304360edc1a2868b101a10fc1bd8a2b1a0a0ffc3af903f01f908ee2868085180e06e42b38e6f05b202d4297852903ce01d42ea8489225904e608180850002249c13f8a5307ae293c1ba85590c1a076c2888567098a17bc2f984eb004a168406b8a090d4a3d7456e8d8e820718c425080850002014c06883c1201e04e40fe9147072a38840fb80250162191c25188fd0462098452983d7149e288c354854f0e9607840818295053a08b448d85ef0cbe0a3411d83bd07760c7434488750d81040e2a784f501a218c425080011726333c2be857f0b021a2429a832f139a040c2058703063a204409e42319c420e5406882df0366351477580750a4a14841fe831d091e0e3409e41398782034431884a1000208c425484f1094604e412f869d22a20e645cc857122be05a47bc8535139a1ca42be80651db5097e09c83c1010a403c06880010792097c14a8421149e285c0d983911d660a8c1578c8917423bac2708a49132a008c292828b051a2ddc18f442182720f2412f829500a608c4254862b0a9e0f04042900f084206cc1c88eb31912138401185fb0d461adc3838f69089600cc500829d13520fec24b8719091d112e12f82950782021480782310272153c21081b31742015c30084f101d618c425082ff1b7a307c43688711b3a23cc2c086c10bd61e5406487c7113e1944151829d21b2270a210c4a1000209fc130803311ce0d7c354887107ef23cc6a743c981a20004394874b0e8a293c51381b307221a7c69883ff2082079a12fc2310272153c30084f10782034431884a10002119c5c98009006615fc2c08ccf04fe28644e186891a622dcc0f341398462180427881390782021480780d1094200045298a11068a06cc8a8839103b600cc4738a511dd621b4438855506be14942908f8711e640c45158d51052a0abc69883ff0e522e841d8825f0e0908c6000823122a21eac1eb4231827208c41e080d1010a00041e4829507ee282c1eb82a3055e06cc1c88eb307ca209c5d08eeb09c2080c145828d07f614945bb8f0487ef13d41e08631094202140008e8f0a1a293c05d80b70e9605a40d380571db616044e643c9827208c427a83c1010a403c318805307ee282c47e84b70792175a1fbc4f507820214807863100023a3c286856f098a09fc1308a4f0bfa0f261af874b0aa219d45f58d5084630f040008a531d1e0f5209cc3c101a218c42508085000216ac7a185110b8a06d4195827f149e2a6405a82950cee18340ed813907ae00cc27881538aaa38f209cc0011e8603441e08b8301c227ac029832b010a14440da80b504b21714527900f04c21aa414a80230ad639bc262852f0a5217bc79685750e5216542d08a090f0610bc3e08d7f0642430c381864d022a246a000c05308be000409c815313b606fc4e8823112320ca402e84f703220e5c310869d06fe26e401483c9009a207c22583f70841112e029829505622a6c11744218aa613dc0528e0d0f8a2bc45958f0d19f10f260298919137200a41948621072e01740fe89db0942117c116822b052a073c0f28b4d00e6261417480bf018218f45a980910cc2361449983d1004a03a42278121145d0dfe34e8621072e07f402980d1078241245cc85711c4607047538f7903ca1abc3c380730c8e0dfa118c05302a6276c250813913a200040df804503ee207c11889b900620ebc4e983970c421a741e483f78e521cf436e83f38d5e277a1e4c05302a600040df89db0272))) (q (q (ReplayFast.packedGroup 6 0xc46de80671cba356c436904f1b3907fe09c80850002294c288833d149e07fc399824d141107fe09c804503ee00041eb84f10942040c49380310c0236f443888f3067a293c288855703fa02142338ff1052a098405d80b706fa06bc6bd8074827318c425080530272009c18f84f10c0236f443681ff0d3a08042e3825f0726101c23383f5052a11344e1440787261a7439486d1225a2a7c80f43f583fe097c1c984a10c620c7c2788139004e18046de886d0402171c2a7869d15e2236443888a9003e040c042805308ce19ac14a82a30c960fd4203844d81a60ff40d6901f063a123c3b8842198a219148c44407938e3da453d8977138205dc82f43f592ce24bc06983fd0f62375212fc4a10c620c7c2788139004e18046de886d0402171c0ff869d0002014c4e680d30a6e1284318831f09e204e401386011b7a21b410085c70002273413f8103124e153c57888d910e222a400f808508ce19ac14a82a3055e192c48d8a230522101c037825f08de27aa12fc0d30002065422c8143141215f42cb85b0840307fc34e831f09e2128409c80270c0236f443680470946007400f810308c60e4c2138a111256155c12f87291ef2149c10082a3055e290c1d886610d2a3752100c1db084e0e4c30084f10c62128475d8e3d06ba0d143598e25040210fc521864d076d097e18f810303fe04e40138047094613c425086011b7a21b423184271256155c50883930d3a2bc446c88710fae007c31884670cd60a5415182af0c96290c1d88dd514f645641fd843b13e60c741a280bf07e907fe18f84f1094204e401386011b7a2bc446c887111e622a43eb886d008e128c00f81030c62014c31581ff0b56153c21085c70af60a24335825f0c96285c4e185fb03a61a8c6808a1885131d2c3a2893703a6289a12fc54f09e212843008dbd165a203457888d910e223cc3eb863108ce19ac14a82a3055e192c4268461125a29247c58a7b13f107fe18f84f1094204e401386011b7a21c447981030a4607fc50889a1142e113c0dc85570e661a942338d010bb20a5450c834d0eee34aa0ffc52300a604e4023862b063e13c425080270c0236f400f81030d621ca4376855705120a54151844d14a22924842866103fe097a226c139004e0c7c27884a10c0236f429186b10e52040c376855705120abc0ed886d008e128c1ba8f870e661e1437e87090af61132384d0851f1e28d237ec969210a25da144c60110da128431881db11661a24278844b1c7a29441a6828903ce26548968e5d018224da376c92b125a421439989be8d63076c29180530272011c315831f09e2128401386011b7a2bc446c887111e6007c081863108ce19ac15182af0c9621342fd86a30bb224b452889950f0a3e3c49b45d98aaa353a291c31f09e2128409c80270c0236f4596880d02060214000892704fe294c527906503b614441c68785052a0abc4e6813514450c7e09c8047003e009c0818631010a00040298a0b103a0f5c0ed8603063e1a741c9842707aa148c39487450e723de452f86b10b1d148e00083d7084e0f54291829505460abc1f288270cc20a2c53d90c5089212dc1ae8ab88a4700041eb842707aa154c27a86751d8a237c1ae88ab096e3d94224846f8b3205dc2dc431f80020f5c505808500a618ac2eb8375063e42141ea84f50e963b1414a82a31ed20f9218fc5d706ea00041eb858f0e661a947ae82a3055e0f9441386610516148a12fc6b70bf504e60818631094204e425490e709e218042518dbd10da097c34e831f08de0e4c1de85c70da217644e146d187261a7402987290e8a1ce47bc89dd12ee1ac6290852707fe3bf45da8bb307760c7412a8a9105f9176627884a10c0236f457888d9020618c4233866b052a0a8c32589c70406375453d8c4d159d171e03285811b3911be081813921ce12a425184f1094218046de886d04be0c7c34e887111521f5c0008053124e09fc72189cd01a611bc29bc7290e8a1ce41978a090816164477e8bb30c8e01bc0a18f49032a0492237c00109e212843008dbd10e21f5c4548103124e390c4e68467052a0abc511806f174205a40ca8e390b3227aa18fc69d0942118c1c98427077a2844495896903b60c7a231c69d09420004493827f14a6076c2b48d79139a0c7e032904484bf04e427884a10c02040c8738dbd10e222a43eb886d0952128c12f85ab0af6108418f892d1c8624dc5b981d3132a289c0338da8863f040c09c860109e212848738dbd10e21f5c454825f0842153c02984a90c562cb44068af111b223cc31880850e962d6418f829509c211844d08e431fe2270c0e48b73040a26a4573907088c318c45ac874b0c02076c89982a3109a085c6a781ed205d108625485ab0af6128c8738001124e09fc52783751c86076c45a81d31399097e09c84f10942180408190e71b7a2cb44068631010a097c2108461125a29442ab9085180e2fd450682951492193475d4461827213c425086010206439c6de8631010a1554399844f08960a541518c0714863dac1db444f94224214107444b8c02076c1788e3c8843040c09c860109e212848738dbd165a203412f8af111b221c44798631010a119c33582950c96301c508892b14a20a8c15785571fe2290c1d883450793080c8ad425fa1ce12840428001124e09fc5298a4f06ea076c288838d0f0a) (ReplayFast.packedGroup 6 0x412089d3066a047440f803302ba27442778dbb10da21c47c387d71152288434f81bd07820e4455b80e1077a27dc49981710b02114a0dec0530206274440f84a3137215ec72181d31265057601980530206276c0ed84a1000209047a189b906ea1e143f68933144216347c787770c8e3bda08ec10300a6274c4ed81bf03b6128400082410a1a011c09c8e8f13a226e42a8802f06ea047439487410e6a28844ef83bb16e634b449981691eed04760818053037e274c0008241008e3a3c4dc8375005e04e44e8850d13b60cd40ed808509422ae44fb81a114d202ec05a81e7130a0a54166805700ea18f45a3912b1242034c1fe8cb304661aa43448a2f1a2e2752081c00100a6040c05481fd023a2a3c4c9838f02560534310813b17e608ac63681bd039e0eb208ec103015207f402984a10c62057427a8201071e0934300854f023a188434e813b1b42119432384b510da171c14087290e8a1ce47bc82730a421abc50e8b9112ed0a06081824d0152080408e813b08ca07f43108da102ba153c300838f09ea18c4250805308ce307c14a83150c9608b44bf831105110476081805302ba16ac12684a90a3a128c2a78601040213d431884a1023a265c3a58281004e006c1e084b5183e15ec436864b0b8e13ac49c859503a63a342bf89988503040c100811d01520e3c0fe8bf300e625fc1a08295053a08b44c085ef05010d060ae8103040204744cb874b049a153c30084f50c6212842338b9308ca15fc2c080d1133224e40d48106849b08040ae84f50b5618c42508103015207f4029824d0c4204ec6d08647077e0d04214881d069601742a98edb0e4e299c2be86148683040c054815d040209341df8621071e07f41a0822d1b4201cc34e84f50c621284736856d1fae14a42988e33090612340a183f500ba046c203c7271db615fc4ee43f5820602a410081fd0c42368409d815d094224944bf89391332154c033818314cd0efe34e8621071e1ca439c8fd704e61abc2c74341815205340268428849b02a41c784f50c6212840fe8053023a265c21485ff0e96188c0268a6d1b4208b40e780730c8e25fc14a8067199e220c345857d0b02266449c83ff01a63bdc2468142840305742d584a1020602a40fe80011312017409583970c420dfc49390c90052154c533832f04020f5c3008f2f052a0ad411381e51445080600085ab020602a44c4812b06fe249c2a9802921921a74310839700ba13d40fe804d1fae08b43ac829508aa28220aec6310942040c05481fd00a608042788601049a057431084271b42264418a811b02bd057608180a9094218c410084f10c0209341c78053023a265c4c8815d0e521ccc39f899b13320c6634f858b07fe1c1437f86470dde07946b182fd0631057610084f1094218040818631049a04744c88f4308ca36f443888f310da24944cb855501520e3c2338c1f1fe20a5432589070682006c0ae8071127201940608d9d1cba1e542c2897f039e26641fd826306321ddc890415d836205741df434181522fcc412897f05130a744c0424d8952128c05480011312294c02e812b005a15a41cb86210d3a36f46bc8f0910da27348b1832e8403128408180a903fa08041c7824d0c421a7409d84271b42264449583d500e60ec40a684f9023600a47368dff1fae2d3c2948531091a120c060827b828625a2126c0a9023a2644214804d04f508060008a5305820f5a081c00100a602140818a8f0402295c27a824d03fa01140fb82df071e3d6c5f984a314c208b456686471316127430585f10bde1d2c5738a4521be15f42bf858114c6275c34f83ff03a63ee42bd880304610936081820114ae13d40008a8f14260934530849d0a9e00cc3078dbd10e21f5c45488f305121d2c5669151080e390c48b428994260004547808500a60a24566869d22a20e4c48b8d5913ae0c7e06983fd035a44b418e81e705b201bc247810708410a260008a8f167a2764102837b04be245c1ba8ab90d9227d43518d1284bf0f04807424d8206080452b84f500022a3c04287ab0a1a011c5668e8f0c1a1d2c48b802f06ea2ae44fa81a114d202ec4c5823b852a44e2100c00102062a3c6058f43210a109c5098917140a2b3401787330d4a18341ba85590d9223cc438813914c207fe24e84f11b7904e660580470475040e04280530942040c09c81fd008a07dc25181ff0b56080416f838f1eb62fcc11688fd0af617bc573824d0a9e097c3a58289125a26540608e5c84bf128409c804503ee07fc1008f5b17e6014c47e81030b5615ec0fe808505be0e3c11685ef15ce093427a84a304be00c449789a30872437a12fc4a1027201140fb81ff04023d6c5f9805311fa040c2d5857b03fa021416f838f045a17bc573824d044a073c27a84a30c6236f4233886d0b8e22cc344825f01a606b429a8ba10afa433a12fc9c7053a2712126c4f50946175c41383e50e96437c2bf8581068108060ff84f5027201140fb81fd020618c4250800100a6249c1eb8601006236f44368af10b8e23644e68201072e18846bd8f590c8e288c14a806708ce39246ce8729065e15f45c842018002128431884f5124e0f5c01886011b7a21b42e389cd0b56128c527857b03a60cbc6d4800f1f0d07fe09c804503ee128c08186310942014c0ff8f5b18162fcc47e892b07aa15ec1d8855709e2)) (q (ReplayFast.packedGroup 6 0x7f43a68085008a128431885ff033a08040548001079618dc8bf89a684030004807904921aa17fc31884a10e9a00040a683cb0c6e279c0dec17d1c2d06762518085008a00040af9099000214442ff863109421d340a68637134e13c42aa88ef00620a548b380bb035e25e20a6c1e30299057e000851103fa0214022856b036a0cac80780b505aa01d4067858d1dca14d479685cd04421a843ae819c825f166c05540a983c61a3c1b380a8819b2e1c58640ab8156033408ec00114b62b345098a8f14c20dac0eb860d093a155401982188157011c0668085023a04bc5668a8f14ae284c48b888f0ff602aa097c047010a0474000850d019a15bc2628a5b14ae2b345098a8f00a617f41b582b9201e05a40cd91db1ae90476000850d019a159c2628a5b159a284c547811d0bfa17bc1b581d70e9a0ae448b84eb1eba16843528a04819b04bc09586010cc618ac2508001010a0334021900f02be046c2a781bd149e285c4d981db00660d8c10c41bd8a9e18c425080010e9606f413f831303b607de0198b5a837b180431884a1000206f450181c903c638b20dec4f10c62128401988e70572112a0afc5110379033630084f10942057c8738dbd165a20340668a4f1186285a066c4f1094218046de8b2d101a18c400080cd04fe0c4c0ed8b5a819b13c42508001019a230c3478a02837b02142b581b50086403c1d28c891dd6008c29685cd0b42067635b8f96825f067408d812f037a293c50b82c3125906f60008631094217fc0af81bd0aa21d2c2ff84f50c621284000904b031e11741f08a030d92078c3478874825f0214023819d023613d42868631094215bc02984c502d2069c2fe85ef09d616540fb8a4f142e24dc15c8581025d07de27a874b182622a44528bdb0b8e441c33a411b8c6212840008a1114a2294c08d83ca833b04742b38511008e021426285fd0bde17cc6cb84eb004a168406b815f03ee06743a68733141107de0008a4f142e26cc4fc82b902ea33820cec0010c6212840ce81bd84fe0c4c0ed8ff9005e40d20cec559209606744f0820f02ea1a946c7419d8ab218c42508001005e16fc15c8c6513cd057e000863109422684493892d134e076c7fc874d029b1a3c054412b8c6212840008a0b07ae175c08d8636823b06d42b5851100a5046e1b581d70d1e1d342ff80a990ea2a5a029c0510002021425f900f0a620e9408b400180a6000405488288207161444340cd8c1600c42b091148153000441f81030152215409580cd02360672066c10300022154095883f0942014c14c82bd019a1ba43008a3b02d2248c24240cd80020a6442a812b0d3a02a4310839703fa081c44087fb00a601342b68b8b14da08b437085cb0a12138c0f286a30d5e22841e980cd06fe00941748a0f108e035c135835903e22aca081c0011102218c253883f0c62021408181cd03fa01140fb86e909e2180408e8299071e0b7c7ad8c0b17e63d6441883d3135a17bc3a5855b15ce43945208af1053a33ca08ec001107e040c0e6804503ee1ba430084f103fa21fc47184a105fe047441883970c420cf46bd822d07a602c434d89ad052a211c816818f0aba04ee1258692823b000408181cd008a07dc37484f11102218c253883f0c62128408e83d30ab643944368af10b8e23644be8b59052a0a9c1598a41135a2d540f28268823b1d34000883f0206073402281f70dd2180427881fd1102218c31884a10a22451c4238373006215848e98c1f02ea192c6cb89f08207000443f88e3107e18c425082ff03b6180c081811d10621a748a887ab0726109c42386e907a6317c278886d15e222cc2e388d90d2625f471d80d307fa06b414a82a3063a123c8ac8a40823b040c000883f0c06076c4408863094e18c4250811d0dd213c401984af10da2bc47c388d9144a04ec1e985c7226625f44d680d3035a01bc083413b8002047437484f1020622043fd883f1e8642144238a0f0ac21ccc8e6411d8206000441f860303b60214318850d008e04e474783d3108e13d43a5802f06ea3b1414a82a3055e02ec05b8a41043e26b2081c001107e076c042888110c6129c250829902061eac374803315a20dbc1ab884704be2282081c001053220fc0ed888110c6129c250883106e2040c0198ad08207000414c88310e9a0dc415c883f0c06076c31884a10dd2011c08184f51d8a19d401788d717b6211c2e3885901a215bc89e897d114232845d589f08207000437480470a1a0a64418874d06e220fc301808510fe226c02983d30ace39bc262852f0a5214c42f78d9709d627c42ca85a1141e108c081802f108e159428b913d1bb63cb445082590f061a9c3e091ca82071d341b882b9000220fc30181db10fe1f1c31884a105fe3b1410d84cf1016380c42c847502ea05bc064400180a6000408189db0482128408e80a912320ca40fe805d029a046c310869d0276109c5f989b913a2261418a802909ee18f40af8dcb103e15fc2b68e3314410476029810313b612840008241023a07f4022838f05be3d6c60581f7044a274c4e8881f11fa073c2a884ef02ba26e401884b510da21c47c387d7115206f4510415d808a02148078230823b014c08189db0942000412081bf023a1a748a887ab0726109c4dc881f13a200bc2778dbb10e21f5c4548e43063e24ca08ec0530206276c0df81db0942) (ReplayFast.packedGroup 6 0x142427084e313ea295c2fd802502f215442cc86a301ae309a08dc1fd040e17f43318001094218c42ff88fd0bc2265c4d9804d17a613e415e8b8b125a142427084e3209229442fd900f004a27e40c887510b321a8c35b8a1f01ae1c1c1a78bab196e2df442c807917b607c433887fd119a1942077c001010e03bc0fe811b14b62b344c9888f0e9a0d9c02e84f9057a218c6028917009241244fa81790446298425286231716142427084e314ae17ec01285510b321a8c06b8b388237000408d87290e9a1cec3a38751132e26cc5068a2714a2017427c82bd0b1641ec60285d7125a2abc2b59102823718c425081fd023604bc0f1899717a613e415e892d0cea012446f8bdb20922fc442c89f902f22abc65785d700ee2e2c8078509143e3af4528411b8c6207f400089b3130613e415e867511be236468288ab174604744d38049023641241e589e703222db208ec0290ab2062c339411b83fa0004024904913ce05e455782930c6d03be00080870236296c08e8acd1426264c3a6836b0572075c7ce805d005613e45b1891701de3b14406856f009605e40c284d30f3227d44eb80bf1941046e04384a10c62087c09781e3132e285c02e82b7005613e41b18f2b025a3b140ab8191101a1ca4095811b0ace441210fc0870cc600044d98a0313060dc402e802b09f21fe479541f98c06078c31884a1043d02a606781a7022d024e3a38cea810f02a400087ab010e0c4c1eb849d09e20924529854f012609fc1df892703f209841a980dd033a180454741f98002011431081f907160dfa1dfc0010152021c049827f077b18841d083bb808a07f41bf4093800202a43d5808707ae0924529854f09e21274189860f03ae00cc6de886d10e21f5c1dd8927018a0da47c58b150f2a067471e8b1313d6098402b80d7054605a48de891b09be024a1ddc0a90f56021c1248a530ae20b0e00083d709e2183c24e80331b7a21b418981d709462a3c31888b30b8e1a2434889cd065e033c84142498152021c124834104fd0926000851101521eac04383d709e21274189860f03ae00cc6de886d10e22cb43eb880d0492249c2ab80c506d247043ca424980021eac1eb80330626075c2b48043036a0cac660829522120982100c81b1795055e24e81d700660d8c2da412d83ae0b0a043c0010f560804310804503fa0d041bf834d07160e8404389d914b6298452b8917093a13c42a78031018a2c5445787d70a7e426a043c2010002188402281fd06fe0e840428025071603a41a6834101ae1eac2508631025a13c430083bb037a24ac1de8005077e0a5415382b3045224bc4d18661230a197c1248157010d0efe3a8854f09e219d45c988d70b022d444b38bcb032a33244d143bd8ea218042788631094236f4233886d0566171c4d18967032a33221ddc0010796269c2a78031031e0eb66be8dbc825b1284000863707aa078c27a8751096e20742a980c5031e3f0c1f0812d1a7a16542cb8ca514be163c52e86af0cba1d645fc437f84562b1c1164341808a02140fe80250c4200042b48511043208c416a81eb17b203a4144c1a31f5e168c63f8074846301141168b07071603a210cc511008a02141d081b506563b9405a82d500e9080600087ab050208041188a5b14c2284c52b849d03ae00cc1b1854f043108c63d582810402128c250828909e208c412690e703c636f44388b2d0fae203416189a114220cd60c7832986ca2c4a161c2b9206508c63d584a30502080414480850086403c1618231063f0d8c8514231a01e0b0c0f184f1094208c43a88a11057200cc818853915a108c680782c3062228441188295054e0acc50089a9040619845588291051a278420782370b3205f45038e39079e2eda118c54f0ae213c431884a104622e4c34c857d0b0214d406789c2862313c425082b90066119a161c4f1094200041e58a03136e153c0ed82b900660d5c81842898c6212840008a0b0c6e0f540ed82b906c6088427a87510d323b1433a8005005e235c441881d0b8e15f42b88eef09d10a061408a610c1e284a140c6010c06282a100c0010a221eac2518201049a09a41408a611426245c24e84f121ce0ae40eb83630aae38f2140c4a10c62078c11084f121ce36f44368b2d116620343488a19118626f2134c5690d32162c71b8535035e0352126c0010c6e269c5018a5b093a13c4873855706de076c15c9030840314443d58043036a0cac71b82950402093412f8a611426298c27881d7006618d41b18ec484bf08c4110424d8a2206d471b87290e761d1c8b68576846313c40f186310942119c66780330d222862110c1e30c6212845058a5f043f0f743a38691168a225426586f88403000431b8a0314b6272424e84f100661d1c233412f86ce1d3425080ab8c620532054c12f015602a452780010bae13c424e89b3010a011433181fd159a128c012863111fa035c0de892d201e057c8248a1f14a227e41a7854f0ea216640be841b1c723594454893717b6069c6648675056626520dec55706ca0672054c085025e02ac02280a907ae155430584f1093a00041898a8f0c62078c34788b310da23b46de84ab0062151449386c7201e4222054c12f01560214022800103fa128c01280d70152296c5308367093a13c43058555033a245c824815f13ea06f452b419d806203145768dbc8153)))) (q (q (q (ReplayFast.packedGroup 6 0x432401480c50aa609561a98e6282930004529862103fa01345c584e10bf61abc504859709c6009406b8e6d0a6214a42b6898900ba0e848248a6d045a1bac77589eb038207ac1288253052a399c0a0891b0232393403c8148849b000404380ef049209fc0978a4f06262a3c0f186310942262427c805d0ad20b0425183d7005a18046de886d1166367482787948493000404380ef025e293c54784a1131201741898663097200ac0fc8927049215c452982c30c3e3bc429785310fe605a410680e11b4d092604380ef00020c4c4c4805d151e12840fc89270056198c25c812f149e18c427c85ab0ad2095c6dd84bb08ce21b40b487291b3a15f467f41f98056078c06283691f9504be04380ef00020c4c54781e30c6212844c484f90cc61a3c2ff88b310da23b408d827f03fa047c1eb804d0c462e2c16084e114a617ec3a585512181047e0168dbc823712841b584b900563192081c58d19fd03be04380ef0236040c08f805d09f20af40fc82490f0204bc6028917103a24ac250875108cd092607780870236040c08f81f9057a13e402e81fd0c42198c736804d17161264297852909c217ec35186b30d5e09246028917125624c44df86310ea2064476d8727069e165c20e8df90afe259c35686e7137a216437d881917b61b4c5e58671045a268c32682bf125d092615e84f90002269c1e589b7143600a41ac841d1ac107e615e84f900ba15a4160812f180a245c40e84a10c62078c3008aaf012605a412f89bc825f000452d8637134e062c557411f823600040fe86211326260c49281e3018a04bc4c8811f052a0a9c159898112fe02443308d85051a17ec48382370d4603746528986825f00044c18365018a07f431084f50ea2154c0c78ac1085201345c584e109c617ec01286af01ae1b7c4cd411f8002260c1b280c5023e04ac1608428825712842788601006238645758dbc823f00042b4898303c618c4250816902ea060412f897b127226642d1858d0b9a13b428480930c0210a2081c08701de046c00081fd0c420e84024822d209208ac14a81cf03d6399c08f84a3025604bc02e84f9020612cc0fc89f5148a295c5308e4d0ea2153c78e41f989f201742b884a10c622abc1ea87511db61c9c2be857f09d2297c0abc0cf187d040e27c805d0ae23c24772814b02ae040c5318a6113ae18d42c2849d005a372a081c4f900ba128455785dd14be13a41ee810282af13e402e815714c629844eb87470c6a161424e888282af13e42508631155e024c52f414b82f206144e0412f82560e842b88621132610a44bd8981094218c427886010126266434c8f091d4e3de44c886b30e52153c483834f1acd04ae0008a5b130618dc4f38179155d047e077808702360e840008621009207f411581eb1cce08b412a8251039e0a548248571040e1ae433184a91cda2e2c24c852f0a5214c4276850909c63a9c7bc8c451dd6403c35186af0e521e1c06b81690e061b9c08f812b02ae04bc0fc834f0296176c44688c50c2d07e602e89e9123a285412485991c9a107c378414b829619c412481f913ca19344fe41f98b3207e2124c91d0c9a28520fcccb71dc22df413e89fe82af017400089e7146e0f2c4db8a1b0b323934215864d0de104ae095812f02ae27d452289d9140a16641a7864d1929055e02e86310cea333c0a5834f060627a45d4891c82972f6c42c805d08ea052c4f4841913c9052e5ed885911be2fc420d8e4d15aa2512097ca4313e60d141db834f0c9a167464a412b8002296c4f38a37079626dc50d86310b32106c3e7411f8002260c4bd8991120e266c2cc834f1dc1046e095811b029604bc2b68569049a047c02e84f9062230140c8892a829704ac10f824900ba13e460289a10c06245a097c12b025e017427c814b180a268448b822103f205a40c889bd04be24aa0a5c00114063e744d3412f825600044c98983038e2494250863103c607e41b180c5005e230c4cc8e03101a01942678d0512723b1470c85910e521d440b48cff1321046e095857102360a0408f812f062205a40a5825f03220f540ab8a1084bf162c3b78cfe82970a040a58157142628643a3825e862304bc27c805d050208845098aaf141508860eb836307e9052e140822114c104be27c805d050200045018a5b0c6e076c01584a1062212ec6de846919e1047e000812f1305046e2b8812b0c3e012c77884c5093214c4276850909c6403c08d821f00ba0efc124831f07821d4421c8a13039218c42f08727138632844f085991756037c20d8b7d10b2216c03c8b2711561fdc05285b90296001c29d8ca5196e047c0f887ff0fc510e602e860318e602344ec80c7164e275c42c8ca1175627d2124c0011406180c52d421f9326180c0e3411b8256046c02e8249063e0efc1e08421142607243188751043e270c650867513c22f6c42c8baa8843075c1fac02b0f850f0602e8a571e5628421dfc169032205e408780e113e509260008a0314b60f2c4db81db005618c43a883571d89046e09580011326260c4c8811b120e18c418f87510cea10445ed83db10b224e45d58ca112f5087e1ed80c708ed04be2148157038d04ae15e82b9038d046e4c8817d031225ec779893881df021c00080ef0bfa46e40fe811b14b62b344c9888f0e9a182c02e84f9057a218c5308c05094a013448b8b8b2092) (ReplayFast.packedGroup 6 0x33fc39487770ed6113c35b84610bfa3e5c2fd84e10b991186126805d08c229844eb8a63023e161467a446180ba078c22a88f1005a175c25b835502991156348868f144d0c5607881f7049a017c27c91b902a618c418a845d0789054e8dc824d09f22b345098a6106d6075c15d802b02a50c5627c8631078a00ac18a43c583c6285c505868f1962047a18ac1e30ad6021c0db84f900ba07fc1a6836b1dd6175c05f82f19696047a0ffc2bb03c618c427c805d010e07fc10d8777220a2032078c1f7049a017c27c805d0002021c4d98a5b0c6e17fc318802d0aaa047c43688711b3a1f5c479857d0896280c0fe8455134e0f141a68361136e03c40e781e113760b4c1178c3b0be2007472c40f180020d844db84f90c6215542ff811f0896280c0fe886d005a0174043866311661e5417886bd01e20aa418a8c1f16d228dc325807722b50f162aa800114b617fc1e280130bd62d721e2c00114b618c42ff80870cc622cc7c387950f0a1a244e480bf12f21ddc37d84051e6206c4382813d04b212541e28ff30249115600081b70ad632fc67f89b70e521ddc3548d011391112e01682bb089507de02f85090ace0b048dc81f708aa11845098a171342128431881e3005203141b68b6a88c313e402e808703ae0aec015845d159a245c1b58559018a43a470189d709a60424394845288bb00ac15d805d094218c40fc892d08b30dac632445583ee0b048dc85670a12017c27c8087036e012c25f84990a5214c467f8eeb0e521ddc1a6844f08a6284c0a68a1688a7075c15d802b1d89113e318863514c507de00082c12372159c284805f09f2021c4d98a0314b6076c15d802b0c6207dc4d3855906ea43a476289790e5204220fbc00114b618c402f82c1140600ac15d81db0ace142427c8087036e012c7fe84bf143614c43998eeb02570d34762405f8002021c02f877d0ad20524126844d02560e747ad8f791326260c21489250d1218c40f184f10c0200c40fb412b810e017c2268149049a15a43be82810492113c4c981c7085224940f190eb018a0da43c2812b127205a4081444f810e017c0a482810492113412685690efa06e42888e9b04be04242be852b1ef20d342278a131416270c4d081e321ce1e12227c281049a075c875844f122e29843c289d6889f18c40eb81ff052a2d8402b844f09e233d46df444f89d2207452f80c1183107fe31881d71966086c348880d14be2cb40ff444d8ad20ede3be839f036e3f3c7bc42498292093400085690efa280c52d89830c6e076c2888e9b04ae00cc084852b134e25e47bc834d0f09052600085690efa1eac30f8509089a37f44c989831be2233c2628109069a078c4928529004e24e40628cff00ca1e740b48ed280bf0004043866300be302c16089931306265c21488fd049a18c40f1868f09e21554459886d11da36fc6c48031116e1514492857d0d8206dc2b5918080bf021c8dc81490492093402f8a13038e285c505863103c61a3c12b84f121ce07de459886d1b7d017e0a4824d049246e404381d7076e021484281b90a22095c02f8295180e2d84013805703ee24b42eb80c50873155c1b4867a83ef075c126836b085618c40fb442b849a245c5308559018a19ea0fbc1d716b643bc1df405f83ae09340fb892d0bae00bc2ab836900bd093624e84a114c107de1b58511010e42140eb81f70c6218e426d891713163ce455e89d683ef075c1268733140a07dc2c743b783ae264c4cb8429094218c40fb42578ad606dc042851100863acc69680b500ea042424480a8849305248dc8087000226cc5018a5b130618dc2508631010a421428884f10aaa00cc6df8a1b089621c439986a5052a23cc7598d4f06ea269a0a4d1b9010e05241248439089a095c50981c7142e078c84283f50d1e083c14a8733199d095e2268439085609248dc808703ae095c14a82af076e0fd449280c5005e0c464cb830386d62daa12bc44d087210ac1248509010e0c0c12b8067062111362b38499094239bc4c94257a372021c181825700ca06e40d889388873021c3188639076d10ae12485670a1246e404381b7009612fc24c85290a6233fc2e68eeb0e52139c24480bb1326265c0e383c18c620efa124c0010ace021c4c182490372011c737832b0a5214c467f84891dd505268dc8087099a133c264814904920c0c14a86690782071c1fac085008e301a1e0c509010e0abc1db83bf0623265c1888994877f0dac0a643b78a12264c4c583118372011c6964303a372021c18181b90362264c4cb81c7124a24e40f1836b1e710c0e28491b9010e3ff41818a13142e083c4d0873306da0532181c1d704ae24b4062802f05870da47014257810e14247fe8567049a1ca4399873f0baa162c50e424d86d6075c0a68a0522f2245a124d1b9010e00044d98a0314b6260c4d381db010a42140238c0706ea286c14a873322f1052626484cd0002159c28481b7009612fc294853119fe1734775872909ce0d3424480bb1326260c0a68996825f154c1b48f1481df1544014818d018a0db470490a4810f00040778087131213e402e8313151e128431881e3025e293c124827f049a052425183d7005a18046de886d116636743ca86890afa02fc06285350ae2249a0a4c00114a607f43108313151e078c250898900ba01345c584e10bf61acc1308149124e)) (q (ReplayFast.packedGroup 6 0x40b20b3c0a100be059c111848387aa175c3a5823b14c1088e050805f044611ee4cb89910e9608ec4c94223808e1434095c0850142075c043812b04462b3449684a10c6206cc18a8eb3016a34b450f829500ae26541a8821b1c0632cc40383071e25088e050874b0aa2088c1e0c917047712841e0422381420dac04281d7010e06cc7598d2d052a2a547628639131504ae04280a100be021c528892b14ae0dac75984a10c6204aa0b3c0a100be021c27684cd099213d44c88a51125602141b58eb314ae04ae14a8c6481430004050863708f600040508637093a017c1e5812b134e088c4c1818d005201742a984f5010e36fc7978b6910e20a5415482bb00ee22a451b8a0320be07d47b48a1a8143000402f83cb0256269c1118983031a00a402e81670aa613d4043856d0c3e08ec05287c51656205482f89c914361a643b880a08447059c00087ab0c6e088c23dc60114b5088e0008167010e088c7ad8a02844700040b387ab0c6e04ac4d3803100be0f2c27a8dbf10e21f5c4548e4312f2021c33182230e521d1439c89c914361a64202859117661c14323846f835a0b644828495088a0492111c00100be0f2c27a812b134e059c3d58637006236fc43888a9093a02142a9808714b618c42338c1f052a0a8c3258a3714f6080c7b489e7143605dc71441678002017c1e5812b134e154c27a808713661d2c2378223130601740c6913f056a0aec11d89bb140618dc24e81671c2e21b443883611b5222a44db89c91c52358c50d4223800226cc237805f07961d2c09589a70aa613d40438085044618dc0188dbf10e22bc445488d91ab225e40d6847b1406011469182df199213844dd863916b20a748708a3688f7021c000805f079604ac4d3855313661d2c27a82230c6e00c42378dbf10e222a46ac8979035a23cc0428663040e0dd459e862b15721b244db820513ce1a8c21e80e71f2e059211dc12b010e000414a82a9056a0aec51b89bb140607d4048804d0c4600947338b890706138453d80e88447000402f83cb0e9604ac4d384f5010e0214023850d0b36280c306802f06ea2ae44f381a114d202ec11d89ba8257000402f83cb09ea021c09589b31dda25e42c082231306061c23d8637093a153c0168e07137634cc501860f057636ca23dc00100be0f2c043812b13663bb44bc82231306061c2c080650ae20e7c27a861f1de2296c24c852f08ef3de431887291db5088e000805f0796021c09589b31dda25e42c080650ae20e7c27a87ab0366010c31b8c891dd612742a780e1017e14b44f3859902e216cc45488a51a761f9c6d4862d026e16f44e4412b8002017c1e584f5010e1d2c0958637093a182c23b8983023e21c4454822314060e6c02484791e96279a23cc599204d088e000812b0c6e017c1e584f5093a182c23b8983023e2bc43df887111e600b402e85510e96021c15d8b3d1866088c5cb89b700ee05a40bd84d701ca279c74685951be911de000812b0c6e182c24e805f07961d2c27a8087008611dc6df80050066280c1cd82df03fa30ec52d904903d618c44f38b7312f216040b88eda88ef00040438315136e1aa402181b3025618dc305849d00be0f2c2a8874b09ea21b443888f3167a1b24501834d05be3224011822514b607ac3188b730b8e25e218ac043036603941c28c888257021c000804b02560c544c1802b140611a6311839b03fa3b6218ac12b001611bc02580010ade017c1e5874b09ea021c33180850a1a06cc2cd8d2d1d6602d425f8a030c8e26ec52d80750a5e14a48db80a90d16122423f8705139104ae237800100be0f2c3a5812b062a11a44c1446f800217fc52d44698096021c00082a9057628dc5018623073631b218ac00100be0f2c3a5812b1306012c2b7855109ea247c4bc80cf1942279c2cc817b221a304a095c04b000215bc02f83cb09ea021c042850d14d606cc2cd8d2d1d6602d42fe8a0313760a5452d807503b618e409580a884df03142ab8dbf10e21f5c07f816910da12740eb8e3d0f2a1e1414a805714fe24e20ffc56b036e33520fbc1d7234d03c61b583691259017e043805f09f203c43be8569089a07dc1268781062a07fc48b8a61018a155c23187d310da2c546df89d90bfa09bc140446380ba408c3ca898b039e075c509839d0c423f8a0ffc0870efa15a422683150f02093402e81e303fe17f414086011d260e7440e86b31ef2031425b852b0f3a03741a98cff0fae05a407a41ff8c62021c22687810ad21df427c805d08c21a247bc834d073a0e1c0ff81c91416268406e855703390c560008781049a13e402e808714b618dc4d386310c02047c2ab886d10e236743eb857d19fe05a40d881a512f23cd44f341f7810e03c422685690efa017c30f8509058237f446784c5115a0d341c384990a52009c00f801b0db633fc2fa8169090e11e414881f7062a284c48b89d9148a03140f7910e862b13e402e81e31e56268450080c505522d320fbc4f900ba000452d8f2b140503c633181f701e223f4566860b14c103c60fb805f062a1e04078824d09f2021c1788acd122e29842ac836d033a035c06d80dd13ea276404781a508f50bc627c805d0c62078c230868f125a175c06282f088c3078c47888b3018a21b46df881c862b0c540fe80f103ee017c27c8087036e15ac1cd8049197e3bac77280bf0a5a) (ReplayFast.packedGroup 6 0x1f5c4548263018a2c542378a130392078c7b2879513c213646f3446f82ce153c2788dbf10e21f5c0508b15018a2cb4406886d02561274043800103ae0da43ca819d1f16086c10b805701ae0a5415181ed237a138416c838709a90b664f48a7b1239098e00080871eb607a433189170c62078c2e388b312ce1a2434881ad137a1dc42c884050df63bf432382d900de098c24a83c308de1bca29bc16700be028409580871eb614b42a78085093a06cc0218eed073e15c423b8eeb01c202fc29984e70e521dc422785371426270c4f08a1900ca05c4533453789e212740eb80331b7e2e5c43682950f2a015c059452d89e212740438a57142218c40f180331b7e21b443888b30fae1a243488a2b0ee2139c49580c50aae397458a83691d221e1471e83b1068a05a44b482950802240a273c39f078315c47bc412b82ce04ac300860b159904ae0b384f1093a028402f812b132e26444c9874b0aa2087c5978576825700042788087010a04ac29680270062139c29c8ac90a7e15141e0892d142e14dc0d9839b1912038416f8d45114a27e461d81eb04b62dcc24b89370e5205c471c43c18a9e127405080870e9614ec1aa83c10aef1a3c10f90b08a771d2c000849d0142021c70b80ab02d2245c509839b1912038416f8c3b13ea07ac0b88b7313ad14e6296803109ce13c424e80a100be021c5288a57044624ac2aa868f11da0c5487283450a8a422a296c12b010a0004278849d0142017c0438dbf10da21c43eb88a90446153c27380c50906390c02282df03fa009406b819d01ee0d341b681690a59139e02f80a1093a21b4111854f10e223cc0958085238a14dc3a584e68a6f0004278849d010e2b344968a170c6206cc1cd82df0b8e14b661d8937199207aa273c0a1010e139c1aa821f07830f0448b44e78142021c05586c9122e1aa41e0c31513b1088e5288a57043f18c40f18f2282570214278849d0142017c04381d7006636fc4368871165a22a4406821f0a9e139c71e8217052a0a8c0f685230256067406285430f2a13642d8412b810a017c050821f0066075c2a784f1093a021c2738e3d052a0a8c6df8b2d101a085c0f685230256010c1e0892c8257021402f80a1043e00cc0eb854f09e2127404384e71c7a0a541518dbf165a203410b81ed0a4621c447986630952081c315812b09c217ec11186a303661b244964523810e1d2c39c8a491ed22832273c36b06a203c4246c315143d088e27880331b7e2cb4406887111e621b433184a9040e18ac0eb849d010e38f410b8295055e07b405985fb00ae1a8c3ca86c9018e26545b98936843f00cc0eb849d14a2295c3188b5a82cf059c111821f04ce10a223bc1b31911099e0438f5b0501087e1118167010e1eac2468207043d088e0b382230bae17fc5304223a372166c4cb85ff1325059e043816709ce088c0058005004e059c02f8087040e00bc13383d5085243ac0d98eed073e15c47758c8909d214cc0708581089205c427a847714c1099e02f80870f5615b430f84c313222494297853109ea3bb41cf8eeb1fae264c49c81690e5218c4133422382ce021c11184e7891a10a47ad8a0a891b00043d5861f038e0f9e1ce804d1bfe07f47a2423b83d608aa111c167047610a411180a103ae017c1ea84f5018a0da41758449010e0f9c39487390b1e1216357865d08f50bae2a980db0b3205dc1758b9d0fb613645958de688f7169c63c43e794c218c4050836900be0f5427a81d7010e2ae47628449052a0a8c54583e48447017c1ea84f50142075c043881d03663bb41cf85711dd613a405f80650b0229841268222847702840eb805f0f5615b430f8991047624941b483e70e521d1439c89991d5e266a1f3c9930c6213d40438ab916f508ee02f87ab132213d430f80a1010e3bb47788939132612640328581018e088e31888c882cf028402f81670446002c017823b07ce175c1b6874b015629821f3c0a107ce265c1b6874b0156264a1f3c0a10b36285c1b6874b0156284a111c2230142059c062848308f6166c2eb8a61049a0db41f3447b818a265c23d89928907031450b8a1308f70db425083e78c62078c5b5423b93220f542cd8a108447059c050805f0476088c241423b8142017c23d42238142017c04280470a1a0da40eb80c50446154c11d8acd094218c41f38739141a197427585a713f2036c0bb8ce115b6398a1f3c4f5010e2ae476289f9052a44d211dc4f506d2075c043874b157208ec4fa81a114d202ec4c58295226d088e0eb80c514a2295c25086310605059e050805f0446059c01380050016120c050805f08f6143404280a103ae021c3318485091a2b3449686310ade06cc18a8eb3097e02d46968a1f052a0b3429785290a6209644ca835114923bac0f7848908fe305c38283e7144d123604280a1010e1d2c2a8823b122e06cc18a8eb31a5a2764166898b0d5229140f785b6890b021405081d700be021c528892b14ae0dac18a8eb30c621a3c1a28295059a17b4521880f2375088e050805f010e088c1ea84290bae20743a58315096e0d54530824d0155088e050805f010e088c4cb8925038e26443a5856f0096188c1cd84f50986264c24c81fd0c62078c347822d052a333a111c0a100be021c04280470a1a166c50b8a1113421d2c27a856f03663acc25f8d2d14260a5424c89a90d1e))) (q (q (ReplayFast.packedGroup 6 0x48c05585fd010e0e7c1118ef1070e0a02111c1230ae2021c1cf8eed025613e402e852f0a62139c77587290ee205a4227840683ef0314014818d2001048e05585fd025613e402e80a102461ae42a885ff0c1646e448b8a6103fa0314014818d06da013473183ab1a81048e09584f900ba02840918223159a24b40f180c5005207da111c001014204ac02e84f90156088c0fe8087073a090c026828394da3b5c6ff4243815604ac27c80a1010e1e0412189170c022072121c05d031a098c7394223844600a401589a08447088c50989a103c631a2111c1d70c0631a448b41f7831a2d32091c0ab0bfa04ac04382950552048c8dc8a4903fa02443308f690506360a091c295010e07dc091804d1bfd048e09582bb05520a5427c80a1010e26840918a010aa6063413189e1040602447b488a50916083a0fbc12b05520a5405585fd012a017c04386630a3a0a041ce81fd045a006c0b383e50c0229120b3c6611ed229ec2e140ab80be02ac12182f10002017c0558167142207dc09584f90142021c111846310da047c1ea42f180be02ac0fb8a5102560174050892b018a00a452b863103c63d3a0b3c05f03ee02ac09580a102ce090e2508a5682cf294415d802b03ae0dac10d8223100d054e3a580ee815707dc09584f90142021c0008167015612841268acd14261d2c23180ef122d02ae0b381f7025613e405080870002054c1788453048615bc2318a1714261d2c2a8868f043e15dc055863103c6333c45285410132304a231c04b08d102ae05081e30c6204ac27c805d0e961544347821f0aee02ac47888a50a820d3405f8c1308bb05a47754243814207dc0a982f108a6059c496891713421d2c2a8857703fa01345c586230d46090a229c08714c220742eb874b0aa215dc35286a914710bc60a9816703ee04ac27c805d014203142a98029031a120c0fe82f1009a2e2c31184e3004a035c07b87d7164e1e7405283ab839e225a178c02901d60bc4530415383ee04ac27c80a1095200b408f887111520eac229845d159a054c3a581fd009211e482489f488bb02840fb84a9025600b427c811f10da0eac229845d018e02fc57887bf10e222a40b3805d012a021c318821f078a367449b81fd073601242be81a9209220245bc89f900e616640bd8cfd05a6148c71c445d8256017405080870f2a408c0e781e31316054c169839b009230ea229c2f1122d0eae27c811f10e21f5c01684a901d606341788c211599059e0fb812b09f202840b384d309422b343a5836b08a5059e050812b03ee059c22e802b057613e402e80870cc60eac26e856f009614b405f846308420d341b58d111599118e09584f9014205a40bd810f01c227e423189f48a5b00ac0eb805d1c062d341a6836b06a205a450f80e51911137627c8a610bae118e3a58cca88bb117448b43ab80560aec0eb820709f20174254811f0a9e054c4368e3d0c621e5418288b283ef07dc02f80870002118c495839f09ba0eac50844dd8142017c0fb808708c624ac7768969018e15c452b81e3094204ac27c805d040e0aec0158fcb0a5a2d341a883d502d229f41a24463814207dc02f8a5703c618c4250812b09f2017404380c50052099c0fc88f107aa284434486910ada187c7198a2a84e70d4c17541f7810e0004139839f03ee0eae310838783fa012413acd33047507de0438273073e3bb42d3827503ee04ac27c805d0142284c4e1863103c616040c384dd235a0eaa139c5a704ea07dc139838711ae04ac27c8087103a245c4d084630c3e0e7402681fd1b3238ea1c3c275025613e402e80871b52118c77685710a76171c318844f14c20e1c5094463903a26f44d0856d070f187c1c342738b4e09d40fb812b09f201740508087005a047c4368da904e63bb42b8853b018e171c31884628a77270c4ee8621070f1a64719427395e223642d38275025601744368da903ee13e40438663122e26f44d086310d321dc431081fd1b3a171c139857d12ce1abc2fa84050df626fc37987050e723764323828b125d09d624c84a1049a15e448b41f7825600ac15d80a103ae169c27c805d010e07dc1c387bd100e235c052821b1c92061c1a882750a750e1e0fb812b005602840eb85a700ba021c6d4853904ea14ec1a883870c62245c77689d6870f075c015805d057613e43e184530b5e367213ac001070e08143598e5901ca20744de856d0d321dc47bc41f7825600ac15d85a709f2017405080870a9e3cbc0fb817b030e0d4429d8f65133e3bb413a45a7825602840b385a7093212841268e6d1425169e04380a1025613e41338167031a00a42a980c500ba400413187bd0fa62294052809d162a386407b881520be0aa41a6854301b62a842dc807f09ae1ca43da889103c623c43448fd71416209c25b8a5f1ac6163a131c029018a017413142678052031402e849d023e21b4131c46303c61e520b3c2bb025d04ae0b382630c02264c0b38263025612a4133453b92623bb44b1453980ca40aa29bc1dd00ce1e52131c12b02ce13c424e80a100be021c1318991132618c40f1846f124a3bb42b8893900ca160406388c9116e00cc3448691038e26643108e3288df153c24e80c5006236fc43688710f2a1f5c45484d9162a379c4838f6512f5098e095816709e21274050805f010e3d6c296854f0a6e439c6df886d10e2) (ReplayFast.packedGroup 6 0x5ec210829521ae02440b344078002005c4ed891907ce207c2b7804b005601744d781d709c2138c80789d50d52346447988ed10161e7429c8f871e22086c05f89331442261486b8ca10352164473b80a70249100e27b80010ade012c00b89af1dda187c49984c30a7216040c3852f114a370439484e687cf00ac00b8001135e075c24e84f3023e21b4438853911e624cc77689d306d615548c78017000226bc4ed8d190d5223e21dac00f002e000412b81b300860c5455689d113aa26bc0df81d7076a207c28687ab1a5a274c4ed8303130a1544354868f0c7a21d468c43b5802e000455689af03ae0c544ea835104ae274402181b3010a1274277854f006636fc71e886d165a0a5429c880d1d662e84499821709c201bc0f681ef15ce2482007c00f076a04be25084c90932005c000824d13b6296c50989171326186c2858655119e12f4566856714ae04bc07782950e523c5a1dac00f0607128424c8017049a3a8c4ed42f18aae4632007c0170002003c1788303135e296c50189a71366195430d850b03b615641ba8de5130601741c382951e723c544bc83cb0efe159c084438780ba005c00089af0d0a1a0439487750efe18b44e483cb0afe13dc0c68eda86070bc4007801706060e1c4dc8925122e268449686550c36142c01580f1076a0a5416d8c650c7a268a1dac6850d021ca431683be8757380c4788295202d0e1e124812b018a0e1c30d850b0756071c5098a1700521a3c2ac836d1a4a468416d89a887571954062802f06d21e5470187d311da0a5470c86850e521dfc1d482a1031a05cc48989f28753264c2fb8996870f031400b81bf1232274c01783690ab2380c7a98e62860704ac178800f002e14340238de513b626e40df89d30d1e031401783690ab23494181898509b634b40b48e6285e3003c00b80010f56187c02a82f1135e296c50189a70caa1dec28581db20263c5c467867d069a121c14a82db0a623ce40398649020e25e2178c00f0f56015430f801702560bc44dc8925134219543bd850b0056404c78b88cf0cfa0d34243829505b614c470180730c92041c188c0c712cd0bc6095800f0f5601542b6861f018a0bc432a877b0a160de48098f17119e13141a68487052a14a40138cff1c061e540e48a110fa6154c58a42f1818a04ac00787ab00aa005c0df8919005e0da41318e030fa63d4c70c4055802e0174033891912fe19543bd82db1e2d003e00b800100aa003c4d78a5b1406269c31b89b30caa076c87583750f0a1fb44bc89c90eea10142c883111306463c14a82ad054226ec51b864305e10c462c884050eea0b940d68851092a0ea4219843d1f7a049437f85330279003e02a812b001e0924121831108522984505881d0bae00ac3478369018a15647018e63052a0d2c28791a086231954124812b21ce0a044928917134224b4279868f16b603c42aa8b490c5a18ec31e8e3d0a7226f44d182950542259c3ba84030b2224bc178c701040602447b4828b0de50926095805d000a003426d8993038e0c44492400f82560154042800f04861954172851304922984505881d0bae1a3c8758369018a15648d042498256439c1248dbf099a0a0448b89a105872d6c4964281818a155c3ca918d06da0da450b4249a1ce04ac43688710f2a23cc0628917134224b45ad85f70c5a217a095c1d703c6284a007c01700ae0194007881f076a13a2007c4db00ca001400780570256144c75089d713862d6c49b412b89b60014007801713b606fc5ad89d280ab005c0008055025626bc1e58a03134e18dc32a877b0c3202ac58d850f049243ac342822313ce0a540b98f2e825704ac27684cf048619543bd861901561a1414a8281124a13cc40e4281899e0314140842914c2282c01581e305850a0606284cf09e6264c0e383691de9090e00b89db137206fc40f81e3018a43ac21c412b80aa005c0958243137224944958917103a26843bd802b023e143c2b481e310da042429c89668487088c00b80c50486207c21483d514c2282c32a877b0c3200ac28781e306d2380c137c2950d09088e00b805d00ca264448c89390a1e1de42b481088257005c04a80ab137206fc40f89d121d60da428885690efa04241374055802e000402a89af1406269c31b86550c3202ac875855309de36fc1bc898310e226dc0c68cec80ab04ac11180ab20b204ac11186550c320de405580550502245c40e89a11262078c2a7835105e10de61028c2e85e302ac492811f165a203401586190ef6195471e8217052a0a841bc81ed0d0a24bc2718d8520350a060958223015616ac0628553048610a4530834b141600ac0f183691cc5090e062826700be075c0e34223802e276c4dc881f03c60314277805e8257005c000805d025626bc05589828257133c02e800f025602ac492846f085104ae267800d000a003c00b89b9037e0da4175812b1eca27da095c017103e27544dc81238aa603740ce40ab8caa41f2050c0510a1a15bc0d98117010f14c425f405f80622d2c6df4017802e02ac2fe805f010e000452b85ff0c02180c52883d507ce284200bc1230942134424e80150016005c24c80ab0bfa04ac27c805d01420934446888f1de223143d98917031a3904593809d014a0aa415d807f0c2e0db41754123824602ac2fe80870002088c8dc81fd0736012476c42238002)) (q (ReplayFast.packedGroup 6 0x1de414a850f0d090c1612190db0222003c0008407060a154c1898983056e0dbc78a4305801e0444121812f02560c1413284070aa60f9a203c655122e24941618f710dee41e21f3c0010256090c09781110caa003c06283c50a160b6470c8e63099e186c45687db09b209241bc8b2b0ada0e8c3c985ba878b10a45e983d6860b0994873854f09de36fc71e88710fae0b0c58982d99ee2063c4c442c3924e0adc492428189de2c4c091818f04c1090e08880010caa003c04283030a2637942758595048609fc50189a1141604ac06283650aae439c3c282f113861e5429b89a905ba2b4c1828a108487000408885131bca0c0c042800f21d6090c1408313134e18dc52d83cb06de076c58d878513ce25e406d817515a6309415589ba8503090c08885131bca43ac1818085001e04ac132828107ae20741ea80c51636112406d81751c3233843e982ab0a72209c56984e8850304ac12181110a2637948758303001e0b6414083c50aaa155c49642818256133426782810586245a1e2c00f0222144c6f290eb048604ac16c8265010a195427583031b7e38f443688710a721f5c47983c507ce16842038927122e26fc39b85f6880f36fc43887d7018a470414043e794a6295c49585f708d630821e2c51314a2293c49b82ab21690b6600085131bca128c32a861905b2155c49583c38ef20efe134851b1b3e1a1216cc0010c32021432a851309d61e7c1328de509460c0c16c84cf076a19f4342829505ba380c32480c504d224aa1dac76d0ef228ac5298a5712560d141ee8691018a03746a342d98c32021432a851309d60c0c6df8e3d10da0a5429c86810d0a1d843b687790b5219244b4819510e5090e00081110a26379487580850caa13ac181800f0b56090c18989a70c6e296c1b78553031e13bc0ed83af08623ddc4d989bb12f2186407642438222144c6f290eb010a195427585950606003c095826504860f5c40e80c50aa6063c70c8e630fb613642678c1c8487003c132812b0222144c6f290eb010a19542758595060613bc2a78dbf10da21c429c87d7115223cc71e829504860b6418282810856249c6a98b5a860b13bc02b84d916c205a457a42d984ca293c49680c521e509961b18369124d090e30c80850caa144c27585950d021a14394876d0b5a16c432481690afe21cc4ee41118002005c4dc81bf005e26bc0eb800f04820d9406289db09422f4c48c80850222274428882430f56011c2b389d3098a15645b585ef09b63994731817513ed090e0008511002e276c25089b9037e00bc4d781d7103e090c2ab878500ce133c64f8933130a0a5409a41118002005c4d781d713b612845e98919005e0d940628553031e3b24731881f09b61eac5b589d2810f346c038c0871b4d003e00083b50222260c00783e7163218dc279849d023e21b4501802b00ba07a452d81db0f2a02fc03883cb036e15ac0ff844d1dd627244d9834d0fd901c60008983163218dc279849d023e21b402e8795017e195416c89b31f0e272411e897900e216040c385c711d23cbc31689bb052a350a11ec775035210142c88107027a01cc16d8643092a099433f8701078617cc11e8d0902490b660008b190c6e1274776839f0ef618642b889790dca171c34c863b1391044600783e716320934088428b8d1a4242088c00f00020f9c58c83b503d204ac08881c71426282c01684f3023e21b4438853911e6270c77681a9142e0f142aa868f1f0e18b431e8a1913521dd420282db04ca125424b8dd7069a2f9c0e441119632101c015811105160b6453085d707aa143c0db81ff1ffa297c1df858e85b300ac22f801709e6047c4368871165a14e4479880d060a0b641b5918f042e0a8421942d993ae0b6452b44338aaa1fb468c85f70d4a1aa43ab81f30ffe2442182ca51126e0b66287877f0ad60422145c44d1dda0f544b484f3023e14e443641118056017432a8b1909ee10cc145834d06a20dac50f8acd0bae039408f886d0a721e5449b80bf060a06a408888b30a4a1484316863b144e1dd4752428b89ee00ac02e828b0aa20b645308439152a1f0c39a816902f6163c224844501c2208a21cc55109ee0a5415083e5040602447b48a7b0b1e1124352873502f634645dd8e2885b3154427b802b023e463c4388b2d052a0a8445488f3101a085c0f682d91a3210e40488a4485b307b42a8802b00021a8c2a086a903e61fec4478b5b09ae37a40bd82d9070a10f60728e588873154468c86c9148a1cd47b48a04851713dc015805d159a175c2a7811f206221b414a82a1055a14e43ca8a49132a24dc05f820301223da453d828b080206a450689f9024a165c0bd813d0afa2bd2219cb191dda0e7c3bd86190ae21b8c27386890a661a647758169087214e421989d70c76277221cc4f710da229408f87550b1e1cbc52f44338a7222cc4eb4407932610a40198407132207fc2268999132e18ec5ad44078066264c2a784ef1b7e21b4438853911e624e477689970752346439a86a913361b3448343e7876a003c00b81bf07ce12844ed43e78002005c48c83e7103e00ac4d781d70866274420189d306d6154420344338002005c4ed89af036e07fc284844d1ffa28844e989df077f18ec39583be880f000400b891907ce207c2b7804b005601744d781d70b5613dc20189d3080e13142f9904913ee) (ReplayFast.packedGroup 6 0xadc1d48363043613a44068185018e316a182c00f0222014c18243a98ad6033c772858d0356043c2278cfe865f038c08d8b1903ae009c197842907aa0f5c15b850f0ad60d8c10d880d101621648058c5b018e13a42c681ab0b9a33fc2d085a30e52163c6b78448865f009c182c0e30236075c085836304920adc67882428493000458c84a3093a264458d897b044224e403283db018e14e40b7842a844315ac067858d035633fc29a87790ee61a82085c49d14a626242b5805d048621b443885390f2a23cc4e680bf0b1a06ac67f8eeb0e521de43b9834d149e0cbc2aa83f081c7046c58c81d7021600cc27780e31b7e21c45788b2d11e61efc406822106c6023410d8217052a0aac14f81ed12fe2604048865b051a0a4411b865b01220ea48078619156231dc22d422182362c64085803309de36fc5968871115212740eb886d0a72038c2a78989139a075c32a822106d60994527861906f10886547880d0b56085c78881ed1446412410689eb0b3216cc2dc857d09ae15fc39488b1065e1a243218e70821710a41eb805d056e064427b822081c7092401384ef1b7e2cb44068af10f7e21c4479849d03ae21b429c801b003e046c32a84eb01c60d8c046821b12720ea414a829f019e18642b889810d0a17ec1488e470da63baa071c11b0caa2c64251849d004e075c2778dbf10da14e42a78a8f139a042c06780e3052a38f41a6836b1dd615c4527424989c2009c2778dbf165a203457887bf10e223cc24e81d710da14e45b8801b003e046c58c84a304920d8c046821b12720a54155829f019e25fc4c08e6b052208dc4c383cf075218641bc83050bf611160c98c308753265c3a783a8860b186410e8379001a3e84483424982362c6425184e1093a009c0eb84ef1b7e21b429c854f151e273408580e3052a19e471e836b04ca0de4527410b819e009c2778dbf10e222a4596854f093a05a40c9810b13d616642d9857d09ae46b429a40e3893a009c0eb84ef1b7e21b429c89cd019e262402e8a8f02362c64251887111e62bc42a7801f0b560874527836b16b61fb42fb8d1909ae0cbc39a85410d5246542c88e7714120984106812101c5087600f86190ae217ec77586cf0da614d4343857d0c5a21e208dc1d7002e090448c836300ba00ac15b821b101a2cb45f8808d13a215ac121881f009614244ed84c50d76187c21089d3099a046a029c111001e005c00080850086014c18989af0a26087419583ca843b000400b89af163218dc01984ef1b7e21c4454854f093a144c021808514b6403c32a81db136e13ac1ab85951c7a0a5405d824902d2384a029c111008602140078001043a0c1401980531632144c1ea832b836a0cac05a82dd00ea033c2294053802e274440f85110ad606d43d58052860b0874088800f060a1112229cee50b1a2e0c7ef844f81ca1de41d2442b8f3a21b43f58dbf0763132c72543058a262c640eb8043010a0c0c251900f04ca113c215821b101a201c596853908a60b741d88dbf060a29821d8c1d70436201c29c8b51099a133c5e58e03017e0ec44c589c50ad632cc2c6904c88a7010c042832b0176069c4b4442b8a26021432a84eb00860a54155829f065602dc05d83b11486080c567842b2325113e28980850caa13ac021900f14a62efc13081b50656168406f80ad05ba282448d8a230d5610b4647444583ae000400b800f04820d8c0888043043a274419582950436201c2888085036a02d402b856b0606403c7018539017e24cc5c181170b1a008c1d28f2d0b9a1b643698f96858702dc05d805702d2069c27483db018e16043f48e4a843b075c0888043010a003c807821d1632144c32a84eb04ca0b0c002803314c212dc1eb8433017a209c31e83d9182e07bc1f2808b85a2022a05ec513163216ac16e80bd0b9202ec2748a5f02d20f6c2c087490c761a4448044338a26021432a843309d50b0e0428043201e0994289865509d62c6418182c314c20f5c1828433852a0aac14f80b70176209c1f28203051a10ae148824f1c8e2bba182c5131632075c02180850436201c5a8853909d2069c05a887300ae209c31e8bca8587075c277854f1b7e38f443682950a720922132c363214109262ca85130b5602dc05d8169034e465403a857f0b92277210ec30303ae0444021800f002e09044ed83630492207c019821c84930214021900f002e27544ed82410ade14343d5805313a6069c0cd868f0e9e24cc5ba89f6843b0d8c0eb801709de153c6df8431206221b44c282950a7208744994243893a13cc08f412f80ba06347314111801e0004121812f022209fc50181c7134204ac5e94111848604bc08880010caa003c86d830504920c4c4d3898314b60f2c1b7805d1ee20adc79790950c6e26cc30d843884930c1412190db025e04440008655001e09942158249122e207449589250586186c21c9095125909260078111048604bc182842b000204ac32a83c50c3609242ac84330872265c5e98a4e88730de41d185148867294c5e989908493003c121812f02560444182842b078a031413290db0caa10cc12487951c06398c47682951ee23c5c39483a888670004285861b025619541bc83a3076a37f2215c26521b610ac4938917109624940bc805d09e62f3a215c12b21b61954062855705e21e5402e84cf0492327c4c8861907cf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e5402e8993132e34044cc421d818a0b843eb865514ca137c10e8c211c821afc4ca421d82d206340bb908f120d057e000800500be025c32a849d0c3a0de40af821d16160c4c4938a8f1312098406285571872078c02e8254843b0004002805f012e0f2c495899114a613cc133415f800a000402f861d0caa0de4277854f1b7e21c43eb88a902be0c4c4938b1504c1057e2a784ef0002001402f861d03fa19542fd86af012e0b841ce877b0d0e089c0f5864304ba125c0b4820f02be286c74f89c8841f26fc0718e2882bf001402f861d03fa0e741708227039e13bc133846e81c726fc39789bc812f18740fe86550bf60214022851305c60eec01284eb067602ea038c15901d1017e00280170002017c4dc804900e2038c40f86230b363bc4066846313b6246429784ed09c614240fe86bb201e09044e89049004a27544fb80d70b32106c09b89d3163e15443a780970fc904de00b8001135e0d3c40f8623074218a47eb822d15ee07ac39482bf16fa01e449040e38002005c071824100e200b448c80850952001402f89b9009226bc4ed84a303fa403c1de904913aa274c0af89f7069e155434789d102fa16645f284ef0e9e2b0a088c6210775038e000801700e200b448c800500be26e402489af0736044460582df1a8a06cc18a847709da27444ea802301c2153c1bf822513ee276c31081eb04b616644e98b73092e1a3c354835512661ca43638171158501c6002801700be26e4024807101c62e2c40f40e38002005c09b891904862bc43df887110b213cc02e80e304821274038800500be26e402489af03fa41244fb81791e5e027414a82b1054a01dc4c28921201e00943309193052227542758237081e0d3c517845b079e168438f847113a217ec3a7862113a504de0428001002e038c12084a900e2001402f89b9009226bc4ed84a303fa403c82489d513ee0d3c20d813713a208640af4137802e00044d781e3093a13bc2a7817d0b3236fc57a886d10e2135c26c85810f2a21644598933060e069c6f6846c81c712740388005002e017c4dc81111232090c279886d10e222a447980e313a2153c0008017000a017c4dc80710222246402489af13b607f40f190490a7227dc499859902f63bb42d989d309ae3c8a088c08515ad01c60028001002e017c4dc8049135e13b427084e300e2207c311859b0a123bc4231891913a214bc0fe900f0d7617ec120904913aa1a8c4fb834f0b32106c08889d30aa204d63a78ac300d1044602e8017103e0e847eb8af70e521fc405240718002005c2768dbf10e223cc254800500be26e443680710a3a038c120856b123201743d3849d09c6137c02489af13b6128c80781e313aa14e400c834f126602fc2c681ab1dca173c29a83a10e521a2454b89d281c7000400b805f137215ac4d78005036e07fc2268cbf1442274c4ea868d0aaa0d545f34071893a005c28889d10a9e01c412088a910b2138c2768049002e00044d781fd201e41244ea89f7069e05f42cc841b0b722afc394874f1442274c34c83a1078101c60248017000226bc16f81b3073632240118225039e07ac29c8b731265017e00b800500be207c311804d019a001400b805f103e013403889190052017428484e313a2021e2a9818d002e00044d780c513b607f425081e3004a1e7406b8f5680bf000400b8071123201744d780c5093a13cc02f81e313b501c600b8001135e031400280850b36011440f849d0062155c038808713a2302c120836505e21f9c29b898505aa02dc09a80bb00ae24cc0b483db0762459a043c031093a005c00089af018a13bc6df886d10e214dc3eb88a9130a390c16a893300de02da038c001002e00142cd881f0aae00c424e8045010a26bc06284ed0a2236fc4e8886d10e214dc3eb88a9130a2c5472189d5126629bc5b980d7037a0902029c56f008602d40108070801f15bc0218086800b005c000811100a606fc5018b191416127400281c7005a090c436800f138604ac29c400f8222014c0078a110ad6005c0df850f1632282c00281c7048621c447980cf0b1a06ac2e68cff1dd616843948779069a083c50b85551685003e00080530222005c0df8b19141600140e3824315e21efc43684f3005a017424e8a03001e09fc0c88f2f013a0a5415882a500ee26a4500865b0256284c29c85731386080c50b828d0522186411b85fb06f2038c3578ab108b5038e067801f04fe064400b81bf1632282c279802d00ba12742518a130ae6285c30c821d0bf60de422240058002014c0888017037e2c645058a03001e09fc08d8a1109de153c0718007000a0c144e1818907b6160409b87eb0fde21c45958c4b15910c16029800f0222005c0df811b1422038c00285130086021413f81a7017621cc14a89a90002033c00b81bf1632282c24e8a030946284c31e81df0d121a443478a19142e1644837411b8a26010c04280010655038e000801700a606fc0888b191416280c007827f09de36fc436812b16a2000400b81bf1632282c2898043010a127450185391386069c05d80b510e60a5402b89a9179618f450940538222003c00b800100a6038c18989af13062c6402e802b056e18dc24e8f2f02d206440bc81850796279c4bc850f2101038e0298111001e046c58c911d001e0444029832f01c6000408d8b1903ae0c1421483d507ae) (ReplayFast.packedGroup 6 0x78c00285db094217f425488fd074215c41de822b045a24640f58295057e0944129805d09e600b416989210482107c03c8179195e2d3466b87bb017e031c2be8b7f188a24cc0a080d70232051a034c01700be01a440f804d0b360b045c5891913a2138c02e8029010d01a600b8001135e276c0f184a1018a017c00285fd0952155c01888fd00d227441a08569123201745e9879d04821f5c7418b150d662752034c0310aae0014000801713b617744d781e309420314277806904822f4c0c7836512322f447bb8e6305d60f341e783dd1266015c4fb8a2f144206542c88fd080d313bc00b8001000a276c25488fd0062155c25089af018a017c7ad891900ba06341318c110fa6151c07b405f802e06fc000801700be26e44d781d7000a17f44ed84a10bb6181c30489d3103e1eac2b8804b1de22464262853100ba00ac27684e10a120de44e889d508060d4412084b90d7602346e587bf164e1604580885912663c9465081ed13ee17ec56a83f280bf005c00089af018a0da401781d7000a276c25086070c12274c40f87ab123201743ce87d71c3205a40c6859e800b0014000805f0c3a01a409a863702bf013428580cc826b017c000823b16320014024815f08be01a430e820d14c2093432a81fd0bf6175c0f190490d460d9c34784492322297c080842900ba26ac09a83d50a1e1dcc33e8a650c5a190c14a81df104d04d627b85510269040602481008477057c034800500be08de0008097092610a440e8a61049a078c5e9415f80d2001402f815f16323c641eb415f80d2001402f814b8002187432a80970926207421483d714c20934062805d00522c2c0f1879d07aa0d2c3eb8553162a308425b83790bad01a6000806902960c4c11b898304862bc43df802d09e60174002815f00921274254805f0c3a128c106865503fa17ec824810b013a3cbc03b8295201e096c35b83cb0b421c920a5c00502be3c6402f410582d2174c2ea85a30b1a052a034c23702be12a4002800100be1874251865503fa17ec351820d00d2041411d8009005a264c4cb899106ce155434782210d8e3d5449c423b80be057c11b84a909460004002804903fa4124034810502de083430e86550bf61a8c24e823b00ba090c7978871052a23cc6388ddd0d6e0d34124850f0ece2992124ca5714a2155468a423b820a01a411b815f00be264c0f1824882df0004085897b132205bc110893882170004259822102950416034815f00be001478c8237151e26240f1802d021501a6000800500be057c106861d03fa19542fd86a30092412411b81050476096c14a82d703d608ac1a6838900d200b44bd890705ee265a034c4ef093a36fc43888f300d2265c02e8f2e84b708dc000800502be01240fe90490476153c277805f041a187432a85fb0d463774114834d03d6096c016897b132e04d62cc813484b7153c277849d1b7e21c445488f300d227e42cc8af50b721ca435f423b832205f44bd420d83fa012430e83a1191a08ea082c54f09de16ac002815f009207f4824805f1e3212a42518237093a27ac5478989041a16640f1805d048600b47978b6915ea21b414a80770afa135c3ca8ddd1b2622cc05f8105209908de002815f0092017c080c0850a260b8c05b80bb034e01d470a81011b25057e24e80050002017c30e8655012e11940af845f046e096c4d389830796155c02e82431ee23cbc2878d9710e20a544f387d70d0a036c3bc8a7306e626ca12dc23702be0004002805f012e119430e81fd0caa17ec35182f104b6143c6cb8305122e2494496824306ce15543478aa6860b12742ab80c506ca463418280c5093a36fc0de887101b61f5c600897a85e308dc0af8001000a017c04b84650c3a07f432a85fb093a0de4178884b124a24ac0bc805d1e5e143c3bc829514c90bc624e8557018a0d948c682f1060b133c279879503c6264a178c0c5093a36fc0de887101ba1f5c6008906846f057c000800500be025c232849d046e0bc44d38a5b075e26ca178c46509de36fc43887d7093a099c48b8d211259099e22f82d9065108de000800500be025c23284ef1b7e21c445487d70a9e057c22f861d03fa19542fd83790d5e0a0416c823704ce286a140c45f124a26fc7b882678e7a38a211bc45f093a0d94140415f8002001402f809708ca057c13382370002001402f809708ca1874277854f1b7e21c43eb82f10626269c4c18ed505c22d040c6834d066626da178c4ef0002001402f809708ca057c1788927151e26245278c3917010bc6000800500be025c23284ef1b7e21b42a7815f046e18740fe86550bf6127476a82e116820d3411486b7039e07ac3b48d5514ca18b432184e3004a035c0ce891708aa22ca11bc001000a017c04b861d03fa19542fd8027003a006c0af823704cf099c1898b0b0795099e12d8b0b124e2a3c4c48a4f187213cc5c0425b893a2944495899114ae15641b680c500ba078c33d42378002195430e84ef0a9e36fc43888a9046e0c4c4d3898314b626cc170818d0b0e1f847b68a1b13921da478f8687146e190c14d89ba846f13bc6df88710fae153c11b89271312293c61c8ede846f13bc6df887111e621b42a786a3093a12a430e82e1046e245c492892d00ba1a3c23086c10c5a2a9211bc8f30fae1a8c0628b150a6e087439487690eea1adc1c18df7039e)) (q (ReplayFast.packedGroup 6 0x2c545144067924a241c4bd80c504e50156033805f00aa2c64002813700d2285c3028a1280d318443e68acc80cf0154000857100d2019c508844d04fe017c28787790236071c0828b19141600b450180050bfa128c509812b044219546e985dd13861a1418f8ac5018e0a54663406980ce017c0008055163200142fe84a3015a19541bc80870a1e1134110877902360994342829500d229840a4842907ae26ac25b84e90836017401580c707b6328c23640698002021c02a805f02362c642518221163602b4095824d000a00cc3048069028e275c0b7805d09e63b8a043c05f00aa2c640d083d480cf01542b8805f1632001412684a3015a04ac0438a131416176c277854f00ce071c02e802d0172270c0678eed04fe064405e8d9d10da229462584ac817b15f42bf85350d322862033c05f00aa2c640438a0b09de001450985dd0bb602b409585fd0caa0de412685ab010a2ab4289827f09d60c7c033808d13861604562883510f102360218571019e069c0878ca1004631dc2d4406780be144c02a8043010a015c03380b705ba26a2043c0ad0256017c02a8b19094609342b88005010e023453084290bb6017427b802b017213a40678eed07ae26ac15b8dcb0afa15fc29a869914bd02e60638f72811b02b4043812b000a17f402f865506f2015458c824d006613bc2a78609028e22444ec8351017201a404682b7032245bc3df88a915e22c0425682110a7e07b42dc85fb0e7a1abc50240b980be2c6412685711c023bb435789d7140a16040c385390b2e34d2056c05f0002015458c81410c6d021e042805f0caa144c2758055155a010c00285fd06f22c64126812b04ca021c53084b707ae176c2ee8433017a209c0338bcb102e20d466680070586074416881ef07c9021e095808500be195428984eb0b2a01545568043000a17f41bc8b19049a16ac2b880330c1201a44ec80870172035406389d7034e03b4056898b21a6291206ac54f09de1e4400c88a70f4e12b42a38545194a28f42d985b90afa16042bf873d13ae298c502869907f22eca05cc17d031227d477989d6810f017c289808500ae019c05b82dd1315015602f80050bfa02e402a808701aa04d402e81370a16077c2b38d5d098a1264294823b037e009c0ca89a1122e181c49641bf800a00040df4195825603140ca8e308477159c0b48cb91ee1077e0028a1114ae181c5284137800a282c3e68a6081ab015405c805f0002195400285fd03be035440e81371255077e02a80b900be000432a80050bfa18dc1e581378a1615b446784390a2a1de43428529090e32e206ac08701aa04dc02e8005002e02e435c86130bba1784250805500be195406281950f3a1f5c41b8e19061e05a47b8817302fe0f343bd81490a1615b44678f170a5214c416d8cb900e609ea0a4c05f07aa2c6c2244137810e015405c805f0002195400285fd085226440a48438810f015405c805f0002195400285fd0a2637945058a6109460f541e187cc80ab02e402f80010caa00142fe808700aa269c4d0881d122e249409590db0a161284303805d080e24b43bd8379119e3c5c6fe870d126214a4298829505b60d3423f8487125e01cc0f781430622432a02ac087000a000406a8055026a04dc0dfca0314b6181c4d9413789ee063402e855300be195409580c5032a350407f812f052a1f6c268824d1e2e2cac83b4135800a071c4c98607132d015604380d50172017c0008655000a17f400b86b906f2184c02a845f031e0e8c09a8a030dee260a09ac45f000a005c35c86130bba1784250805f0bfa2f4c1e28bd120260f743b6899881ab00bc01481c680ab001400b86b90c2612842fe805f0caa0de42a9800100aa280c31b8983062626dc285805d031a13dc06e835d070e0a545814055800a005c35c86130bc212842fe805f0caa0de42a980c5032a04bc214890713122c5402a8cf6810f02e402f80010caa00142fe80850a263794181808709d618dc50590eb14c220741eb8595025603140ca87cd0aa6063c1bc8e63099e04da05cc05f000a127487380d5028204ac06281950aae04d40d08b1b0172051c02e8e63003205cc3d389e1216e27d205cc05f026a068458d800501aa155c0a08195018a04ac25484a321ce127432a85fd010a144c275808700d206fc0e481751cc6015c03380b905ba2654302898a81731a142e080b8839300144fc860513e906fe000805f0a26195400285fd06f20ed41df41a1800a28443048a56810f017c2898655000a17f41728c2b010d04d600280d50aae05040ca80c50256439c24e8135025e051a0cac05f0caa00142fe836d06d20d4c50b83790391051e00281c70c12264a09ac54f09de16ac00280d50282031409590e7093a12a402f8655010a144c2758595010e01a40c783650269050600280011406182452d4137831e04ac18f80c5026b03fc73187db09b2307206ac9a10c12245a043c001010a017c32a851309d6128c00285fd01560b94707857b0d021a142d4877503421a84324887301aa4152034c00504fe1824547405f802e017c0008069137201244d780050bfa276c0fe904913ee021c40f859b05822e2c2318ef11232274427684e109c6090435d852f0b3217ec80786a313aa0d3c09b89d30aa21d3c08ccac31a9d021e00b800100be01a44dc804903fa41244fb89af13b6) (ReplayFast.packedGroup 6 0x166c7ad86e911fa20c427884af043e21b200bc017013b001400089b4802f005c033c005107d005e00b806700ba078c00282991052073431884f90c060aec440805f0ff61ef440388d7013e086c10a866f06a209f40f94067802e078c2508005053220a40e688550c06021412b831511020f4c450886309ea0d44253805f100e21b410d8b67052a1ba42868eb280bf00140f184a10a72087c4be8eed1061005e0028001136a001441f8005108e128400b805d000a20a40fc81cc802f001400089b50532215441f8829039a211c440812b0942180c062836910c6129c00b83d300be201c436821b052a0fd437484f116cd017e0028511010a00044da8e750a7226b455e897c802f000400289b506d2180c25080170dd21eac418821f0abe1a3c3a58bc8802f13d40008005136a0da406284a10aba005c5608295054605dc5208a8b13e101562c681ab19fd005e2779030800b015404e80490002019c00285fd00be057c31b80170bae128c78c8a610caa07f408083d70bb617842ee85fb209210a41b386a30892042c02e80ad07aa143c110810509d20a5416b8ac5104e2fa441b40ad8aa21d3c27b85990231027600280010bfa017c02a815f00ce18dc11b814a810f02142898d9480cf01540438049093a12a400b805f000a17f400084a31e3219540fe8101017a17ec824806702160174279802d015a0274071850f0442035430289d7018e041414a82d701722d32082cc7114ca03b63b386b681ab0004043805f0952128c056809d01c6088402a810100ce00b4279805d1e3202f402481fd2092042c24e8017000a2b3449b85e10bba031c3ce8b4d106e0a5473e8ac4815b005c002800101a9027600b8055010e01240fe9049039216642a7805f0202019c01684f300ba3c6405e84a90946042c00285fd0caa17ec351849d040e02b430283670e9e223c81487fb1152229c593887117ee0274256807700f2151c80781f119222762056c05500be021c0808067005a13cc02e8f19017a12a4251804903fa41240858017000a2b342ed85e1015a0b5c8398994815b001400b8001159a176c2a7805500be021c080806709e6017478c80bd0952128c02481fd2092042c2fe86550bf6127463882290d6e07ac05687290eb634f451340ad802e015402f80050bfa1a1c35f864322463b6a043c0ad093a005c02a805f000a0004043809700ce13cc0718b0b017a035402e80050bfa017c000865500aa07f42fd801717a630140e785e1052a0a941178a45074e0ce46c140e3802e001452b860514a102b600b8005000202b406aca5b0c0a26ca056c00100aa017c04b8067010e063402e8465000a17f432a81fd0bf6153c277849d002e02b405e826717a630143ed81cf0bc20a54595822f159a1f841d386b5140902f600b800505f6293a056c0c500ce063402e80050bfa017c32a805503fa17ec2a784ef093a005c17080bd047e02b41928b410d6a0e0c00e801b1bee073c09787950f3a0db4452821d18ae2832056c05f00aa0b8400285fd0caa07f42fd80170d6e1da40568686817b031402a800103fa017c00281eb1bee0d3473185e1017307744c540ad8c5a0174277801700be190c0568acd13b21e6c53140ad893a005c02a805f000a178430286bf1191021e00b8005122e18144964067802e00144c98605132d00663bc85690db5005e35c8055040e017c00280170002083404b8493049a02e42f08019103a18dc2148bd30295006600285fd00be000432a805503fa17ec1bc820d012e119400c8067134e260c1e589b70aae01742798b0b0a1e1de406e831314ca0d6414a906680cf0064033800100aa017c106809708ca001400b82070d7202e42f085db092609342fe865503fa17ec1bc80ad017a0174279808717a624ac28787790ad2299414a82d7220a08044d14087924e021c13040bd815a0064033800100aa017c106809708ca001400b82070d7202e42ee85e10bfa19540fe85fb132224944c4850f0ef22f4453283d905ae25fa056c01900ce000402a805f041a025c2328005002e081c35c80b90bc2124c12685fd0caa0de4585822312560d14043c557018a0952033c00100aa017c106809703fa00142fe816900ce3dc44c8892513122c6c8d2406785c20e743bd8df70d0e125c12e81ea8033000402a805f041a025c2328005002e081c35c80b90bc217f432a81fd0bf61abc24984a3049a0de4277854f0032269c4c189b7143601740c680dd0b2e2e7405f80c112f2019c4e486990eda164429a86d500d20c4c1ac873d1f8501a61708df70d0e190c0f540678e5e34f200cc54f09de000402a805f041a025c2328005002e081c35c80b90bc217f432a81fd0bf61abc1bc801900ce01a405680868173223474240ad80ba153c277800100aa017c04b8465000a17f432a81fd0bf61a8c249824d17a6245c49889bf05020d3c39e841d1152229c5958af30f3a2fdc42e832d06023742043c05500be124c1268005124e2a3c13080c50bc20d4c0974069924a241c4c4899b018a0d4c39e859718b1019e000805500be025c7b882d91249006600080050bfa017c32a805503fa17ec3578493049a0de4106809705c20e743bd8687044e18b40e781eb0c86097424b8169003201740328067032e24e200cc019018a245c4de80e31a79006600c879511922cac3e9857f041e))) (q (q (ReplayFast.packedGroup 6 0xdac2468a4e80cf04ac17f8001131a072c5748a59010a010c301900f139e0d440338a4d0d52027438d856f0a1a29ac2f9904913de02e418b83a505721d34054879712a502e60d98eb300a60a5402b8e02813b1a3c301855516b6311c565866722e5019e00080850086403c4e7835114b2180c3d5871b00ce0c5c15c812d1c06203402b8b2d1b7a13b427d80b5036a2952033c0010f561c6c2b8804304ae06cc776839f14aa322408b895309f603842998dbd13de3de4438859902e21ca44548e3880bf155c8e18dbc80bb155c7c1401780022634000892903960da452c860302561e944428085002e29342ac868f1f5a2c5407d89cf01ae151c2a48bcd1a32011c4798ba70e35005e0008929002e072c1b48a590c061e9444287ab0e36155c02e8f85117901763d584a3000224a40e5836914b2180c09582ff062e017452a856904d21df451681090c5e1a444a985ed07d220ea02ec0010e3613ec00240178002072c1b48a590c061e9444284ed0a22143452a871b22fa154c6de819d000a21c42a48fd51499001600087a5110a072c52c871b062e154c3048369024606744e780db1eca27ba000c09d00ce001405c805f009207f4824805d0002081c00b86e9110203544f8862305822e2c3fd882902f20f4c27684e109c60af43a885fb1b26403c35180d711420d3c65b8bab03e240f442c40b9802e04640628067031600a4033805d000a000402f80170dd220fc06a804d171612840f1882909da038a033c0050002017c374859b10a90006033805f002e02e41b28367023200140fe8049209200040858829041a20c208cc005108d02e600280b903c620fa07ac6211d8502e6033805f017203d408c800503fa0124824849d002e000442a83d313e220a401681790caa1874106850f0bf620c40828ca9052a219a08cc05f03fa03d4024904900ce042e002849d002e20fc42a89f10c0200b415e817910cd03d605c800500ce127402f8017108e20fc42a83d301ea0314018818b00ba13cc8108829169a20c432a861d07cd03d62788067093a005c002884710aa0314018818b00ba038e15e8b4c817302e407184ef000a019c24e805f002e000441f8855105200b410688311952343a071c067000a127400b883f10aa18040168191133902e60338005017200b4018893a8173019c24e8005108e2154062855d025d019e002805f008a021424e84a9002e000441f888103c6232c03388470202403c1de8829114220c447e863109e20d3c347874d043e333c46b88ed054e19ac36186a70ca1019e002888110c6129c41f805f008a021400b806707a6144405c8829010f195430e82e305f2021a05cc005002e20fc4408863094e019c1e98511006203ac0f184a90946127400084f10c02341c436821f1dba20c41348a2480cf00c4277855d1e9a0cd202fc05f0172005c1b18005107e1ba4250887f1136019c42a805d00560adc07183d30ace142407a88471632012c41484c50c62187c632883081eb0adc015836303ae03140c58e031cc6181c2b140e3802e0adc015805d09420d8c0eb8005032213dc7958b4d1052031458c884680cf001443f889b107e1284374801706c6075c3d5850d10623794303868f105218c415c874d043e32cc5a288ed005e13d42b286ca80bf001444088630172321c00b83630066075c24e84a700be215427982b719e22d9a02fc005017200cc00b81d706c612744408863094e2b444148c8708be0214289805f0086046c1e984ef16ce21b45968539101a25f410d81a71bd9017e0028033002e075c1b1849d1102218c2538ad11052144c32a84a9094620fc0008847018a017c1e98b1b13e205d403388311c4e15842678e6280cf18641e1405f893a15747644017813a005c033805f01c6001400086e908c6166c423802910a9017e018802d01c6002c2548005108e215441f839b00be3c646058315111223f4418882907a6228410f874b0ab623b456c40e3817200ac01780330012002c00286e9108e215441f87ab163202142868257106220a475983d30bfe1a3c318829509ea22ea05cc0050399005e00b809c80cb1ca43218d54802f005c033806501720356002861d02be1ba205ec2e10c4e3f7205cc49d00ca001478c883f1616211c0f183d3018a2204277855d10c6129c67c886d0a6e1e5429c89ad00ba25f442a804516e501960328005107e04ac0e686e90caa128458c861b0a16211c6f280c506d2215402e80b910621a3c30383aa817300142858de510aa017458c8847018a186c32a877b06f23c5c38688a1052a29040f790f880cb019405e84f3012a127400081e9000a20fc09581cd0172211c32a8c87017e031c440897d10c63bb411e84a7106228945b38f8710d902f606280b989e6017424e8005025607343ca888110da218c2538b6680cb1274002883f0256073442a8c87010a144c0558aad05ca20c407888470d1e158406291a100ae0194750897c80cf001414c4017800200144da801700cd02b60fe839d0505017e02481fd0002188413a40178942005c002800110520a644408863094e02b442a84f90172211c23186e90c02341c02f886c817313e402e80051102218c25381fd03c6128406287950fa621b468386e90c4601341608b8b07a6138c0fb818d1b2626b406b82d30e2603d2056c0051102218c25388290942) (ReplayFast.packedGroup 6 0x54c00782ff03fa01b402480ef036607e40a680e3033a0ef407a81eb057e08740ee84ff0022180424f800110ee01240fe888901aa2bc43df8a3f209227bc0bc8cfc829b06cc0fc8011001e054c03680ef043a180424f800110ee1a3c3a68367029a07744448a9716ae03520eec001131905360008ae9036607e41b3874d00221a3c007815300da03bc10e8601093e00040f18049029a2d243198b71158a263c4a980851dd106ce008800f02a601b4077821d0c02127c02481fd05fe00041cd8ed90c4217c4526843d0d1e273c1aa81b3131a13fc57481bd8aaa36f43548aa68367012400081b305be021460580bb14aa13b42ad874b1d9503be00087a50ffa21dc02481fd05fe15bc2318623098a07e4107850d09c6138482488890ea226348078d930bf627bc0c889cf01ae1a8c2cc834f015b106c64e8b7d00f207c2036c00115d2054c17f8001015a00443d2887d098e019c0f1882d0f5e232c062821d0aae127c30080ef037a07e41b2806d1916017427684ff03ba128c52a898d04d228b20dec6210022180424f855703fa0bfc000839d07763b644c6801d01aa135443889cf0fae2c52077c011043a180424f8557018a000407781f906ca017447a8a4d0d1e224a036c0c506ca180424f805d1072206c2ab81e3000236f40de916710da21c406e87950fae3004036863307b22e5c75d83090e76194456f82f4843b000438d40ef818a00440f18001149a1c6c34785ff0ab20db424f81e916d601744e7862f0c6623d4516898f0d8e358c35289ec815b07f40a982ff0002013431180cd09da019c10780ef015a13840fc83790bf60d944e786af1ac210744f6420f80020b0452a40ef8022188c06684ed000229342cd874b0bfe03bc4c6420180021ca43a3873b145a3e444f641f980020c5a0a9c15303ef000457441e986da15643548d271629077e0c68c5883bb18bc34888b082a7054c00841d782e204da0a9c00f052a0bfc0a981dd0002078c0e58a4d0d1e07a40ef871b08c6166c0eb41df893e077a0f4c04903fa0bfc0008355139e03940f48367062d07a61cd822d0be239620efc5ff169222cc332866722e62a5a0eec0010396067631081fd07423b420a9c19d0022000400781cb125229342ff81dd0e360b042cd8623019a29544c684ed02a507761b685ff0d1e03140f1849f00ba2dac47a8665152d0676008800105fe003c0e5819d0e3601342cd80ad03af26340e8c2bd062d067614a800f0002072c49481cd093e18040ce41cd83fa188417f8001069a0d941a9822d062e273c00e84d4833b000417f89290aae031400781cb03fa188414a81cd131a021402283bb004a0e7406b8317033a322c276823114a907362ab800109fe0aa40ce8a3f01ba19846c289ce838f061c2c4400f801e00460008a58801f003c24c849f038e00440e68001149a1c6c2b7804b15d212fc276850919961d2c52a41cd8022003c24f849901e300042bc871a8023071c15d800f0c0600540eb801101e2086c054c001125229340548ae88023071c15d800f093e180c0088499000224a438d8369119e13b428484210393063452a41c7800226340e3800f093e126402180010e3614346d841c7838e00044c680f1001e17a424f8603002a12640e440a9901a203c6828c0f015107260008929149a1c6c2868085008e130457484bf0be615642b3802514aa035c3a580fb17fa2a5a0e3c00f093e1264000898d037f000438d850d119d003e103800e816313c4233404f809e02c20d5c49b075d068601d8e5e832b154c82b416f856e2c820afc1d916b5055624d90b68297126c47341498b220552028c0510a2d051e27e84788283181c54a41378c16385a09ac36518e9033602680cc825f15443f0412d86b24012091c5591fe1046e30c872c80ab15ac02a411980a23a3a085c56904bd038e0008a4c813b186437140178ad23c22009c06f1cfd003e0958001001e004c04e81cb0002296400b800115d2031c30182bb000229344a9836b043620344078b2d181e03542fb871b0e521d2c2b7805514a9005e0008a590c060aec0008ae9149a0dac3478fcb0436005c823805700b2203c516898f12a6303c2c880cf0bee0c2c3a68316813b004c0078001013a003406381cb00022964301857100022ba44a98eed062e04b44068b2d17e2035438d861f00961314276850911ba295204ec00103960004574800114b2003c009812b0139035627f8dbc813b0bfc000809d069a0d8c1a8831707d6273a04ec0010f42227430182bb1f96086c00b805700b601644068a2d0b12263c4a988ab0b2210340678eed02860c5c0b481ab14aa14047904013801e004c04e40a986d215645e2409d8256000449481cb15d2296452680c506d20aec30185590d1e086c7d680fb101e15246078d188027004c00740178c0632d2009c12b000224a40e58ae914b203141b482bb03f2180c10d8059101a254c682805d1802386438d8317031a15b452a8509033d003e00b8013018e031405f8001131a003c033405383660e7c775400f808600040e58ae914b2254c04281a7201e273c1a880a9149a1aa404e871b0a1a014c007806f052a263c3198c6481530d440008a590c06010c3d585711dda128c0548ca1062e27bc15c812d101621645d58a5500aa163436b853480cf0004494401780ce005a05cc36306a2)) (q (ReplayFast.packedGroup 6 0x155c01881db0c120dbc15b8c250436151c598416f83fa318a0a6c7430d16181c74a8a9682570d3408941298d3e15c41cc876d1ef1043630383750d161d047028d3681e303040c180f681df3f3410d40e385be011411640c786e6158424f8031030235dc2a385451b1d02e621a812481530dc43a5850103222d8c704880e813b0e54086406987c2150c6c74005800a0d3417f8001041e01a4071809d00ce08340a6836301520fac18b40a9800a083c03480e305fe0274033820d029a0d4400089ce813b00140008365062e00141b4814d041e01a407182e1039901a600282ff00020db41b3836b06aa019c0a6861d03fa3c6405c894680ab143c0218085015206d46ca4005800a0bfc10781290c3201a432a820d012e053458c812b0ef2143c22680a90946015434281dd052a00ac002800101e200444a9849f0c12031c8634069841e04a400282ff041a053458c812b03ee027403481dd0056000400883170e36127c15b854f09fa40c2034c09d05fe083c106812b0caa18641bc814d0b5602140778513006613ac046808b00d2000418b89cf12a605bc0c48d5e8117144c04280430caa080c1688fed01162f84127828c813b0bfc0fb820f163208340a68571073e3bb4005877b155a027427381dd0a661174015800100221c6c4a98a2d13da127c2a7860909fa160c2cb8af482df010c00083d907b6263c7df89528253083c00282ff000205bc09480e3012e2c642b584a304420414095814d0152077c0ee41058a1e195430e81fd0bf602e408286b705ae16843b3906b1b5504a60008ae9000a083c0b78b1901c6069c0ee812905fe083c0b780e3034e07740028b190c3a07f405c800100221c6c4e7868f0c0a127c0df41a7800a2c640428513020204ac0a68005008615440008011062e1c6c34786070e9e127c0198b4902822dc414a8ac50176069c4a9416f841e00140008f19025605340b78aad01c6025c58c81dd0ad61dfc08181df95d200ac00080110e36254c3478607093e031c02c8f7c82df083c0028001155a07740718ae9000a2c6478c8129829a04ac00087a500221c6c3fe868f018b181c2a8802b093e13f46dd9031037a2cb41508fc68153143c02180850655025e0008a5480d3000451f400f85b6192471b8487002d001e3578424800b0bfc1078067018a000400386190caa00441bc8ae903c6273c06e8005062e01a40e583a3005e003c52a84391ff6005c10e8689145a155c1ee8d46801f00bc0008ae9041e186432a8379139e037400881e3018a154c0c780fb0fae3184007880b10ae263c04b81dd056e05bc61282110bba1c6c68f850b064e2fb481b40978022078c32a80010c321eac2898b0905ba08745168681093e18243488fa280d3000417f8005062e083c0338ae9000e186432a8379139e03743d287fd018a081c0fe80970bf6077435186af0052062c60089ed0fa2318420e8b7f107a215c19881f1054a0fbc23a89ef0e7a0ee452a4005841e019c0008ae9000e186432a8379139e037400880c50ef6001452a850f0ad2365c09480a90e1a1a140cf89ef03ba072c51f829512a605cc01481ef19c201642ef90f8800b001c107877b08be019c0008ae90c3219541bc89cf01ba00440f180c50aa601a40e5802f01f61f5c3e9880b03be087424f8609000a086c276826e83bf083c3bd80010c321eac2b6850b1e2e077425e82db0932408c4c74069800e083c3bd800105fe2ba432a8067018a186448a81fd012e0e7405486af03ba01a427689ed005228b42cb872f03bd07a6287861b0ace3c5c33e8d5d052a18b424c84588153187460440658c8601d2003c2ff00ce0314107800101c62ba43d28559105a00440f1868f000e053404b822703ba0c5c014818b18022f4468f87db07b20f741e78c0f131e28b417a80651aa1001e071806700221a3c0f1820f0caa00043d088c711161e943fe8ae90ab203140038607005e07a4054821b042e0a540f982a1052e07742898229043a127c02e815f00be23d4320828b0a0d08a630d80470a32126460a422785fe004410786550002019c30e81fd012e0b842fd81dd0d46089c52a850f0efe2992113c68f0caa063436287290d0a13b42858b810439083e00080071395075e20e8afc83a320342a287a2837f13f401681bc817301241c48c7104560b5c0f5400f8fa62dc43eb880b0556329c6664009842e0a7c0f94007801e0024003800f017203bc019814c81df1eac25181be817302e417f83bd000d02e60078067005e0534113800e80171a643b884e6800f003c003800983ba00a403382ff001e00ac0a6802d043a118c00081d101dd001e0078007029a00bc033800115d20bfc00380850022003c013900f00020534019821d0ade06cc29880090a1a29ac2f784eb0b2a17cc01280d70c0602e452687a5139e295443286a9094a2ec2004c1b504ae0e94775400780022ba400882230c02003c013822703fa4124042900f0002001c004800b149a27bc4e7868f0aaa0d5435486c711e623b445f8b710c5e18cc187830d131e0bbc0eb8317041e3ba44a941d7800221f4427845f18160fb40eb8a54844f019c01882238b36087210fcb2b1931083e0f1868f0bfe1d345628833152d07d63178092820706c408141b3808e306a0a9c1f501221052036c5a10eba1742007c06d001e053600081ca80db) (ReplayFast.packedGroup 6 0x2934494874b0aa20dd4017804f12a6060c07788f7045201b61518fba809f00040fb80150396003418b871b00d20464494802f0f5629341ba813914aa15443a5850d008e0214008860303b6198c5b981ad0c8e263c05d82af059a3a5c0e682390d12273c1bd9188802b07f4008800d00d207dc000871b062e088c160804d1716188c1c7898d0f4a29545f98c6d045613b426f84e309c208b4432898f147e073c6c985fb052a1294319805b01ae1a8c00a8a4d0e9615442ff867511be236446b8bf111322e8c5a88e4d0b2e340412289ef13da008411983430ebe1c8c3778a46802b07f4311804d171613842fd86a3002200040fb8069001a0c5c5f9898f0c660e3c116829518da28fc27682c114aa1a74117856d0b963f5c4f689cf0e52165c2168908801b02a4036800103ee013c033800d002a01a40088a550f42293438d856b11161d342ff82c10a1244f402581cb139e13140ed82b906e2086c2f9880f10164124607885913de2a5c65685e302f2141476240a980da01a400081f7009e019c068800d002a12a4251801114aa2934300856b0e9a155405481cb03b60ae41b88e97029a1a247c68020815307dc000800d149a15540088601093e005452a804f00ce01a4103839500922e140548ee513de0af40bc8db312a501b60278067002a01b4019802d015301a40008a550396451c4c6406d804e01a400081f7009e019c068800d002a117c331801114aa293438d856b0e9a17fc1608509227a12fc26281cb139e14bc29485f30bde0ae41b8802b0d5241244c689ef010a06d42ba8ddb01763cb420d80df0b4219dc12c87830d2e1f0466187030642430c0f78115147d013e014800d03ee00040278011149a072c036849f0c021d342aa81db0572230c0e8912a80db013c006801503ee00040088a55149a1c6c0e5874d0bfe15641b9850903b60ae4121814d225605a401086a50b1601b44f6404f802a00040278a5505821c6a027c1f70aae003400a80690002004452a8a4d0c021d346628373018e26344a980850a2201147c781af1b26263c05a80bb01ae078431982b300ae0b2451f824102ea27bc6cb8fb10c96273c3368beb0245003600a806903ee000402780a9004200443178a550b8a24a40148113131a0af400681cb05821c6c24f86010aae13fc5cb400d800200440fb8069002a29542e28929022626340c582bd005221f43dc8569009e1a740ed860311860dbc0d38b17101a1c6c6828bf10c3e38642e5800d139e026c20d841900fd044e00081f700d2005452a85c5125200a42b480a900421a7419e87ab0396128c38d82b906de35e42ab811312a500a60008029005e00c44c682230395044e7da8b111ef502a6008804f00d21a7400a81f7000229542e2856902161dbc4948f7902d20d341c08397139e072c06e81db0c060ae40178b17184a107438d8077a0f627b2027c0150002013c52a82010a121c6a027c0110952128c3a3802100d21a7400a81f70002127c3008a55040217142b4810b0a2224a46bc8169131a155c7f58952804300045164015802a01a400080d10b56117c33180a9069a01dc526869d124615c47bc802103960d5c4e7820522ba1acc072913d0b960d24089851d0bde391c00d84ea80431a742b88f79124603440fe8049009e06743108c45209203d40e08ea7004207942fa86af0c8e01cc17487871e92102c2c8809d824a14f418e4077815200040fb8011002a01a406887510aa20dc41ad81cb139e07f402480e5201e44f4824809d00ee0214048871b13de05a44c68a3f09f600b42cc841f15e61f92054c0150002047427684fb0a021c6c4c6804b17161eac0e580a91499047600081f7002200543a88069023a29342a885ff0152072c0fe8049209227bc2cc817d026e2ef438d86a9227a273a054c00103ee00442ff8551002a1d440ed82b9015226340428043201e273c59e88f31746202c42b8cc3175607b482489ee823b00040fb87a1113a004400a87510b56198c034892302d204740e581db0c060ae41248e0b1d8a3e6445485e50c5e3c842c481330262380a124c001006600ac124411d80d2000449181690ae21a743d287fd01a2117c10381fd0092013c0ce86212092311407a82951d4e172c4f780d703ca1a8c4e78cb7078e0ba2034c001000a26c200ac001000a26c4033806903ee154c3a880010022293408e81cb03b6180c461836f005e230440680151d8e45f428082498e361eac4c6411d800207dc0348a4d0022154c0c787510c42047424f860109f600c46de8af310e21f5c45480fd1c520d644f689cf0cba0de208ec0010c420e5c0fe869d03ee1c6c111856d14da03344c685cb03ca13b415e8029139e263c06e835900b6419a034c1f70aa6063c3a8800122fe00440348243114e072c6308ba3044604744c6406983ee45fc1b98553031e1d4400080110486072c111898d0a0201a460942438bfe0dcc461802f045109063a680fd0fae318440c8bdb10ae091433682771f8103b60fe861d1fd20b5c85e85fb0d0a0df4076423d8c3a368a11dc69f1f1908de0d68872845f1abc3b285f8845320344078d05181e38aa113c39702dd07762b481dc84231a743bd84e6841f1a7430c85711e51078e34e8bef0a4e1b920efc3951bb9077634e86190b95073610d880f181e2cf20dfc69d072e3fea0d3c49f0316)))) (q (q (q (ReplayFast.packedGroup 6 0x85c799829503da13b427e898d010a059c51f8297131e08dc4a9810d0c7e008202ec01100d200043eb88f31a6e254c0e980210d16424202cc031000207dc3d287fd0022076c24f802b0a9e00540fc8033001a272c0348391155a03444c684fd018a40c4344868b052a0a840108a3f07fe1ec423e4031800200540fc804f149a0dd41af803100ce273c36689ec809f000400689cb0caa01a4108861906f243f4033403183ee00ac2cb80010f4222740088609093e153c00a81f9006600344e583750d4a1cd40338aad131a13f46dd8871115223cc09785b11a02071a015c00103ee00540fc8069012e3d0c21380670aae00ac1ba8a4c805700040fb801503f200cc00689cb0caa01a40088a55093e076c287877f1b2e27bc06d802b1fde05cc4a98c2501a60ff42c681b1052a0a8409e8495017228fa015c1f7000200344e58a550a1e19546cb89ef01b601a400a81f9084e29343d0888b002218240ed849f00662634283808505ca0a1c0dc8dbb00be301c1bd8ffd10d603044e789ed107a254c354842f06623e3c0f79131147d0056019800d00d207dc000801500ce155c1b78011093e069c30487a50f4226343fe888b005629340048a550a0e459c21889531f1e263a004c1db06de063c3a7822911ee002410d402b800207dc008801500ce069c4c68085001a272c32a851309d6165426388cb0c12076c24f836f0aae00cc30c8379139e0374018818f01fa30943eb8295053e21c43428a3f0c9e12c43b08203052215144f6840f005500c6034869d000207dc3d0888b0aae12a4251800d14aa141c2b491671af2254a015c18f0e7a03f474c870e802b0044034800103ee00344e5802b004204a400a80330caa076c304887d14aa29343dc854f06e239ec3a7898d010a144c02184eb201e16544e78b3d039a23d414a829f0fee02ec03e81690336236c4f7402b802a00cc25484a3000207dc00689cb0caa1bd4008849f03b6182452a87490056004c52680850a26010c1b88e550d1613ac0a688f3117e0a5414f862d017628fc3418e471ec500ae03480d1000200344e586550d3a18641078379124615c43b089cf02d214d44f68357083a164c58b915f056e263200ac06901a200cc25484a3000200344e5850f0b8a15ac057823b00420044009c1f70002076c526898d06e20adc0a6400d802200c40158001001a07e40348a4d0d3a109c1c9915114aa24a400a816902ee060c4f789531eca034c1fe912d063a0bf409084370026123c16f81e6802b0054300849f000207dc034800d03f200ac526842714aa13ec0189151125200a46de887111521f5c2a787a1113a417c4f6865d0eca1abc23d89ef0b32036c6f38e3901e23c3a018c02b000200340fb81f9002a01a4008849f0c021e94526898d0ffa1a74213802d09fe295406a854f005e21c45788b2d11521efc406905f13da19743b286af045e11ec27381cb13de24a40ed82bb1c7a33f48d78214805f01a40b4818d1246019a015c001001a07e400a8069005600c4019802d00ce072c0ae898c8057005400081f70056295427d874b0022127c3058555001a07e46de8871165a22a4479880d005e26340a389ef009e076c15d844b167a0e3410a85e3139e019c0f686c10d460d1a027c00103ee00540158a5509f6182c008849f1b7a21c4454874b005e26340a389ef011e198c254851d15e2236447987a5109215540068005039607f40278b591a9a178c0c686cb0d821aa41bb404f800200340fc82950552059c51f402f802a00040fb802b14aa13ec3a58011093e182c2aa800d03f201a4042802f039607f41c7804501c62fcc16f85ef131e2b9c3198a3f053a2e5a017c015000207dc0158a5509f6182c008849f1b7a2cb4406887111e61d2c3d287fd0aaa00340fc81db167a273c18a892906ea01b41c6402b802a004424f860b000200340fb81f900d23d0c4948029005626342888c0b0372072c7fe81db06ea27b439986a50bb244ac47a82af00ba263c0608f8f12a500ae008802b000207dc00681f900d23d0c4948029002a127c30585550cc613fc06a844b039600bc1c787290e7e1ccc010831913d900be00a860b03ee000400681f900d23d0c49480290022127c06a8af111b221c447984ff0056155409189cf040a2e5c33582b50552192c4c78b8d147d00ae00681f900d218b431780210d3e0ffc2c58fa6802b003403481f70002004400a81cb03b6180c38d8317005e263401582bb009e254c02c8a4d0152086c4078c0f00ee29547a185670a1206c449481031ffa15643948e5113d901de15d86030436203c60785010e963e047624059800207dc0278953005e26343d28865094a003418b871b00d21a7421383930ada187c77686e114aa3f5c2e589290d461abc2808729139e06342a989ed01ba4142027c00103ee00540e5802f131a0aec015800d062e1c6c0348059009e293434e8427072615b430f86e114aa3f5c3578501030e1dc44f680a50042165c10f87c4809f000438d8015039602a4027874b0e7e1ccc52a8077004102a6034800106be0dd44e7913d00cd013e00081f7005e263402c801503960aec015800d062e004430181db0436203c4708c0f152e178c2f4868b0cea3ce4010850100ce07fc52a402f800207dc3d287fd001a0c5c38d8011002a072c30181db00d204e43d5811914aa) (ReplayFast.packedGroup 6 0x1f5c01b84f30aae1d244b986990dba0d34686854301ba37a40ad84d9071623744ad406d800203ac4ac81c301b6394c6f740678002155c3c5896d119a126c4b780670c62180427882bd006e0c6c02f8ebb01aa01843a8873b0ca22bc44ab896b0f7e066467e895880cf00044b6849b000623942ab896f117218042788067004e00ec4ad862100da01a44b58569035e068c4ab895900e21ca43a3873b12e63abc4ba40718002036c310896d0c621e2c466807101860f6c07c84110fae31841538bdb10ae19ac23884230ca101a6000855712da000c472849b0c0213c44ad806d0c621e3c400878b119a1d44034815b01ba01dc42188df0cea19ac153865103e21aac6854077965a22ac78684aa80e300044b08d6b12ba0acc33a841111be0f7c6828fb301f101a631086310d7207ec1c58bd906fe08b40e782ff052a01a2036c0010c4218c435c834d06ca0d644b0815b0d3a2cd46b586b30dc21b740e7895d0ad21ca4159896b00d304ec6674067800213c4300849b0aae12d44388af1165a1f5c45488d9101a019c4ad862100d203f407b834d06ca0d644b08fb302b61a7482986b30dc215a44b540698002036c4ac81a312d61d44579406780020ae41b785e701fa1d4406d896b03462562015c3690055017e24d80b080bb167439b86a50ab20dcc0098bad1a9d016e085864880b3126c781400f8ef219f40078684809f1544760812e8067180c0ec8ec48063144c32c802f81123212016c52b0b9d00ae0bf908680530d7c0f78f2480430e147ed40158ec61c82009c1750846053a008c0850009003639c864d14ed00260008db8800b195428984ea8003004400081f7001a272c32a80150c36142c5c4801f0bf61a8c00d8b1900ce033472281cb131a00a4002898f001207e416d8f170e521dfc3bd8a5502ce29340c68a3f0c0e0a848924009800200144c7800d13960054722898d0c36142c06681cb0caa2e2400d84eb0b2a007c2fd86a3115a2c640338069056e062c1b78009097a14a401582c5147e004c0108643081219f459487030e5227b4373914c802700040fb800d139600144c7802b058a28fc00a861b0a1603340e58b1900ce0dbc722898d031600a432a8b89003e17ec351801306f21abc4e789ed01ba07bc3988ab4805700040fb8015001a272c30d850b019a072c58c806706de39144c6818b056e00144c784c7119600a432a8b89003613ac2ca801f0bf61a8c78b86810e521c5c32189ed0042004c1bc89cf01ba10748ec4005800200344e580151c8a263430d850b019a072c32a8b89003613ac00f85fb1632019c034823f055a01cc00484bd0a62001478b8de10d021c5c18b8649005a1dcc06085a90292254a002c001001a272c00a8e45131a016c30d850b019a072c156823f03b621f44098b1900ce00a4015831705ce0dbc13580050f7a1efc5a88b010436176c75b824707a208d2002c00103ee005400689cb0c36142c06681cb1632019c1b78e45131a062c02d82ad000a1e9443284a50f42222c43e87b9005219545c4801b09d6165400f85fb0d46029404d850300fe154c59b402d800207dc00a800d1396186c28580cd03962c64033836f1c8a26340c582ad001212f424c805b03b600a4718402b800207dc00689cb002a142c30d80cd039639144c682ad001212f42948531093208fc03981e71632019c01488ad00d200ac4a9817f01823a743e98e190152013c526402ba25a0ff42438142801300040fb8015001a272c30d850b019a072c0ed87a50ffa2c6403380290caa2e2400f85fb0d46006c27588ad00d215342b685670a42293452a83750c0e44ac00480ef0e521d0439a81f912a600844f683fd0e3a1bfa00ac21d000b005400081f7001a272c32a80690022072c0fe861d00622634015834d217a263c02d800500ce155c01681f905c20cfc5268b8f226228fc6f0829b09da143c0e48b04805b000400689cb0caa0dcc1ac8a4d06f2273a002c00103ee00540e58031131a00344e580690c3a00ac1a690bd131e016c00881e1005a07f43d287c9093e195400280eb1e32012418b81df20920ac416589ef147e05e403c841f01361ef43df8b2716a23a74578885901920f7c12384730c5a176c394811f09da19f2015c00103ee00540e58031131a00b400689cb0caa07f430e85fb00d200ac5268555005e025c2878d9701da27bc4c7805b0066019c0688049072a27ea019c00103ee00c44c6800d139619540fe861d0bf61a8c00880db02e6363c07e87290fae1a1459382950596026c03c8a3e805f07dc000802b149a15540088605002a072c018898d005a00344e5865503fa18742fd86a3093e12a425185ab005e21c44798d7303f23c64033857b00b900c60fe8001001a272c32a8069010a144c080804502de0b8c275802501760df4038402f89fa047a015c00103ee00344e58655002a072c0fe861d0bf601a40df82271fd20de43578a55131a263c19f89cf13da153c01784fd062e107439e82b1174a38a200ac00103ee00344e5865500d2081c019801503f200ac00881db00620164526869d07261dec108861906f2078c7bc806720c6273c0f38527131a03741fd82db063a00bc2489159184a0a8451f40598062004430481db093e07dc015854f0b56000400a81f9006612a4251800d13961ae402c80670af6017440588710436)) (q (ReplayFast.packedGroup 6 0x55c4ab40a38c3e15b426284e106f1003600082a3001218c427a860312e22a0c06389750e720034762805f11be23641a6841317e22c042b687ab042a22e40f790190146056c4aa816918b9031e0008a8312e20a8c31884f50c061abc32e80c7101a203c59688e1029619d471d84130e5225cc30f856d0d321b6a063c00112e21abc54182a30c62000c4728603043608540f681ef0bf6056c30f841300be052c24d87510e8a21b414288b30d9a1a4c1b48954815f000407e85571505020e304836303b238f202ec001050a0a7c4af86570556257415b88b9052a25b4302808304060a44146805512d6031c00885131f8a370c05d405580020a1406288b912da1e2c3da851100aa255404682b9053e25bc03e86550022365c2d0895912ea036c02e40558002002414280c511721444042837112da010c0da80bb052a3bec4b780af00a90316000837112da18142aa84a900720adc062808d094625ac4aa856b001201e40aa81d910e2258447980d11caa08ec4b940c98e6e2d0a063c001004e25b406288b9008625540d58008818b00043a7878b22ee0dc42aa81910012320c0aa40c1859e3da205ac0011505024e0ec8092815706946fa401d800200243c588cd1506007420980ab12b6188c5c484ed0a1214344b588b90aa6063405a897106c202e6000874b0d5225b431885ff1aa2013c4798bdb0cd619d41548650816b0004209801d0c462e24284896b09c213b400188691506008c06b85fb094a1a8c35789750e724142055c0011506008c00e80d706ba02ac4b8861f0f562e2445c803501421424270896d001225bc4b585fb0c060aec2a9818d0d5e03f44ba87d70e722a1a055c00101d60c94541801d01d21aa4000855912da181c01f88b9001200d4050896f20b625ac2848e650bde2e22050c50b0c362e2204bc173006e03f2014c2a100510146000804712e206fc4b08365041a2552023c001069a0d9c1ad837312c2056c8a58954807f000400480850a1a1ae4023809509521e243d4800310d21e347228b89111225bc2fe862312b6025c050896b0ace06cc24c85310a5e14a44b685f30bde18c425280251cca13ac06b89590b2a16844ba87330d4a29d42ac8955007e03946ed8051036a3cb40ad8259052a19dc08b842f08b212246bf89610f0619343e080f312bd025e000809706e20a12050c0011c8a25bc3c688890a1a011c5c4862312b6028414282b900021d2c00484f50aa217f44b686310bde19d460188df0a821a9445589750b7200bc0be895881430004722896f0e96002427a878d1112154428680471712188c4ad85fd010a12a4001886912da028425285f30bde009427580d70b2a2aac0ad831501ce0dec4aa895912c205dc6a540a1800225b402380a10bfa17fc5c4850b12dd0286000878d111215444b680470952000c434850d010a02847228009094a2e2c5c4895512de18c427a895b0be617c42f7874b004a13ac06b8595155629d40ad89751a2610fc4ac8dd502ee257c2dc82a317bd02a6000818d02f625544ac804b1e95026e000818b032206144aa896b1dca255a04bc00106ea0dac4aa811912c1023600084a9094618241b7803b0aae002404684ef09e613c44b588b912de004403885a30b4225c44ac897501b605d4352873717fd0236000849b0c120dbc01d85571b7a40c44388af10bd607643eb885911521efc4b0809712e202344b5818f01fa03fc2a18e131f65025e000803b1b7a21c43eb836f0aae06842a48a9d1f6603ea046c00106de00ec2ab85690d3a35e44ab818110de03fc45c80bf00e208ec4b78fb512e5022e004800112da11342e2828512c20d8c0ec80890826126c3048079117200440da896f09e20ae40fa810b12e501e615b80788113012c2848ff480f3126c279860900723d7a03ac54f09e6126c3048039056e2bd426c84ba80e3000430c865506f2056c0558011050a0d5c03889550ae2022c4af829f00ea06d40cd896b12b216a4277854f1ace1abc3b087490db61a644b940758086021400885130156195430c8923017602d402a82dd011a01d2038c00101560a140088071031e05d44b585a312b101c6000803b0c3219541bc815b01ba155c055828506ae00442ca809512da182424d80fd0fae21c47548d7109de15144b585a300020d6445c878b0f6a155c4ac806712b600ec07e87d116fe20f446d812d03de01f2033c5130caa046c06c823c802b00044b6849b00ce155c2798037002a36ec67c8dbd12b6151c29f85450bba178403c8071037e1f5c3e88961164e20f409a89570332256404482a519f50226000878f100218644af81f10cae3614096815a80f3000401b84f3012a1e2c3da855708be03ac4b581c3038a051409380890fae1f6c5938b2b1bd2136403c80a48113000407e80f706ca3eca00ac001006e13cc04a878b0f6a243c2ab845f01d621c457887d711521efc00a807112d6070c7068fd9028a01e6152905c80e30004038834d06ca3fec34e896080e3000468680ff01b603744ac815b033207744ab80c312c101b62c5869900da005a00ac00110e21f5c01b86190aae0054398873d12e625ac2c58699002e15a4036c34d207214d200ac0010e5221c43eb8037012a1864331855708be1ae44ba86530d5e01b4038896b0ea6169437a801508a236d2038c0010e522bc43df88711152) (ReplayFast.packedGroup 6 0xdd42be858102f6044c0988121019e0344147401b89ee195416d801b023218242a7807510e222a4479801f0d0a2bbc30c86430222047c3a0857f1772340200fc7290ef61da43ba81110002340c08f401b8caa2c6430d80a1119e3c5c098801f003604443948553031a17ec275860706ea1a8c2ca8bbc8067046c00484f70caa126429884a309522c6430d850b01420524098801f003606342fd84eb0d46165401982db0d0a1ca43bd8769022200041ba804e8067046c0c6855309ee01cc6f08129052a18f403180a51b961eec2bf85811216047c09080db020e065c067400f8caa04cc3bf850f0066159c30d80a11e2e3574456800f004e0b6c29885290222079c65c81e9090e12041918112806719542878d97019e1dfc2518119093600e430484f300ea2bc43df80331d6204b40488203059e1c341488ae70c3210ec0598111023a047c1af868b037900ce32a850f1b2e033c0b9816d026204847a182208033002405a80670266043408a82b7010604442b480790262062c01a808d06de046430f8509115a00cc2e5811d01ba006408b84f9011217d4330865d0db604b4000872903de106467340898a1215a430f84c5003e39942fd80cf0d5e106c000873b1bf5006609885090c3e22b42b485cb023a037417f84c5003645942948531026604341b780f3119a198c32a87790032189473284eb0baa1a8c35780cf0b2a06ec0008423024e476408587311c32047c3e88643081620f40f3832105da0cb2019c5090c3e22b4099810d02620dbc01a8569022600cc08b86551d9e0de41d14033856e18c427c809b0066047c39d907b000101e604485c50232044c0ec836300f1020e15b8607018a0dc408c81490106045c31884f90e9a19d446c8bdb16022e8c42c85f7152e044c2f5821b0426009c01a81ed026244f4824811d019e05e46db40838a12195458c861b014239940988027003e006c0678559217501d624d80de80cf02d40338131219201d400481110266043415b808d023215b430f80830e521d2439e811f1d5e0002041c10110020dbc15b803509ee154c706819523163184580885b1fb203f47928475115203740f98b2704f2406203ac553001213dc099810d01fe181c01a8375056e1d3c3e58141123e382406587db1c31019e033800909ee04cc0868607018a0dc415b81910e9e046458c81170c62300c33a854117b9019e00484f7022204cc08682b70322028c08c849b00ea00e42a7859700ce020c000811702261d8410740a38ae22c64025861f022e028c26186310c061d4408e85310cea0d5c46f8bdb115621648298bab02423284067414f839e3c120a6c49b09ee156c72b8af111b218c415d8b588293000c43484a4828b1ad45e0413d8ad21df409e4143854e194209ecf790a56144474d413b8d323f9a09cc6a3188104de357909e826b183c1578b96800300044ba41338002256a098c00112a904b6000895e825300044ae41218002255a08fc00112e50476000815a8237000445c41198002104a08bc00112dd0456000896a822700044b04111800225c2086c0010509042e0008fb2820300043c740ff80021e3207cc0010f11000e000800281e700043c540f1800225b2035c00100d501060008040807b000401e40cb8002032a077c2cb18d503b6318849b09e2155c75d40df89e636ea067c00112b102ce287877f0fb1026e30181d906c61d1c7624081800225543a884fb17b6033c0048169032206240be809b1172255c4ac86750086020414a82b3016601bc4ae40cf80022f6c3c487a90ea213ec0338009013619d415c82bd0079026e000863112d901a60008751108222a44798dcf12ae01a420b895880d30004067854f0ea2038404780691c72064445c8043194215c44b88b3f179a056a034c0010326038406785950a82150c2cb816102ca25d4090840f08ae25940ad8b3f12e215c44918eeb12c20d346c54067800225b405a80178002153c300875109f61e2c00488cd093618c402f8c1f1b7a0a9c5878650800b000404d802712b607f43108017006e22e40428d93019a0a14034896f05c6144c00280bb02b2019a066c39d01c5005e000809b12da002424d84a90946009c4ad81fd0f121ea4541878b12aa00f40ce9049002e45c414a895912d605ec2cc854f018e16cc45488a517b623a44ae8c8d05a625bc14286011935026e000802712b618843c487a90826010406680a30142138c0ad896f003a364a00bc001004e005c1498412802f00042b4802712da07f4310878b006e45c44aa819d07420edc14a8ee5002e3cf4004828512ae25cc4ba90490936026c03083e30b0a18ec39889591a76108c7e940698002256c0fe80090f121ea454180270c420254042803d1b2603ac034896b0a22035611882d50ad2035406c80e880d3063c03440d987161acc624811081ab14441444093800200244b6849b004e182401d803912aa22e4042807112de13c431880d512d614442b481b5076e042c49180bb050a25cc4b08295012501c6000807115050356000896d001218c401c88b9010a00ec4aa849b0952128c54180c701aa1d443a28285001625ca06ac0010f1645dc01c88b912da182401388cd01a6210c46f86750cd60a54151820b0412192c4af865104062b3c14886ab19b1034e2a78b2d115636ba063c0010ae215f42bf858112e6))) (q (q (ReplayFast.packedGroup 6 0x2400587ab0946046424d8609003213c400688711b7a009c01d80930262403c08e400d80121eac08c801909e218c424d86b901e61ed43d680950fae22a400881150a9e003c098803b1d522bc446c801b019e01ec0098059001a01ac0c18d5900421d1408f400d801213c4318849b01e623340ea813514f2003439c865080271eac08c803b001200642bf811f0042063c2d78013021900862a7800909e2005c82f810d00021dc4242401b81b63e2c0bb8de706d203dc2c0810a8027126c278854f1d522bc446c803b0c62182407987ad010a0254335805f026a35643258295054604a4090806b025a100405381ad00de01641018d09024a15f409f400f8f5604642a788a9003213c43188609010a010c2b880c700d2403c086811d00a60e7c77680930a663d2c09080590042003a008c0090f56046400c849b010a144400d84eb0b4200040088131008611340da900f0176043408e82950e76024c05840118a22021400487ab0232006400d84eb0b4200042ca88590022033c2b487f50fae03cc3da80950aae00ec06d802300fa004c086813d084e067c1a681130242030c07d402380761824151864d01d9006e304864b0cc21394096808b054604c401d80ec802315a428885a31b2e068c04585d30b9a2f542f785f51c6e04c43be858d0a5604b4370811f021a04841519110801702d4003800902660214088803f0232126c00586630c6213c43158011019e006c47980230e661d2c00081150cba144401740238aaa181c59e811d040a039c0128027004604e460f401b8aaa181c4388bdb1b7a3aa4013813100622ac408a812d05462d62008c4f10c62155424d860701fe1f2c0428011003604c4807811d06be1aa401588f310e22f6c255853f006204543a58081177a44cc086817102522dcc09040318a2201540dc8ffd17ea0004096864d1b0100ae354835f0aaa181c59e8e3f1a321d2c08681131e86045200dc55506ea00ec06d8ea902be2bac01540118c62155424d80270086052c0af813110e20dd406d87d70055002e05a8007007e04642aa8009093603fc3e5882f01e623343da8133010a025408b80110a26165400d811500aa06e47fe85a3155a377c62a8001019e04c431680270d4a0dd406d815f02260a1c1bd811d085e00ac3e8800b16fe20f457d81ef065a193c03e82f30e220ecc0a8402b81f603f40b580ca803700fc08c85550936181c277801b000200c4067802b004e010c25a813110e20dd455d402b807e046424d84ef0036000401880cf0a261954042802b0e521d3c3a0810d023e0b9462a80b70d0606b4032402b89de00442ca85550936181c042802b02622ab4807810d023a0dc40be8e4e80570dd401d81770885006e2d58011007e04642aa87070d4a1cd42d4802318fa006c086805d01c2023409840238c0e009c02184b5026221c41ba83f6803715543038085004a2f345678c7d03da0474096810d06be106459e8aa911e6151c7cd401980e2045a007c0cf02e23f62005c6070fae1f6c4058c0f1e35001e05a811b003204cc0048007022e180c15d84f90016045400781311e8611340ff81130222047c1b5868f0e7e3d9c5f58a96801f13e415d86030c62003c39487770efa1dac08f811100021a2c1ba86a51525003e01a84f90576180c318800f023214242b38109024201840bf80a50f7e1f1463088e10cde192c73280cf01b600ac0898427022215641ba80fc801f00d424d8075165a2034007817302fe033c090808f0b46040c0b185270a4a15a4088815f06ea044c10d83fd029d003e03a8af10f7e126c41084bb0252015c03081210802040c2c6852716c9002e00484f90576180c31880f3119a003c24d8039029a153c03a805f02223aec57887290e8a1ce432586510f7e047c000800b0d5e11ec09880cf031a3ac2007c2bb0c06002431881190066003c0988553031a092c08f801b0e521d2c39c81110002187c75a401b89f219d454388df11522fc46c3400f8066052408c800909f20aec30186310ade012c007811d0036131426184e109c614c429780210cea237c46c88ab160200a40f6802302563c92019c1490232002427c82bb0c0618c40138035026215bc007811d0036131426184e109c614c429780210cea237c45580290046043c0b481a91b8216040904029a09217ec01280cf0d46035c0bd85990a9615440888dc1001615fc08f40218e521d2c27381108037002427c80f3119a17cc30f90490222033c2a8835f02f602e2007c205227a403c072838509c639642f88b88800f02d40048133023600640078115000e009c01c80a10231001e08d800909ee1954019801b09c6137c28581190c12153c03a8871165a22a4479880d003e001c0888029023a0514000812f0d4a1cd40b48187031a05ec68081210262033c08f8405004100a659e80290e6a04b400082030181001e304854f001201d443888f3003e2cb44068af10f7e22a427b80f30f6a18641bc811d009e04a416d867f0c86047c003857f0002165c6a4404f8c1213dc15681d500c62084734809f02f607bc03f401b8caa046c00d8073025218f415681d500c6019c6f082cf025a013c08888cf06f2046408e860900ea07bc6d2404f89ee181c0278119163204c40c68ff6809f181c27b804e80cf13dc2fe86190c36044408c804f8936463c02c84bb02be) (ReplayFast.packedGroup 5 0x9c08d81cf031a36f4436887115e23e1c45488f30f7e047c097801f00021a1c0a98643025a04a414d8820801b002c302854f03fa13bc24d86310e96005400c88a9003636f402f8c1f10da0a543258021023602140228c3b039e22cc347811317e60032010c2950e96051c15480cf14f604b200dc74b03fa006c08d8147006e004200dc74b01f21ea40fe8207012a038c01e85f1024604747a880cf0b3205dc60940198e96198c302854f03fa21c45ed801309562d6433580270a8a0a5432586c10d1e044c5f98129056a0a7408d812d010a2b9a00ac74b0c62198c302854f09de126c47988f510e22f6c03b80d300262d643358581004e026414a864b0242046c5b98085001b04a4573829d0259002e302854f09de126c1a6839b071e0e0c0988113023a1a3c06e86a9037a1b1c013803711e6046c5ed80851b2603a463e800b022e04b4318874b11de19ac13682711551000e08a8009000e000c01080190936043405a800d022e1954028850f1b2e033c0bc8015022218142aa801b026200dc06d83ac80370444302861d00a202d40fe84a90946126c024856b020a03441ca823b0456047c0e79190802b008400681170a1e19546cb80cf02f2187405a84a9094606fc3bc820d0cfa1a1409882d7002a016a006c0b50952128c24d8601057a003409880250092006c0884025816a011c77d401b8ad607f41d080f50b8a04ec0e7811303ea047a006c2bd0c02062c01b85570046017c5f181110e8e1f5c310856900da047a001c007001200640fe811b010a0114288801b1b26045c0868003052a0a9c58380bb016e04b40da866105220a340748447066e2ddc1124003823602140228d9301f21ea4001851f0a22006c08b81fd040e0094098803d2092017c006874d0221009604280451b26000c28f85110036045c0fe80eb0046044431080d480470dcc77d402189da13c4279811b022e006e0228085010d0066605811b09e6302c08d8b0b0936006406780b50036045c09886310c0201241cd81b70ad632fc7a181ff089a3b9408e8113023e044409086a906aa1cfc2c2855500c230a4364401b82e600dc0fe855701b6004c08b887115e21f5c3df809701ee33f41a680bf025a0b1c330809105222b9c1e49159207604741a981128033302c08d8b0b03fa023c2d1800f026200dc00d81a5003202d42ab8013022e047408888710c02037435483610fae23cc05786c7004205fc347810a80330e743be8569003100862b0836101f5006e07380aa803300b47bc40139b7a180408b40118262033c007c04920910036310856901b20864074400b8cc2080c2208dd4800f001c05a80850266)) (q (ReplayFast.packedGroup 4 0x35c00e8553023a309c7d88599019d000e0018009000e02d40fe84ef0936081c00581110c420014006810d019a04dc08d80010b2e005408b80130e7221c402f88a9052a38e40ce818d0261005631081370002165c0fe80cd0236081c002854f0caa3c6417080bd0ef60de40988687023a063406e8015022607ac1a9864301fa047c3ed857f165637a200ac1e5067d0036103800b0222001431080f3119a153c0fe84ef0022005c08b865506f217ec08e86a30d5e000439e8e29083a075c4548b2b0c9e2c9c42e800d023605bc28986d304790036152847510420d341a78129217a044a005c54f09de126c1038605001604343a7800d022e18c40088077002a237c570401183fa05f40c78010802b18c43a7860501f21ea407988cd0a9e13bc24d801700ee00f446f88f506e6008c33580c902850036005810d0e9e181407c87a90a9e07f4277849b040e195430e85fb0d4600344388dbd095614fc00a803d06e6063c5de4015893613bc302854f001604340fe86550c3a17ec0068871095614fc6de8027164e1a8c3a78037032204c45de800f069a033c6ee80ef052a0b5c096812900c63932006c6a30e9e22a44798b3f1ae604741a686b502de000408d8191025d002e302854f03fa13bc24d800b001a045c30e8f1905c23b540b78df70262) (ReplayFast.packedGroup 3 0x78800b000e002400180b5023204340fe804d0582188c0a48b8b01420454276850d09c2138c08b811b0bf60034002874b0e7204443578000801b02a40c6839b026100160fe81190c4617ec35180f90f520134103800502620104007839b0052033c63688a91e0e04b2005c007000602d4103845f023207f402682c10c4604040a48b8b0142045440084ed0a1a138427181170022046c2fd8d930ea20af435180d7000a04c40078ef10ade403c06785310a5214bc08e8599184e02b42a8834d069e04445368eeb045a1b9408986af03ca0704174878700e6191c7a4840b0139001608c804d1b26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok58380 : (runProg 6 (evenMask 217) (s58380,get4 s58380 0) p58380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1747 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1750 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3994 := (m.outerC [1, 7, 49] (by decide))
  have Z4015 := (m.outerC [1, 11, 49] (by decide))
  have Z4035 := (m.outerC [1, 13, 49] (by decide))
  have Z4054 := (m.outerC [1, 14, 49] (by decide))
  have Z4072 := (m.outerC [1, 19, 49] (by decide))
  have Z4089 := (m.outerC [1, 21, 49] (by decide))
  have Z4105 := (m.outerC [1, 22, 49] (by decide))
  have Z4120 := (m.outerC [1, 25, 49] (by decide))
  have Z4134 := (m.outerC [1, 26, 49] (by decide))
  have Z4147 := (m.outerC [1, 28, 49] (by decide))
  have Z4159 := (m.outerC [1, 31, 49] (by decide))
  have Z4170 := (m.outerC [1, 35, 49] (by decide))
  have Z4180 := (m.outerC [1, 37, 49] (by decide))
  have Z4204 := (m.outerC [1, 42, 49] (by decide))
  have Z4210 := (m.outerC [1, 47, 49] (by decide))
  have Z4217 := (m.outerC [1, 49, 55] (by decide))
  have Z4218 := (m.outerC [1, 49, 59] (by decide))
  have Z4219 := (m.outerC [1, 49, 61] (by decide))
  have Z4220 := (m.outerC [1, 49, 62] (by decide))
  have Z4497 := (m.outerC [7, 11, 42] (by decide))
  have Z4688 := (m.outerC [7, 42, 49] (by decide))
  have Z4898 := (m.outerC [11, 42, 49] (by decide))
  have Z5017 := (m.outerC [13, 26, 47] (by decide))
  have Z5548 := (m.outerC [21, 42, 49] (by decide))
  have Z5603 := (m.outerC [22, 26, 62] (by decide))
  have Z5814 := (m.outerC [26, 31, 37] (by decide))
  have Z5864 := (m.outerC [26, 42, 49] (by decide))
  have Z6008 := (m.outerC [31, 42, 49] (by decide))
  have Z6063 := (m.outerC [35, 42, 49] (by decide))
  have Z6199 := (m.outerC [42, 47, 49] (by decide))
  have Z6209 := (m.outerC [42, 49, 62] (by decide))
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
  have Z6313 := (m.outerC [7, 37] (by decide))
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
  have Z6334 := (m.outerC [11, 37] (by decide))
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
  have Z6354 := (m.outerC [13, 37] (by decide))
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
  have Z6373 := (m.outerC [14, 37] (by decide))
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
  have Z6391 := (m.outerC [19, 37] (by decide))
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
  have Z6408 := (m.outerC [21, 37] (by decide))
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
  have Z6424 := (m.outerC [22, 37] (by decide))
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
  have Z6439 := (m.outerC [25, 37] (by decide))
  have Z6442 := (m.outerC [25, 42] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6444 := (m.outerC [25, 49] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6456 := (m.outerC [26, 42] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6458 := (m.outerC [26, 49] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6466 := (m.outerC [28, 37] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6471 := (m.outerC [28, 49] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6476 := (m.outerC [28, 62] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6483 := (m.outerC [31, 49] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6494 := (m.outerC [35, 49] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6503 := (m.outerC [37, 47] (by decide))
  have Z6504 := (m.outerC [37, 49] (by decide))
  have Z6506 := (m.outerC [37, 55] (by decide))
  have Z6507 := (m.outerC [37, 59] (by decide))
  have Z6508 := (m.outerC [37, 61] (by decide))
  have Z6509 := (m.outerC [37, 62] (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u99 := (R u115 (R u103 (R u67 Z1829 67) 103) 115)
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
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u51 := (R u115 Z2575 115)
  have u33 := Z3893
  have u97 := Z3894
  have good : Claims4 f s58380 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u115 Z980 115),(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z980 115),(R u115 Z980 115)⟩,Z1559,Z2640⟩,⟨⟨(R u67 Z331 67),Z3670,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1665,Z2889⟩,⟨⟨Z597,Z3874,Z597,Z597⟩,Z1313,Z2050,Z3208⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1443,Z2344,Z3311⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3538,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1033,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1033,Z1033⟩,Z1581,(R u115 Z2663 115)⟩,⟨⟨Z377,Z3756,Z377,Z377⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,Z1750,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z647,(R (R Z4105 u66 66) u114 114),Z647,Z647⟩,Z1358,(R u106 (R u105 Z2144 105) 106),Z3258⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1459,(R u103 Z2416 103),Z3336⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3577,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1116,(R (R (R (R (R (R (R (R (R (R (R (R Z6427 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1116,Z1116⟩,Z1606,(R Z2758 u53 53)⟩,⟨⟨Z470,Z3782,Z470,Z470⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R (R Z6534 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1229,Z1229⟩,(R Z1886 u99 99),Z3073⟩,⟨⟨Z722,Z5017,Z722,Z722⟩,Z1402,(R u41 Z2182 41),Z3276⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z827,Z827⟩,Z1505,Z2471,Z3395⟩⟩,⟨⟨⟨Z262,Z3642,Z262,Z262⟩,⟨Z1141,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1141,Z1141⟩,Z1626,(R u115 (R u103 Z2832 103) 115)⟩,⟨⟨(R u67 Z543 67),Z3832,(R u67 Z543 67),(R u67 Z543 67)⟩,Z1245,(R u103 (R u101 Z2006 101) 103),Z3102⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1423,Z2243,Z3295⟩,⟨⟨Z902,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z902,Z902⟩,Z1534,(R u49 Z2526 49),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z995,Z995⟩,Z1563,Z2644⟩,⟨⟨(R u103 Z335 103),Z3677,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1195,Z1195⟩,Z1669,Z2946⟩,⟨⟨Z608,Z3880,Z608,Z608⟩,Z1328,(R u103 Z2061 103),Z3232⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1447,(R (R Z2354 u42 42) u45 45),Z3317⟩⟩,⟨⟨⟨Z152,Z3543,Z152,Z152⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R (R Z6411 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1586,Z2674⟩,⟨⟨Z388,Z3761,Z388,Z388⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1211,Z1211⟩,Z1837,Z3009⟩,⟨⟨Z677,(R (R Z4159 u66 66) u114 114),Z677,Z677⟩,Z1381,(R u106 (R u105 Z2148 105) 106),Z3264⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1463,(R (R Z2431 u107 107) u109 109),Z3351⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3583,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1127,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1127,Z1127⟩,Z1610,(R (R (R Z2785 u102 102) u114 114) u117 117)⟩,⟨⟨(R (R Z482 u9 9) u42 42),Z3818,(R (R Z482 u9 9) u42 42),(R (R Z482 u9 9) u42 42)⟩,⟨Z1233,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1233,Z1233⟩,(R u37 Z1925 37),Z3077⟩,⟨⟨Z746,(R (R Z5864 u107 107) u114 114),Z746,Z746⟩,Z1411,(R u41 Z2186 41),Z3280⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1511,Z2481,Z3415⟩⟩,⟨⟨⟨Z267,Z3651,Z267,Z267⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1644,Z2860⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3854,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1251,(R u103 (R u101 Z2019 101) 103),Z3109⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1427,(R u106 Z2261 106),Z3299⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1538,(R u49 Z2530 49),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3517,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1573,Z2648⟩,⟨⟨(R u103 (R u67 Z345 67) 103),Z3701,(R u103 (R u67 Z345 67) 103),(R u103 (R u67 Z345 67) 103)⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,Z1673,Z2964⟩,⟨⟨Z614,Z3890,Z614,Z614⟩,Z1338,(R u103 Z2065 103),Z3237⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1451,(R u106 Z2374 106),Z3327⟩⟩,⟨⟨⟨Z156,Z3563,Z156,Z156⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1592,Z2746⟩,⟨⟨Z399,Z3765,Z399,Z399⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1215,Z1215⟩,Z1861,Z3032⟩,⟨⟨Z690,(R (R Z4210 u66 66) u114 114),Z690,Z690⟩,Z1385,(R u106 (R u105 Z2152 105) 106),Z3268⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1476,Z2456,Z3382⟩⟩,⟨⟨⟨Z185,Z3613,Z185,Z185⟩,⟨Z1132,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1132,Z1132⟩,Z1614,(R (R (R Z2813 u39 39) u51 51) u53 53)⟩,⟨⟨(R u106 Z501 106),Z3824,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1237,(R (R (R (R (R (R (R (R (R (R (R (R Z6544 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1237,Z1237⟩,(R u37 Z1929 37),Z3084⟩,⟨⟨Z750,(R (R Z6209 u107 107) u114 114),Z750,Z750⟩,Z1415,Z2229,Z3284⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z894,Z894⟩,Z1521,Z2485,Z3432⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z3656,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1157,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1157,Z1157⟩,Z1648,Z2864⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,(R (R Z1278 u9 9) u57 57),Z2042,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1431,(R u106 Z2265 106),Z3303⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R (R (R (R (R (R (R (R (R (R Z6376 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z1547,(R u115 (R u113 Z2603 113) 115),Z3460⟩⟩⟩,⟨⟨⟨⟨Z61,Z3531,Z61,Z61⟩,⟨Z1014,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1014,Z1014⟩,Z1577,(R u115 Z2659 115)⟩,⟨⟨Z370,Z3722,Z370,Z370⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1203,Z1203⟩,Z1731,(R u106 Z2984 106)⟩,⟨⟨Z618,(R (R Z4035 u66 66) u114 114),Z618,Z618⟩,Z1354,Z2075,Z3244⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1455,Z2389,Z3332⟩⟩,⟨⟨⟨Z160,Z3569,Z160,Z160⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1602,Z2750⟩,⟨⟨Z403,Z3773,Z403,Z403⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1219,Z1219⟩,Z1882,Z3052⟩,⟨⟨Z718,(R (R Z4220 u66 66) u114 114),Z718,Z718⟩,Z1393,(R u41 Z2172 41),Z3272⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1492,Z2460,Z3390⟩⟩,⟨⟨⟨Z258,Z3617,Z258,Z258⟩,⟨Z1137,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1137,Z1137⟩,Z1618,(R u103 Z2821 103)⟩,⟨⟨Z518,Z3828,Z518,Z518⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1241,Z1241⟩,(R u37 Z1933 37),Z3096⟩,⟨⟨Z757,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z757,Z757⟩,Z1419,Z2233,Z3291⟩,⟨⟨Z898,(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z898,Z898⟩,Z1530,(R (R (R (R u49 (R Z2505 u33 33) 49) u51 51) u53 53) u57 57),Z3437⟩⟩,⟨⟨⟨Z308,Z3663,Z308,Z308⟩,⟨Z1165,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1165,Z1165⟩,Z1657,Z2885⟩,⟨⟨Z588,Z3865,Z588,Z588⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2046,Z3184⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z785,Z785⟩,Z1436,Z2269,Z3307⟩,⟨⟨(R u67 Z970 67),(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z970 67),(R u67 Z970 67)⟩,Z1555,(R u115 (R u113 Z2616 113) 115),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3506,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u115 (R u67 Z981 67) 115),(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z981 67) 115),(R u115 (R u67 Z981 67) 115)⟩,Z1560,Z2641⟩,⟨⟨(R u67 Z332 67),Z3672,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1666,Z2890⟩,⟨⟨Z598,Z3875,Z598,Z598⟩,Z1320,(R Z2051 u39 39),Z3209⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1444,Z2345,Z3312⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3539,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1035,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1035,Z1035⟩,Z1582,(R u115 Z2664 115)⟩,⟨⟨Z378,Z3758,Z378,Z378⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1208,Z1208⟩,(R (R (R (R Z1780 u66 66) u97 97) u102 102) u114 114),Z2999⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R Z4120 u66 66) u114 114),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1359,(R u106 (R u105 Z2145 105) 106),Z3261⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1460,(R u103 Z2417 103),Z3337⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3578,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1607,Z2775⟩,⟨⟨Z471,Z3783,Z471,Z471⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1230,Z1230⟩,(R Z1887 u99 99),Z3074⟩,⟨⟨Z723,(R (R Z5548 u107 107) u114 114),Z723,Z723⟩,Z1407,(R u41 Z2183 41),Z3277⟩,⟨⟨Z828,(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z828,Z828⟩,Z1507,Z2475,Z3397⟩⟩,⟨⟨⟨Z263,Z3644,Z263,Z263⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,Z1630,Z2840⟩,⟨⟨Z544,Z3842,Z544,Z544⟩,Z1246,(R u103 (R u101 Z2007 101) 103),Z3103⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1424,(R Z2244 u42 42),Z3296⟩,⟨⟨Z903,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z903,Z903⟩,Z1535,(R u49 Z2527 49),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1006,Z1006⟩,Z1564,Z2645⟩,⟨⟨(R u103 Z336 103),Z3689,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1196,Z1196⟩,Z1670,Z2957⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1329,(R u103 Z2062 103),Z3234⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1448,(R u106 Z2367 106),Z3321⟩⟩,⟨⟨⟨Z153,Z3553,Z153,Z153⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1589,(R Z2680 u114 114)⟩,⟨⟨Z389,Z3762,Z389,Z389⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6504 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u114 114) u117 117) u121 121),Z1212,Z1212⟩,Z1858,Z3018⟩,⟨⟨Z684,(R (R Z4170 u66 66) u114 114),Z684,Z684⟩,Z1382,(R u106 (R u105 Z2149 105) 106),Z3265⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1466,Z2435,Z3372⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3586,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1128,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1128,Z1128⟩,Z1611,Z2787⟩,⟨⟨(R (R Z484 u9 9) u42 42),Z3820,(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,⟨Z1234,(R (R (R (R (R (R (R (R (R (R (R (R Z6541 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1234,Z1234⟩,(R u37 Z1926 37),Z3078⟩,⟨⟨Z747,(R (R Z6008 u107 107) u114 114),Z747,Z747⟩,Z1412,Z2195,Z3281⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1515,Z2482,Z3417⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3652,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1645,Z2861⟩,⟨⟨Z565,Z3858,Z565,Z565⟩,Z1253,(R u103 (R Z2028 u99 99) 103),(R (R (R Z3126 u45 45) u53 53) u57 57)⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1428,(R u106 Z2262 106),Z3300⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z1539,(R u49 Z2531 49),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1011,(R (R (R (R (R (R (R (R (R (R (R (R Z6396 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1011,Z1011⟩,Z1574,(R Z2649 u51 51)⟩,⟨⟨(R u103 Z346 103),Z3703,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,Z1674,(R (R Z2969 u42 42) u57 57)⟩,⟨⟨Z615,Z3892,Z615,Z615⟩,Z1341,(R u103 Z2066 103),Z3238⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R (R Z6318 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z804,Z804⟩,Z1452,(R (R Z2379 u102 102) u109 109),Z3328⟩⟩,⟨⟨⟨Z157,Z3564,Z157,Z157⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1599,Z2747⟩,⟨⟨Z400,Z3767,Z400,Z400⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1216,Z1216⟩,Z1862,(R u115 Z3034 115)⟩,⟨⟨Z691,(R (R Z4217 u66 66) u114 114),Z691,Z691⟩,Z1386,(R u106 (R u105 Z2153 105) 106),Z3269⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R (R Z6337 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1485,Z2457,Z3384⟩⟩,⟨⟨⟨Z187,Z3614,Z187,Z187⟩,⟨Z1133,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1133,Z1133⟩,Z1615,(R u115 Z2818 115)⟩,⟨⟨(R u106 Z504 106),Z3825,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1238,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1238,Z1238⟩,(R u37 Z1930 37),Z3085⟩,⟨⟨Z751,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z751,Z751⟩,Z1416,Z2230,Z3285⟩,⟨⟨Z895,(R (R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z895,Z895⟩,Z1522,Z2486,Z3433⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z3658,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z1158,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1158,Z1158⟩,Z1649,Z2865⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,(R (R Z1279 u9 9) u57 57),Z2043,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1432,Z2266,Z3304⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1548,(R u115 (R u113 Z2605 113) 115),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3533,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1015,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1015,Z1015⟩,Z1578,(R u115 Z2660 115)⟩,⟨⟨Z374,Z3725,Z374,Z374⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1204,Z1204⟩,Z1743,Z2985⟩,⟨⟨Z621,(R (R Z4054 u66 66) u114 114),Z621,Z621⟩,Z1355,Z2076,Z3247⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1456,Z2392,Z3333⟩⟩,⟨⟨⟨Z161,Z3570,Z161,Z161⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1603,Z2751⟩,⟨⟨Z404,Z3776,Z404,Z404⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R (R Z6531 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1220,Z1220⟩,Z1883,Z3053⟩,⟨⟨Z719,(R Z4497 u107 107),Z719,Z719⟩,Z1396,(R u41 Z2173 41),Z3273⟩,⟨⟨Z824,(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z824,Z824⟩,Z1494,Z2461,Z3392⟩⟩,⟨⟨⟨Z259,Z3618,Z259,Z259⟩,⟨Z1138,(R (R (R (R (R (R (R (R (R (R (R (R Z6444 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1138,Z1138⟩,Z1621,(R u103 Z2823 103)⟩,⟨⟨Z519,Z3829,Z519,Z519⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1242,Z1242⟩,(R u37 Z1934 37),Z3099⟩,⟨⟨Z760,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z760,Z760⟩,Z1420,Z2240,Z3292⟩,⟨⟨Z899,(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z899,Z899⟩,Z1531,(R u49 Z2523 49),Z3439⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u39 39),Z3665,(R (R (R Z322 u3 3) u5 5) u39 39),(R (R (R Z322 u3 3) u5 5) u39 39)⟩,⟨Z1166,(R (R (R (R (R (R (R (R (R (R (R (R Z6466 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1166,Z1166⟩,Z1659,Z2886⟩,⟨⟨Z589,Z3866,Z589,Z589⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2047,Z3205⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1440,(R Z2274 u107 107),Z3308⟩,⟨⟨(R u115 Z971 115),(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z971 115),(R u115 Z971 115)⟩,Z1556,(R u115 (R Z2626 u99 99) 115),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u115 (R u67 Z982 67) 115),(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z982 67) 115),(R u115 (R u67 Z982 67) 115)⟩,Z1561,Z2642⟩,⟨⟨(R u103 (R u67 Z333 67) 103),Z3674,(R u103 (R u67 Z333 67) 103),(R u103 (R u67 Z333 67) 103)⟩,⟨Z1182,(R (R (R (R (R (R (R (R (R (R (R Z6476 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1182,Z1182⟩,Z1667,Z2891⟩,⟨⟨Z601,Z3876,Z601,Z601⟩,Z1323,(R Z2052 u39 39),Z3210⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1445,Z2349,Z3313⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3540,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1583,Z2671⟩,⟨⟨Z379,Z3759,Z379,Z379⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,(R (R (R (R Z1807 u3 3) u33 33) u39 39) u51 51),Z3005⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R Z4134 u66 66) u114 114),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1360,(R u106 (R u105 Z2146 105) 106),Z3262⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1461,Z2418,Z3338⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3579,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1118,(R (R (R (R (R (R (R (R (R (R (R (R Z6429 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1118,Z1118⟩,Z1608,(R (R (R Z2781 u102 102) u114 114) u117 117)⟩,⟨⟨Z473,Z3793,Z473,Z473⟩,⟨Z1231,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1231,Z1231⟩,(R Z1888 u99 99),Z3075⟩,⟨⟨Z724,Z5603,Z724,Z724⟩,Z1408,(R u41 Z2184 41),Z3278⟩,⟨⟨Z829,(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z829,Z829⟩,Z1508,Z2477,Z3399⟩⟩,⟨⟨⟨Z265,Z3645,Z265,Z265⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1637,Z2855⟩,⟨⟨(R u67 Z546 67),Z3849,(R u67 Z546 67),(R u67 Z546 67)⟩,Z1247,(R u103 (R u101 Z2017 101) 103),Z3104⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (R Z6265 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1425,(R Z2245 u42 42),Z3297⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1536,(R u49 Z2528 49),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3514,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1007,(R (R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1007,Z1007⟩,Z1565,Z2646⟩,⟨⟨(R u67 Z343 67),Z3697,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1197,Z1197⟩,Z1671,Z2959⟩,⟨⟨Z612,Z3886,Z612,Z612⟩,Z1331,(R u103 Z2063 103),Z3235⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1449,(R u106 Z2368 106),Z3323⟩⟩,⟨⟨⟨Z154,Z3557,Z154,Z154⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R (R Z6413 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1040,Z1040⟩,Z1590,Z2734⟩,⟨⟨Z390,Z3763,Z390,Z390⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1213,Z1213⟩,Z1859,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z685,(R (R (R Z4180 u66 66) u102 102) u114 114),Z685,Z685⟩,Z1383,(R u106 (R u105 Z2150 105) 106),Z3266⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1472,Z2438,Z3375⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3591,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1129,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1129,Z1129⟩,Z1612,Z2796⟩,⟨⟨Z497,Z3821,Z497,Z497⟩,⟨Z1235,(R (R (R (R (R (R (R (R (R (R (R (R Z6542 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1235,Z1235⟩,(R u37 Z1927 37),Z3079⟩,⟨⟨Z748,(R (R Z6063 u107 107) u114 114),Z748,Z748⟩,Z1413,Z2223,Z3282⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1519,Z2483,Z3418⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3653,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1155,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1155,Z1155⟩,Z1646,Z2862⟩,⟨⟨Z566,Z3859,Z566,Z566⟩,Z1254,Z2030,(R (R (R Z3130 u45 45) u53 53) u57 57)⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6273 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z779,Z779⟩,Z1429,(R u106 Z2263 106),Z3301⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1543,Z2548,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1012,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1012,Z1012⟩,Z1575,(R Z2650 u51 51)⟩,⟨⟨Z353,Z3706,Z353,Z353⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,Z1675,(R (R Z2970 u42 42) u57 57)⟩,⟨⟨Z616,(R (R Z3994 u66 66) u114 114),Z616,Z616⟩,Z1342,Z2073,Z3240⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1453,Z2382,Z3330⟩⟩,⟨⟨⟨Z158,Z3566,Z158,Z158⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,Z1600,Z2748⟩,⟨⟨Z401,Z3769,Z401,Z401⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1217,Z1217⟩,Z1863,(R u115 Z3043 115)⟩,⟨⟨Z695,(R (R Z4218 u66 66) u114 114),Z695,Z695⟩,Z1389,(R u106 Z2169 106),Z3270⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1487,Z2458,Z3385⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3615,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1134,(R (R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1134,Z1134⟩,Z1616,(R u115 (R u103 Z2819 103) 115)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3826,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1239,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1239,Z1239⟩,(R u37 Z1931 37),Z3088⟩,⟨⟨Z754,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z754,Z754⟩,Z1417,Z2231,Z3286⟩,⟨⟨Z896,(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z896,Z896⟩,Z1523,Z2487,Z3434⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z3660,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨Z1160,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1160,Z1160⟩,Z1650,Z2866⟩,⟨⟨Z586,Z3863,Z586,Z586⟩,(R (R Z1280 u9 9) u57 57),Z2044,Z3158⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1433,Z2267,Z3305⟩,⟨⟨(R u67 Z968 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6378 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u67 Z968 67),(R u67 Z968 67)⟩,Z1550,(R u115 (R u113 Z2612 113) 115),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3534,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1031,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1031,Z1031⟩,Z1579,(R u115 Z2661 115)⟩,⟨⟨Z375,Z3742,Z375,Z375⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1205,Z1205⟩,Z1744,(R u106 Z2988 106)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u45 45),(R (R Z4072 u66 66) u114 114),(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R Z640 u5 5) u9 9) u45 45)⟩,Z1356,(R Z2082 u102 102),Z3249⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1457,Z2401,Z3334⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3572,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1604,Z2753⟩,⟨⟨Z405,Z3778,Z405,Z405⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R (R Z6532 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1221,Z1221⟩,(R Z1884 u99 99),Z3065⟩,⟨⟨Z720,(R (R Z4688 u107 107) u114 114),Z720,Z720⟩,Z1398,(R u41 Z2174 41),Z3274⟩,⟨⟨Z825,(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z825,Z825⟩,Z1503,Z2465,Z3393⟩⟩,⟨⟨⟨Z260,Z3619,Z260,Z260⟩,⟨Z1139,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1139,Z1139⟩,Z1624,(R u115 (R u103 Z2830 103) 115)⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1243,Z1243⟩,Z1950,Z3100⟩,⟨⟨Z766,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z766,Z766⟩,Z1421,Z2241,Z3293⟩,⟨⟨Z900,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z900,Z900⟩,Z1532,(R u49 Z2524 49),Z3441⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u39 39),Z3666,(R (R (R Z323 u3 3) u5 5) u39 39),(R (R (R Z323 u3 3) u5 5) u39 39)⟩,⟨Z1167,(R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1167,Z1167⟩,Z1661,Z2887⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2048,Z3206⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1441,Z2329,Z3309⟩,⟨⟨(R u115 (R u67 Z972 67) 115),(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 (R u67 Z972 67) 115),(R u115 (R u67 Z972 67) 115)⟩,Z1557,Z2628,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3509,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1562,Z2643⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,⟨Z1183,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1183,Z1183⟩,Z1668,Z2892⟩,⟨⟨Z602,Z3877,Z602,Z602⟩,Z1326,(R Z2054 u39 39),Z3211⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1446,(R (R Z2352 u42 42) u45 45),Z3314⟩⟩,⟨⟨⟨Z141,Z3542,Z141,Z141⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1584,Z2672⟩,⟨⟨Z383,Z3760,Z383,Z383⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1210,Z1210⟩,(R (R (R (R Z1810 u3 3) u33 33) u39 39) u51 51),Z3006⟩,⟨⟨Z671,(R (R Z4147 u66 66) u114 114),Z671,Z671⟩,Z1371,(R u106 (R u105 Z2147 105) 106),Z3263⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1462,(R u103 Z2428 103),Z3339⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3581,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1609,(R (R (R Z2783 u102 102) u114 114) u117 117)⟩,⟨⟨Z476,Z3810,Z476,Z476⟩,⟨Z1232,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1232,Z1232⟩,(R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u39 39) u45 45) u53 53),Z3076⟩,⟨⟨Z745,(R Z5814 u102 102),Z745,Z745⟩,Z1410,(R u41 Z2185 41),Z3279⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1510,Z2478,Z3412⟩⟩,⟨⟨⟨Z266,Z3647,Z266,Z266⟩,⟨Z1145,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1145,Z1145⟩,Z1638,Z2856⟩,⟨⟨(R u67 Z555 67),Z3850,(R u67 Z555 67),(R u67 Z555 67)⟩,Z1248,(R u103 (R u101 Z2018 101) 103),Z3105⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1426,(R u106 Z2260 106),Z3298⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1537,(R u49 Z2529 49),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3515,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R (R (R (R (R (R (R (R (R (R (R (R Z6394 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1009,Z1009⟩,Z1572,Z2647⟩,⟨⟨(R u103 (R u67 Z344 67) 103),Z3699,(R u103 (R u67 Z344 67) 103),(R u103 (R u67 Z344 67) 103)⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R (R Z6483 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1198,Z1198⟩,Z1672,Z2961⟩,⟨⟨Z613,Z3889,Z613,Z613⟩,Z1333,(R u103 Z2064 103),Z3236⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1450,Z2371,Z3325⟩⟩,⟨⟨⟨Z155,Z3559,Z155,Z155⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1591,Z2745⟩,⟨⟨Z396,Z3764,Z396,Z396⟩,⟨Z1214,(R (R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1214,Z1214⟩,Z1860,(R u115 Z3030 115)⟩,⟨⟨Z688,(R (R (R Z4204 u66 66) u107 107) u114 114),Z688,Z688⟩,Z1384,(R u106 (R u105 Z2151 105) 106),Z3267⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1473,Z2451,Z3380⟩⟩,⟨⟨⟨Z184,Z3604,Z184,Z184⟩,⟨Z1131,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1131,Z1131⟩,Z1613,(R (R (R Z2810 u39 39) u51 51) u53 53)⟩,⟨⟨(R u106 Z498 106),Z3823,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1236,(R (R (R (R (R (R (R (R (R (R (R (R Z6543 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1236,Z1236⟩,(R u37 Z1928 37),Z3082⟩,⟨⟨Z749,(R (R Z6199 u107 107) u114 114),Z749,Z749⟩,Z1414,Z2228,Z3283⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1520,Z2484,Z3420⟩⟩,⟨⟨⟨Z287,Z3654,Z287,Z287⟩,⟨Z1156,(R (R (R (R (R (R (R (R (R (R (R (R Z6458 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1156,Z1156⟩,Z1647,Z2863⟩,⟨⟨Z568,Z3860,Z568,Z568⟩,Z1255,Z2041,Z3135⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z780,Z780⟩,Z1430,(R u106 Z2264 106),Z3302⟩,⟨⟨Z941,(R (R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z941,Z941⟩,Z1546,(R u115 (R u113 Z2602 113) 115),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1013,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1013,Z1013⟩,Z1576,(R Z2652 u51 51)⟩,⟨⟨Z359,Z3716,Z359,Z359⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,Z1677,(R (R Z2971 u42 42) u57 57)⟩,⟨⟨Z617,(R (R Z4015 u66 66) u114 114),Z617,Z617⟩,Z1353,Z2074,Z3243⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1454,Z2388,Z3331⟩⟩,⟨⟨⟨Z159,Z3568,Z159,Z159⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1601,Z2749⟩,⟨⟨Z402,Z3771,Z402,Z402⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6528 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u114 114) u117 117) u121 121),Z1218,Z1218⟩,Z1879,(R (R Z3048 u107 107) u121 121)⟩,⟨⟨Z697,(R (R Z4219 u66 66) u114 114),Z697,Z697⟩,Z1392,(R u41 Z2171 41),Z3271⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (R Z6339 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z822,Z822⟩,Z1488,Z2459,Z3388⟩⟩,⟨⟨⟨Z247,Z3616,Z247,Z247⟩,⟨Z1136,(R (R (R (R (R (R (R (R (R (R (R (R Z6442 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1136,Z1136⟩,Z1617,(R u115 Z2820 115)⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,⟨Z1240,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1240,Z1240⟩,(R u37 Z1932 37),Z3091⟩,⟨⟨Z756,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z756,Z756⟩,Z1418,Z2232,Z3288⟩,⟨⟨Z897,(R (R (R (R (R (R (R (R (R (R (R (R Z6359 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z897,Z897⟩,Z1526,(R u49 Z2494 49),Z3436⟩⟩,⟨⟨⟨Z300,Z3661,Z300,Z300⟩,⟨Z1163,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1163,Z1163⟩,Z1651,Z2884⟩,⟨⟨Z587,Z3864,Z587,Z587⟩,Z1281,Z2045,Z3170⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1434,Z2268,Z3306⟩,⟨⟨(R u115 Z969 115),(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u115 Z969 115),(R u115 Z969 115)⟩,Z1551,(R u115 (R u113 Z2614 113) 115),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3536,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1032,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1032,Z1032⟩,Z1580,(R u115 Z2662 115)⟩,⟨⟨Z376,Z3750,Z376,Z376⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R Z6494 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1206,Z1206⟩,Z1747,(R u106 Z2991 106)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R Z4089 u66 66) u114 114),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1357,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u42 42) u45 45) u57 57),Z3256⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1458,(R (R Z2406 u39 39) u45 45),Z3335⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3575,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u102 102) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1605,Z2754⟩,⟨⟨Z459,Z3780,Z459,Z459⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R (R Z6533 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z1228,Z1228⟩,(R Z1885 u99 99),Z3070⟩,⟨⟨Z721,(R (R Z4898 u107 107) u114 114),Z721,Z721⟩,Z1399,(R u41 Z2181 41),Z3275⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1504,Z2468,Z3394⟩⟩,⟨⟨⟨Z261,Z3620,Z261,Z261⟩,⟨Z1140,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1140,Z1140⟩,Z1625,(R u115 Z2831 115)⟩,⟨⟨Z531,Z3831,Z531,Z531⟩,Z1244,(R u103 (R u101 Z2005 101) 103),Z3101⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1422,Z2242,Z3294⟩,⟨⟨Z901,(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z901,Z901⟩,Z1533,(R u49 Z2525 49),Z3443⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u39 39),Z3668,(R (R (R Z326 u3 3) u5 5) u39 39),(R (R (R Z326 u3 3) u5 5) u39 39)⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R (R Z6471 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z1169,Z1169⟩,Z1662,Z2888⟩,⟨⟨Z591,Z3869,Z591,Z591⟩,Z1307,Z2049,Z3207⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1442,Z2343,Z3310⟩,⟨⟨(R u67 Z979 67),(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z979 67),(R u67 Z979 67)⟩,Z1558,Z2639,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p58380 ok58380)
