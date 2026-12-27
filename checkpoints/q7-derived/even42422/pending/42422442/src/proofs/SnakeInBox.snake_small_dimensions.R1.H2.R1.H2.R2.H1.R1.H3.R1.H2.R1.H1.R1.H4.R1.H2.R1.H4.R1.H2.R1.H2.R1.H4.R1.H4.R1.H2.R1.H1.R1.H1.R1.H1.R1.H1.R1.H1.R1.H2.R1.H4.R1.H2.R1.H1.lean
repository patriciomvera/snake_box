import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s43050 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3195235) (lf 1155209) (lf 1155209)) (lf 32438747504683) (lf 106115691421881) (lf 66528306045013)) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 62127843385361) (lf 141304224653533)) (node (node (lf 7969822190145161560200) (lf 139649252048936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023605) (lf 15034196124) (lf 141303419248833)) (node (node (lf 88521357631641) (lf 16107044948) (lf 88521357631641) (lf 88521357631641)) (lf 95507501207548606221221916) (lf 16712081641) (lf 3440943))) (node (node (node (lf 319503) (lf 3375473) (lf 319503) (lf 319503)) (lf 61026184060967) (lf 9445602264933595480224) (lf 17114800375)) (node (node (lf 7674638256168252850312) (lf 131951596797976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12483739827) (lf 5973385237) (lf 69827243663455)) (node (node (lf 121506572230805) (lf 109962840309806) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297257) (lf 1843297) (lf 3178765)) (node (node (lf 106113677861009) (lf 138555109113976) (lf 106113677861009) (lf 106113677861009)) (lf 139100905906333) (lf 7584194605) (lf 3309885))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688749) (lf 99135754527527676485861384) (lf 113643749955258445950943288)) (node (node (lf 3691192343) (lf 131951865233436) (lf 3691192343) (lf 3691192343)) (lf 9002839869819446395028) (lf 53332287332425) (lf 70927023743073)) (node (node (lf 88521357615255) (lf 136351522422836) (lf 88521357615255) (lf 88521357615255)) (lf 33539064487979) (lf 9445746396616225063072) (lf 3408153)) (node (lf 12148088997) (lf 69823216672799) (lf 17114734831) (lf 3457353))) (node (node (node (lf 10537279629) (lf 1144009971320127534) (lf 10537279629) (lf 10537279629)) (lf 62126769446929) (lf 12249124504285802430476) (lf 207816154374202)) (node (node (lf 84628054252200188107210772) (lf 136350046027806) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9076626847213796245654) (lf 16711885001) (lf 141304359002305)) (node (node (lf 18144022437905) (lf 109964048269376) (lf 18144022437905) (lf 18144022437905)) (lf 35738222026805) (lf 1958055) (lf 3227941)) (node (lf 89462576903014139050622984) (lf 140200551866527) (lf 111225898279994892218925104) (lf 3490133)))) (node (node (node (node (lf 1220749) (lf 3342691) (lf 1220749) (lf 1220749)) (lf 12483674283) (lf 106115691323553) (lf 68727329300533)) (node (node (lf 82209907429028706310520840) (lf 86871619387416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132503030800529) (lf 14027399313) (lf 9445872513900345131228)) (node (node (lf 102815008792731) (lf 105564659515436) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 192422991364191) (lf 9482770504547611443392)) (node (node (lf 88521357598865) (lf 15033204832) (lf 88521357598865) (lf 88521357598865)) (lf 139101174472891) (lf 16712016041) (lf 3277107))) (node (node (node (lf 581671) (lf 3482023) (lf 581671) (lf 581671)) (lf 91277957943850287122169870) (lf 5704851525) (lf 16712130743)) (node (node (lf 46731190542357) (lf 86871887822876) (lf 46731190542357) (lf 46731190542357)) (lf 31339638464533) (lf 7852433477) (lf 115457138711704186634616894)) (node (node (lf 8117288054694580748428) (lf 131953073193006) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184565) (lf 106390194929471084095537184) (lf 3162383)) (node (lf 8265006124671624773784) (lf 69823350956087) (lf 13429788193594314358828) (lf 3440961))) (node (node (node (lf 11342651529) (lf 3195259) (lf 11342651529) (lf 11342651529)) (lf 35737416622097) (lf 1044953874296242312) (lf 113643749955257345633878072)) (node (node (lf 12282175639) (lf 92369580261406) (lf 12282175639) (lf 12282175639)) (lf 93694038668630720082395158) (lf 48933972287513) (lf 70926889590881)) (node (node (lf 105014166282383) (lf 109963377180726) (lf 105014166282383) (lf 105014166282383)) (lf 138001528627387) (lf 7047258181) (lf 3522841)) (node (lf 30239724216359) (lf 106115691405471) (lf 17114718383) (lf 3440973))) (node (node (node (lf 94568470151309) (lf 92368640737296) (lf 94568470151309) (lf 94568470151309)) (lf 97318524526737) (lf 1826959) (lf 2072701)) (node (node (lf 101715094462613) (lf 95668786282536) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 136904298930329) (lf 141304358904033)) (node (node (lf 53328528793617) (lf 131954281152576) (lf 53328528793617) (lf 53328528793617)) (lf 68723570860085) (lf 66528037642341) (lf 3408169)) (node (lf 89464347826477860678582280) (lf 140200551768223) (lf 132506789224625) (lf 3211615)))) (node (node (node (node (lf 1613973) (lf 3506533) (lf 1613973) (lf 1613973)) (lf 90673421238059478307602444) (lf 141300197728417) (lf 139104933028021)) (node (node (lf 88520417992845) (lf 98966247473176) (lf 88520417992845) (lf 88520417992845)) (lf 8855234388183685070992) (lf 123709085524113) (lf 9445872510601273245884)) (node (node (lf 15944730714125) (lf 11543543852) (lf 15944730714125) (lf 15944730714125)) (lf 106115288719541) (lf 15101321375) (lf 3482023)) (node (node (lf 123705863954577) (lf 139653010145376) (lf 123705863954577) (lf 123705863954577)) (lf 106115557138589) (lf 132506789159081) (lf 3473717))) (node (node (node (lf 2751602697) (lf 3211639) (lf 2751602697) (lf 2751602697)) (lf 8781505959783715651750) (lf 1638597) (lf 17114783927)) (node (node (lf 1243039680132513813) (lf 98966515908636) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 134702591025331) (lf 1827033) (lf 9408965512754617893054)) (node (node (lf 8117414157133615890572) (lf 100067638165556) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288604825) (lf 123709890961617) (lf 3457297)) (node (lf 29140078370853) (lf 34638576148527) (lf 16913375404) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (lf 26941055115281) (lf 893009) (lf 9445854497302812360920)) (node (node (lf 18143619768341) (lf 100066161770526) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407757334) (lf 66526963769369) (lf 70926889394241)) (node (node (lf 8191210140627843104910) (lf 131953610063926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 105015911276699) (lf 7315693605) (lf 3440925)) (node (lf 11745435815) (lf 140200686117047) (lf 70926084202577) (lf 3162451))) (node (node (node (lf 25840603766799) (lf 100065222246416) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 6510223433) (lf 139105067245805)) (node (node (lf 119309428007061) (lf 105564391079976) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558569) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 53328528777241) (lf 13422461000) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 66527500738601) (lf 3522857)) (node (lf 101716705222821) (lf 70922862534705) (lf 8892402629997261095088) (lf 3375457)))) (node (node (node (node (lf 188425) (lf 3211631) (lf 188425) (lf 188425)) (lf 8707709976289488486540) (lf 141300197630113) (lf 2023543)) (node (node (lf 6493974569610265067656) (lf 109961363914776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32439284441139) (lf 2768980) (lf 70927023792191)) (node (node (lf 51129505521677) (lf 139649520484396) (lf 51129505521677) (lf 51129505521677)) (lf 106115288719529) (lf 2089183) (lf 3424519)) (node (node (lf 123705863938201) (lf 17046683748) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 68727060930661) (lf 3473719))) (node (node (node (lf 4899282953) (lf 3375481) (lf 4899282953) (lf 4899282953)) (lf 1450033) (lf 99135164195684672269221896) (lf 70926621122617)) (node (node (lf 12147990677) (lf 109961632350236) (lf 12147990677) (lf 12147990677)) (lf 134702859460757) (lf 1826967) (lf 70927023841377)) (node (node (lf 86441664369572614550798358) (lf 12080283700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9150449853405433594024) (lf 8302034753247350751392) (lf 3277077)) (node (lf 1315079681447624741) (lf 69823216705583) (lf 201219084509230) (lf 3293511))) (node (node (node (lf 1946296333) (lf 3359103) (lf 1946296333) (lf 1946296333)) (lf 62125695672337) (lf 565261) (lf 9445854497302006923448)) (node (node (lf 31337759285257) (lf 10603888670) (lf 31337759285257) (lf 31337759285257)) (lf 105015642841239) (lf 12691900403601361141784) (lf 70926084087873)) (node (node (lf 18144022470681) (lf 12482936890) (lf 18144022470681) (lf 18144022470681)) (lf 102816351084699) (lf 1958121) (lf 3440927)) (node (lf 1384489) (lf 105015911309487) (lf 111225898279995991999184944) (lf 3342675))) (node (node (node (lf 10671497359) (lf 9664364560) (lf 10671497359) (lf 10671497359)) (lf 106114751766697) (lf 6510223377) (lf 139105067049149)) (node (node (lf 7969714099905612644488) (lf 11275108392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136297) (lf 8389369941) (lf 141304224555201)) (node (node (lf 35736342700049) (lf 136352864600136) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311901) (lf 62129453998121) (lf 3440941)) (node (lf 8560118005452542083208) (lf 96718788228421268288241696) (lf 2007157) (lf 3490145))))) (node (node (node (node (node (lf 1220745) (lf 3228003) (lf 1220745) (lf 1220745)) (lf 163831125213227) (lf 106115691421857) (lf 66528306044981)) (node (node (lf 26940249612301) (lf 138548129792016) (lf 26940249612301) (lf 26940249612301)) (lf 132503030833297) (lf 62128917192721) (lf 139104664527069)) (node (node (lf 1269787) (lf 95669054717996) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 16913244316) (lf 9482770506747171700928)) (node (node (lf 88521357631633) (lf 16643981396) (lf 88521357631633) (lf 88521357631633)) (lf 106115557187765) (lf 16175145161) (lf 3457327))) (node (node (node (lf 581647) (lf 3408241) (lf 581647) (lf 581647)) (lf 61026184060943) (lf 9445602264933327044768) (lf 17114800375)) (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 6241820741) (lf 69826975227999)) (node (node (lf 121506572230797) (lf 11677630510) (lf 121506572230797) (lf 121506572230797)) (lf 136901614297241) (lf 70925010329689) (lf 3244301)) (node (node (lf 123705863905425) (lf 139654620758136) (lf 123705863905425) (lf 123705863905425)) (lf 1564735) (lf 8389501029) (lf 3350935))) (node (node (node (lf 10268844169) (lf 3506553) (lf 10268844169) (lf 10268844169)) (lf 35737416622121) (lf 1044953874766045380) (lf 113643749955258445950812216)) (node (node (lf 3691241495) (lf 136349911810076) (lf 3691241495) (lf 3691241495)) (lf 9002857884217955877012) (lf 66526963769429) (lf 70927023743041)) (node (node (lf 105014166282395) (lf 138550545711156) (lf 105014166282395) (lf 105014166282395)) (lf 32439015923739) (lf 2900068) (lf 3424537)) (node (lf 12148121765) (lf 69823216607263) (lf 140203907735727) (lf 3490121))) (node (node (node (lf 11611021453) (lf 83572547584016) (lf 11611021453) (lf 11611021453)) (lf 91882494649641645491191824) (lf 1827025) (lf 140204713140411)) (node (node (lf 84628054252196339615170568) (lf 138549069316126) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9076653869361651826838) (lf 14564270233) (lf 141304358969585)) (node (node (lf 35736342749209) (lf 12885590080) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 2023591) (lf 3260709)) (node (lf 89464347826477860678582308) (lf 105015642808479) (lf 132507192107185) (lf 3539285)))) (node (node (node (node (lf 1351821) (lf 3391845) (lf 1351821) (lf 1351821)) (lf 1417261) (lf 141300197744801) (lf 68727329169461)) (node (node (lf 82209907429036952849072140) (lf 92369177608216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607889) (lf 16175079633) (lf 9445872513900345131196)) (node (node (lf 12483526811) (lf 109962706092076) (lf 12483526811) (lf 12483526811)) (lf 66524816023593) (lf 192422991355934) (lf 9482761497348356702400)) (node (node (lf 106113677910169) (lf 131956428636256) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 15638012073) (lf 3326259))) (node (node (node (lf 9666409167489918418952) (lf 3506545) (lf 9666409167489918418952) (lf 9666409167489918418952)) (lf 91277957943850287122137102) (lf 6778593349) (lf 16712130743)) (node (node (lf 46732801155093) (lf 92369446043676) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 5704818709) (lf 9445881521099734106334)) (node (node (lf 8117414157133615939732) (lf 136351119769646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 106390194929471084095471648) (lf 3375377)) (node (lf 8265006124671624773776) (lf 35738356146207) (lf 139104396091565) (lf 3473729))) (node (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (lf 62126769446959) (lf 1044953874766045320) (lf 141303956185273)) (node (node (lf 12282224791) (lf 94568603549726) (lf 12282224791) (lf 12282224791)) (lf 93696104730989123407855654) (lf 66526426865689) (lf 70926889590849)) (node (node (lf 87421577519247) (lf 12214501430) (lf 87421577519247) (lf 87421577519247)) (lf 103916399648939) (lf 7047258149) (lf 3293467)) (node (lf 3154452519) (lf 140200686117051) (lf 1958063) (lf 3457357))) (node (node (node (lf 1171471) (lf 94567664025616) (lf 1171471) (lf 1171471)) (lf 132503030849709) (lf 1958031) (lf 114852675792889672658419804)) (node (node (lf 101715631349911) (lf 98967321215016) (lf 101715631349911) (lf 101715631349911)) (lf 31339772813353) (lf 1117015867454455960) (lf 141304358904001)) (node (node (lf 53330676293663) (lf 136352327729216) (lf 53330676293663) (lf 53330676293663)) (lf 33539064438813) (lf 62129454227529) (lf 3424553)) (node (lf 89464347826477860678565896) (lf 7084410014100092207262) (lf 141303419117745) (lf 3244383)))) (node (node (node (node (lf 1613989) (lf 3539301) (lf 1613989) (lf 1613989)) (lf 6936768500368374268044) (lf 106115288670369) (lf 16913465589)) (node (node (lf 97316511015049) (lf 100065759117336) (lf 97316511015049) (lf 97316511015049)) (lf 8855301943827497320592) (lf 132505178546321) (lf 2089087)) (node (node (lf 18143888187405) (lf 131952938975276) (lf 18143888187405) (lf 18143888187405)) (lf 101717107974313) (lf 17114603743) (lf 3514795)) (node (node (lf 123708011454623) (lf 16107044964) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 136904835670185) (lf 3522869))) (node (node (node (lf 4899086345) (lf 3228023) (lf 4899086345) (lf 4899086345)) (lf 8781442908838841073806) (lf 21878079559) (lf 2023607)) (node (node (lf 10537345173) (lf 100066027552796) (lf 10537345173) (lf 10537345173)) (lf 134702859460787) (lf 2023641) (lf 2105473)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 141302345441441) (lf 3490065)) (node (lf 55528357437477) (lf 34638576148511) (lf 1957999) (lf 3162439))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 900812294652559497) (lf 900812294652559497)) (lf 62125695672361) (lf 663565) (lf 9445854497302812360888)) (node (node (lf 48932092846103) (lf 102265185058846) (lf 48932092846103) (lf 48932092846103)) (lf 101717107957911) (lf 66526426767385) (lf 70926621089889)) (node (node (lf 8191210140627843072142) (lf 136351656640566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 138001528610995) (lf 7852564517) (lf 3473693)) (node (lf 12282306727) (lf 106115691307167) (lf 70926084186161) (lf 3195219))) (node (node (node (lf 3154370575) (lf 102264245534736) (lf 3154370575) (lf 3154370575)) (lf 106114751783057) (lf 7583965257) (lf 139105067245789)) (node (node (lf 119307817394313) (lf 109962437656616) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558553) (lf 53332555767837) (lf 141304224751809)) (node (node (lf 35736342732817) (lf 123158724870216) (lf 35736342732817) (lf 35736342732817)) (lf 35738221977629) (lf 57731139051561) (lf 3195179)) (node (lf 6789194545579406164104) (lf 70922862534689) (lf 9445818464107209818288) (lf 3408225)))) (node (node (node (node (lf 319497) (lf 3244399) (lf 319497) (lf 319497)) (lf 8707709974640019669132) (lf 7121298999747529801888) (lf 69827109511223)) (node (node (lf 7674566190327676371080) (lf 10201235480) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 168229171789875) (lf 6241853525) (lf 70927023726687)) (node (node (lf 85837127537679366701088780) (lf 98967723868206) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106115288719513) (lf 1826975) (lf 3457287)) (node (node (lf 106113677893777) (lf 136355548954736) (lf 106113677893777) (lf 106113677893777)) (lf 103915996946589) (lf 7584194661) (lf 3506487))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (lf 26941189365801) (lf 99135754491495030974873608) (lf 70926620893241)) (node (node (lf 98966516727957) (lf 10469670940) (lf 98966516727957) (lf 98966516727957)) (lf 6936804533563976614036) (lf 2023575) (lf 70927023808625)) (node (node (lf 86441664369572614550798350) (lf 123157382692916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 9150449853405433594008) (lf 9445746397716005191840) (lf 3293461)) (node (lf 1315106070263595045) (lf 69823216705567) (lf 17114734831) (lf 3375433))) (node (node (node (lf 3020038157) (lf 3383707) (lf 3020038157) (lf 3020038157)) (lf 35737416572945) (lf 893021) (lf 9445854496202495295672)) (node (node (lf 48932092911641) (lf 123155906297886) (lf 48932092911641) (lf 48932092911641)) (lf 100617327796375) (lf 15101272265) (lf 141304359002361)) (node (node (lf 18144022470673) (lf 123157785346106) (lf 18144022470673) (lf 18144022470673)) (lf 138001260109995) (lf 2023657) (lf 3473695)) (node (lf 26940786663461) (lf 105015911309471) (lf 111225344864161882050265136) (lf 3391829))) (node (node (node (lf 11745239183) (lf 123154966773776) (lf 11745239183) (lf 11745239183)) (lf 97318390276241) (lf 7583965201) (lf 141304224719085)) (node (node (lf 7969822190145161576596) (lf 131952670539816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136281) (lf 6241820701) (lf 141303956250849)) (node (node (lf 53328528744465) (lf 138551887888456) (lf 53328528744465) (lf 53328528744465)) (lf 33538661785629) (lf 66527500509225) (lf 3522861)) (node (lf 8560118009301034123400) (lf 96718788228421268288176160) (lf 68727597867109) (lf 3514795))))) (node (node (node (node (node (lf 1351817) (lf 3260771) (lf 1351817) (lf 1351817)) (lf 102816082665643) (lf 106115691389105) (lf 66528305913909)) (node (node (lf 82208726765350394861289480) (lf 139647641436176) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 106114751733905) (lf 15101206729) (lf 139104664527037)) (node (node (lf 32437673631771) (lf 98967589650476) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 1826911) (lf 9482770506747171569856)) (node (node (lf 106113677910173) (lf 16912449620) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 16175145129) (lf 3506479))) (node (node (node (lf 319511) (lf 3441009) (lf 319511) (lf 319511)) (lf 91276186993368266130636814) (lf 9445602263833815416992) (lf 140204444672183)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 7852499029) (lf 69826975227967)) (node (node (lf 121508719730843) (lf 123156980039726) (lf 121508719730843) (lf 121508719730843)) (lf 106115288703145) (lf 106390194929471084095537232) (lf 3260685)) (node (node (lf 123708011454617) (lf 139654889193596) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211759) (lf 68726792429613) (lf 3375425))) (node (node (node (lf 11342585993) (lf 3539321) (lf 11342585993) (lf 11342585993)) (lf 26941189333009) (lf 972891882211803272) (lf 113643491687329514818043960)) (node (node (lf 100615985504407) (lf 138548935098396) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424645268) (lf 53332287332377) (lf 70927023611969)) (node (node (lf 88521357582479) (lf 139650057355316) (lf 88521357582479) (lf 88521357582479)) (lf 67623924949019) (lf 7315726437) (lf 3473689)) (node (lf 98967590600869) (lf 106115691405495) (lf 16175194287) (lf 3539273))) (node (node (node (lf 95118293082253) (lf 85771570872336) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526761) (lf 1958097) (lf 16913490106)) (node (node (lf 84628054252200188107210760) (lf 139648580960286) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9076653868811560468630) (lf 16711884953) (lf 141304358969569)) (node (node (lf 53328528793625) (lf 123158187999296) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 135255904026790) (lf 3326245)) (node (lf 89464347790445215167578120) (lf 140200551833775) (lf 132507057856721) (lf 3178841)))) (node (node (node (node (lf 1613965) (lf 3424613) (lf 1613965) (lf 1613965)) (lf 26941055082509) (lf 141300197728441) (lf 64328208916533)) (node (node (lf 82209907429036952849072136) (lf 94568200896536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7084346957107568115856) (lf 15101206673) (lf 9445872513900345000124)) (node (node (lf 12483543195) (lf 11543412780) (lf 12483543195) (lf 12483543195)) (lf 66524816023577) (lf 1843423) (lf 3416479)) (node (node (lf 123705863954585) (lf 136354475212896) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 136905372803273) (lf 3391797))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (lf 97318524477583) (lf 55531042054213) (lf 2089207)) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (lf 93091568007182266614972436) (lf 7852433429) (lf 9445881521099197104318)) (node (node (lf 8117414157133615939724) (lf 138550143057966) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614280873) (lf 106390194929471083827036192) (lf 3408145)) (node (lf 8265006124671624741008) (lf 69823350956079) (lf 16913400045) (lf 3506497))) (node (node (node (lf 13490266249) (lf 3244411) (lf 13490266249) (lf 13490266249)) (lf 62125695688721) (lf 663621) (lf 141303956054201)) (node (node (lf 100066162573463) (lf 95668115193886) (lf 100066162573463) (lf 100066162573463)) (lf 93696104730989123407855638) (lf 66526963769417) (lf 70926889525345)) (node (node (lf 8191075032088930599054) (lf 123157516910646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 103916399648923) (lf 7852630117) (lf 3326235)) (node (lf 3691323431) (lf 106115691372719) (lf 17114718383) (lf 3490125))) (node (node (node (lf 2080514063) (lf 95667175669776) (lf 2080514063) (lf 2080514063)) (lf 106114751783081) (lf 130856783577230) (lf 114852675792886373586534460)) (node (node (lf 101715094462601) (lf 100066832859176) (lf 101715094462601) (lf 101715094462601)) (lf 31339772813337) (lf 1810525) (lf 141304358772929)) (node (node (lf 18143888220177) (lf 138551351017536) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860077) (lf 62129454227497) (lf 3457321)) (node (lf 97318121824421) (lf 1581121) (lf 9445818464107210014928) (lf 3293535)))) (node (node (node (node (lf 882795696851353736) (lf 3178857) (lf 882795696851353736) (lf 882795696851353736)) (lf 8707709976289488486564) (lf 141300197695665) (lf 16645005492)) (node (node (lf 97317584773263) (lf 102264782405656) (lf 97317584773263) (lf 97317584773263)) (lf 8855301943827497287824) (lf 132506252353681) (lf 70927023792239)) (node (node (lf 51129505521685) (lf 136350985551916) (lf 51129505521685) (lf 51129505521685)) (lf 101717107974297) (lf 15101321375) (lf 3547567)) (node (node (lf 88521223381137) (lf 16643981412) (lf 88521223381137) (lf 88521223381137)) (lf 106115557073053) (lf 1117024664621220008) (lf 3359031))) (node (node (node (lf 2751668233) (lf 3252619) (lf 2751668233) (lf 2751668233)) (lf 8781505959783715651726) (lf 1646665) (lf 2039929)) (node (node (lf 99516339658901) (lf 102265050841116) (lf 99516339658901) (lf 99516339658901)) (lf 134702322573461) (lf 1777815) (lf 70927023841401)) (node (node (lf 86440483642843358226989070) (lf 105565196386356) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 136902151184537) (lf 141302345375905) (lf 3522833)) (node (lf 55528894308389) (lf 69823216705591) (lf 69826572574767) (lf 3211591))) (node (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 761925) (lf 9445854497302812229816)) (node (node (lf 18143619751945) (lf 105563719991326) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091735) (lf 12691792317210304249880) (lf 70926621089857)) (node (node (lf 8191210140077751713934) (lf 138550679928886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015911211163) (lf 6778560549) (lf 3522845)) (node (lf 12282355879) (lf 140200686117039) (lf 70926083956785) (lf 3277139))) (node (node (node (lf 1215997190170869775) (lf 105562780467216) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 132504104607919) (lf 5436416017) (lf 139105067245757)) (node (node (lf 119309428072601) (lf 11274977320) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023607) (lf 8389402717) (lf 141304224686305)) (node (node (lf 53328528777233) (lf 13422592072) (lf 53328528777233) (lf 53328528777233)) (lf 35738221912093) (lf 66528037642313) (lf 3260715)) (node (lf 8560118009301034123428) (lf 96716463925156082222497824) (lf 9445818464106941382832) (lf 3440993)))) (node (node (node (node (lf 581641) (lf 3260783) (lf 581641) (lf 581641)) (lf 8707709976289488437388) (lf 9445602264933595545776) (lf 205617131094135)) (node (node (lf 7674638247921714299016) (lf 123155503644696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619602099) (lf 5973385285) (lf 70927023726655)) (node (node (lf 85837127663781805736280076) (lf 100067235512366) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136902151184567) (lf 17114587295) (lf 3490055)) (node (node (lf 123705863938193) (lf 138554572243056) (lf 123705863938193) (lf 123705863938193)) (lf 139100905971885) (lf 62129722662957) (lf 3522871))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622125) (lf 99135754527523827993837576) (lf 66527500640313)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 9002857885867424759972) (lf 135254830153878) (lf 70927023808609)) (node (node (lf 86441664369572614550765582) (lf 12080414772) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9150418326558640242840) (lf 9445746397716005126304) (lf 3326229)) (node (lf 99517413531813) (lf 34638307647519) (lf 1974511) (lf 3408201))) (node (node (node (lf 3020136461) (lf 7379481341585722294300) (lf 3020136461) (lf 3020136461)) (lf 62126769446953) (lf 761869) (lf 2056315)) (node (node (lf 84626873552489231146975240) (lf 10604019742) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9076653869361651925158) (lf 16711950553) (lf 141304359002353)) (node (node (lf 35736342749213) (lf 12483067962) (lf 35736342749213) (lf 35736342749213)) (lf 138001260109979) (lf 1908903) (lf 3490079)) (node (lf 31339370061861) (lf 140200551866551) (lf 111225898279995991998988336) (lf 3424597))) (node (node (node (lf 11745353871) (lf 9664495632) (lf 11745353871) (lf 11745353871)) (lf 132503030833321) (lf 62128917192777) (lf 141304224719069)) (node (node (lf 7969822186296669536392) (lf 136350717116456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 139103322218653) (lf 141303956250817)) (node (node (lf 53330676293657) (lf 139651399532616) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810925) (lf 13282160193960214593576) (lf 3359023)) (node (lf 8560118009301034107016) (lf 96718788228421268019740704) (lf 68727597867093) (lf 3539297))))) (node (node (node (node (node (lf 1613961) (lf 3309923) (lf 1613961) (lf 1613961)) (lf 12483657899) (lf 106115691389089) (lf 68727329300565)) (node (node (lf 82209907356971112272592904) (lf 85772107743256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 132504104607913) (lf 16174948553) (lf 139104127525053)) (node (node (lf 155035032059931) (lf 100067101294636) (lf 155035032059931) (lf 155035032059931)) (lf 66524279119897) (lf 69825498701855) (lf 9482770506746634698944)) (node (node (lf 123705863954589) (lf 17046683732) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 16712016073) (lf 3260721))) (node (node (node (lf 581655) (lf 3457393) (lf 581655) (lf 581655)) (lf 91277957880799342247591950) (lf 1613893) (lf 2040055)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 6241820693) (lf 69826438225983)) (node (node (lf 6936696433977169445004) (lf 11677761582) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288703129) (lf 106389051217826615441096736) (lf 3293453)) (node (lf 123708011454609) (lf 35738356211743) (lf 7315693613) (lf 3408193))) (node (node (node (lf 13490069641) (lf 3187075) (lf 13490069641) (lf 13490069641)) (lf 62125695688745) (lf 1044949476249731208) (lf 113643749955258445145505848)) (node (node (lf 10671562903) (lf 139648446742556) (lf 10671562903) (lf 10671562903)) (lf 1499191) (lf 66526426865737) (lf 70926889590897)) (node (node (lf 105014166282391) (lf 105565330604086) (lf 105014166282391) (lf 105014166282391)) (lf 94905178124558541550665770) (lf 7852597349) (lf 3490073)) (node (lf 1368103) (lf 106115691405487) (lf 2089199) (lf 3391821))) (node (node (node (lf 11611119757) (lf 86871082516496) (lf 11611119757) (lf 11611119757)) (lf 106114751783085) (lf 1712271) (lf 17047707834)) (node (node (lf 84628054252200188107194376) (lf 94569274638376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1515577) (lf 123709622395033) (lf 141304358969537)) (node (node (lf 35736342749201) (lf 12885721152) (lf 35736342749201) (lf 35736342749201)) (lf 33539064504365) (lf 1908841) (lf 3375401)) (node (lf 89464347826474012186542088) (lf 140200551833759) (lf 132507057660081) (lf 3211609)))) (node (node (node (node (lf 1351829) (lf 3457381) (lf 1351829) (lf 1351829)) (lf 33538124849165) (lf 141300197728433) (lf 13724936103172250435636)) (node (node (lf 82209907429036952849055752) (lf 95667712540696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497320616) (lf 16174948497) (lf 9445872513899808129212)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 17114603743) (lf 3449251)) (node (node (lf 106113677910161) (lf 138553498501216) (lf 106113677910161) (lf 106113677910161)) (lf 106115557138605) (lf 136905372803241) (lf 3424565))) (node (node (node (lf 1677860873) (lf 3178869) (lf 1677860873) (lf 1677860873)) (lf 105015240155279) (lf 6778691653) (lf 17114783927)) (node (node (lf 1243022086335823893) (lf 95667980976156) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 93091568025198314593222676) (lf 102762974726248130400518164) (lf 9445881518900173848766)) (node (node (lf 8117414155484147122316) (lf 139649654702126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614280857) (lf 106390194929469984315408416) (lf 3440913)) (node (lf 1351717) (lf 69823350956063) (lf 16108069036) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3309947) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605737) (lf 761937) (lf 136904835801273)) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (lf 93696104703966975552176150) (lf 53332287234073) (lf 70926889525313)) (node (node (lf 8191210140627843104918) (lf 12214632502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 7315693637) (lf 3391773)) (node (lf 3691372583) (lf 106115691372703) (lf 1974385) (lf 3539277))) (node (node (node (lf 3154255887) (lf 98965710602256) (lf 3154255887) (lf 3154255887)) (lf 97318524493969) (lf 1712209) (lf 141304224768221)) (node (node (lf 101715631349909) (lf 102265856147496) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136309) (lf 6510321749) (lf 141304224751857)) (node (node (lf 35736342732825) (lf 139650862661696) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 66527500738633) (lf 3506473)) (node (lf 101716705222823) (lf 35738222010417) (lf 9445818464107210014896) (lf 3318163)))) (node (node (node (node (lf 122889) (lf 3244397) (lf 122889) (lf 122889)) (lf 8707655931444491223180) (lf 141300197695649) (lf 16913440948)) (node (node (lf 114910844559501) (lf 105563317338136) (lf 114910844559501) (lf 114910844559501)) (lf 1466419) (lf 1080987069898621072) (lf 70927023792223)) (node (node (lf 33537319477261) (lf 138550008840236) (lf 33537319477261) (lf 33537319477261)) (lf 136901614297269) (lf 140202833862815) (lf 3358983)) (node (node (lf 106113677893785) (lf 16912449636) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 1941613) (lf 3424567))) (node (node (node (lf 4899151881) (lf 3277175) (lf 4899151881) (lf 4899151881)) (lf 8781505959783715618958) (lf 99135754527527676485877828) (lf 70926621139033)) (node (node (lf 12147957909) (lf 105563585773596) (lf 12147957909) (lf 12147957909)) (lf 134702859460773) (lf 2023647) (lf 70927023841393)) (node (node (lf 86441664234464075638292494) (lf 109963242962996) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 136901614182553) (lf 9445746397716005191888) (lf 3178773)) (node (lf 55528894341157) (lf 34638576082975) (lf 201219084517487) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 892997) (lf 9187586568371679461560)) (node (node (lf 31338296188949) (lf 109961766567966) (lf 31338296188949) (lf 31338296188949)) (lf 101717107859607) (lf 12691900407449987481624) (lf 70926620958785)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (lf 138001528610971) (lf 107598678076773038304034852) (lf 3359007)) (node (lf 100067236446375) (lf 140200686117023) (lf 111225898279995991999184976) (lf 3293523))) (node (node (node (lf 96217938927759) (lf 109960827043856) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 7584096337) (lf 139105067180253)) (node (node (lf 6789122479188201341064) (lf 123156577386536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772715033) (lf 6510321693) (lf 141304224686273)) (node (node (lf 53330676293661) (lf 131954818023496) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 66528037642281) (lf 3391789)) (node (lf 8560081976655523119240) (lf 96718788228421268288241712) (lf 9445818463007429755056) (lf 3473761)))) (node (node (node (node (lf 188431) (lf 3285391) (lf 188431) (lf 188431)) (lf 1433647) (lf 9445602264933595545760) (lf 205617131085878)) (node (node (lf 7674638256168252850316) (lf 10201366552) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12483723443) (lf 7852466261) (lf 69827243729007)) (node (node (lf 85837127663781805736230924) (lf 105564793733166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107875993) (lf 17114587295) (lf 3522823)) (node (node (lf 123708011454621) (lf 139654083887216) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971869) (lf 8389533805) (lf 3440955))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (lf 26941189365777) (lf 99135754527527676485877768) (lf 113643749955258445950943320)) (node (node (lf 2080579607) (lf 10469802012) (lf 2080579607) (lf 2080579607)) (lf 9002857885867424759956) (lf 1777753) (lf 70927023808577)) (node (node (lf 86441664369572064459407374) (lf 131953475846196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1531963) (lf 9445746397715736690848) (lf 3375385)) (node (lf 11611218085) (lf 69823216672815) (lf 16175194287) (lf 3424585))) (node (node (node (lf 1206988891270283277) (lf 8855211866882985787432) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 62125695639569) (lf 892941) (lf 69827377979451)) (node (node (lf 84628054144109948558278664) (lf 131951999451166) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9076653869361651925142) (lf 15101272217) (lf 141304359002337)) (node (node (lf 53328528793629) (lf 131953878499386) (lf 53328528793629) (lf 53328528793629)) (lf 1548349) (lf 2023663) (lf 3522847)) (node (lf 57728186064937) (lf 105015911243935) (lf 111225898279995991730552880) (lf 3473749))) (node (node (node (lf 95668115996815) (lf 131951059927056) (lf 95668115996815) (lf 95668115996815)) (lf 106114751766673) (lf 53331750363153) (lf 141304224719037)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 16913268957) (lf 141303956119745)) (node (node (lf 53330676293649) (lf 15033172052) (lf 53330676293649) (lf 53330676293649)) (lf 68723570810909) (lf 13282196222757233557544) (lf 3408175)) (node (lf 1400875) (lf 96718788228420168508112928) (lf 68727597867061) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p43050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc29747118e22209c2f04b958b3a0dc42f08a8307ed2e4e14481fc9723018c04e4a3d8a8a17723fcc7f9049228f24ecc9d904212e3e27b852e971b166c2f04b8b8c8e151c3214b878ae22e1a5c4c2390bb92e1e30183050c912e1612981e496cb2d940714a5580de0232387c70f0e86039250bc0170042079a405c557142e175a3e2ca5510151c5638a87c48f230abc2ab8791101f20a44074b8381ce2e0604789c5938a1d0a5b7cb6f01cd2dfe3fb87cb88c21c443e54b7d8eae04f25bdc7f30a5d2de600782be96ef07040fe4b7581ca2dce00b813c96e301840514b6f935211025b6c39308492dae03e815296d309cc03b8b4296cf0e542124b65855e1e363c6874096c705741b983fe96c326a40734b5f90521f025adc57116b52cee3a183a916752d76036808696b7180c3224b598c7217825abc17901c92d561d482d096a70c5407d4b2788c22c9c3b44b5187a62d3e03e8236969b1fec3a34b4b8a82118c29d4b49836a07aa5a3c24d00e202325a2c43f0a9210e25a1c09f000202825a0c461164e1ef24f6c9ed0f812cfe4f081ea967b0d7c1614af595ea028a59dc70f0f520ff259cc06101352cc659881ea955f2abc0f54b37953e023259acab304552cce1fe89d593aa1d0a598c9a701b92c861978b209613155c58489cc965f06945074b2d81162cae2308b298e5a2c9e42987c6964b2c043364b238bc2155c50bcb0710451dae50b876a964302dc1604b1f88762c7650c85de963701b44e5474f823e1d3c1fc4b1994de08aa58bc9ef03d12c56414876c96271bb4289853e962311442ef4b0f8dfe1952586c3a7145118262cc8609161707ac2ab8b098ed22c1e429880a960b0e9c17a83fc9607286c21d47338de213f42a047138e6607ac389876e96032af44284aff8dfe0cd432a4afd90a6214238bc71700552bee37285170a7d2be62f08a7b0a552bde036813d13f20232514ca2905a12bd6006844495e707a43b7871d80561c4c38e4af1837e07f2557c76b155e0842577c51f08d92bb628f85cd08d92bae19681bd03f92ba61e2829e95cf21143244ae58c4612f2571c6010c912b86316856495bf0a240fd4add8e1e1d0a56dc48908952b661d1823695af0d3c1504ad5866e03f2569c00f03f92b4606480fc959f27a43244acd8aba07ca565c3cd05c51c3638685991593202c2ab4ac78b8a17d2562c53f0a721be42814ac38a0a11b2560c1bf03ed2ac6142833103422ac40fe42a587ea0a941644abf8dea16c23abc75710b61fc255ec85310452aee06484bc957316b410e4ab790721e5642d8794956b0f1414e82dc844f089c559c77d0ecd2ac60058a2a955f20fc3bc4aad833628aa3aec7130eb91f6e38687db095d211638a88449417137c5054aab834e12340504aa9866e03fa553c3ab044928de1d58a36954b192452c852e95472a342f04aa1834e0a140514a9f8e661fec4154a97891a068c54b4a9d8eb22a6e41f8796953312fc25e4a9780f6028254ac7130e652a4e16282c107060a82548c82d0bbd1ece42387b2951f01845154a85950a1782546ca2d10492a2e3be872a9513118c25e483d8e5e1cc43878711107a1fdc5394a878dae1922542ca2504492a0e53c87aa950301ec04e4a7f8a5e29f62f08a7b8fee29e6414882694ef0c840e9858903f129d603d85cb08d929ce26186d30a5e12943244a71872a0872537c7110f051df642d877c94db068418d80f6947b28f41fe4a69834229a2535c6d707560ff2534c31b01fd299e05b801494cb1b1c2fe864894b7296c2964a63813a11ac2f84a618c9212bc52fc83b10a61f6a52ec5070a59296e3238a59945a1fd252bc85114ab214c41d4a53840a08d2528c8450756058c1fe87150f5d293e30882c4949b1b4c2f04a4b864e0402524c1d70ac9291e23484bc948b1784416c7151059290e1c782c49483130c36986050c9128fe1d386d907f928f638987ac937726ec3a04a3b872e109251cc4ad0c9128de11281350f0620a43ad4a358a5e28ce3d68a318ff61fe2517c431002928b641f883c94071e0c50183fc9457026423380a294530ff44fec9fd0f29289e19389d7820212d407b474f93ae1d3a512c77d10b62082511c1cd018228860f380e3134f269c3b644438886001e003844a943f10b4240856b143b110450dc5e114331efc50bc83f104928560c385170a75284e14381fa94230f3c1714a0f866203fa506c3c704ce08141184a0b8dda143c29d4a0980ce0e6c1094a0789ca0cd407f4a058e62280e41487aa9403216c3ab49ff89c2110a4fec85b0f490e1e0948131070e04324fdc2af0f4e1e36429878c93f31d5c42d872a93ef271c04349f5810e271c21f49f3833e04c24f8c1c1008a00524f7c76d13db20a4420477784aa023c108872d10a61dda4f5c1d303f527a64ea883c93cf074c0fc49e583a207da4f1c0250032079a4f0c76f0f871fec3e149df8e2a1ff24eec8290e61276e2c285bf04e217c24ecc77713af214c3d349d5907e1ea24e9c08d13a314bc4e7c73110521fda4e6c1e3003607aa4e5c08d138e10ea4e4c08d138f1efc4e2c83f0e5d270e0f289c18e5e26fe41f876a937b1cb44ddc8530e9d26e61ae866690b3216c42c49b78e8620fc3fa49b5888226ce3fa89b1907e1efa4d7c5f70ab217ca4d6c1c3073a08724d5c0e313531f044d3c8290e89) (q (ReplayFast.packedGroup 6 0x20fc3df843898030e440954bff88fe149a5fec57116152fee26d8bf98a1e12f23c7c83f0f1d2fde37b85b097eb13a429d4bf3872a04b2062c3cf018a053a5f8c19b02592fbe12685b50bbd2fb61e683c504112fae19a8bbc97d30ea417483f897cf11d42158be59656023a5f1c6d902fe2f862f0845f011d2f7e37185c30bdd2f761c982c497b7010c5ecc0b301f12f5e545822a97ab161413e81fc97a71b545824bd18dca1aba388c7110f5510de220801d086d1d8e40f8762979727b42204bc783f62f0e00281f4976f0a242fa4b07871a04ba504c44107df155c58387bc81272edc1f78092937b26f408f43ef85ce16f41f7830b06120bf41788a090c4e2ef432c86530aca224444984bf09ba138430881d5113a2264452888f08e213bc368885110c6123c2fa85ed165b0a0c2d84a09885e16f4451894112a62f2c05b86330192159450481c703aa2204495825b00de1e0c4bc8b2d00aa016c02c89151186070c1cd82c50576184c14e8b938b562f1a596c4750ae600c4594808913a715444e1478389c6012c07e43ef8b7a10bc17383ef13a61e0c5968bc300922e4c4a982e9128207040fc81fd03a208e4144827d1256220448a806f0b4e016c5e58b2912f22f3e2438bce965311d40198461165202225e5c4ed09de263426f848b0a1a14da5c9c049085e0b9c17a8301126207040fc81fd03a208e4144827d123a21c4483806f00b62e4c5e7894908ea2f2a5e7c4e308852f2e2b784c700662f440444b9388de121c2458949129a131c36b8b92978723b417a88fc965b16f44e98783085e0b9c31980c90aca074c0ea88fd11d20c0447580b7141221a4124806f165a2f0c07e84bd005a012c282851b11e623242b7847513960eac0138af6978712fc26f84e311ee23cc36b8471172713bc4284b2d82ae05fc07d84df11ed28262478043179617d24e9c30d05e623f407989528f07228c44582f501e6224a1f7c5bd05ce189c5de86590ca6159425f84b109ba13842188783141207441f7888f113a2264449847109de0ba4448861103822294368885110c601145c94851849201bc0bf803313a50fbe2fc842f05e60bfc498894d129218440be847109de00dc4aa85a30da214bc41387f70fea1fcc02a8829107e214c39887c10fba214421c84af0cda008c05283ef011a27c44384a0991da0bcc4454783838e17e4313842f03a6075444588f711e623a417f817d08e213bc01b88eb0c2223fc5da85a30da2240429783ad0fee1fd43f98829107e214c39887830f821f744288439095e19b401180a907de0ddc04688ab044a239c43481ff050603de0e18a0881e718cc0e9856481272edc2de82e7085e2f0c2b28b2d128e074c0ea88f1123e024c07988750062091403780f7112e0c3c4b58659097e1374270896512c211c40bd857317a503de018842f05ce2ef4064896b0ae20c1449a80b701ee03f40ab84bf09be138c4b2896108e22f4a079cb2d128e024c2de8bc30aca074c47882e7091e17d42f682830b6203cc44b8bbd019225ac1828935016e2f2e07b80fd012a0a36258846c81e70b9c181830f126a25ac308865281272edc2de8bc30aca074c47881d505ce03cc146848f0086024c44b846d061e12c432c896a851b08e40008003000a00b448f88f1178610bc1738875051a01bc5e7896b0ae20c3c44b804b12c22f2c23a84c717a702345e8c9c708812f2e4b5830f112e03241738157179622dc0ba896509be03ea5e7cbbd0cb213840294bcb85ce25ac182893507360b1415d81310c260a743418bc78412086a079c005005a16f45e1856503aa247c0e988f1085e0b9c2fa846f08c6123c2338487091621d4029896112ca09140378bbd019215cc260896b097a110418280f30f7e24d441f872f011a02240b4817500b6235445b890902a628241ed8208965b2edc2de8bc30aca10bc1738bc7112e0bec17b82ed12d623c449a86590ca607040e884bf096213742708611123e25944b0896d09fe11c401b85a3165a17d42f781fd091e16c4001800110ea01bc0bd8bcb010e016445b8a0907362f36097820906b20aea5e5c4ef0e5a1cc442988290f8e1fdc230852f00b21ae445b896f14120e6c09786af17930d541044b2d89de08e4144827d10ea2424037817b00b62cb25e3c5bd1786159421782e7177a25ac17782f9126a23c405b81c1009207440fe891f04720a2413e8875121201bc2d3805b178e12d426f84e301ee25944b0815708e213bc5964bc7923e21d4037810101fa055c06384b900fe11b4237848b0116259439684ef178b214c3e3846097870b9c25d8627096618cc4b5894705f60bbc17c8897126a23c405b804901f92ef63138bb8976f2edc5de8966978318ac32c4bbd977a265417386270cb2139444f82f3129e074c5dfc5bd0ac92ef6173830d05ea0c0444f893d009207040fc81d3129d2ede5db899511f20c2c4b34bbb8c562ee62728658976f0b9c31389670cb2139444f830911f12ed62dd86af0d560f761ee866497671bf43294bb1956e0b425d7c07916851e5e168822b0f2e20fc3c04bad85ee0b422e2c5c5169d2eae4e7808e975305ac5be852c974f092c1fe4ba580f62d0a5d1c9a901c92e8641f87f50a5d2e7e0f489e1087d2e7636b8646973710f4226843e9733167c27a8a7e963b2c7421f4b9786ee0fea413c4f50b46) (ReplayFast.packedGroup 6 0x1e2256fc58515bd0d361a6810a8e271c4c0474cab899a1b4c6554cff9366149267ec6290cad0d2e1a5841c936b26d42934cfb88fe05ec26789b517fd33e63a8878f055d33de3b58b11962217621f2c63107ca1aba67ac50f0dd214fa679c8430c9133c61cc812c99df11044f6864899db17e43ed4ceb8c5612f2559cab3044933a6288814c95672acc0f44ce7895610f2672cadd145a2a9262fc02f02c201b462f80de99bf01b438b4bf380ca2fca42ac7d510aa19b20f5ccdf03d5338e19b81f899c31b641308baa955313945544cdf948a1dc266ec4411432176a5b6c6f716d901c60388245011908a61248071075608a40464cdb873210923b6c30904ba1db266cc01901c1335e3e0852e99ab02ac0734cd380b616845f24cd1866e195a625cc4b011d333e64580fc999b0e3c1094aa59472039a113c22703d1128e26184a309522a92665c6230ca1332636b84c3094e12b42978a59150d331e4e081e8998b194c259865a998712bc4218644998302a46588a8a997f1b1c3354a8d951a190265ec755023d32ee65880e099731dc40f14cb78c9232d64f781ea996716944014cb18fb61d02657c4cb151532b61288b0a994713746514aff89be189c57f4cab936a1492654c83b03662012653c1eb0aa21782652c3990722185a545c0a901cd08a6545822899470ccc37f8658994311044f68a8696f71f6c5bd4c998c22326264fc30b150d289e0cb8a26993b0cac4eb4c9b8d961922429c58910a51a26344868d074216ba64cc32f09ca195264bc39b0435325612881e4992705840464c8589fa0e84097477b8aae1dec1084c6180ca0e6c10e4c418daa19222a0cc410a812f8e2c18493088d2b2602d85a71789216e1cd8126825304a4093839f09fd214e19b8bbc90971bcc1c9868a909313842c98448908f1184401483f82ae14ba41ac5ab09fd20ce1308be2903f1acc2f0481d8dee1092409c0c7029920462598448901b137c06480fe90130f4428787ef8c621aba3d1cb4d0f86038c25584408ecb1e8c3b2473d8f461cf23a6c7a30e991e2e3d1878a8fa71fbc3e9473b8fde1cea393c7ef0e4d1fb63f787ec8e971fbc3a547b98fde1ee23f1c81f0fc5201e40f881c8f0f207c3c347b7903e1eda3bac81f0ee91f8641a87e08ff720d44194761906a1d823efc84b0fbd1f3e42587ce8fbb212c424477390961dca3e6c8470fb91ec642387cc8e53211c39445578f62155a3ecc7b10fb11c7e3d8871e895f1fec25744618ff61182400c83f10011f5641f87d48e3320fc38c480590a62b2238bc85b0e2d155e4098556900720442ab4801901a155a2a1c8090a851ffe40385428fc720142a147e19006150a3efc8010a851f763ff8542895f1f8425747d98fc612ba3ebc7df095d1f563ee84ae89331f6424c47d38fae12623e8c7d509311f3e3e984988f9b1f4424c44618f9a11823e4c7c908c11c7e3e7846080571c7c01547198e3200aa5dac0bf18c11db601a876c939300644e4485188fe2142317c62f17692e6623b8b98944700d45114a5f8996297a57ac04715e929ae0b58a6a94c7123c5314a3f82d628fa558c04f1561320e13c8c8298cf069c6334c5984ce3162628c1a318a12f6e0ca8bda818b062c0624b69831e2da255ac3111569297e3028307190a297c3244c9182f6016c4134231879a08c2647c9d709c600442224c8d89c603fa5d5cbab0a5d322e25a8448991327140464c87895e118464387dc97972f2c3224c858c0a02ac2574ad386622b4c4eb47bf8f7e11025b2cc850bad2cde59b85e090530dec5b2434b86960a7a3e0c7f710521f0421b4abd8d0216b23e3c4610bc22af43e34c87907e1f22642c82b0f861102641c1bd19030e3c10e4ba18dce1aaa574c2e315d20b82407c80f0aad1efe5d087be98ff29642924acd959a07f263ec65918f71bcc30b4bf78be22fdc2fa4c79805207a263bc1cd05d607a263ac1cd05f207a2639c6b30841101620a84050d5d31c61c783cd083531be2cf85e098db0e44635c0b9026131a637e85f498cf1c0424a853c96ef0c945bb4c0181723002632c26d18c707440fd4c6182c201b40728c5f938a021a5c0cb8101c931761e1813c98b701640474c59870a08141094c5783d627842204c558b32178204cc27b00c60262512ca250455314e4e3808898a3124427385388e3720a438d802a989f07542b247c58f8a155a626c6ef0c2d312e00b808a93cf0c4c4f347438e8620fc3978c2e80ef01dc0a94c498f5e0ff25e0c315016e03f23a3c32117811cc63d587ad10521fec3988747011a007c5ab41f183e20052623c0a5002931163598528988702fc0724c41896214f221fc1e9005210fa61fc62d09793066063818b183130f60638c16987701b40464c398cf6184a3fec7fd010d30de28881930196304a61ac3e305c530ce0f48c31804230be0468453010930b601081e88ffb116421c476d8fee1ff441487b10eda1d240f4802501c930ae0468c29803e0392613cae70e91309628881930a7d308e0c3853c984302f460fc61909792726013801f139210fa392c81f0e4930761d38af6983714440c3853a983314741eb8152982f137428884bc982b161414381f498270f3c0a94c118e0214f2607c51102a530361e682369817137432c4c098b02301e270865897f3137c5fc4c058722067c20d4c038e5e))) (q (ReplayFast.packedGroup 6 0x16142f88561088e004c0fb4d6188f23582667c1fd0026003c6674e5d8b22124c71f4a35898628d272dc1d104ca07da1a7c213058608241a7835b0d611fe623c817f1ac20e943fc4e5981560c1c65d4e578c4e19626f0c4db1bc1395626686031941394e2b5843a9ca31d5c2954e4f8c92190425f8c1e9c9b15bc3f14e4b8dd61aba6d4c33113ad28160bf8249074a023c5028da89c931e141154bfd8c062ff2723c30301cd18ae315831d15d12eee2c08bba9c8b137c70643d987b20a7a721c5810dfa2faa6e7c6eb1b9d1f162b886030bea17c435985970f8a2e1a720c2870be938fe14485f09c7b2a6c1684e3b8b120cdc0fe4e398df617d26b3c1a31acd38de08681269c6b1b140b583fc8fc71f8c3e84e338af61912718c5f90ca52a6606e80e7017a2a626c4c3c91b1138be1d28249145138b61d486c5145138ae13f8a2a9c530d6410d4e27848a3882712c4d101c1388e35987469c4300fc0f44e1f839a0bc41684ab3847608045594e1d8dc6196270dc35d053d1ff64ee8b5f0ff91c5e38b873e992701b46494e1982f6149a318c63107ce0b8a70bc24d0bc131e63698648974f1b545d3401d803a31e2028c58b00a2111a70ac02f16ad384e2dd85850ac932d65c381b5196938461e48152951b2a342f04e0f8df213f429d4e0d8a1a37f26d6c2591b59382e2b784409c130eac09a4be193ba29e45f04e0784ba0bc451f4e05834612346fc4ae58a322b92701c1cb048e07a2700c5190b821b8c6f6415582a605540c2810a9bff188c6f686ab0caa0f2c33986649bfb1c04245853e9afb160431385649857146c0c58d7c972309ec5c849ff969a2a546154007890e138400389fe99d713746754a3d8ada16742ed45df947a177a6fdc1bf04f20e126a2c047091213846a24adb808e2b6a5d4c6c5075e2ea26fcc50d09be14fa6fbc4ef085e2f126fac4e3009611226f9c55b0be937c628684dd033a123429f4def861a31026ccc53f1b3214da5bac5290fea1fc456e8a0116e937b631186ae9bd7004400184449bd31b4c25684a70c9229646904af982ee1b6457c4de78b1e1b8c3118bb9866e2ee26f2c0e5094203725b9c01916e5378e0bc80dd09422d5a3b6c6d90eda354a4ffc58d13fd305e3138c169bc3143425e4ddf87aa1aba6eec6110652194a6edc4ab01cd2e663668b989b3f0e446cf4da982fe36a26ecc38f050210926ebc06709fa27ca6eac4f700b22eaa6e9c391000a0b126e8c38f03860b126e7c5bb1b7137361c882bb083e049c6e5c351054137260cb8d7a9b8f141425e4dc582f603926e1c33517d631ee63d86569b8311d402d808e9b7f09e40de8acc87170e2c15d4dbd816e275a6ddc04916ed2b0613c8ac09b0311e46c04db98d561abc1e586649b6f0d3c20e4db5837e09e4198804915992f0e18c8bc313d50d9e1368366982b09e40df81f49427284c0028c149b6716243138ca29b630f2c20f4daf82da36b602b808a9b1306146c44d87830a361a6d5c5ab04fa08726bac0c91ae936a636b83fc953b2a741644a838c6615921ffca8307fd369e37486ae94670ff45198d529b4b1afc3214da383a215926d0c0491a6503ee07d80fe940f281c07dc00301f5367e0c281309b3b019c10e4d9b8c0a0bbc3244d9782f6365a6ccc19f0a05365e01d808c9b2b09f42fb4d6182fe1b5c6b04c0f8a22137c29c478d87c6303a156c78d0559364e278852e94a7099c5294d9182f614ba1e2c3c507a2199a6c7c39f0589363633182089b170e2c1504d898212053a6c3c10902a1361627d84290f91360e36385e09b0313d42974d7f88a6023a6bec0c71a4535ee1ca81308bef17dc23285ee9af3119411b4a53878e294a6bbc3cd062235d631982e29ae715640fd4d718db217826b7c1d5181935ae0b286bd0a5108ce6b582329adb07541f182369ad708dc1e382069ad309fc0328a2a949b15d45264d6789be03e2634c28b18d1356623b8d589acb0a741c582bc9ac714642364d6189de14ba6afc3d70d5d35760d184df01fd356e26f84bc9ab31dbc3b88a31105a14bc22d85e09553031c5544d57831e2eba6aac50702ca14a26a9c17d0a5d2a4654887709aa316d45884d4f95ce1dc26a6c1a11a97010c051478d8f1a039a6a4c4e515a129a606484e514d104e62838a5d0eae04e2565c1d5159529763608a5c9a8f0b1430885ac9a8b161c2254d439462114a1b0c361020d114e229845d0a5d28d636b8a3514d5332e2728cca870b087410b83850411350637c84fd0a7934fe1ac82c29a7b114c22c84409a7716ac4d74d398daa0c341fe4d3785161c044d749e584de2792635c39f18d534d636e85f49a6706fc698c067002934be14281c1159934b605b89f09a5708e457ac48915e927ae18c89ea9a53189c2708d27897a118c2254d25898a05ec0704d2380fa0f4c0a9436798ca07445e1434785320d9c10083469a43130c369852e9a3f168c2fd88049a3b2c5453c8ca68cb7196c2ad86549a371bfc19a84249a3315b4129822383662732110c22104461c5a68bc3d50b9208da68ac9a901bd344e54f85dc9a23162431086589a1f15cc22049f3872a27ca686c7010be5342e1cb82129a1316ac1cb8218986700c439a87711865341e6178d058e5e26fc681c1e90a960782680c1e70aa61912521c325037a290a3c4c2c505860c4415047758eea) (q (ReplayFast.packedGroup 6 0x27745af8d3d010d3d4e14c82c89ea3031c0c080fa9e773cec6a647ef87a21fba722c1a51c893d3e4ee8b5f185e3d3601184389e97122c37d8df896ff165c5bf4e9188b2312a664c6d7098633247484f49891637e27a3c1cb048607a27a2c27700f62d0a7a1c2a1058508de13382369c57018c715480d863620327a0c6e11abd3cfe18d8f3d819203ea79dc00913ad3ce60ad876f152a021a79bc04303420a141988f3593ae00245154f338342010c6dec3271b793cc60368169185d3cbe17786449e5b02944eb4f2b80ce0e840984f2989de13045bd4f27816e0cbc4eb4c9d816e32725b5c4ef1a410f8e1f18b6a98b705cc62d4c3b82ce30ea5c7c177171d391e0558e469e4b0aec56bcbed15ad3c8e30580ab0fad337e01780bf19bd26ee05684c501820bb40b889ba953f176c54f8c929e4305dc29740a7814e037278fc05500293c7600f8086988705946214f1b93fe1dba78cc9ff10853c564ee8b5f1e2a2e6a78bc3710161377e0238489013917362e68dde9e2b34f401180889e1b12347864b03899e1b640be803708e60c2412e85790eda356422d8455003a2c0a50cca1908750ffe1ff85e09e270c2c3204f1188f629146194f0f8b3e19aa3bbc3710eed3c260b98f08973f00e45cf4c6f88ee1b346374f0d834e2e9275fc0df00b20c1c0584bef8d762fba38cc7191d7d3c2e0348014937703844dd811e9e1301646254f0780f62e42782c82516213c0e23c803104a2375271ac3971c692bb603e8aec9e0326fc7014ba584e62e9277fc9b31df536063668d809dfb0f9c3574efb82e22e3a2f3c51f0b9a0fa435745e38bce178c2364ef982f6399a77bc47917553bd6262817d0e5e1cd456e89df01ce129c6a94ef38e2e3792623c055188d3bc6186830b11153bbe6648ae69d77032c5084b1f8df63aea4eac3fd13aa379258ecb1f093a2c72776c1a704fe10920dec2c105760e4c3094119871e06f415d41178112023408c81170cd93bae0d780149db3068c76c4ee98ae6315a773c4a519413b961c8861305893b8e1cd82bb043604bc1ac810c972f09545cb4ee1818e062407d4edf837e2b32503c18b018e281a76ec4f30fad2a4e0e08a929c3b188470e4edb83423b6602181009daf13842c98658980f161c6034ed583a6284a63ec6270b0e138463e8ed2903b0a2c40e4ae789a2039c6728749094a2b9a769c58709c2195a768c39101720b12767c6fd0b02194a766c58b06cd3b2e14280451599284e2c28a129d930e4c15e4ec789be282c2878dfe9d8b12bc3b74ec396be1f5a760c4dd0e8d3afe39780869d7b0be46774ebb8b02189c6054a91952207a2278c60709e22dea75cc08d153e177a75bc6e51a213ad61e7841e9d671b4c26186489d63269c6f24eaf8c260b0a756c4c316f5327e2b88c9e9d57031c5ed4e8984f63a22754c56b08813a9e15787d90f252cc60bc803b16613a960e483a505912b3e56783f69d4709540b383f49d43167c5e288230bad3a7e263842d1c152cfe0208303085a06d42b98b3f1d3b01046874e9b897203ea62ac6cd18a9292e05b8a4a9d3304c4097818502193a5e1ca819b024d3a56056860d098210b45bd4e938b0a2b4a748c4a314c13a3e2168e8d807e343a745c2891d1301140514e878dca189419086589b4f012408045c38b86369a1bbc37709e219b2741c331050e07f273ec1d104da162419981f48f8b06d43e24b75817e2dd26aac1651aa928d60b58a348ff31b5c3fc476d82fa1db2653c56d194d2a962658aa4994313346504731805e1cc2607c4df181d21562788854996b0c1465a4ccf8092333a72cc6051cb1281617a8a0497fb06d45fe47fd88ea1ff25ddc32317752f8623d8be09bd3130c6f44dff8dce37fa4ffc02f13fd37560ba8dd49b87189c6e14d298b0e34a268ec56d1a3933860bf8ce099a7096466947a389921e8a419c477106533be2638cee9cf3070c73e44b7896e39e251ec2531479397e0268e5e9753141c5d4458d8b1a001a6b5c4d11ad5281e2728a0699f700f467d4c5f817e317a114c16704512ed60178bb495a701245694a2385ee288a739c4771d0538d618c8e729c1f0ebc71a4c93805e324a5adc30516b5293623e8a4c9aef07546bb4d2f864a34ba647c04b191d282e0d28a0a8c63032c3184dbf833e383a5c8c0451721361e1928dbe9ad30f246c34ae18b8e2b826a4c19b1ad135061918d489a6f067c6a04d098502342268dc1a51a352fce24a8d36944f066c5f94099808a0262404c6ed101102d605a8a269d0b1c441fe4cef8ade10b43008cee9d07167c27a8bc49d0306dc1b8877a981f031c0c680f91bf2303c05986f50a0539fe263864913da10da42ac4c30d92215273ec38f042a087410280090f112d0e2478b429cf7185c3294e79896239de32c86510652185a627c3bf05a118a63148c4e9ceb0c241218d02947b15b40d98a3d0ed60792666c1c3199934d62e08d349ce70f443708279083936562c28d949ce315142a68a86996332c40734e6f8ae218043224d558a0e355405f8b7c9cdb13440bd8e6705f61c3e38787f49787074c5e14e6b89a20bec7304e6980920cdc4eb4b5381922d4a5eec32717b933962978ce50fe9399e3648d80985300bc3fb87f513ba2b7461480869ccb018400a4e63956e2e2a730c6bd0c36190a6b0c4c31ac1139e27385369cbf) (ReplayFast.packedGroup 6 0x34f623a8d3c998f072c6634b3184b62cc2398c1790e613f062158fc09d5310b47545015808240527adc4771eb533660548cd88f7f00f43df4f2988e23ca2748c4751d2132d62b88cb48ff3130c3fc4e5989963962667c4e3199d303e2458c0e90ab17f442a4b3f89922cfa6e1c4e51b8533862418ce099a711ec66950458852414a809c42b20893be62688ef89fcf15a48094fc98d9a3f9a3c6c0cb0f193ab62668eac975700fc5d542cf85ee0b3a520c5771481304e0658c129f2700bc7c94f7f89163f227b4c6e71ed12dae23b8b6a9ef313147bc4ea585e23a9273cc2671cf135ae2838d6a80ef0f4c03b4a81891e2a02406c1a510193a5e24a8f7e993b012464e4e8980c63a2270ec5811c3901960328e969a5f01146974b6189922d847544fff898a3ffa304c56d0c11416e0b280dea0b309fc10e50578742084a82ac6bf19dd32e62cd856d0aae32e2829c4ef09821f62828c46b0ac9338e2c48ce2a09f13543244b2d8df62cb2826c5970bdd412e35990498b563652823c2fb19dd41162cd856b0aad410e239859b0ad60fbc75450418d72209a81fc19d0a792cb67f98b2d0be917fe2ff8f80a07b08e42fa503b8c42171c28fc51f1abd40e6182830311452ff61828bfca06f164c2254a9784d22a5a81ac6f91fd140ce27b8bc4a06316d466e502f84ba11cc62b4aaf8b4e093c1ba8aaea05b1bbc2d8502b8516069c5f9870116da3fbc2d84ef19de223f2814c2830b5617c2813c3930dee1072812cad70835408e1a882c2a043067c1c34cfd862e33f21a2c345020d407e1ae82a096b31ef44d88805104a2d6280ec56d1ae3166c6b8460f8c1e201280dc27d0b613f7e3088fde995711f46555019945a1ea45d3501787562e9a80ac4c91a1d404e3008eb2a02315dc2b68994a01f1bcc3484ebb8c663aea806c5711dcd3aa62648ea8a0172c5473a500985ce401e3598c06961f0ca45874bfb8c5a2fea802c4ef0da62982801c4b30ac940061e282e297f318b45fc4edd89863b726adc50d1ab53ffe0b884f319613f062b98fc09ffb2c2c2288c569ff7188c28786aa909718444254ff988e633727fbc611198934361458d0c9f130e447c44ff59b7e184a686c4951a193fce24a85ec9fe30f341e382a0852b086c10e820505293fbe1c78eec9fdb0a740854dd588f237527f5c29d057d3fa656b841c903f20b440f45118322144429f4bcb861e134c5e54fe789ea3c3a7f2c30f1f293f8623d84ef098a3f82296c52b093614b26f7c4cb1bdd3f8e28c85cc9fc305ec2978be10fed2dbe23e817d16dd3f7e31186db0ca53f763618a909d4313e47504fdb952a118404784ed02ae2d2a7ecc4f90b3e1f1a7ebc6230dce36e26c5c2c11b160b1268dc6ff1a3606941cb83950a062d2a7eac3a5174d1fe617a87f89fa7137c5a54fd18b4209043e34c8184fe3202796c1571e593f3e11d81e49f9b0bac0f34fcb803e37925d5c17f08fe128e185857b09451dd60bc847909de13143628baa86830d0410187750535304e28d8c12862b0b14161831505413f2628684df0dea14fa7e3c4c70992228a7e2c6fb0a7d128e36b84a29f871acc5634fc188ea11027dfc3ad07f917062e085190dd61fba7dec1af05893ea63a28de2859f03041674ead82fe096c1858fa895cf1b4c7564a73861615dc53947bf861e05ec2bd847f15ce129c3df4fa98af63ea27ddc0c70979015e02b8baa94830c145204fb9894e037a03bc18f00ed30862828c209f2b1b4c7ca4fb78da6297a7dac6bd0c3d3ece28880cb19d50b3e0e682ce94af295c3244fb182da32ba644c16d191232ba66cca8b02de33627d7c01f01193eb601b803911153eae01b8b649ddf068c6a54b2f80922cba773c30d1ddd128e3df84a31dcd3dce4ee80889bb71fd456e84c9006e376c7b94ac784ea2b1a7d4c47f087d3e9e7a781e89ee300d40f4876f169a3dc46734fa586123bd46cb4fa3804a37927d0c025169a37927cfc03302fe1b5c23f84a30f7e129473f4b9f89be06945a947bf8982128c3df443f807210fc397808d004600845cf443f807226c44df843e963b2c740148a9094af295c3354f9d819612f27cdc6f10a05339e2648b4d0f86339c0734f998a1638627cbc17109e634827cacde915cd3bbe36b817d1ddd33a6246850d032201e40658ce902a6026c1ed806102153e4e05f81611bc93e464e38c3a9f1f14646dc47fd803e009c3fe4f8d874e387a601c4c9085200cc23a8e910e8a300c6f24f8b8f461dbc7104d838b3e360a7c4c19f08493e1e1cf8a4e9f0b26c43978b5f0e8a02a402c816d1e3b3c7406f4d8f8172363a601c01f004e300c6174f83806627240724f818d92192264dc5fd19353dce26480371ee53dfe030819d1d152a2e0b78a8a9efb03944db8d529ef702941624f7982e22a2a7bbc51b1a453dd605587da9ee71fdc3fa8b5f15ba10e47b8c0271bc93db628684dd091a3db27b7c5b30bb53db637f81a70a7d3dae10482129ed30f5c6f64f678dce37b278dc0351e3607a27b2c03503d23d8e4d38c429ec3016c0434f5f850a3d760228a2a998f00d40378245198e365a7adc17b16d53d663ca82d0983f132c3b78771169a211407380e5095a02f460f86449eaf140c29c4f5580f6018c6ef4f4f8ede1dc45a6884515493ca62148f28950309dc5404e91806627747488f4e9a7b)))) (q (q (ReplayFast.packedGroup 6 0x356c46480c918ea2342552cb4d061a05e40178aa511b13c66130830d02f2132c78c8deea2f7232c6da88c8a2cb23742b588d9085a0a8c30681b5100a3f342e988d1167e459444482e11199451e46e833306520c7446488cf11a215b48a35179836e0fba8bbc4e51e7d45d63008cc8954718042b886d31d66166c1238aa298af15cc17e81b518ad345e13a8d16a2e71d148b8c161007a03928b7c59515c1072612281c8a2db02943ed4a25944a1762312c42b16510f7631290cd07ba2f428b3c47922cd45ae23c817f04c245a62f0882b14622a548b3c4531895459601c81cb036a07928b1c56d036a07aa577c07915dd458619b81009dd701547754e75839639d2592cc6f09ea2c92356c6e10d59457e0db880489d313a46684ea789f602b41b98ea6a2bb01748adc9b11b09456613086d5154631028abc1cf1ea5455627d8059190d454e2398436a2a311d421b514f885e347c41d8c9a955f017455750b380721da43de90b2a29b27847e64c418c0231028a5c60d09de10bc8a54c319862340a65cc42f1971452e0be80c1015632ea8a4c2f71ec9451e0da8fcc996706cc6595145851606845a18e2b08d62fda654c5711952327a8a1c59121ce3a2a8a0c6d308ee178289fc3a11b3b09f40df85ab1b39271e4e38c92a27b0c3c701513b898e298289cc56b1cfd44de02480f9001e12f42ad856303ed2c762bc8b1ca26b18043205055861a41527cec6331f3944ce31385890ac944ae24589db0a1a01fc23649db93b6074484f8271225544c628684df157544be0ea8a82a25b141c296512b83ee37cc0df8abea253138c2c19127890e110a892c0490b0a448e0df8e5aa243280409a511789b6445a88fc4811d5142de26d8485216d447624285870885446e26e8b1f097a0b5c37d907ca233133c5ff51178b06110a88ac24d222716d42ec51118b9a01fa887c62d1abd44362de8e40869b0b7c1a6841ea2171734884c1d715c1441e58a8a38a20b099c68d50658b7a4192881c62d0b9944061408b66a1ff1c04319834b00fe064c75d83cf1822107c2ae86870bd90d2e0ea8275079a08c416e9027069543f62fe86b50c910d36092834c8827122c38085bd0a1a137458f85811bfa104c2fa50fb96ee07042d8800100060e3c66690f99fd20aea87bc3290c223b3a5d0c6fd17423f5c8648333050e3b3c33885f6a1eb125c23650f3896a196418e80cc9f5f120c262817b0bba20ac5a68a31152a3ebc253852ea1e30ccc1b350ef818200bc17d80e4a1db0c6c06484e30f0612f42318deaa1d72db430941c985f207246814eb586363ad2874c67d09fd439e0068001088d02166828084a1cb0b9c8704faf805e3ebc06f50e3805e039a870c4e3009602cc0cb8100a1bf18b4375851ea1bb0c3c62150db8662333a86cc4e3009603e286bc335140d43562628e4699ab05fc17f84c5005e3352869c2a105753fee19a80b30096275a7e6c1cd1f99188e3728ffa8a1f188c2878bd0a1a3041409a4c7b80c202e46cf4a69808629a22c9c59309c231ec76b50cf898a354a1bbc60706ed433637286aaa1973b0c21b482985da20a2864c6e7218e17340eb50c78a320f447b3464d8b7a123c85e85810c4e01141448bb71c7e03cc37785b1019a2e440df8469159a193425e50c5804e10e2861c6570de23e6e0e08616832313740c88f9b0a2143062de8d7ca17f171c5e8502d808606847154fbb8a363eea170c0c903aa0b846ba4323808616f424785811afa40b485f81d701920c8a85fc5810c4e2ee419b82891c7e1bbc6268aeb0b6140b62478a8104ee018c2f8902d0be90c8e272858106462f0462650bd80f2146c236508d89ba1bec286908d0ca142ee339865a9f373e6c29c50b98a1a123453a50b78b16110a85acafd197d31e62688c78a167426c0f350b180c63332857c311071942b60238a2aa157136c57a45338dea14cc74485b0a1530e6c1a74e1383a6384a853c56715c1429636a824b0bb1428e0318dfaa143160c56d509f8b0a368a84ec47d1d3d426e014801b0879426626d8adaa12f15bc2168436a12b0c3466c50938ad21aec324509182c60ebc09e4f2f8b8e358a51cc4cb10821d1451c80e29e5b010c059819513ad3b763fb84f31dba3cb469046058c0a3cba847c043032a2ce24fbc9f71d3d3f3e0d98fcea11b12547f9853f0a6e06743418502984f02fc6138de4a117156c25e50898d82180426185690c3618fa843c0ab14452fa636085b50bbd27ee5f482e913f542162de848f08d9078e35d85b5048e17642a881e298d316042de8c68a107161c6e1508185ee15b401a8e02a0ff28942ef507d963e189c26e848b0a7e12f407580cc9f0317ec7c0507b891e0a2c2fa50798a26373a6d8c6e71b612ede2c28bb6997f16642fd8cbe94fb15a453e4feb830e04321c6c38d1fd541de19685890ca541d60bf817b112d41ce43e817b113d41c644f8171117d41be17a8ceea0db0d5410d470d8c0e1c32835c6b319dd3286302860d132911fe23f8ca098d3123c63450698472419e3599062a0cb122c3808e418b0a3902831c583090e17d2626c62709ca2ef46268656a0c33bd4046505f89861314451505d8ade1922829c103025d2dbe28986df0a790f662678b6e85c30f641704237879a08da5bac16516e9410e2159042979701045e54d1b89d2346a7c2c02f1f09) (q (ReplayFast.packedGroup 6 0xd0431386590ca20cb430b4ca391ba236421786cd09ea328c46685cb03a20d9c8998331064a23844448a5f119d328e3bd886711ba10bc36684770b3216d41268faf1d42222402d8db511952a9631386ff22fa239446988c9041e3db4433420f8062083a469c5891945083e23d86ff09ba173c2d68cfd11ba238c2cc825f0ada2f444128823154a26fc57e8157228e2d2c32d84ed0a0617e446c8617194a3c3c336842f1fb21c3405c841f0cbe083c02a81af11a6232c8368126a2fb144c6dc4cfd91c61acc36686b711b62394310c5130b8e18825e8c8e311ba166c63785db0bc2236c2d986b30d6e239428986218c4236e2552c82b104a2a544df808d18960084037805500b601640f288cd119622a40d7826714e10d8e23d8aa511c2460446e859b07da45f453388c90ada00c4130836311c61b3c78885e105e220ac46887c3152a0234625802300de116421d88cd11ae172c2c3862886c723741f6917d14ce23242b6803104c2166c55288e123020d8c46d86d91e2245ac2f082f105fa12fc41588d1119e1f0c54a8611011a312c67e802308b2161c21d88d686c72a94470918111ba166c1f6917d14ce23242b6803104c2137c3789183033222a4784873513ba20b43d585db0bc216cc36188e50a2618848668bd10cc60e8c469836307ea0b9c17e86550c22233a8c1c6f111ba2d2c46c84ed09fa10bc5f280591151460623d83ed22fa299c464803104c2055c0b9817f1152236c05984df2302238c37884fd1695460646e859b0ada1b3c2f0882b104a1f0c4df9181119e0cbc080804b11ae10ac21d8b53003a0bc446851818ada06d48af517d911205e4017826111ba166c23d8aa511c22364217917d119216248bf88d70ad6300c26482f319ba23442d980f2a2ff189c02684e10886349c23280f3019945f646c8aa511c223742cd817904c215b41848f1118061b6446b88db1dc7138488e4a6791aa2a9447083370b1211ec02482610b9e020446e885309ca189c359865714ce0034009801108622b340fc8a771cd242dc0e381d111a206ac4668293074a01bc83f85b511ca1b6c2d684ff1dc6185a533c5f911ba236421786b308f6166c6fa88d7006615ac50e85e11646130424d8823035e236c5e286f100aa299c30b515f85fa1b3c0f550a984be00c446e859b154a23548548889064e233c5fe842f11b142a655288d508f6097c01882e71f2a236c78d815702da22a446c88dd0b3615c41738601085e2c2c5fe81b3119e232c18880b900ce23441c380c118ea13f458a88e30d8e28e278dc47b00623e5446d8aa511aa23742cd825f0ae23c4435d88e50b8e236440484cb11a2073478d4f9582f623742b48f9511b13f0e01888dd0ae2121c2c18443097e136c27188db111211e40bd8cc7119a236430084ef199233947e188d4954711dc5514b918b1623540ab848915b612c427184e114ea22244708341119a030446f81cf074a0a242998e5f119616c411e8d351452186c4724533851216f424785850bea1dec0229029037e018c5c88bd51cb607dc23481d30ac614cc46b90a100a2136c27184e1002206a419d87051f6f184c85445338b0a01140df828903ee074c468856317aa123c5c884690b7a40a447185f50d6638fc7db88db0a66068c06684bc9f6f0b9c0ab877b11aa11c427a8f7d111203ac07a84bc9efb030401b84cf1ef91dee02282850ef6237c2c285bd1563123c5fb85f5037e38ac20b8eca8ef71dec246848911b645f446b4aa18b3a457a3bdcd2f119e0a1402288dd155a22a43bd88d70b16439c56d80511562236455084e1084e222427d88db11c215a47db477b808a0a1455688a911ba166c69788cf0ad610ac8be88db1e1a069c55088cd1d12015400588cb1d9606dc1bd824106661dec30188e0a2fb2374215856b008a0a1455688a91a5e233c27b8f3711b2222430680ab09821f5c805cb5f22a52ab60308aac9d5f011446a83410db216242f0824b04ae2b46466912311950d0647088dd11b218042b488d51d5e11bc23b847311b6235c84c90b90a1a42dc26d80470ab223344648deb088a11b40e5800d002601ac1a088891bde00d480588408683237485c88cd0496238446c8601216e23240e58ad1197206cc46581b5119e42642ad850d09b612f405e86d50ad2173c0d18e0518a203244688341162216d447286df0c2616b42818f07873638a609382c31c520c521a0c3a5104a208453c8a9b0efa1eac752822506820fda757c8dd11b210bc470860111aa2b4436a85691cfe235c2448eaf04ba092c12b88c9119a3c1c4654eaf91c2237446c86010ad210bc46a8ad10daa39fc46b84890b3617845468b23104a29e430c81af153628b43d58fe7188237bc46d84bf111242e485b81a31c0a356c6f58c8f119a232405e80c911a20ce430d83a51d4a23941fb82970dbe0d7c7574ad18daa23742b482e706160c0417a830d1192233c46888890092070405b8acd13ce08e42c588d70b3611cc21585e110561f0c8a984bf15a12a9646e859b0daa15a4130847b0bc220ac41287c3145a2a94444917d06160c0417a88c9119e234402481c113ce162c46b80331d3e23628bec8dd0ad21b54130847b0b3617844158825145a2a9444489bf14621f0c8be88d9006600c46b088d7119242dc46d517d91ba23646b08e9f226a236c46b8619216e) (ReplayFast.packedGroup 6 0x166c23d802f06ce2334126806f011a02242f0815702da016c35988a9119609e45b34d119dc63192602c02f11ba447c46c469f8ef6219c56888df08f600bc46e85211f2a05ec19985890d3e0d9c47188cd00fe1bcc126806f185e1cd44168be911ca344427084971e5d2b4614385851786234483288db0ef6219c6028ad122193016060802f0dee1bf44718e6d11c12b4646e848711ae10ac83288db21e61dec4338479050e16145e188d1018205ec01785f715a22ddc46782ed01ca1d144ee8b5f08724544011856f010e238402d80590666189c6628e7b119622a43428d9c95a30a1c2c285f70b2e237424388d70856419446d877b10ce11e401780050002000c46c84ef15a22d7c3e58e9f00b6016447088cb11520ccc66283950b56084c87c861695a3419446d88d909de121c46b90f308c61dec43384790b7a0a1c2c28bc311a203040bd802f0e8a1fdc6f290ef0a5e0b9c17688e11426233c3138ba121ee239435c88e28e27092412a8ad0841f083c21f803111ba236421684c70992127c4708889154a233c0da8b0b08be1c4a552c32f163e237c1b188d50dfe2bfc5f586110ab22a92107c2e7180a12fc46c84c7099223844448b1f11be0d8c46a86ff15fe06945f58f3f0ab2234476382eb11ca233c308820e980b00c446e88d9085a3a3c5af89b10f861cbc3b7808d011e01ac010806f03ca233428681af0aa606cc0da85cb08da232c467845d00b2122c3eb88a911be02941cd8363057623547f882671809427684e88d708ea23742b9836311be096c018817f21e222248798fc11d2210fc4d887f705e21cbc8b388d10d662eea879c4c111b143c60bf825b0612133c21f509d86c6163446f4e4780622374723909d11c2161c88e844311b6118c24388df04be15b4854888911b2189c25e8fe10d6643ca854c8dd0b0e110c24388df0b3611bc88e88db066a37d421388d917d6438427786b3115201643e3509d8c6a4274243848511be3e5446d509d93c6222431a8e470886160c46f90a91f2a323c78dc1a511b5391e27084e311c2278c4444dd7844e238401888dd11b2375c46b84c71f81375e4f18c95a2522222606c8cd048a072c01888dd03ca06bc0d981b51196233c606822711c130361c788dd119a072c12280311a060b9c31a81c9061e234444480b71ba20aec14e8209042a16ac30944918062237413a8281119a232c0e581b31929089e46c88dd1c86189c2c08889006a1634860841318d216f446b88db10ce10bc2b984c908f213bc747817b19f62d7c28287450fee2e84723852f11ca233c35c90f711c5027e04f88e10c4e1dec46488dd0ada23646a28f6d11ae236c2cd842f007211cc2608cdd086e28742d987bd0f861acc360876f11ca451c28c90c722ca173446888cf119a3ccc8408888813f1dec464809f038e072c0e688cd11a209cc2e5807b1819027e6eb88d911ba18043bd88c90ada32e40d981b51196233c816827f00c642c444481ff006a3f642658d0311b61dc40d3848d21722114248809f119a19242e8806b044d375e3bd88c9060a0c3c4678f33111128be3e18cb293c7020401a830f019e23742b881d921e2235478d817b02da236c454909d11ae014c269842b1f821ef45af87c30e8a1dbc51789e3139a347c071825111c602946eb88ca9e3f122c3808d3a945f23740d781b3036a232c4678067017228ba78dc081006a0c3c06788dd0ae2076478d88df1f86235c02984d308ea3f045af89b10f861d14397876f01ca039c00f89e3014a021c0d784311e3d43c601a830f11ba15c41b1825b02f2237c6198fc30e2a235c2698fc0a13b136c01a830f11ba15c47e1848511be166c23d8f1b06c6097c0ab88d51626239435d8d1d03d621042a9864909962362248c035061e23742b490f111ae124426d909d0ee220b457a8b13047223942cd86bb0bc143c601a830f11ba15a446c8ea90f861dbc70188cd091a2e9284ece031e1a23327ecc8d911ba15a431a860106821dec464830f006a31e44208843162a2d7c5a68d19213a3de446588d71152011c6a44f9588ee238446e8fd9111200bc7ca830f1192319446b88d9213a26cc7ad4fd991c243947ec88d8a1cb0d8c46a825f04b245ea7ecc4ef11ba10bc261836311aa11dc2cd86d30ad217843e3882b104a01643e18a2d115245447f390e511ad319665f88d920da1dec43388dd11c215a4026858b18ca233412690b711b6120c3698fd9111236d46fa90e11196109c45484f700b23f427ecc6d311ba15a40178fe0997f238446e88d90c0241b43bd886705ce0cc418c83251112033446888cf018200bc26580ab01c61d143a48b5f108a447c7f3909311ae236c5fd88e48d3f328c34f88e50cd232fc46b88dd0856328c34f88e50b8e11dc2cc86690a323f5c46c8fd9098220ac7d7c7c322a532fe2e384e108862b6c231886706c63f5c46a4ca391ba159c2b5856911ae238402684e115b61124433801106c645fc46a833517d6333c20c8e688d3f1b3427a847711ba166465185890b16238446b85fb085613348a987bd16be26c457e8841104a32fc31f869f0bad328e36684f508ee23742cc918121e220ac5188faf1946236427288d5219e2222878c5d70b6a23348788fd991aa3abc7ec5181994641b646a83411fb30d8c4334faf8d26148433485cf19462354383836310ce))) (q (ReplayFast.packedGroup 6 0xc2108ad7058528ee04f88df0e02236446e86010916445c46b856f099210bc28685bd10821f5c05488a91a6e238c8be90fd11c9089e01b88dd0856027c46f85bd21e611c446c84ef044e23842b78601212e3b9c3de8b5f11aa1f6c420869f014a02a446488a9061e278c7198cef10ce186435986c90d7a123c145819b00c226bc47188e5070e146433b86aa844f2364067809f11be16f42c08d7d044e232434f864d01e6074446a886711a223340be82f30a6709246014227813e237c2de8d7d038e160446c84ef08e243cc46e842b044e15cc74e88d516be43c40be83090fee219c2978f71091e0d8e359903c8683138422141f3813e237c24781f311b60d0488b88d686830d040ab81f311b603a4444803711ba15bc10788c9061a42e446c88cd1e9e39d21a0c1f311b603a4444803709a623742b7820f11920c3404f88df1e8a233446c8e750c02353a107c09f11be123c2de8585176e38fc37a85b10a663a220f9c09f11be07cc464858507da16f446e80f311b22344217860105ea083c46b856f08e239fa107c09f11be123c5c8914283e7027c46f848f11ba15c418588d90c02130c64f884110862c5451881f308e2235c2c19129008e439c4448a81006a39d446641f391b2130c46e860109de10bc04f88df1cfe354c64a88d6813f083c44480e911b6027c46a83630db2219c51d8340813f083c44481f3119203a446d85cf162e027c35986d30d82219c47088e51c8e189c2e38519092e44442364a3b9476235458bc8dd041e22240f988c90ada03a446d84770b362364217809f10ce00c4723825f11ae43cc50e409f841e22240f988c9205a027c12988ca94772374107888903e623242b680e911b611dc2cd836304ba219c2f0882b0f8623646a2842f11ae43cc8a9420f841e232434f88d506c6219c83685891946033c46e859b1a8a189c46c88d7085a132401b847322a626c44128eaf11b6143485c84dd119a12f412580cd1c462872107c8dd006a15b458b823904be0974129824710ce235446588cd041e018c03d88db1bbe11dc7ec88d711c210ac879915316be1fdc51d8157033622a43138efb09ee1acc36089b511ca14142e64a3b962e097446a825f10ce083c46d8fd911c200d411c8247119a01ec12988cb00c6377c46b90f311ba15b421591530f861dbc8a38b5f0fee11dc2e58a53021a28ac001806511523bec3598a3b19f92c5e5df88d7162e23541b188671a8a0d025dfc8dd0ada00d42cd85cf086a10ac23988d90992405450e89b10e5e2efc46a820f013e236c43384970d82365c472806b1e5d2efe46e842b08e6236480a8b5f0e8a1acc26483630daa0c245818cd910ce238446d8df111512c5e34f88c91c8e027c433420f8d3e232410788671e1a2334123809e841f1a7c46488dd0ada11ec4f18e4704be238446b84dd0dfe301410789b102ae05b44128b4b115213f45e84abf808a16248914aa59f02238a406c5851c7e3a2455f8bb681d3237407488c9162e237c2b68bbf101a219c0218e05217223342cd8247013e23541a08f271a8a1bc446788d711c606d401c847322bd203658b88df177e03a446488dd0ada236440684df0062097c1b188d51e7e391c46888d7039a10b42408e210ede1f0c21b8e9f093e238455288cf036a32e25dfc1a3034a219c1b188d4962f03a446488dd162e219c7229129177e235446b815708ea096c2b9820e977f03a44648b1710ce00c446c880d09be23747a591290a1a122c47088d70a7e11d48354b1781d2232446c880d11ba068c7a28e451e9644a47bf88cd11aa238446b88e30486072c2b884c700722c5c64d40e983e6237c5df8289034603a25dfc1f311be161402485bd22552e7e28685bd173d03a60f988df0b0a012426f80e901f212ec5df84df009203a407c84b903e6237c2c281d10ac232fc24a8e3f1d123dfc2d84cbf80fe2e7e245846c81d3137c08080e90a1a44da080c0490202003c566480d85ce2e7c4678cbf119201240f988df163e238418082ef11aa20344684cbf973e233c26f82fd05d623544688c65834a3cfa5cfc4df05ce02dc76c8867154a238463288c905f20c2c4688b9f11a9319617384df016e3b644338aa511c2012464e80fd034a032446a82f511a12b461448a678b0a012419b8e3b038231320f9c04903e62354533906d10ce0cdc63288d715a208e412b8acd037e232a632c48916cf138c81b4ad183e6299c433847311ba10ac2cd8ca320da162419b804911b23cb4429862709ca22a4359865709f617842fc87c71046201402e81af119609ec71d41f395a222a446e8db5119616743bd886721ca016c0f988cd194601bc5b388d708562ca427d88d896cf1dec43390e518ca138c8544ad1866201240598a71832e275a0f9c77b10ce0cc402481d104da0d9c0f98589001e3e5478d89d68d3f1dec43388dd005e2b4446f847b0d3e236c68888d7085630143de8cbf16ce15742c488e109a623643008f85208622a40d78d9d119a09b40f980010006408427684fd159216b453888ca9b3b1a7c46d8ad111be344446b8cbf16ce162447084d30ef6219c23d8ca3180a23647c288a9033e26c4412872f11ba166c017824d00de02242f08d8300b61acc47188cb074209e42124cbf866632fa5b3c77b10ce2b4446f8ca30d3e236c68888d7180a26c4412872f11ba) (q (ReplayFast.packedGroup 6 0x22642c6901d114120ce21780c70196224c0e682f11c6e096c23c8d030ede1dc43e18a31152a20b46b088a3106622842c688991c8f130468748338ada20ca71bc0c71c6e218c3b888df105a228412e8477203938de1f680c70196218c44988df1c6e09744504c9f8c02327a71dc035061205f486789b71bc927f6121898b129a26345e989fd1d4927a6121830b098629ac4f48c9e9c6f073468182f105ee225a711c1cd10fa15b412385b5077e17644128821137e1df4840822b10c601cc503ca07013d375e56487bc9b771f443db84329b3b12142214d75850a2f0a304c1b50c110426084809e9adf29e45af89dd0ad6120404685e10046153c21d41eb84a607aa59bc2610d9e2cda6abc04922c1353e2bb80352279352e74887f68a3f147c04f4d1183a22f1a52ac03314a92bc613d8af099fb05fc6324ce985ce0c3c18688f91daa259a65fce0304a616e42ed4ca3850e2f0a0c6c18d013d171613881d10b89203624785bd10193256247828b1aad31be01c857b1e8d17161f485c498cb01bc124808c98c717b480d85f4985b355c04f4a8f808606545474c2b88e205f436884f51ef906260c4809e981b210c5a68841006605ec3fe8aa4980b1624668856319c5144e28990be97a311d40198f14977f0be417a82fb05de23e44b3889f127a16141438dba97230a1c5a8c5851785145e28b809e964f014c00a4b178af2094c50e418b8316027a580c1d115c12a9601b84cf01c928ee037802f049a120c04649e38b8a027a472c15b1b59238e1998049177a370c5bb8419193923860058eca91bf16f424790bc8c572fac064855d0c5523762e390c691b7435c04f48d99f922c0463748d78de6184432d48d58b9609cc03d8d6e846f075411b48d19856027a466c64110822c5412f8031185a2332467c4d1006a310a466c47b0c822a34420845f1ee50b5e26e8581045b2c7c37d8627091643042de8b9f097a0b5c2fa822d03ad17262e483e49197069419a8e9b17e923260e89132814f05bc05348a9813e07442e58b5091130114433cce9013d1dee31991308e27072c713429f83aa0f3431982e51aee0a7a34fc31903a618cc02480c91aea2ba40e08c9d08122b32248cc8b03822ba2107c04b21b212f4008855b102107ce26f8c6481d316ec86f409f91ba027c46f81f310ce1a7c464871311aa391c24888d70472091421585731bae23343de820f11c203a417381dd05f20c1468f88d1119e238c1e69026841f027c46f871311aa083c721888881d307cc433809f11be1c4c46a869f1192375c5af884111ba391c46b8573041e222407488db21e62a940f98867013e237c38988d50d3e232424882391bae2d7c4208245119a0944465820f111203a446d8e4711ae43cc2de88dd0dee16ac4d785f708ce118c2ad855d0b9a08dc47288d10d7a186c5c547138d3e23240f98867041e222407488db013e237c3bd88e11d5a0c2c7e188d6892312440f988670d3e2324018820f111203a446d8479013e237c46e8e4711ae10ac87985731d223a3421f87f713620b9c3979167189637043598059119622a40cb9100892307cc433869f1192083c44480e911b611e446e815702fe05d446a88a91c8e02cc46b842b21e615cc74687c30ede12444eb82e7064e27340da88ce892307cc433809f11be1a7c464820f111203a446d817f11aa391c46b90f308f223742158e8d0f861dbc2b98491181a1ef40ba88a90166055c0028001070e13b456488cb18b20e5471b469f83e6219c107888901d2236c04f88df0b0a2f3c46b87130d3e055c0bf88d5050e2b4a389c20f1112012404f88df0b0a07cc433871311aa0cc46da8227119608fc466469f8d3e238404f88df041e22242c28bcf11ae237421580e911b643cc0f988670ade45444d8872f16be1fdc01991671b821b5c4658db511a91dee0f98867041e222407488db02fe027c46f8581213a232402487130d3e2f3c46b469f83e6219c04f88df0b02083c4448049066e089c466806f01d2236c23c88dd085643cc0198e910fee0234396872f136210dc2a2885311b21acc2298df6844f09c463141f3841e222404f88df03e60c8c47041f3844e2354107888901d207cc46d4227841e2224021809f11be123c07488db11ba1dec81681a1228a0a2c46488cb1e8a352c2b38583155a169c0d988cd00aa235c45481cb047610ac238803909ee2c9c0f2420f813e237c46e820f11b6089c46b84870b06439c8938341097e238434f88c9006a0c3c4f18867008e236421784ef0c0228ec46a828b14562ab40ab8cc1115128ee04f88df041e236c11388d7090e160c1a088e10d3e23244f1886703e71b5c0f9469f813e237c10788db044e235c24385830682238489385bd0d3e235436b88d903e612cc0798867213e23443fc88cc841f027c46f85bd0a1a083c6be86272235083e46c809f11be122c88b88d7099200dc5cf806b0b7a2374470856f1476232434f8585041e03cc46a886711a20c340bc8d3d01823ea251dc8dd013e237c245911711ae23842b788d9061e278c43390b9119a072c51d88d503e6090c35f86cb1ee22394471815702de2dbc27e88a8947723844f18867061e236446e8601013e237c245911711ae15bc217850d0b7a2fcc38081a718220a2c2cb8df309da28ec40781af036606d446588cf1e3e38ac1c790b10c26) (ReplayFast.packedGroup 6 0x86c13581090411470e1938dd096bb055c5ae819295730e5455c51c184ea172c8c5858508ce2fda5c2c1b3170946fe2d68c82822b056c5ae4113822a044c5e251bd847208728ddc25f186146e60e68e7294b311dc3698c7914b23bea8dbc1cb1f9d40ee373903aa36b15c42cd825f0da62f828b4c4790b3609342b486d322d146ce37f84dd1695369e1988da6a36316144ed51af80ba244a83ec3ab15ed2c6e23a803316353f1601c825b02ce01b423a89ca975f122c7e2409f975e027a28ac515013d40ee81d809e969f2d3c04f45c58b8a027a64acc95013d237e46f809e98f731ec04f4133826641f285ed0bd013d3eee7dd809e8323064404f4aef95de027a074c0e9013d443e887809e9f673ecc04f4f9d9f3a027a75dcebb013d1446288809e9eef3ddc04f4d5f9abe027a3c6c78d013d30d661a809e9e833d0404f407780ee027a609cc13013d3da67b4809e82ab055404f4aed95da027a1f1c3e3013d179e2f3809e9ea33d4404f4ee19dc2027a57dcafb013d303e607809e982f305c04f46318c62027a708ce11013d30f661e809e9b3f367c04f4d899b12027a6b4cd69013d2aa6554809e9a47348c04f4c199832027a61bcc37013d204e409809e9837306c04f4c25984a027a086c13302190316062809e828f051c04f414b8296027a0a1c143013d05060a0809e828b051404f41498292027a0d4c133035106ae09981aa87a70f4c04f43df87be027a0c1c183013d064e0c9809e835b04cc0d643eb82660faa03fc13300fd0f9e1f3809e8197032c04f43db87b6027a1e7c3cf013d05360a6809e82a3054404f451b8a36027a28ec51d013d053e0a7809e87c30f8404f43c98792027a1c3c133070d06060c0809e80fb01f404f415382a6027a1f4c3e9013d063e0c7809e9423284404f40cd82660332679c28312292e3e01c86d7061633ca3e0c47108561b5c2b787c1171d46b6026858b03ed46ae02c88aa830f061c04f4a1b8b3610ac2b58473143546a60bb89728123024423651a7861205e47884a15942a027a23fc03f08fd3a062d3805b1d0146962158e9c87af0f5c04f4efd9dfa027a6b6cd6d013d2bc60228af0a347123c5db51a19c5609fc1ca8005043938e60df89e4975f12345d74c23891638e259bca81001627922ccc599166d145628a8c22a33f0c2c36a8d1c96930bf45a4519d804630ba827c023003a27064e08c2e9f07154c827477780b606dc3bb49c98856134c2b781791d221d1422089c91f0626c406f82ff0e5e3c240584b2d8b7a16045964d3b850634ea557c1b3155d466e26684710dae11044d98b8e9d03180c740519985ce2f5203cc079013d33ce2b884371dd21f0c2a98cf283d706cc0f551978076097c0bd8be0844f16141134eb59d6a027a739c03104be340a58bc4cf08ee1b347398b171df6017a762c0a91d8a353a8cac61107261bcc346517b80b2378c8bd4fb9810e1cb43978bc515ba126c7dc519380b608fc564872d0115464602d823f17c9124e249858321cd463e01790f893a701bc01881cb048a021c4e98be4a31b1f6c3a080de9477011c145849300c2066c05144f382f628ea02bc4f300ad3b361928ecca1bf176c86f85e0a31709b40e88232a31318345504b6996d2027a812c19b072a09fc19490b10172070c81282ba8b4b06cc2d2903ca30f0cbc58f51858ae60c2412d843e9d573aac04f51818c020c343ed91811961460e2d589aca30300648bfc74101c145ee3968c4aa2cb01641b980ad0e3e32f2879c60d05fe43ca5b3c04d16cd458627d8f14a2bf00bc8a3c06f0e8544f6300842d0072131c3248841162a2d7c84d8d02a26f00e426483091ee200945d1909a94331b3c2408b370bc2008c50c4f2189e63c82895c42d0ad6130450dca1b086d448e3068e7ea23716f4243828717ed4446243910ca1f3183417690f3815632c2388c711160943c614386fd0bee109488083990b61188637f8620a1cb134c17d80e2a1bf1b042dc50d781c603940ac80b0a18f1b6485f4e639cc60b3285fc25d08ee1c4470350a982b2330284ec42f08e2391a584c5a7036608ec584506d85f2186c35f8e1f156e44d263fc6bb09de130c7f3850708ee31fa835c30b006a058c7d3503f8b2e40f640290b2988b29d42fa8505188934062b887450e922c544228d009aff121c2c18ac697c311ec2f08be110561fdc54a8d7e830b061404f4bd382ce2f4a618c03113ba2c54618447f84b60c2c2b8847f099a154c774502782fe3322810c42b08f2133474689b1104a166c12f8a4ca03b091452a500f86523b3c2d7900e9bc713ec02c8bc48e8705e43a18de2818f031c04f501b898617fa7ecc74101c53f0e05487da9f5311d474f4f958de213f40cc8bf49f231b5c7c3c56f1cfd3e0627e903e96df13f45b74f7380ce0e840df821a9e37016c4234ee781723b9a78ac05916563c22773c1c1065a3e1a5b8c19d16e1086603383a104313b6602e8d84842b085400582189d5f01640b98be49d5b06cc2b888009d4b094c0d98b229d3711ec02d87ca9c6f07341788d02906711e412d8833013e10bc71b80c91d363ab48948ea51f22391a752c25b1d4a2522682c1cd05e23412756c25b12a23a960e682f11a0a30ea74dc47904b61b642cd856d0bc220ac54a8c3a9c6f11e412d842f18761cbc39a89b1105a277c6b088a31c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x177c5f485b31b462482398c17f169a28c466a852f225a226425f8fba828715a42b6856702821acc0a188f7131a1b6c3138d450682264443d846f08ca09842b280f3038e07444a687311249050e2b4856d0ace0504359814311ea260c23b86db0c4e35141a0898710f21194130856501e6071c0e8894b12461cc61d485b50d45050e2b4856d0ace0504359814311fa11dc36d86271a8a13841a0890110d2118c8e58261097a02f41d080c70196222c47684c505e60ea439883fc874301b489683af0a0e2df20a1c5690a8a15242b385cf02821acc02687570e1211dc27785c70c5a146457080f3038e07444a9892b074a092c3ea888123963c540379193118624540df83a10286138c0598d271f7602f45018103021a04d43318a010d621e941a88a3f05ce0ba415d8940940702cc1d081bf00ce0e94359812f024e19f434080eb058a3dcc4a081ff05d2280c553414392a613bc82f88a30a5e03040a147d58b8e122456d8aef097e138c0b5852f1146277c1798c488eaf01342b381410d661b6c3138d4509c20d04694846f08ca02f42b280f3038e0744171867f110a218c43685b5075a3eec12586a780e641fa33fc627068211942b281d1038e11bc36d85cf02821acc130867f114e223c2da83ad0d4701bc83f467f8c4e472c1a084650aca07440e380f3009a34a405e88490022003423784e11a8a1b6c0a086b31f760cdc6678cd11aae01b4149867d0cf619fc0d5812f1ee6040c0ff8a37123a24bc1d3912d0cdf1d5c09a42e3898a0b8c27790ce85c705f43fb8a7902862214436824b17d1050e3fa8add0fee27740178c651c2a0bcc48e41418d66258c0a0896b0de21b6c377862712ca25bc4b484ef08ee050c44b84c505c6159c2b5856d12c223c46a2834110ea11940bd85650a5e07443fb891f13ba13ca171c963098a11dc2cd842f05c6258450d9153006e06b411c87bd0f762d7c5b285070d461a9c6fb87950fee16cc2da805508a6247c0ab817b00fa21d46b68a2b128e011406088f1039a2eb2171c963098a166c3138d450b0e0d0443a8465005e465c2b28fe111e20744126891e8287189c4b1842f09ca3eec28382e311e215b40a181ad05ce2584769804b0b0e349c30880c9126a0bac4a342e389ca189c7dd850708ee258c2c4804905c615ac4b08d451a4e21d405e80c9239601b44a3912d07822df2171c3370b1213943138fbb0a0e11dc2cd8963085e06b44b08d45199e21d411c91cb0bc229ec89641ad88ee13bc0d6414388ee258c277842f0ada050c4b081ad898233fc8a941438ada166c3138d4510ea097c8e58f108283258c359814112ca1bd436f896912de15a40a184bf098e132c4b08897216e12143bd88f10886251c17c81cd0ab6186c89a8fbb10720f040618f58828705044b286f512d215a436f896f12c6180421786b30286225c3bd89470c3618fc4208b1516be29e48a98961216e012c47882f9039a346446681e3121221d454b891e828705044b286f512d215a42cd86df12de258c300842f0d66050c0d688f1216e258484b8a1b1cfe00dc3de823905ce0c1c5b29043126a16d40d7891f159a42e400088751bc6096445b89091b1e19ec4d641ad828615a44b18601006a0c3c3248841162a34746a7825f123e42e443a41438ad214344b1847b08e621d44b090b9213242dc26d891f0ab623c425e8035061e353c05e9106828318d44b186b30a4213bc261814108e211e423b896110ea25a48e988df0dba44a4035807b12de225c8e8891e8283258c2618601085e1acc8e287f70fea2d7c53c8a2d212e25840a088972252012c4b4859b0ad23f9c40785e105ce06bc0ee8239159a23c20a0c963085e47143f984ef0cde21d45648909098618043fa87d5014a28b456e87f70a421acc067817b015602a48778935116e251c1cf80670c66471c098812f035a05040a191cf05ce0c3c17181d311e1473e4b184c30c023f9c32489690ae2460c13e88f0a38f070c33e8681058a26b41738313047230c4478466f92c6130c8e287f716be425c4b084ef085e18043fa87d5014a1fc45008a2d0a4218d43598489008e471c8e991d5112e02ac05491cf126a19bc45b51d592c6130c5af909712c229e4300842f2252138c4b48adb0b3615a47f3858b101e17840ee88f0a3a712247978709214212c484251cf92c613bc21784c30c021fd43ea80a9116e060c359806b012a01ec48f91cf12d21b744b791d1878635528e7c7f5145a1fdc58a89630c0210bc2cd85691a9e3f9c40788f105ce47360d78acc8cdf01841cf81290262026c081866f00d611ac234807900f602fc48f813507460ef41e1894712de18cc35851c7808e12240ab91c7112e05c40b288b7239301e459c51c792c644a44eb896905ce3f9a8e2c963098613bc35985250a5e14148e2896f0b8e1b743168969238e25848e588750912472485e8a7502ca057c44b88b709c62a3c56d858b051d472e0b4907509c63eea8e4c15712c6122474490bd14ea23c40b2815f123e225c45b8aa305ce3cb28e3c5690b36258c26184ef0c0210bc84b8a1b1cfe1ef417387db178a035c0898083112e22dc7968874a38b1acc4b184c309de14bc0ab85250a42180431a842f0d26141c38488df10ea05d483a88b7225202cc4b090970ade1ef473f8ac905ce24244eb85ab00ce0e84002821d024e) (q (ReplayFast.packedGroup 6 0x189c28d851f11ee01dc2c384e1180e19442b28f9d065217e40e3894d0e6224ea03bc9892076264428f88f70ada1adc4c7859b12fe10bc28d85cf12e611cc01c862b113a132459f8cdd127616d419488d7124a12d403e807721e9147e4c4859b12fe10bc28f89fd226622744b981d10ad611cc01b84c9206224924fec6b313fa146c88789910d7626343138333180d27f62c580f3129a013428f889d0d6625fc0668d29131a1aec17d89910c5a146435787d510f61224142805121ce028c009840715991f5623d8f93138a324a28fc6b30b36173c4bf842f1b6a214c79b83310d3e243c4c6887b129a1b1c35d847b131e264431685190d561abc28f85cd0cc60e8c036892500fe256c0e78f2f0402125c11290e10efe378c45e4773806600e443d8f3711ed18ae359859b12fe10bc272833510a6196c47b85f90ee6235c49d862b036a25341758b0a8ee7263c35b89910a323f5a398c1b505d632e233fc97308e615ac2cd83ed03c618d431384e51f761c1c33f86b30d861b3c4298991131e23dc2e3851915ca1aac3578039017a032433183a3129a0fac71b821f0ece1dc43ca882d1c3e176c30e85b9100e20da33fc70703c613943138fbb12e611cc2b5859b0bc220ac54a867f10f600cc61d467f92fe10bc4b9856b0b3611cc3838a1b09361f1c02a849f164606bc2f08a790f56078c27286271f7610c4021867f002a264405b80b315ca24ec45e80c916c60ba44a6470783c6092c12b825d04c2249448788f7157e21ea0f1c97f085e263436a86010ad2078c218897308e611f473f825704ba0984180830d121e23dc43d893b113a018c69641e3931a15a44bf86010daa166c0f1887b08f6098478c85e1113a20ac2718a950e0e162c2ad88f71f7600c461d47078b361b542b4826108f6178453c87ab104a28b44bf86011e32227402584e30886118c353894d05ea393c5e980c68d4f18cc0648d268687073c1d2907e84071564232844283c726342b4897f0c02166c0f185b30ab2172c56d892509c6429444e8825145a37ba0f1c047091226340f188f700a2162c353801313ca24920f1c489217a011c4bf898d0c021b54217859b04ba0c2c0f1892500f629d479784b1132211141d7800d1bbe026c1348157121e0ff475687a883c72634185825d091242f42b4897f0c021b5421785cf00e60eac0e58b0920d632e4487889d035e06d4271893b15b6156c3838ba70f561eb458a8a6f14f21d747018aa703c600645b981350a0a142425e87e901921dcc4fe834304051c1e2718adb0ab612246f58063217a011c4bf815702ba026c5a990d9117a11a44a680bd02520e6c836810d0262264427f86630d561ac433e90228d4f122485e83ab0ad225fc300858b15b603cc271894d113a0bd46f78163203111f62638a1a85c7173c35987090e0e189c0a082e31322050c23e887b1a8a10c44b9867f0496095c12e8925121e2afc47b467f88e625fc217859b0bc2286c53c84bf0992127c24d87ab113a2c8c3e38fbb008606bc02a83af002a02dc059893b117a05741b983fa88fb25fc217859b08f609848b0867f0bc222f44158a79152a1eac23e889d005e05e48d38c6511ee24942e5913288fb189c2728fbb01660ebc61d816707fa00cc17389730f06161c23e467f8b3609842f08a790f5620ac54a897f085e458445e86270aba19fc44e84e51f7602cc1d78c3b02ce0ff401982e712e611f43c1467f8b3609842f0882b152a00bc0bc91a718ca23dc0e8892488fb13843138df51f7603240598013075e059c4a683fd07f60b9c174835f149e24ea171c5cf0e121c1c31387d508fa161c1a084650aca11bc6a28435028218d4359814305c61ec450188790b361f948b585e109b220ac8d38a9511ea13cc0e8892285c7173c38381430e12189c3ea847d0b0e0d04231846508de13846a281410d660b8c33f825d04c221a233fc4ef0b3615940e384bd0bc220ac4128821146226fc3be90cf0cfe1a9c897873110d2218c43890bf1f751cc68e5912d1f76222c44982f11ce51a9e474873110d919fe0e3821f0b6a0eb40eb822b00e63e72171c5cf0e12189c38387d508fa13842c3834108c612f405e84650aca071c2378d4502821acc07981d105c619fc431887110da3eec1d4824b0b6a1a9a3eac5cf0e0e050438486b3130e166c23b87d512fa44ac125825d125e232448047d58b36173c3838143130e050438486270d66161c6a284e106822214231916b097a131433f89010e6300c4419447d8b9e14840a086b30d261c2423e81430e6111f62b5847d0faa166c5018a1b0bc212fc267882b14f2226c5188a950eba1eac7dd816b075e141c707852b16e60b9c27b8c3b11763cb443c4a038496097449188f51193172c46447d5898210b423e856b0b3613bc8a987bd16be26c46fb87f7104a0154867852f1e42175c2f0815702fe05ac2d985b5047209743ea913303a23d7443647d5911622ac43484e51d551d5e2c4913301e6074448e473192e2166c23b84ef14061fdc53c85e104ba098447988770b121f520a1c1410d66159c2b585490ada15142b4814312e225cc4bc88f308ee13bc36d862712fa1cc443b87d50eae20ac5188a03a19e22642728fbb02d644b23eac0450496095c4908e3912151d5e23b87568e63189c4b884ef08ee09848b088b91dce24dc398882b0eaf) (ReplayFast.packedGroup 6 0x1bc4c486570cb21acc37986e70c2e26440e085b514ee07e44a681c7077e41fc2378481206e25ca56fc97f03f621ec017858902f22b0c4b9804d09c234a481b80bd090e080c4c5913301e609840e8894d124a0bcc8a34ad189c201340fd887b0b12262419b8b6708de189c4718bb9199e34a4769897f2252259411c8fbb1bea2d8c217898b0b36080c0b3801300220b8c8bd91330db622f40e8861709fe16b4149870787362f3410d41fb83f635144b941fb83f6162438388e312c91c1e4c481fb15a231244c541fb913a07ec326898a83f707ec4a680c11a8a25cc01b897f09922624216856b08e611043838b5f12ca1d14697893b0f2302ac17680e283f735144b9898912fe10b402285890642074c53b8af115be07ec0d781c1121e262c142893b0b3a15ac4b2860d01560dc417f879095170704487918912751c1e21a8989085625fc5ab86270b122f4c4c5856b0e0e19fc2cd889d18b63aa450d8cdd0f762d7c35986c30d9e16cc3ca87451322263c89980f30a321aac0e381d1129a198c49283a505e603044ad82c915160a6445e8ee712752f4e191864c96af26244bf898d03c6262c2de8585234603cc359906f12992b0e23a803313122b0c44e8c5b230a23dc4bf8bd3085e0b9c5be8c03086e09841248b5f131624943a285850b7a07445ab8a830182253262dc4c912fd2b0e23a897f15862df41738989085a2eb40198435198a008c010843b13621f0c397876f0862316c6e08d03117a243c47b8cd581663682662c2e7131210b401989cb011a1cbc4d889bf1d3e00744c6833711ed2eb613082550492096c4c5890f124a449447b4ac393122b0c47b8573085a2eb4624898b006616f423a8cc500d6008c037806d087624944d887c30e5e1dbc6e08e37121e2534135c26b1ad9331623a8989158623dc2b9842d175a31244c58033139630bc013872b0e5e28044d889bf1f523a3c71b898d097e25343138e1d1f7603244c883af1b8e04f2561c989175a31244c58033010201242c28227124a01bc2de80f308ea30bc4a6872f13623ea44c6862709ca2ee45338fbb0bd601fc0618ac320f9312621a867e97a72eb44bf8033131205e46018309061a0bcc47b898d129a074c860898b223e12044d8872f18ca24942e58756975b08e4130824904b6262c49288f70b0a34425bec9890ae623dc2b7898d02320b9c19b889d0a9305e46014119931208e408c896504c20954124825b1316243c49288f7037e07448d689730ade43044c641199312046447b85710ada15cc4c6898b0b1a25ca08cc2390ace15244c6862706662f1c1b38561124a093411f898b121e1bf476781bf17aa17bc00180010b56185c1c78ccd1fd204622a4c567178625344bf89890a8e152431a856f0ad225cc4c5804d21b62ddc44e893b09960bec2de80ab16e6418c3a086f70fb613e44c749c583a625344bf8427001a022c4c59129113a0bec06084870c6a0744492806f009a15844e28239049208fc5668e5f20c6259448783250b561acc49d898f09f2297a4e2c02f12fe1d0c4b28b7d138a2dca045c9890c0218d40e8892500de01340e9894d0ac2078c2b4824d0b3611ec4b289fd0bc22c8c415882510462a545168de3117a022c4878db51b0e227449d84cb1b35022e4c4805b036e2b24045893b09da055c6364ac18b16013453c89891582243c12c859d175a109c009880f03f206dc192893a975b111c408846f1ede1592248c58b009a18cc0e9831903f2004c2484b7d8b0a328c4a6898d131225fc30084cb16e61d2442286450c92186c359899101d216ec649846f1c812dce4c6897f09961614651894d01820a1c01790ef01c6055c05280ab12760c948758a9296a700dc4c4856f12fe132c3008281106a21ec7d48b5f0e8a21045a380e90a363e744c8894d0c360bec3224b47899605847c990ef061e25345a888f6906b0a040338c95155a066c00280031e8a0e1c41a8384949f189c4c4897f085e2d4c4b98a4f09fe263c5a384f90002018403380b510f6243c2d8889d08ea00cc56484c90f7a10dc88f8e9d0ace262c47b85bd0dfa0a1c2f74a4f81720e44194862712fe262437988d70c223b9c87b8a4f097e12d42728cc51ba223dc7d6898b035e22742b3855d0b5e410c42584ad144640044a64b4781720e441948989085e3a646cf813102ae066c0cb887b113a11d4019806d017e2d1c4c586fd21ee263c2d18fb900b6243c0e18281057636dc1094b47817e01b40198475131210bc2cd8ea91f7226c402d872f121e2d1c0e18c5912492d4e05c83910652189c4bf858d0b0e3514270834121c2301c4c5887b0406235c2378463113a13fc2d6898f097a00bc27c8b631b3e03340b0862916a609344924b63800200346454b539312166c4bf842f17ca334c02a890f18da070c20c821c957f05b48bd4a9789c2161c4c4897f085e0cd40258dc321c2292c45e8a3782ae45ea08bc9890b3625fc217856b08e6286c2f084bf0992127c24d882b1046227459187c70f862a5457e83350ee601547298023022e162447b81b3036a243c49d902d016e235c43d84ff1bc628da08bc98917d6238c6e186f311ee3ccc05b84ff131e06cc43d8117121e28de6e488bc80ef26242cd897f085e1acc03b85b30ab211945f58341113a25cc28fc037099215ac7fc40778d66262481d899112fe))) (q (ReplayFast.packedGroup 6 0x201c42786250d661bb4370897f0b5a261427a84cd09a217ec1ea89711136248c70890ed1f7601cc46c8b2507ae19841b6890c8c4b14643f1862d097e12f405e85c70b3615a46af86af0b9a1fbc06683a30796248c4a5895900e6073c1eb890d0482080454282250c7618dc71e878087af252c3e887b70b9e18d43f1902d1b6a21e447a81d715e62b8421984350b290da64c385c70a3218b41b48d5f0fde1894061894a86d31f8c4c385c70a3218b42cd85690b9e1bb437086b30b5a1f443e9897f130a201c42784f50bf60f547088a1b1732236459283d712e2055c330889b09c6012c1b48a4b12713846491824d048e090443c88f5214624321eac62d0ad2087c1ea85b90d62175c32e90b510450f5e5cc88d902ca19741eb86b094b3056409a4a27891a069c702827f1dda3a24858833c8c4b1f8c31685190b9a171c35783cb0412357c08683a30fde36e4355859b0ad218d4491894b12b201cc0e7862512fe1b4c50588791c222a14486806304fe0e5c10990b1037e24e447a902d144e180c81c889b14b222ea542c24104022a12708c7e312fe282c43c81cf0ad2140433c806103363d7c09388f501660be41238f651135282e0b491688c4b1f8c31685190b9a248c2e387ef1296073c6af80730d5e0f2c4ac83a31b72166c70881a509be282c7028df91b7e13b443c848511760164126862512e138463d8873712961f8c2b480cd11362fec17d8971085600dc8a987bb16be1e543a282c90532435a2dfc5bf213d371e69788f29b8300d486e4af380620be412f8af28a2f1bb428b8d5e94db010c5364db7848a24ba579c56d15e536be434886f036a15cc7e64da39b4621ec0ad88bc9b4705a40af88649af323dc0e5892496d301f41e98b6904e635e262ec50718b9309e18784cb006a309a5adc571036a2e1c5ad8fcd1f6936863098dd09767091c59a458f8666163c5d94d9b850a2ab26abc4df0a1a122c7bf8f569a4f13745d74b9d861a13445ce4d2381820bdc6f24d11806a03047588e3699ff180482e4cc596be28e262dc32d1d6d2bce0e68af29893340c4f78e6e983315bc185913c982b00d43d587ad162a2d347d18d02981327bc89a4bcd8d662ee63089076829b0534708810a972b095c5ca4b679fda0b7a5abc17d1c492d462b587fe8b77162426e8e86892b12542c285bb0dd217d21d9c66307d5041e09b813d0766041a59acb351a05288605581b51441013e0c4804f15512d1e24784df034633d256fc475085210ea568c30903d11c7638e8e48953b01e4609479b874e0f044b741418282259a158c0bf073e0b9c35984ef0f360b0c158894f12a2254c8c0856908ee37a23cdc39f0d6613bc33d867d135a04bc08181350ebe28044ef8a9c85630b9c277829705620b241a7879b0f2a28c454ec7a50a5e0ff423b8929047a244a545c1d100fe0114233855d0a42158c23481d3019a12f427584470022004c87384ef038e11ac035905f05123a2c72f8bb703fa1acc173841703520cec4e281410cf61b74340839f025e0b0c081829715160e9c1d78956951702fc6aa8135153a255a4e2c9c50e091ed62de846f0fbe1f8c3da847109de113421989751a8a237c02385832252449c4ca905f21ce111c44f84b309622a040098011017e05942b29085124e39640e3806b127a256c47c8d2f05123a2c72f8bb712ce06a435983ab1aaa266436e89c59f6e16c24adc035061e3bca2cec043228912062b081c7061e262430080310bea1acc324884110862c545a68d03168e3ec412288bd124a061469143b1850e0a144c5887b08f60a1443d826d124a01bc4c48287131609e4487859d023226342b482390b160ec42d985b513fa264457085e103da20ac02d89c5152a02246fa802f11390ec61368925092225340e7897f050a21ec0378989050e262c13c890f0b3a04644c685690472162c2ed882b10422a543be822b077a0efc1d8899112b612042338ae121ce10bc04544818a3a30646b4889d1b5e22f20fdc2791dbd04660fd887b0232259456f889d00922b444b98ac302ae059c55441198232262c4bf81fb10f616244c488e306660d9c44e8925005e1204037824d00060004026897318b611d4216856b223e1ef44d8872f011a055c0b688bd151624ec30680ab15421f6c48784ed1af52a2e2c488e3113a07ec43d833306ce2494037802f090201344b984750232262c126897f1312447c4d8872f011a05b45ab411992fe189c0fd887b0b1226245a8896511c60ccc1b38a13050e1bf47678a8b113a24942b08c091c8217bc32c8119047e25cc23784bf121e10b42d591510c2e3e145abca4f11792d460fd887b0b122b7c44e833715a231344b98c9d02ae2b0a545c1d3129a15844bf862703f621ec2c4898911c60ccc14386fd113a302472085ef12e611bc2cb842d157e22f48788a4f02ae24ec1768c028903162456f896506660d9c492897f0c4e07ec43d84811316284c14386fd1d9e2d442b08acd16ee30242f78e7b129a06fc49d89730d0a243c1768425047e055c60144818b122b7c4b2833306ce24944bf862703f621ec0178989049a120427084b112e611d4216856b223e1ef43dd89b10efa1cbc6498b57182a2a2c0fc4b578b120ccc1b3892503f621ec126806f038e15840e98f69129a26441df85b5045512062c4833306ce24940fd887b049a) (q (ReplayFast.packedGroup 6 0x22ea119c15702f62b4c44d40218fc604fc4c085bd0ae208cc43c803104da0ee41ea836d038e00940148021039a072c4a589230b820f348978275130e278c2c18971085610ec3dd8a0106d20eec09e850712fd0db609f8981046621e41ea83b90fc615c41b685f30c0625fc3808b9f0916445c612807d12e212fc2fd89228c071f8c2f980e9130e0f5401885710b7a180c44d8cc709a2248c13a807d1ada252c30d8d0121dd180e1ea87e30ae244a44688971124613342fdc245087d17ce1ea80310fc615c43e788310fa21edc03683bb12fe17cc44d912912e2133469e8fc1087e1fdc42089b10f8608e41288e670e5e1dbc4868985010e2d6c2d58055135a24e22f9c06d006202fc26888cf0e8a1c6c69e8432877701b4722848b222e226c4b880bf09a634f48b9436d877209b41198879027e26040ab836d11760eec12289230b4a0da60b4816106d1169603e88d1173e226c0bd897e87770f5401887e30ae207a43b78767152a1e541dd808900d6007c0368c1301d2252c26ac9870c360b421eac46f08ea11e44b8911712fd0eee31a87e300aa117c22c805b17fa243449c828123060e3c0e180b9199a184c0938d3f0f110ee6119887900621f8c2b8813f13020b9c18782f9060a226c4a589392252391406485c1016e25c44bf8d77130e10ac23a84cd086e1af449189b10f86072c03782450e5e1dbc6ea901d0112079445d815702d201540d7839118da3ad487482c484db08cc43c8031027e26043f183a3059a261c136892307860efc0e5806f048a0ee428d894b12b218cc0658d89117601641b6808505ce0c1416f829d12710db60b6817506d3226c722897e859b16f431685191c9509b613a83a300621f8c2de826d0a3623444f1807d1136071c0ea8b9f08da0c3c4a5897f090e186c060817b09a225c46808aa484db1f8c2b885bd07760f044ac894b0c6607548978a0d156a160c486893912e2169c0d982510c060c142158b0a846704fc4c08c95059a261c11983c10786252c46a8922846709b409f8981091e0a2c2de83d51be641ec1b4836d0aba248c69d807b04650f5613682cd130e32543f185710d661c0437b897f130a141c27a85fb07aa226c894902d12e2243421584cd0b490f562688b7484db0c3c182826d11350da609f898103960da44a5828b0fc616f48318971007210ac24785f30b2e41ec2ae8c9500e615c41b68d3b121a08ec5598bfd12b22ad449c436d827e260414587e30b7a418c4b880390856123c2f98597059a261c64a85710f621cdc4c285b10bf61ad4816889b017e134c32488411086203c5a681b521ad0da614587e30b7a418c4b88039059a261c2478c950ae2186c06182f905a21e643ce8b15108a079c2a981b5036619043228939121a1ad42698f33068b34ec45242cd891e0a2c3f185710b7a18b428c85c10dd61aac6dc8f2f0b9a252c35790630cc634ec0358923039e0be41d1897112b2243401c8ab284db3ccc49c41eb8c360f0417d8e62827f0da435d87e30ad204fc28d81eb1136031c16688d10316252c49183d50c360db44128a2d1c9e18fc17384bf01f507ae35d87e30ad207ac49185b504da23d41b6882b104a1f0c54a8a2d09aa21e4279897f216e25c4269834489ab1f8c03c8d2f050a01140c789391556304c301897f1cd6252a1b6c5b50fc6166c2eb85d9222a11bc11c8c2d10f109b66a7824719ed07ae28d85cb00fa11b4237823711ea00d418781ea846f09b445441eb8fc6172c35d859b0ad207ac486823714a6252c4ac861b018207341da82d10f321e7458a884503ce154c320413f86d21aec3f1859b0ad204fc166889b06da25fc28684d51b7625c426d90b7090a080c47a846d006a0c3c03586250c6e248c85c887904be3c4231bc5b50786072c5d946258a1a136c101848508da01ac85b88f5006a02fc0ab816110f23c3457a8923047216d41e181cb0e39135605f87b10e6e1aec3f1859b0ad210ac23984d3006e454c5b28b5f136216d43a2872f124642e443c806d02c245c475f808686db1aec166889b0fc615a423b84d102ca29743fb87f516be2b746e088f5092225c41a2c42b22a50b363f1863303e60324876831b0d3e25fc4b88acb11ea133450d8247124504fe24c874d06d21aec3f185691296186c1e080c306da135423b85070c4a18dc1ea8641108620e43ae879510b20b4416686a9004204f409f815f068918de0ab81a1032e21e445d806d09ee394409e462586d21aec4a5861b0782030c1b684d50a0e11dc17c82ef11ea24e46da8f370092327405a890d10f2055c45d806d027a27e46d644d5819e25fc0d283d509aa0be417788f5193a24e226ac97f0f621f943f1856907ae135421584730c82210441c8b5f0f2a0b44014801b08750f563f185f90c0617ec49c89851b7a02dc0028bdc86db252c06183c10c361aec3f185691136033417d836d0966156c1ea897f07ae134c6ce897087af1f8c5c5884110722d7c3ca82d10052006c0e68b9b11ea42dc4b843d58d7611dc1eb436d8d761f8c2b4836d07aa25fc1ebc4d10a0e059452d43d58fc615a428684bd097e136c5c58971108210ac805436d88ee11cc4bf8de112e10da64c3862d0b8e0da423b847b08e625fc43c89710dda202428b8e05019a2fea1b4c9870a321f8c3168369097e12f405e85c70b3615a42e787d10fa6) (ReplayFast.packedGroup 6 0xefc0da83811a8a09fc19f8329116224dc0cd81ad22561084283824707a6246a1dfc20b0ada166c01083bf066a0ca418e83d5070222444988d45098a00d45118937095a410a1eac42f0c1a200c3e182bd0a56351444c83d5129114ae431887107ab131484343bf872e082c379856d0b3600842178627180e0cfc1c088770c1a0fbc15e433f8d82008413f8425031e066c28381ad117108d611f86f30d8215b42cd862700420efc19f85f9093e12b430683c3046a301c1c0887704a644aa11ac56d0b36008421784ef1a8a08d4129912b0f8e22e449b805503360e6405c884b057e26e409342358de6148411a8501115a22c41c7869087870cd4194831d1122288c49843bf847e1b040d781b503660e041df8061073208d482c832912090efe45688b100c6320211ac6f30b360084030819b073208d4212823922550e06432886b10de0ca430880b91ba10cfe11f86f30d8215b42cd8021085e13bc31385571006211c591880b0ee21f0c02a82530b660af411a88770b0e301c5f5856505ce218c0e3803503cd0af601c909c847f15b42cd8021085e173c29084ff0b5a08fc44188c51a8a01840cd8c6d12f6250c01c84c10c1a06d4504423f8d8215b42cd8021085e181c752802102aa181c360856d0b3610bc277823f1bee118475087f310ae3c3c350852b0a4a055c26282bd1a8a08d445c806712150af643b88651ff6218a11fc0210c0e10bc02a805f0e4e1e8411a887710ca21ac2c384e1072a08fc0028013089108fe2b6859b07da087410d823904ce08245918b25067e06d41c042359a8a22e4485819b2341055630386c10ada166c21781ad007213042208b650f7a1a8457e8fc8827f16242708ed71da6110c35985f908de2dea069c0451b3500860108983027e0af411f88f501a611ec1ea898081a700bc3f1862701a6248c2e582350e6a20b40aa894b063a18a446e81d51596159c2c089871d7602f44c081610b36097c54f85e10d3a1a6c57b4155846a1cbc4df8add0e5600bc3e887b70fc6073417b80c102aa39cc0b08cdf130203942198413099e25fa11ac3bf12960bdc11a43bf81a6248c2e5831d0c5207542c08ebb13020eee12f8c92846b00bc3f180c102aa01b40b08c9304be2604209858d12fe25c42678aa50ae634f43a2415581a6248c2e586270a3601f41e983bb0472097c1288b4f046a2604486855d040a1bf40aa85f7096a16ac73b43bb8fc640ec4c380c1039a034c491802f1a061dbc3b38771169a1e54416836d1302104c2c685a512fe2a944b8436d8b3615b42f085db0d2a1a7416840d3805e1f8c0e5806f048a034c6cb8c9312fe40ec7d98413130e252c4c083bf05ee16d459a40d3848a072c01787e30e561cbc4df8d0305ee252c0698dbb12e2337c270851b1f39034e3f181cb048a00bc39789bf1a060bdc4a588dd130e1cd441689b10e561df4500806f0ae63f040f284cf01a6036c2a8897f1f66104c1e1813d130208ac34d9114847f04fc15e802f0f621cdc3f180211306189c6d98589066604641b3847902f6248c1b689810dfa16341438b910bee19644b8894b0b2e12fc21580c1047e1cb43978add01be2a9417680b100b240ca11fc13f057a00bc01089831b6604640bd83330b120d9c491806f06da26042c689710c4e1bf432c84bf1722252c06090c10b7a39042318ba1130e0ee423c8a55010e08fc02c890d1176061488043b988f23174283875b0ebe27744ef808708ba2ffa1b6c47901021f8c31385cf09e6093439a882d17d2261c28c85c70dce40ec603807f21e90af6010898311360af447a83698b12238a15ec13f0042260c44d8335140e01b43f18e43130211ec2cd84e50f621f943e888070c4e15b4018825f057a135c4bf86ff0a1a44740d28bf5181625c42768559085633745948ec700b6261c48685b5220a248a15ec47b0fc6166c04086270a4205a46178735105a17842ed90df0d661b042d9821f180e261c03f84971ac504fe3d8882f0fc600844c1862710f231a47b68d45130225fc4b8859b08ee10ac2b5813f0b1223d401c82bd04e609fc491890d039606cc1b48a3d170a226c2da8769066a13944c388050dce17e432a42bd90f2260c15e889b066a010c0d08f34857b260c43c8d4512e200e43f18c69130215ac2158f6d12fe11dc2cd87b1105e1f4439284cf234a0da43de8b5f0f8624343a287f70ede018c58b83b9130a24e437983970652070c66686111fd20af209fc7e30042260c43c8c69130235144b8856b08563db44bf84770b361f443928627027e23d401c836d1136133c8d287bd16be1f0c3a287f70ede2c5c4c286f30772377449c43b98fc606d418181e71c06310c0e38b6912450db67998dc286d31f8c0d98253007215ac21584770b36133c8d28a1b1dd21ef436683030c1d08ce23b859b00ba13dc3e388470d6638c209fc7e30042260c63489811a8a25c42b5842b1eda25fc23b859b0666238c0228af11136366c48684cf1176454c02e84f71681008609f89810b7a008447a8585050e08cc43c826d808a2ac2119c13f1302008447a8b9112961f8c832897f050e16142de83d5046609b444d802f09a203048778e6d0e8a26145af86f720c625c42158e0a84db008447a813f1302161414387e320ca25fc11983d5225236d45698971238224340cb842b0066248c2d3919109ee)))) (q (q (ReplayFast.packedGroup 6 0x12c41e0899f0d72267411f8611052e194c2ae83d512a223545088929017e05940398c5c87ab073417b80c1059e1a6416443c18652171c7b388dd1fae0f2c150823e877b0ca435986270cb2235c2ac899d0d723e3c4cf420b866a139476d865b014a33b20aacc6900420af43e1876f16be1fdc3de80390ae6130421784ef0a5e055c0aa893f036a0d6c7e688a122ee25420aac02109de1494282852f18d2148479988a11df60594460903b00f231ec8128d6909fe16bc333884a827f23ec6348868822300840888155085e166c09f88dd0416351446a82bf11e62404474856b0d8216d41de8a6911150ef62628faa857f16246ba420b827e237408881550b36008443488850b122f0c24886c1047244ac43b413f822205542908627004204fc15f84c5041621a419983c1077a164c43b80371d510ef6290811102aa04fc15f8021098a082c43483330b120d9c43688710182219421784ef03820e4405c8ee7057613fc44182a10d9a0ef402a882702ae05940848c00877b02e41c88c6d025e367c0ab8103077a01cc337852e8783008409f85210222055415f84c504162194434859b085e13bc3de8b5f1bee1fdc02a835b10de3b9c27f888318da1b3441f435b8c1a3dd2105c0211a8a082c1998d2f1d96034c45881af06b622e2105cd45004223cc47688ab006e030475487bd16be1d1410582e70652038c1dfc0ab11d5082e0cd80611a8a23cc2b585cf0416239c1ca8d4904fe0014212821d0de616b2105c021085e173c10591890b5e23ac6368391017213fc093884b203e08fa15fc3810466222c15f88aa84673cdc0698886827f04440aa813f04660e06434836910c508ce010842f1a8a08cc479888b098215ac8168f3322a6239c47591890f7908ce6a28021085e189c2c4833306ce3b2c5788f37035e223c4468899048215ac119423591da21c479b8892827f00840888155085e13bc31384c502e202a411a88ed10e20ccc09f8d2f1d96252449881af06b700dc3069042846b00840548171098a04440aa842f09de189c06081ad06b621a4199813f10ee08d401b80de86b70084277842f098a05c405480c1035a351411a80df006e371c49b42358152131421784ef0c4e1d143a0874916be1f6c4ef85f90a8e3bec8a986b3126e41dc47941ad8c1a0bb465d4155804213bc47c887d0b120ccc79b8d2f008a0a1457880d3113e24f44f58911117e253c02e837b1375044601081110a8621f43b28d4512ea10a401c84c10af2454c5af87c30e8a1dbc0aa88bf035a253c11a889f057f0cd47964235839a0bdc06081e903ce038c12980ab037506b60108d4512ea10a42bc84c122a626c441288dd11aa266449386c1048e35420aac021022221f46a28975085215e4260915316be1fdc0d6894f11ba05544cc889f0d823bea0d6c0211a8a25d421485790982454c3e1876f136220945af87f70e8a00e43f0881b035a227c19a8a07205a3ccc0af8a5d122224f42d082eb197d06b617b8f7882230084277842f0b3615b411a811105ce0cd4194831d035a351415f835b112200e40b880a916c106b6438886310de131401a817121f1044611a856d0b36008421784ef0c4e0e040888155035a161c2708adb180e3b4c43186b30bf213140b880a916f506b62b68021085e13bc0d688d5077e1b044be88a7125e00e426082bd0152072c12387bd0f861f6c3b783c0877f15b421784ef077e226449084c5006a05c405481cb048e2dec6ac83c18aa607921dfc59b09820af48958b5f048e1fdc77d888e835b221443b88630d82130477f82bc82ab189c01084e521da032453484bd110a21dc28281398d8206b2088c2350ada166c0108111054606d415f908307a9044611a856d004210bc2e7862702aa0d6c2c384e115b6301c2218ed310de21c435986f308c617e42d68883097a02f45b18111098a218c0258df51e4e004c20c8411043a21ac12981b3046504462cd856d046a0e040108885085e13bc1df8863140e057c1e0813909e2044482043bf806a05c417b8cc086b700842178937129221dc7998899098a00d417b80a91446154c7ff41558b3615b411a83810a42043c28085cf0042130415e87bd16be37dc3fb805500ba0efc1ad85ad0a563ccc0aa8919038632020aac2bd16be1fdc26086c102aa3bec452452b910a0554441435b8b36189c0108611072608fc8ca900f05420d6c666823904fe44ac3608884877f251443789050d8240b477d88908703189c01085190b8e3d9c37388dd207636e42e683a30796301c0af82a1047e0afc49b89331262246c15e8105018601cc89087ba857f008421784ef0c1a06d40568847101e0f543eb805d0982242c8168876846b15b42cd8021085e07642778627046a14642e38f670dce237481d86ab1b72173486483cb15c20a84086858707020afc30681b5067e211c1ea87c300aa139415e865b1bfe22e443b867517e10afe11f8021057e24dc3b787c305790e0619a864f06bb033425e42bf847e22c4437893112363cb48408890847f18441c98b791d9108d62b6859b004210bc2e78521046a22144638d4500c2066c4be82bd0f8608fc19f8945204a0e4405c8c6d0b5e049c27f884b0c22199c1ae82be867f18340da8802847f008419a8329063a25140da83d4846b15b42cd8021085e173c360823f0de608d42d7820b072e) (q (ReplayFast.packedGroup 6 0x16347218021113205ec4ba842f026e4304277833303a613c40a88936826f00cc0178898811f044401084ef027e0524047813705b600c41b488f285b704fc01084ef02220524047813712ea25dc2cd842f11b601b427283350a42334c4858db511e6097c2b68be522f630bc02a88b9152a02cc6e4833f09fe235c49b413791b601b427283350c4e00842c3820321c2012c6fa8c0718fa34a44718565084e003400886f3017a071c2d682db026e00c4295845f0b261c643ff87b9086514ae0188459115a244c12f917a88b3016c1c0c25117c904de47d88f91156239c2cd825922f5023e088813f02920084277808f026e00b400b802f0062227c44c888b085e161c1b381fb111e464c4464137811e044409f8149004213bc2908627026e1ffc4ba889f0f72161c27082030886301c63e84c50866235c2b284630d6614bc27f81c7097a1fd43f88cdf017a2d8c56e80df014a02a46cf88be826f023c088813f0292008427785210c4e10bc1c084590b0e13841018443180e3b4c46b856508c61acc37384ff0b5a164c25e8b63026e2284669888d071e070c10e82db047202e48bd8886826f02f42fc8021085e13bc262852f16f61fcc3f880a501522b2450082db115a2464652812f1b3e040c0368507026d0b6e1c781c31906087415d826705b6075a22cc381004210bc088813f029213bc44c8977098a166c669890b0386116429785270d8214141e0897c88b3008444c84310222020427787f70fe627743e58de309e6015445c8921017239f45934381811e04fc63e8899004204fc63e89370c1a25dc2178111029213bc26280ab02a22dec46e86c112f9054626286270c1a02ac87c8b7b200e2522047c111027e052401084ef06520c7404789751132252449b842f098a463a047c31d06660ca41738111027e052401084ef0c4e161c2708203088615942318467038e075c25e80bd019a0f4c17684c5005e03943a287410e9227744ef852f0d6619442fc8617070205440c283bd011e1064217835b198222c220cc99304be23e21dec45900b232c405588b082a305442108ca50712042a1c0c0210472099c5c0845900b632c4055890485db227c450889111160e04449414981021484313802102ae05ec0ba81690a36052446d88a11132221c2c384e1040612f47ce856516c6224c0e382ed06520ccc448888b0703183412f873085db189c6038ed30de613fc63686168293055c4ba90731ff622fa09fc111010204fc0a4907302d2236a0a4c13f0fc2206c4c981110102148421a849700421304019842909de334c48882bf11f2162419983671b6a09e40fd8927113e2f0c000824d1806253c6fd82ed0b5a052449e42bf806615e412f915113621cbc412901d011e117c86f413f80421304214811109de0e042f98b5f0fee106429786b30042044421484c1070217cc5af87f709de10645ff85050a5e0ef44d8872f0f861ef40408521086a125c01986270a5617ec09f835b057e1b042e689448bf7222c45088910ada166c19f452b8a0a04440408627066a13946e18a070cb6159c2ac806d0a0e17e4236808700fe117c2e68805128a06d4480441987020444010817b02d240ec46d888b1142229c12f859b0d8244aa1dec021022210a426083810be626c441280810a4210d424b832908320ef446b8149096a12c4272815702d23ddc1e0888b1142223c453825f17d10ef620c83290042044421484c1070217cc5af87f70f7a148427f8593077a378c6fb815702d201546368a07110d0ef601084c1022213bc2978bff0a0a0f0429588a109ca0ef22f9ce8d22a215ac47d4419822202042908435092e0084260842902f605242c985a500aa016c20c45a5898200cc2148df70e5a1ef47a680868b27166c2d1899c82930ca401980810c4e1bcc46b823f0c220e4c25886530ace15648a8846d136201ac3978c2f047210742128ff100fe052220cc435022202041c080cf00a605ec2188021098200cc21484ef083215ac88f8cfb16be14143fb83c10a5e14ae6c086c113491066260842909de23ec489899d057a070c30387bd22da00521c0c02108520444277858906660d9c47183810382106449488a100de05ec8c9891303f60e3c00080031a8e320a20cc381066616241b38021098210a408884ef0ad6166c8a887bd16be26c46f18ac91bee1fdc3978055083205ec2798d81115e3b9c49644198b12238c443888d1dce46fa1c0c58911c60ccc1b3802109820444019842909de04fc2b5859b22a21ef44d88de3159237dc397882500aa0afc443888f111a0e54037824d037e09e4109808d17d208240ab8db1114d0afe1ad84f3123504fe2608033114224fc0bd860d06b602ac3de90c52319044601084ef022205542608419027e162419988e3070221fc45082bf1a5e3b2c57880d3006e254449f81af12262304060860d015620a21c0c1d9004210a45e98b91070221c401b80c109e221bc1ad80ab05da3f62278c5890dfa0a1c2fb83330c4e43dc87d441990fa31a44c9415582aa25dc6a2887e82ab31a42c68876827f00842178111027e13bc3138435098210c42b982bd0f7a055443f8e4310c6014c1ad886f065243dc76788830bf2168c3ed88051bee082e0528eea82ab008415e87bb0f2a28043de84c1085e13bc3138c6902aa1acc10588a106b624fc19483bd096a) (ReplayFast.packedGroup 6 0x2040ec8085047e014c19484dd11ae1bfc105825f0af2173c019847508620084214801500aa0b6c28191b302ae2d7439789b1086e126c2648be50b26227a16dc19f1f120e44033841f05763fc4148423f8652137446b86ff0c4e0b6a105c085065204440aa8475010210d42188627004208fc20984dd0dfe2c3c605899311ae17e42b38593133a13e410582dba26206944658a4b016e140c00080051b99082e0ec8429086a014c45084c91d3a1ef44028bc504161f6a11fc3290222055423a80210852023c31389891316293c2c08e430dfa43dc76788bd0cb222744c785f909f6016405484bf0b46321a042c11102aa11d40108429011e08fc04289891276262c2b9860d036a160472186fd063a227411c84c9060640fc2fb4085847e04440aa803308ea00842148627082613742868993127e12f405e8085047209444898d1b1142132474e80ab060626aa042c23f0826264c010893f036a183408885730a1a13740aa803308ea10a43138b3f1142236c8988aff00da254430b81cd05d636fc58588c108be056c042423f83b204440aa803308ea023c31380210b9e15e412f823f063a137428682db097a0b1c0e680bd05da0bdc7c5431d931224ec59f889c85b708fc0aa825f022215e423a802105b6227c4a7893d09923ecc1818161087d0b6e28686ff09ba08fc0aa825f0b9e0764088803308ea0084214859b06660b6c6df86170cb60c744498b3f12610cce02c8abf1fb617ea16dc887167e22c211fc15504be04442bc80210852189c27288db1b8601b42ac82db0dfe44c457f88cb047e185c276894f09fa166c459805916510b6e08881550066023c4c4862b022d08fe0aa88db00da139412f81110af200cc23a80210dfe2bfc46585f90c2e13b427e823f127a22fc63b80591e7108fe0e6825f0852166c3988b2900b222c20aac1110c4e055420988d31eda21fc434887d007208fc431913115fe21c42fc82db10de36bc0da90130ee10b6e0aa8f6d047e218c19a86ff17d6156476388850c4e44c443884dd1196069443e841310fe166c4698869149602dc46b80051106140c35b83911c46107c15d8ff110d908fe088802102aa3db431388d310d200e443e841310fe166c2b584730a1a137421484c91d3a1ef43e1833f10de0ca458783c111ae17e444285ad1106410c65984f90d6e06bc4358bc514360e3c02a91bc82ab00840888429011e262408c887b11ee31a42b9898b08e6166c0aa889d09923a743de89b10f860cfc49d8329149e22f427d80a91b0a1f6c02e8607121e263c13f839721621bcc7f4823e82ab023c0108c691316046447b898914d240b4799894d121e24ec0e682530c1a1cc2088c08f02aa04442c384e1223a2b6c43d415582aa023c313802105b6161c270911d0406001c2b28989023223dc4c581c7085e097c2cd8a97113a2afc45e8a4f127618340da830319710b6e047862712e6104c469897711e6097c16d815723660ccc27e88b902b605b461e88988667023c0108973236613b4209897712ea189c46988f30ada166c21786ff02aa18842d6897b0a0625f430386b716461f1c0d781b50366015449b890b06520e3c05c821b1e4a107a16dc021011e25cc209897712ea189c46988f30ada097c018859b085e143437f84dd02aa45ec45c819f1b7e46cc31085ad12f613b44be860719a62f9435b890b00aa2c8c7888395035e06d4173821b126e107c56b80b905750556047846f027e25cc088841302a311ec4bb413f8b0e0d02088c08f10ee3db44b9408f811e11e423b847102a9023e01084ef0c4e0444040808f0b02390c37e85bd0b1a10c409f842902a2227c199805311160af42b987bd0f862b2444682810bee17d42cb85ab08c60cfc6dc88a51122181c1948dd902ae0b6a199ce430b1a04dc37e85810c4e0ccc1b3858f050e13c473d888f0bee165c2d58685111a10940ab919082a3008409f84c1085204440478e430b1a04dc37e90c10b0213bc313817b02a20ccc1b381d3050e13c473d85f70b2e16ac0ef85a500b6241487c890683bf249c8c8891082a304440bd8021027e1304214808f1c86163409b85bd0dfa1604277862702a223e41b4893d21ee12dc6dc899713321ae429787f71bb62d7c74881df086d0da621480ab0606300c658823904a2182c2fb89110b56265a0a8c11102f6008409f84c10852023c721858d026e13bc0a88369077a02ac47589050787169c22c43bd804210a4721858d026e0ef48c687fd0fad0ef631380210bf2154c30685471d9e0f0c475436982a204440bd8021027e1304214808f1c86163409b85bd0dfa43042c084ef0a42189c14085f70bea165c2d584670b4a13fc73d805505ce0c740eb8a5306d20e5474c80a519621834303894286d30164458860d07790546047858d02220204721805302f6008409f84c1085204dc21885bd0dfa16042778627065243dc76784b71b7217e416d8e8d087223fc48080272082463402d80a502a2239a16dc021098210a427787bd16be2b243ed87f7014a14bc0a889170d7224620a8c0210502070c2fb80150b2e01542d2413f804204440478e430b1a04dc21885bd0dfa160404084ef0c4e25d444c842f098a05ec09f88f300a6052449b90f712f6168c22c890b038612dc6dc860712fa1ae48208c4716f50526262835b0e82435209fc111011e))) (q (ReplayFast.packedGroup 6 0x230446284f90d8e19b2209c39118020b1427e8612878342dc20482e700ee0084449887112920c1c84b89311f0a07041e088b288130b9c03b8021058e0be417782fb1122227c445842f20ca34bc0e090b71142218c44c847b0b36425c3de8de3110e0f0605c8391152606f430982a10df213f420f835118010ef614881f3034a0ef4237848d0782253c16e82ef193a24f21e0c2e70522069415b84df1c8a07cc2868021085e0f044a88871129215a42cd91510f7a26c46f18825116602cc6df8da712aa23b412f8d828783008421782e70522069415b84df1c8a07cc286807705f20bbc1e98409078223cc475859b0be602dc52587bd000a378c4558dbf1dc91026010842f1b6a32746d38367127e24dc48280b30ad210dc02d915b11610f4e4348c9d10dd0ef61738291034a0adc26f8e4503e614340108df9162614e435986f90a063cb40598da713ae00b416e8593078218041de887105f221a21e0c8fb05f225421dec5690c7e0cd450f825f06d323b430d8900866b252430d897c85bb253c17c88f8856f1214647429185ce008414882b705ba3ccc1998303086a44a402584e31b7a055c19a8db51d9a162c667831d088608e41d8842708de0da443e88bf132624442d0917a86d30da443282ed22d222ba1b4c36709de45ec435887f10da01742b486d31fa10d9e2cd85a712250cd643488f711f222ac47d805909de11e42178edd0b361f2a181cf33004210c418e88f711f222ac47984ef06050c7605b8f331b6a01240e08f0a860715bc010842910d223dc23a817500b200cc16d42dd856e0a4406782e700420ae417782dd01023cdc8168f2d046a23dc47c88ab11ce18cc277842f015a169c02e90ed190e11c418142dd85ce0a4415b82b905de0b740528011066a0c0c6fa855b0b1643b447642dd85ce0a4415b82b905de033c010831d066a0c0c894804b0f060b744eb80c909f6055c4a68235129e254423c842f15cd0cd6067802108520d9c34f886911ee0cd447c4367804210a44a68235129e0cd62778479065315bc865431d85de0b9c01084ab094e02b415482dd06060c7447688b3009229c218ec0210c660b8434f88e910d223e4455806f006611d42b781971d3e275c3de89b10002001456488050e5e239c2cb845f070a08e4044430392921a7c47942dda1c21e0c06488b285730084475893d12763cdc6da8049085e13bc437890508f2169c564805b190e1ef43f980a5212e275c49b815722522dac49f42b785220b9c01082f9060a0ae421780c5127624c4277863305c243b4064891b126e11c415e87bd13621f6c39780a514da21bc8108ac9203a0adc49f890502ae05a44588281072a0f3c20d40c59e660ccc06288bd129a21ec31990ed019235dc018805912e624947e0847500de091462940c586663ccc062830305ba21dc18e8870818b00842778f330ae210bc01c8471057a2d7c3fb832905ba21c431980c91aee21b406288850a32171c2e087ef10fe1acc123859b1439031606486bd0a4a141428380c5079e2d9a194c021057a26c439787bd08e213bc799842f10ca40845648328866702dc03b8391032e02d40008005025231b40de82c509fe19f420f8351021a3ad41504329816e01dc45988c1115a03246bb82811ba222bc309901d02ae2db2181c303117222cc18ec04b02a90c0e05b80770722065c87080b512920004002812918da06f416284ff053a19f40868eb485db22e489488c085bb00c423c802109de15c4217810f02ea01648da89d305b60b74894804b05d705544a842dd929224840648d7685b726d44fb850500d601b40c580c702990ae606780210ffe26244a7893d0e7613bc31990ed019235dc7998975124e21f4214857b08e245443de89b10fb61cbc05782b782ea4072148c2e700ee00842fc8ca10c0217f431c893d1312265c79980b7072621f46e882c5122200140e080b511f23c0c45f420b809a082a11fc0ab060e038a105c2870b222dda0aac0c909c62f0208bc9d7191a00446454111898a2e62047c397042901de0108627011e0444214815508ea00cc03b808508261374469850d11f623e42b58117047209644738d1b1116132475487bd1f0a22ac6df839500ce16b447f821d035e1c3208bc0770042189c047808511a623e420988fb0222055401984750852045c475860d041630f40c9888b2366132475480ab09da3b0a105c0770042189c047808511a623e420988fb02220554019847500da082c44589c71d51082e08b8021011e01dc04284130c4e234c47d88f90b36143437f84dd02aa04442148aff1196185c2768dbf23562ca208bc021011e01dc04284130c4e234c47d88f90b36143426e811102aa00cc194823f11ae0f0444588ff1202132435b8a1e810b046447b40778222055423a80210852023c042820b04be0a444c48a4f022e166c45e8077056b056c8bd429182aa082c12f81110af2173c042832903b2020401084290c4e137437f850d161e12f411f82b5035e070c15b82b9084a107c14883d3079a033215cc03302ae064c58d806d0052270c61742b5810a08fc10585cf0652137446b85ad0dfe189c605855d0a1a12f4587815504be04442bc803308ea008421482db0172002415c82b50a0646cc0ab819300da033461782dd0e5e10244d8821d086e126c2648cd311190b6e088843502aa) (q (ReplayFast.packedGroup 6 0xf4444e886309de08cc44582f9060a224c448811b02ae0844030813b110d084601088d5111e072c2b88601085e01dc08e888d0b4e06cc756823b100a20943b481e5005a28ac14591411141046e46a8021085e180444e84ef0466222c03b811b110e066c030839118da047427f888d103a169c75688a10fea2daa08dc021085e180427782331116043c09d811b0a3601e4065818f029904ee01088d5111e1804217807700aa002c0048063037a223414e85a703663ab411d88950ef20dac108411b804210bc30084ef0466222c46a888f039615c403b811d111a169c0d9823b00ba201408d8769005a079208ec1c3071e09fc10e90b117da082420e8c391ac9046e010842f0c0213bc119888b0236029408e8013038622342d38ead0f9211dc23888a117c6226208ec02111aa223c0398077037a005414e8431112a082424483b7023a277c5b588a10b7a0a2c2c190b117ed0476082802109de1d7c3aa813b023a1414283836f114e22942e386e10fdd046e010842f0c0213bc119888b00ee1f6c3ec87bd0fe61d5415e8b6b02362264450810517c622540098011053a06f2119c021046634bc0228ecb112207ec00580ad111a3d7c3ec837b00ba055c65e43d1860e0bec18780210c0210bc173841b08b2102447b886911d6066c030839118da13fc40e88fb08ee1b4c2b4859b01ae0f444798489008e028c04d823900f217840b2882b14622daa06bc4ef0f7a2d7c3ed8bc50fee035c229440988361164010840f01a6102443d887107a2074c5c88b5f1d7621fc3fb816516d5116645588651a5e22c220dc0210c0210bc27d82d90f7a1fcc1e88409081e23dc43488ed02e22dac47d85c111be35ac480440f892221c46978930881323cc43b8d2f126d0f46010842f0ade425c8a98471129a262c76a88f680d300840348157034e067c0c983d120ca42dc154840910fa21dc4318865085e180484b82d90f791026010806902ae069c0cf819307a2419485b82a90812264c44f88bf12ea00bc7c284290aea1102204c02100d2055c0d3819f03260f4483290b7055210244438899026e01b402c89f688130b9c183802120ca42dc1548409094e117462f4409817e01b401780210c0210bc83290b7055201dc8c680a50152230445c88b119a627dc0e088ad00aa106c0de8279071e40d466643d1878210bc30083cd10d2222c455802f017e13ec054918c879b10bc1878863110e01b401884fb00b20f14450848b222e226423a89f6878b11ec2cd825f08b101a617380770042102403483c1085e18041e283cd1116224c43183050ae200c4448840f114211ec2cd825f07a21acc37c8a1f1646184c44c81b3090a136c6f58dd111190f46034840900420f041e283cd1116218c1738601112615c41828891081e228412f847b085e12dc446838f084a107c13383a307a20f3c44788a700da072c2da86bb20fd12de44588a104be0f042cd847b006215c40d9805b10062d647ed85f309b62262207c02110c610bc28685bd173e122c380911721fe376444c88a5111a11d45178e8c879b0084217850d05ce0c3c18388ed10d223ac01783cd11f6122c38091171822376447984ed11ce11d46eb8e9e879b0084300842f00ee11ec2b4859b081e2afc45580b9072212dc20f83d1079e0f344808a9f0b6a23a225bc6b30df22c8c3098fbc881f08e4126825911d231c447343c580d20f0420482e71e1a0f1425b830f060e23b447488eb205623ec20782390482239c7f7806309e1103e010902b11f6166c2b4848d085e1434207853f09b623cc01b847308fa337435d85b310122402207d02b11f6123403b86b30df2286c30988f309b62bd46f5840f058912de2048069078a3c34246802107821804173888b111e0c142b888912056228412384b7036622347f7806304fe13c61c286f90b5912de2cd8021085e143440188010f8620948a9889909b62c4c29f88a70d66444a1e2cf0d091a00841e08601085e06bc002800b1c5628ac04d8239051611ac1b383c5061e15c444988a1111e20044048825114e16d435d8b10878b0084300842f11da23ec47488090ad2240440085b50d763c121e0c89f061e23e2034c2e700d223847af4069a16e419420482e700ee00841548069129e21f44ba8993113e04dc31981d3085215d41838ebb088224f47c281c1156a22fc08683c48553054443b847310fd054623a815080d30084300842f216e419428682e7078218cc0e98ebb00d22ba405e84b5096e13c444888a1113204dc2b4859b1d3e1ef44028de30552221c3ed8dbf09f22292278c0210c0210bc85b90650a1a0c1c0b0893f126e166c01b8e9f00da3ee48218f8500aa016c0d788b1120a36fc13c8ab8896f21bc183886280d3074c75d86330042180421790b700ee070455a810d00d221dc43180371d3e1ef416c8865078b02e420942d989f63f0a034c1d31d760084300842f20ca01a405280030172361c1b39155110e22b402d8c5e80d3074c75d8633156a04340e08021085e42dc21890650a1a01dc0de841308360e4c37c841f084a0f147f882d9047209e403f84bd0b5e0d9c034868f002a13b4298802d08da16cc22c8887118215a454f445980b2056c5f2441b886201dc01086131ba20b14034835f002a00b420d872d0f7a3ea445c8977121601b4472441b8b2618042178afd1bc6) (ReplayFast.packedGroup 6 0xa6428c85c70fde1abc2e68db900360f2c4a88235041200cc1db429992020ef4463401b9f76030c01084c309de180423890970f7a1f6c05680a50f761e5428c85c70d5e17346dc83a3079608241e0801b00660b241e6829912bd0f0601084c309de180423890970f7a1f6c05283c111f60edc1e643c18042130c277860108e2425c3de87db014a3cdc6d383c1032e0edc46042b985720cc447543cd87823cdc021828b155a22aa1e0c86910ca0ef60cb8da6876f11c401084c3212e1ef42b7860109de05a40368ac913ee015422f8d09100a239c0d780490b0a3a0a153c02106de13bc261800b00ee24f44ba8ca108e20a9c47c8f371b6a1a7c43e8911129e00cc02d8e61133218b42e38fbb02d201b4669808713261cb414385850dd641345e242a788e2008403b8ca10fbe20c427784c30016290401c857b1c66264c22086490c321ef43dd87c30d7a3eec3ed87950ede266430f80c31f9a0b340e682a707460b221b7c429085e25d215fc02101b2130c193833306063ccc005836f0fc221f44ba88bf102e206c23c857b086e01640ba82bf16be26c46c2843f0fee094473385a886df008406c84c3064e0ccc1818f33001618047f380c50ae239bc73086490c321acc3648fbb1b460c7630c82c71e660084061831d10ee21fc4328885057a146416685cd0f760e8c1e5886d140221cc03990d0863b0b6c02a805900b6230446288ad0502460a16dc03108f218642b8802109de130c16d89d3066a3f8c49040d9801600844c4842f0c020dbc49d8f33016e0c9c43d8333117a016406c843112e60c7426387730ade11d48a888f71c6626c430c872f022a3eea06cc02109f62624217912901b21e0c4c588f7018e0e3601883c486df00844c48601085e002c17788f70ae206d41b789732252262c2cd88050ed2273468c825f121e40b443d436f8042262417788f7036a15c4300842f0016131c3b990b31c662e1c7fe88050c321acc11c85d30b2e11444c589af212e118c3e184bd0ede03247e6894c85df00844c48601085e3cdc6da887b121e169c0db80d912e6131c2b783ef22a103662c583b121b5002e01080d9097e1274265849f0936130c263863d00160dac4b9836f12760c1417788f70d3e25321b7c021131244a44c5859b05ce438445e804b1e6636f40aa887b02ae253423d805905f245ec42388f7047247321b5c2e703e6069415b894905f20bbc47982b3993a24da005c2e700ee227c44e88990a1a42dc2428443111637ac2ae855b05f20c1444988911f3a2ad4086800b158a00840ab81a7079904ee00280130889002e0cf83910826002c09340d985ce00841de80690236035c44e889f09de11e4217860101b2222c17c83050ae200c444988910276228436991b50b36097c0ab816902ea1f1c59183cf110e01540d7839118da3b44874841e8277008444f888b0ae210bc44e80770b82229c35e813b0c2613fc452829d110e02e41c8838d1da2002c74c429d88f201640ba9040827716f43198021111600c444f842f08f213bc1c986f70696223c1228dd5110e02e414e813b05890a7612281cb0062227c0d781c303ca22345648768827702e437b83930b7a008444f842f00ee06f414e813b090e160c873836b0bd904ee445889f010210c40298899002a3a3403387bd1592223206cc021077a035c44f842f023601a444e847909de0b9c03b80d911260bbc44881c102762284143820b159a226400080030ade454454987bd0c262b248c1888c8277070401080d91126227c30080770da615a4844863f114e186428c85c7027605a40ba8f41110e184c768413b8042227c2b4842f16d645a43fb888f16be3b348a8889881b3008444f81d31722124475d88a1113204dc03681690ad203645b540d78236020403482e700420bec06b89890782253c017907319d2074c24889931d7625d45b5806d0aea036669e87f681af04ec17d830f05ce01dc010842f0c02035c47b88ed09de11e40bd802f01b20acc47d86d30ad22b9c669916917c2029405488e711d208e445581c3071e37440338c590c2608741b5c6831d310ace06c8479004213bc300842f00ee170448086bd16f614bc05287f70fe61f2c564805511ce0a04108d1831b4103662cb859b0b46169c47d88ff11ce0e4c37b8281083a2fb410a40d782760bec17380d9129a035c2cb85a30b4e0dac4aa89070dee365206bc17b08f2008427782fb005e070421782e700ee035c4a88a13050e0744566891d0002000c8c88a93037a241c30982b31b55035e0bd847900420bec0178601085e1b4c2b4916901ae24742208ecd129103660108601085e04ec04082e70c66074c5c884911d762ad4154816106d603644c58973005e01b42b4915113ee34f47c2805508ba016c3eb88bd121e0294108436b8b2e0d9c0fd80011905036601084ef05ce074c75d8161092202045c882a90c0210bc06c8977005e15bc8a889b501ae141428386b3133e08ce2e387ee81b3008427782e703a63aec0b0849101022e44154863302762ad4300842f0da615a45738b6b01ae029406c80a90fee110466987cb1172242c02a821187223a646418a430d0613fa09dc30705f60c3c010893b11d624c449e847917221244017842f0c0224fc49b8e9f0da6166c06b411b823621f444f83c1060e34bc49e411b80d20b9c010842f0c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7348a98a650f86265c3b786f903d2381420c887c820300841b781a509be39140058f371b6a2cbc1988da702020aa406380a5016608e40c5899310fa244445f85a10569062e154836f06ce023c43b82b51171023e300856f0c921acc7e984ed0651015e0058077004223e447988fb0b2a18042b790930c92191448086b30c32442a00dc00b0042006c25f84b5096212cc27180570c02023c0ef82bf0b7a0ae40c588f711e615bc23890970c92406c3dd86b30d7a23fc3ca89011e820b342e085cd07460f2c47688e911de030c8ab418b83be16f4010860100161a7c84f826303160a9c35986eb1716393c2b783348533068414c42bf864e0afa153c5cf004218041b78f371b6a012414385851d0644341318b770bee06bc2378157032e0ae42cb82ef09de0a9c2b78921121621dc0399192854f200c3e184af015a0bb48a8886483bf002c01081df1e6e36d419882a705de24ec15fc33306050a9e154836f09de3f9c4bb887f122615bc6eb843683bf23dc7f388fa8393125c03f8f2e811f008402b860109c612cc25884bf001601dc0ec85710c921acc047859501b2171c3f7910a81b303147f386bd133d03164c586bb1321023e25f802100ae180400585710c921acc73784e306de12cc25884b50b7a03644b98039011e264487e861b131e253418d834b018a249449d8ae9036a15747fe907b048a21ea047c5cd059a373c49283cb16120824047890e81b316f425f802100ae180400585710c921acc271836f096612c435e80d906360c9c0e4910f0b9a0b346e7840507961004104821503be08d64908b09121508562d5821483bf15c4010860100160af411a87c31262246c3b781cd1612389c482902d10dd07264a2897d12ae06d401c914d0579036625f802100ae180400585710c921b2435e86b31cde138c1b784b3096203640e4829903be25144be8885036a11c401c82351dd223446db41df853216f40ec87ef221e17346e781d700fe077c5708f2f1b4617a466d42998086123c1458f3a83bf07640eb8ae100fe3cbc2f48425072e0e64010836f03be21dc45c805905b5077e2b8800b00420af411a871510de24141288c32839301dc30a84bf0042015c300800b0ae2192435e86b303b2138c1b7818b0342065c28081c9128a08d44be41c98b7a12cc25887ef0b9a0b346e781d700fe100c5708f2f0bca1a4206cc5cf0ae20084300836f0666031406c81c9063a062a0e4c2c7016e00841b780771b7a00140de82a10706107c18e83c881b30ccc79981571b46376446880e9016b2464584892e80af138c25884bf001626244ba8057132616f405a80d902ae077c13188f90af619240e486b30d7a24f44cc8f330666368c88741c989c600844ba857b03be002c0e4901b132d098e1438e9283bf015c4c985bd09c600844ba847106de12cc25884bf00160cc418d832711f2253c49e80390af6073473084410c92406c4cc87bb0d66265c0ef910e81b312fc271898900ae264c05a85bd004225d423884ef0ffe1fb41b784b30962002c06c833106360c9c47c894f127a00e42bd81cd1cc211044da86492036266428587bb0d66265c0efc2cd0d56198c061879507463d4c4ae40d9897e138c4c48057132602d44ba84b30962002c06c893d03be373c4cb89990bfe39842bd894f0d3e23e20efc057132616f4271802112ea11c4277836f09661bdc0e488f91e6e36d41438585213e21f42f780330b2e077a0e4c05713261bdc271802112ea11c427787df10620dbc25f800b007215ec71984410c921ef43e186bd0fb61dbc30f80ad18ea22fc11c819719b503664c980b5131200844ba84710fc2205c1b7800b1e660ccc43e8303117e00c42bd84410c9210fc3de86c904a216a46f140b5931200844ba847109de0dbc03b85f9194217f449e89971e6602dc19383330dee0e4c43e8dd10a020c0c45f86910062244402c81750b2e0e0202bc4e3004225d41b784b1096a12fc00580770da615d48a98e4f14ca2d7c2fc8ca1132e1fdc49e839316d602dc19382c502ae00146de401b8016008406c801b2252015c21384a9085e37d44c985671d65015e02591290042130c00580770392264c23b86d304c623e45209011127a3acc79980b7064e02d46de85f910fa374445f81570062097c02b891084c744a44c9804b00423cdc6da83310b1621f448890e1022e168412c8a37117d07260259129001600847f381c911f63cdc6da83310b1621fc1b390e1022e436c23c88c102ae08e48bd41c9804244a40058fe70c02130c2b88e6f0c92186435986bd21da3eec4cf89510a3217344948b09122640b443f8479006207240b4876f152a01c200dc02101b2130c005836f057e0a9c3008fe7003624dc4bb826311e62e1c2b88e6f0d661af4364861912fa25ec28c85cd059a24841e58b090412242c047c2810b56023a131c02106de13bc79b8db506620a1c43b890b2382040423c892102ae01bc8c9401b804203641b782bf054e180400584c30ade191430c8fbb0c921af435984711fce425c3e1876f0036076401c8235127e25142e085190b9a24c448d8713161236bc8168904846b00e423880210986425c3e1876f0ade002c7f3860107da06d419f8b5b1ffa079c50b845f0b4e20dc01481cb0f0e098c0b489f48037008426184ef0c0211c484b87bd0fb602947dd82b9015a) (q (ReplayFast.packedGroup 6 0x280484e843d1322008c34b869902790b7e01e816d00ae0084300842f0036002c0b0816502b221ec45e88d516a62494584890e85b702f401e816d00421804005801b0996015c3228c9501960cd40c580411f822d7c3a280e502f60ae64a6861b132100f601086010016006c26580570c8a186432486b30b7a033c03b906517220a1c8d1910d20c6118c27584bd017a03340748335031600f47d48b5f0e8a37145b9416d80421804005801b0996015c32286190c921acc21785bd019e028c47980370572143424582db120243f447f8d37115613ec660816d02b2325443442db8a1a00848be85171a6e22ac15fc4fb21510ae603b88f709d61af448082ad8a3203a42e0835c8147008421785bd086a121c2c18d7f20c6445c83d88e90502028c434806f11ce13bc23c817b2325015e2b8856f00ae4194245911711e5015e2b785710ace0084300842f0b7a006c02b907b014613bc15688f310d235fc831847902f623a4140806f2326239a156c5bd0036033c03b8ca3050e4434831846309d62524735897d0c5a0d7407440a391ee44444b940578ade15c42b385bd0042006c265800b0d661bac37b8b8b09fe18642b280570c360ab424380a3129a074c47b42ad866a074c47940a3804213bc00d84cb00161acc5c5861b0ace16f430c856500ee1bdc30985450ae210bc89384b50146074c47f82ad0572239c5fb828b10d211e464842ad804215c400d84cb00161acc5c586190a96159c300842f02ae102c208841705be0a5c15f84470026004416288eb0156396400c82ac857f00b4002800319620b141df42b9a1ce008421782bf0006011c15c42bfa1ce008421784471c56004415cc869053a35ec45540a3a1ce1bdc375802106d22554026820b223607ec2238931082e103400880ab026221541bf88b280af008400d84cb00161acc5c586eb0ade15c42b3842f132225f448084ef009a082c243849122360a1c0fd894521ce255c20b80ab06b6028c06087411a4a062a00dc00b0042006c44f860100ae159c2b8856f0ad2222c44c88a1194642dc24391271126227488684bf1cc21bac45340578042006c44f8601085e002c02b849b09f2113c22e84ef09f6192432288a5113a221c35986190a1a36fc69b84db08ca1234245889910c622848a98137212626c4453872f0a2e1734036888f049a022202bc0210036227c300800b00ae0ae444e84c31fce192432288a10d661b2435e86190b7a0a0445288a7072e085428c85cd1b1a1aaa15cc01b0572222c02b8021113e002c03b850d057e12fc2638899090a080c88b844308da22842ad8a47059a44d416d86ed0df2229c30988a50b5a186c4498f9d05de069c0238e2a85df008444f842f10c601fc12f80311cf2182444842db8a1a008444f842f0a7e30940d3819f10c60e3444342cd8d661aec61288a71012033215fc50d0572015c010801b113e180400586490c8a1acc30c82bf0b7a0a0478f88a51b7243f445342bf8a1a008400d889f0c02002c03b88a12126229c2e385171012173406681d717f645ba15cc0570042006c44f8601085e002c0df8279057222742869065216e228444c84730b36131c73f90970c8a299484986b30f7a186445288a7178a0e5c2e385cd0d56198c02a8f6a8573227c30084c31fce192445086b30d920a9e6ca85ab1149015e010801b113e1804217800b00ee223402b82a7113a130c7f386490c8a228435986bd0c32229c28c80e90b821734066888f097a2c24275820b11150a9e010889f0b4e180421782a710c60ad444590b71132131c02d81de856b06cc0188cac854f008444f842f1e1a34bc4478b091115077e8a884751681015e010801b113e22342d38601085e002c44881b70aae1e4c0ef84a10986015c157889d033e0dec44341df8042006c44f888d0b4e10bc3008891036e20043cf880f00ee185400586490c8a1f5c3598619015a221c0ef889d1fce406c35e88a1114a229c2de8519059a17042e686ab0cc60e8c449888f0cba0d1c44a41df8042006c44f86010016191430c86490d66040445286c721fa228483c88a68203143427e83991a6e1a4424585ae80af008444f81b70c0212fc25084c3098e0abc44e889906fa143424288a50df214fa00dc00b00ee008400d850d03e6391426f81a500ae42dc0258485056e36f46fc813b0a722c4c2218445081a105435986f909da159c213800d15ea16b410e81011942180449e41018c820da40c581bd0202253c30d89988203164c08041bd92a2186c4cf418b90e2186c442410188f6097c3e38b2300b603b60da890480af3914005802100ae127c24d84c712ea25dc2b480ed0552023c43b40ed804225d41b78f0d1e6e40b411a88f2811f00844ba8e4512ee166c1b781a5011e23cc6da8c9d121624dc0db8f1a811f00844ba8e4512ee166c0f9894906de137c2868077039a097c65c8e730e6206bc0d98769126e242c6f180b7064e362c7fa88b880af00841b781a51c8a07cc286800b00ee04042ca8057031618042b88e6f0c9218643598d5b1c0a37e47e982a908ca13b42b281c703ae173419a808f014a15c400580210c021924359836f086201dc84b80390f7a1f0c3b781e903ce08e40d78551036a2f1402a801501da108c7f881bd128a424c49f418b8a1a07cc722810100ae00841b7800b12ea253c4c9857b0072) (ReplayFast.packedGroup 6 0x34bc2488285127e254461680ab02ca06b2070c0210082180400d84cb019e002c03b8fe70ad2424c53286490c8a26444c786b30c3214642e387ef0b9a1aac3318d5f124a082406684bd09d60384017803510f623dc24489fd0762162c028824121ce004c685890e81c3008400580411fce006c26586010ad2192435986450c32424c4c885190b9a24942e387ef129a073c6af80730d5e0e8c091844f0baa174458c80e08247008400580411fce006c26586012126264428c85690c921acc2e386450c32357c3558a65131e198c086812309da129c22e84fb18be22f443d819b00c233c2091c01b019e01dc010800b00823f9c26586012126264428c85690c8a186432486b30b8e1fbc6af80cd097a13ac2e68925129a1abc2cd842f01c22c5440787cb210206bc02a88f713fa0ec4026824d159a21ec2038f5e81c3006c010800b00823f9c26586012126264428c85690c921acc2e386450c32357c05f86ab14ca263c331810d085e1d143eb8f9301ca08fc05280a910f6055c49d88bd072601840934041807a008400d84cb019e002c03b899300820dbc4ba8473006e15d421b8b5f01c2262427584ef0da632ac3238c2114710386010804106de25d401e899308e6006c2658575086e1f0c3b78b5f0e8a002c5328997006e1434070887d091a3c340d38d37124e22fc6a78caf11f20564142809e81c30084005803d1326006c265804112ea15d453289970df214341b78473086e26c44128b5f0e8a00dc7c98fb1032622fc6df8d37096a12cc2328f771abe249c5f78998808300f44c980210036132c00580770082262428690b7090a136c47c901114ca265c37c8c250a7e069c43e84190fa9010601e89930042006c26580cf00160104070887d20e600bc3878f5a81c3010401e899308ee0084277801b0996002c04080470912048469087f515ba03940708035015602a447c8d9b08b10486067815720e205948e44041807a264c23b86d3004213bc00d84cb019e002c03b8019017e03044a7849111f240446728157153a41ca01ec0210036132c067800b0b7a00f43ff87b900821c0437586f7131226644cb85fd21fa39ac2b3894f150644bc5c881c7124e23e42bd89750866121c89384b108da01ac02b895b017e325443e8479048a399c4e78d9680af41cc51d9070808300f42a1878b0b7a006c005802100ae253c0209065173e122c47c911712ea04844cc862d057104862bd81cd006a0304265861b1c66191c30284ad21ca1cfc3ca83d505a20ed414d4041803600f40108057129e03042de800b00ee262427780bb221a23e402089750b06449c6bf84b31491010601e80210036132c067800b085211c42bd843716be1d146e08041154902ee4c487ff0fda132c067846f08c6121c247897509d621f48398ddb0a5e446435e850b1332033461f4057807a16f4010801b0996033c0058b910b8223e44cc803500ae2444140906312ea15ec87e89970b563c7c4d7898908de123c27786bd20e6339202bc03d004217044cc8b9111f2006c265800b00ae2624245911712ea15ec87e89970a1a0084245911712ea0dbc5c888f900ee34dc45f80b5127a32840d882d9216502d62458b9f0b7a0c4481590fe80af00f401085c113322e4447c801b0d7a015c49388d51afe21f43df897480af0084277801b007a00d42de84cb019e072c11d80570ace41ec43e907300b63bda02bc01b007a00d401084cb019e002c7d38f6500833254839403d8b7a008400d84cb001610bc30080570c9219143598619007a05b402084870b06449c6bf9063222e15942f684b104720a040e381d70bc61fbc03580b5006a1af434a8699166a2492020c03d02da0084300800b0036132c02b86450c321924359842f0b7a033c03b8431055a14345cf848b05720b7c02980bb0326309403e853d096a0104104812102460a0478f8503220203dc19e4123816a186c16d4121879e053c0858123024204941a6801508420c4414081c480830ab424580210036132c300800b00ae192435980bb184a12d428681930a7a2e7c03e85bd0c8a186415c803d02da10bc1e48d890a060e24210841f04720a0411a80b500823ff430d81b301da0c4448340bb8036033c01e82df00a616f401084cb0c02002c02b86490d66191430c82ad173e0ae4035848b0a1a10c40b6807f04ea2b1c4d7855d063a081c55a8a0d038a16c469b80bb1e15081e13a85bd09162b1c2ae8231135e1434103829f0b5612d46cc431d89960cd40c5804102c234f43a28f9285bf0ab428680210036132c300800b00ae192435985bd1e1a069c1458c671a1a0b7c2d8850300ce38ac1ca8005000610841098bc9024d0b7e2de82ad1a1a165c2868c67034e3c34010801b0996180400580570c921acc3228619173e0ae4245803d02da10bc69d8687046a207405a861b05b60c4481e80ed836603b216dc91d1612241a15cc50d22fa145c2e686ab00fe319c33b8d0c855b0084300800b0036132c02b86450c32033c03b84eb055a006c067807709d60084300800b0996015c32286190c920bbc15c851b05b612f215cc0210036132c300800b00ae00f40b680410c8a186421780cf017e0b7c06684bd0a0a0ae4181c4ef08e205944da42ef92e61af44be42df807a05b401086010016006c26580570c8a1924217804105be03943a2873f16be))) (q (ReplayFast.packedGroup 6 0x20ec30082d900d2166c2b4850d14f2353c10388f31156136c0cf8b130a7e240435991150b6a21a469585d8840f008404784cb0016210458a8b5f10862d34020801b019e035c0e2842f1076180416c80690b3615a42868a79216e22e469b80d312f621dc15486c71c2d071626581c5124e353c47c90b706de25d4100c57522a5071628685cb217211b443e81939f2601f2047c0410036143403b8021011e227c0f984df034a253c5898df90a72266435986f90c36140c4cb80b30bfa369c47c82dd2022233443e8edb082a2a3a047c0410036002c4208b5f1076008421786010ad2166c40781af00d2064c0e2808f113223cc8c48db512150716010842f216e136c44581a500960adc6fc8dbd088a103420a86f911d600342d69189043a239a0c9c021085e002c42086010082006c2b4859b101e29e40d981b5011e064c10085e108f6081c0d282b7038a10546fc420789b62234431827f034e2bd2100c23904be091c0e288631e1a223a0e2c4db034a012c57a8dbd10dd064e28684db0886156c25e82030082006c35982cd025706940b6408f8042002c4208b5f0082006c03485690c02143444c893709be06941b58f330a720aa443b84ed011d01a62b4842f098e454a020c50d001621045af8b15108601dc0108e4520ca1c0488b836f0082227c44588990c0215c42638437213645447d68069089e079c43184af035e06cc0da81a718ce2fcc052888d112216ac1c786130a0600f601e82c28083008488b836f20ca39140058843169a21045af8b150996035c020854311f225d401a87650af62e6c84d915103d2009c0f3887d047e3c340dd823b124d010688b9065008215c42b788f280830084265911706de002c41d860105b2391406b90650a1a21045af8b15008222e4455803521363f040f388650366319c5f988ad020b16ac281404180421804265911706de1c045cf90651c8a16f4286800b10822d7c41d884300ee067c69b8dfd1822184c25a84b309da0ae4257835b014a03640d78041120223cc47f88eb006e2e6c35a83910f120b0c01390af1b120a5c0f588ec808306bc03b804101da0a04880839500ce084c2108bed06790366300836f100a347c228909712f501061c880770c26008426581af03661e2416190af1b120a5c01e8919122e241c05f86b503d500f61c8828101ee2b5c210401b8016210401089930c02071401e88a10996035c00d403d8042264c217850d00ee137c0d2853f0a721be430985930a06203c0598da711f606cc0da8913238624fa00dc0210016210c3ae801b133e264c0e28601085e143441c879510762bf4420807709960b644608d370c26164c4ce880f09f21ad452b866d035e12bc1ad865f06be029449f895f05860b148578297064a25440de82cf11f5006e286862d0b8e1bb4404910f0b9a1abc7978db912a20e8c1e5806b00fe34dc061895f1c0a23040828a591141002e010800b0036132c01e80410c020364286812b038a192432281930d66186446082011a6e267487e899f0b8e45f2100c021007a04ac06c801b09960104300800b038a192435981931182067c0b689770c8a1864237846708ca123484b887f16be1d147c98c370a2e06f20b6c50d02d907162b8856f11f642dc4bb419383260084005801b09960104217860102c204ac06c850d007a192432286b3037a06c62e3910e83270084005801b09960104217860102c20b643a0812b01b2143401e80cf186e3e7403c84db10fe04dc7d84161817e0582095c0d90a1a00840208601085e00f400d84cb001615a48498a650c9219143598619025611942e385cb134a24bc69b88c709f60b6476287bd1202454c85b897c82571434010812b0326145c4d2812d118e0b643de915312fa05b624284db0a7d04b60c9807709fa0e6409181090cce1a2434786150b5e019c635412b8a1a008405f81610256231c4d28dbf1a6e136c237848d12fa221421b89a91f2504ae01080bf02c21434067807722fa20242e686af0d5603341d183cb17f60434104812302563cbc035807f034e22e429e84730cf2289c096416181520b640ac917e825b22e445788b5116622b401b87a3039e09041008785044904ae067846f091a049409b81611f262ed43ea806d0e8a01641268d3d10b9049643b8865006e0afa091c19f09fa0e64070c12b001204b206cc02100821804217803d0036132c00580e1131613bc091812510fe05ec23c8cc11962230405280ab127e0e4406c8c43176a1d143a4805500b627744ef891319263be46b5852f1c32070c11c899d133e1acc28280f7043a18b42e386af0d562b5c33882c281b3008401e80e1008218044c584ef0016006c265842f0246049443f817b198223040c2816d08d6171c60980d9037a2e2a0b6c51b007a0084070898b024a21fc23c84ef0082180400d84cb001605b4359910f01b105b60bd8b8b0c9214bc30c85670ae21fd42b288fb15ba074c8778950824b006c01084cb007a0104070898b0246180400581250a3601e40c78c1312a239ac4cf862d0b8e3cbc6af846f09121acc6778976824b006c01084cb007a0104070898b024613bc300842f001602fc62181650e923964660918d13be24fc46080a51ad6066c0308129133e0e1c08685190b8e13fc33183cb0d59048e01084ef085e006401b802f006a25dc43f88fb0912) (q (ReplayFast.packedGroup 6 0x17840418df680bf00ec0058843146200845b5801b00e2211441c883b1082035c08d802b10fa227c2448047024100ae5188b6b02ae2d7c23b808f0da613bc2618a790c0215a42cd84af101e175c2f08df7022608e402a820d00be1c8439187b30e521d8421990ad10c60d6c0b280d501a206e411081db00ea00aa08dc0d70042130c277803b08ee002c4218a310da61494282884116be006c038808f16d629e441d897510ee226430085690b363e5c1ad8165095e203c2f08df7117224dc03c8c7b014a06bc02a820d072235a427f890b20b203b6341878881af0084005884116be210c518801b007601c404780d712ea21dc30085690b363cdc8168f33101e03b447940d78042130c277803b08ee002c4218a310da614942828b6b02ae006c038884114f2138c0258a4b041e031c283815f01ae18042b4859b095e203c2f080a50472369c57a8869036a21ba06bc4e3041e12ec101887d133222fc57a84051e5901c62138455089a1274217836f13121b4c5b585250a0a015c43e8489008e048422284e3113d015e0ab808102d241cc063804189c6083a01dc01b0016210c5a680210082046c01d849d095610bc4c989892252227c02b80d721c500ee08d80410036002c4218a31004200ec4c58993098613bc23c8601095e02940c788a100e214bc0ab8169038b031c86c40718236008401d801b131611e4005883b132613bc5648913031e22846da88fb0062010427182031082277435986bd133e18b428c910f0b9a05a40388928831f008401d89930c02046c00d898b08f213bc261800b108628c45a6883b019e035c77c817b05b23e4c4ff899d21de14bc460818504720e644a886b3079e108201dc11b0082006c005884314622d3401091290b06449c25f803b0ffe262444f80570fda13bc23c80d70a4e14bc7c986bd0a1500ee0208583224e12fc894811b0036002c4218a31169a01dc01086010076071406b80a30d661bdc100818f16e5080647b8ef911fd028e243910d014507162c19127097e121c87391290036002c421802111162274026820b223644342778447112207ec37b84af002202b420b840d09fe04c4443403b804218040208583224e12fc24390e7225216f408d801b0016210c518883b007622742778479095e2b24052888d05021f142f890631122165c2d586b31bc613fc29788871b3e055c1c3403b8ae201042c185bd224e12cc2b281c7096212d425f84872252046c00d800b108628c44208b150042035c01d8d030472418c24086b3031f13bc23c8d908237063c020801b0016210c5a68841162a20ec010887b10fe21f426184ef0b7a44a42438583224e10bc30084af0236218c87384b10966029416c835b08da1594432886f038e082c4348dc1006a01f40c28d9f1a06075c27f823906222db20c7c0410042011c0c78427085e2f8c4c9418f8082006c005883b108200840e2898b1326130c300820111f615c40c788a1205a3ccc1b380ed101d063e0108041038a002c41d801b1316130c4c98601040223ec023848910862d3416c8dc11182063c8e4420180423cdc06988a105b223020e2c0470912006c0058843169a20ec03b80210b7a44a42c191271476237c145849302462f8c83d8bf7205212fc51580110c26105c6e881c511f222ac445860105b107162de81c50f8a26246e0889e838b24ec6e08890808300841b7804112ea25dc1008877024607142b888f28403006c4b984790042006c4b984ef098625d41b7800b108628c441d8ac91216081c0b482011cce14bc479904b12f5081e010800b1076006c4b984ef12ea0dbc564890b0502130c4218601095e0294518851b01d20bbc297817502f622e444c839500ce031c4688dc91b1213fc104821484030084018801b12e613bc261800b108628c442089dd02d2149c038852f0a0a2484359910305dd0716010801b12e6130c4ba860106de002c4218b4d091e237c09188f31b822264148902d03422e9411a41238b0a048a020c021098e006c005884116be27740208993131211c421b85670af623e45c88287129e2efc091887d181a00cc44f843915a636d401181571ec22442091c2870b7a09b2020c021098e006c005884116be20ec300856f212e4544237845108e221ec407898b035e010447b81b3121e40b441a889d05b222f2020c5bd051616148868ecb008a2fdc20b8e2a8037002c4208b5f0042006c2468485091601044c9887f12ee00cc7d440418042006c242836f091a11bc0058843169a210453c8b5f011e25d443b80410ad2166c09185e104b2093448589211b6a08dc44c8f930996035a091c021001621045af801b08de12141b7808f107625d42cd848d10ee378c45c84650a1a1acc36386bb12f625f4091862d221e1abc1e5810c811f131c100404180361214246846508de002c4208a79162a25d443b88f30ad2166c12f80310bc231d435d8949101225f200dc0210016210458a8b5f10862d34020801b011e033c26580d7038a10bc30085690b36203c41d82d900d2143403b82070462172c85c846d00fa3e4c43b8865216e34dc43486130b5a34640da886b1cf221ba118c1af0a1a01dc49088af216e136c6f5819f1a6e23a429f86130b5a34640da89031236374403384150709081e010808f0996002c4208b1516be210c5a680410036033c06b81c5085e) (ReplayFast.packedGroup 6 0x10bc451905f005e02a402b803d1336166c6f1872d0e823c7202bc42f0a8e1514643403d80ee002c010801b131a00ec4408995085e417c02c8479114602a462f80e913460a744d086f71f0a05d4277915112f2028c6bf89d3125500ee010800b00ee006c4c6803b133600f402f88a320be015a02fc02100ee002c09188fd091e265421781a1053240b47998ba505ce24544a0892b19422c2202bc02100ee002c01d899b024623f400d898d11be057c14585bd09de265421780a9017e00d406f918d0e8a181c5af89a1057a1bdc8318978807b008403b800b0076266c09188fd0036263446f815f091e13bc4ca842f0ace151c2ce88a320be02a405f8035231900ee010800b00ee006c4c684ef132a10bc01d8979091200f42b3856d0886439c47e84bf09c612446978f5f1146254c4a08157015203040d6403d804201dc005803b12f2122400d898d132a10bc01e849f20be068479b902d191e2e9447e891505ce2c24495403d80ee002c01d8979008e006c4c68477132a166c01e86b300ae40b4031827f1c56228c6ef84171df601ec0fd87f7125623f453c82470bc1015e010800b00ee006c4c68477132a166c277842f122a01747e887c71256094c2e5807b231623f201ec02100ee002c01d89790036263423b89950b36173c087850109de10bc01e89150b5e0174230805711463cdc79988fd067e250202bc477132a10bc2cd84ef0e3e1d546fb87f3015205c477d8c87023e1b342fc835f0d22268201ec489008e006c08785010042002c03b898d09de2654217902d00c609fc71588a31bbe30b40ab80a900d601ec05f803d006a23f42488d2f12a606b44a0403d8042002c03b892b017e006c4c684ef132a10bc06f918d0e7e17e46508607140225044d08c5d072633344d18d8d0d1900ee010800b00ee006c4c68477132a166c277842f098215ac8a98b5f13621d143fb8ed9122a40b445180a91df605c401b86b30d8226d406f89a30a0a02fc0d8401b80ee008400589950a1a006c650849f095a181c2a3854d0aa625044d086f9007a230c01d8881034e3ccc697816d114623f44bc80351446254c05a831113363fbc2398ea922ba245201dc02100ee002c01e88c3132a006c2a68547094a127c21780590076077c4cd89790916445a01ec077001600844ca801b0c0e268437c8ca1128217e40cf80b909fa3cac080403b80ee002c01089950036181c4d086f90a9a151c252849f085e016402b81df114604ac4bc401b801601dc010801b110200ec4cd803d1186015c45181a5001601dc010801b110200ec4cd803d1186015c45189950b3611ec2178de30e5a016427d850d00be23f412f8031078a0224063806b0299017e00580770042006c440803b133600f446180571146137c27d8995085e42dc6da8049141e25e448a80c70066056c6694057932a166c23d842f1bc61ef40178abf1d52097c4bc90b711f900f6005802100ee006c440803b133611ec4ca859b0a1a10bc0cf805f1146015c35986f9134213e401e90b7090a136c47e82031bd6110c808825f08da156c2f087c7097a20ac02a805b152a2454649839500cb052c093405f833e008403b800b0076266c00d88810a1a26540f984df0166254c6df8da70c2623f412f81cd0e6225041938dd31b79015e01080770016067c0b689790036220401d899b08f61434264803d09da129c27c845d0a7a268462f8465221e04b201ec0770042002c4ca89790076266c00d88810066410c0d7911f0f7a1324067843108f6166c2178ac90fb60d6c5e28915014a250402a89f3002a13f40298613148500ee005802100ee006c440850d132a10bc722906509161c0488b88a311fa25e409b84c90ae611d47e087bd16be1f0c7c288c3033e34dc6088613134213b42d18f2319661f6c4028941122a02940d7838f0079006e286802100ee002c4ca842f034e006c04f90ab12f200ec25f84df114600dc05f805713361c046338bf309da017c46180a902b2463202fc1a7013e12342868b7100c234dc00280030b620e54032821308420d540864057804201dc00581a7003642ac4bc803b09be228c01b84bf1e1a12342868995085e173c23990431d5206bc3de82d91186034c0308d3711fa16b40d98385122900ee01080770016069c85589791e1a24ac246850d132a10bc7068b130a7214fc4cd89a30d661be42cd84730ad616d428185d701a62a3c41588fd11461f0c80a401b8042002c03b8f0d1256069c4ca842f05160a1413f899b11fa24541b39011039606cc584855705ce1dc45c280350072228c15b897880170084005884110862d7c518801b007601c402b89890c0215a42cd8069101e25cc02f887b00ea0ec413f88f70366243a03ac01b00ae0084005884116be00ec4c4806912e6017c43d80470c02210c518807110762ab445e8075113a06842718af480eb132c16c405f8036015c010800b10822d7c01d898900d225cc2cd85690b9e29e458a847b00be17842ed86b3018a16cc31685190fde17344fe894d1af223dc17c8e7280bf008400d8057001620ec01d89890b3611ec4218a3100e2378c45e884116be01a44b985690c02096412f890f11ee019c0458ac080af008400588431462006c01d8071108229e45af883b098613bc369847716d61494047850500be01d402b897480eb11dc36985690b36)))) (q (q (ReplayFast.packedGroup 6 0x252c4b8889b01820bcc03889830c4e1bec6058d7d00eb07bc611407182f239342698d3d0e8a385202fcb9f091616f40248c0f13b601fa02bc5bd090e0a34893403b80161f8c2c2896312fe05fc01d805700be01c42de80f30856252c03a898707521b1403b8923213e074413886190c4e2f1c4c182e71c9a2e2c4f6915080ef002c019847912c605fc67e824910a2277422e84f50f5628144c283fd13061bbc1738e5680eb002c2c285bd01e6252c4b1817f0076015c01984790f9e20642e786930b8a2b842db8923038e33f412483a500de2f5a038c585099e133444d8983066e01240638ad5016e313202fc00b096612fc4b1817f0076015c01987e308f21f3c40c85850b9e16f4079909f0aca10ac4a58923038e33f412483a500de1cac39789dd0efa26c43d5822b22a216dc2b786c513060ff427282f31135015e2c289712252226c6dd85bd000e121c893851b005e03cc0458983097e11b44a581c700d6030438b90ee80771614040803b12e216f42439127011612c40e8803d80fe11b201dc00b08f2258c0bf8585006600ec25f84cf099a226c4c18337009231345338de7016e08e44c380fd075e141c05e8af68077002c019806d08f21f3c40c89630b0a173c2de80f312960e9c0618ba9130e16dc3168ae1213e071c4918cfd04922f5a010c72f0e6a26fc4168ca68037030c4a8400b804201dc0058995085e006c4c6803b118600f444080d311fa015c0388979098200e42b980751336237c2e0805f1346228c283830280eb008403b800b0076230c01e888101a623f400d898d132a01c44bc82bd0f861dbc2b9803900ae235449581cb00c210bc2cd8b851c060cfc48a82e7023a2502038c02100ee002c01d88c3007a220406988fd00ae235449581cb0c6601840cd801b131a26542178047091228ec8768e2b0136266c451905f122a0d9c03c9011006a02fc0b281b3170a1dbc3b48b4d100a12b406f4057804201dc005803b118600f444080d311fa01840cd801b131a26544a981cd00ae266c2cd8477202201d411c827303ae020c0238489013611a423580790116156c05184bd019a01c479640a3839a12fc27191491145022e80184428107266c4ca89790b2a44ac57086c1134501d603b8021001600ec461803d1102034c47e80571336404400d898d08ee254c0e68061033626545568a8f215a00b400280031146417c4bc80c105ee0af451087a316be25043b78745072231b40948b85188613fc084891501da26b202bc077001600ec461803d110201840cd801b0b7a28ec24788df05162d0c41a8d4d17ee033423484eb211500f6010800b00ee006c4c684ef132a11e401e88a320be05ec017805711fa01d44a982f71a461d143a48b5f237630c44ef8fc1133608e429789790b7a419a03ac021001601dc4ca842f003626342778479007a228c0bd802f00ae23f41e18915029225041888075133601dc005803b118602e41408067042101d601080770016015c47e801b131a00f482f88a3132a166c80891970d661b044d185190465015e0108077001600f4451802f003626340bd803b118613bc4ca842f0106015c00080050006013403a8979030a022c5c8899b19a615ac48a8cfb072a09e410e85070b5a38d44d1408b804201dc005803b1186020c02b800300ea061400d803d009a13ac00288a3005e26340bd905f09de26542178953019a43e44a0839115260aec30982a10116266c50986f70ac62a24886408b804201dc005803b1186020c02b800300ea06140268979000a000401e88a3005e006c4c6817b010213bc4ca842f0b9e334c2b5891519f6316428381c91345020e0108077001600f4451802f003626340bd905f09de265421783250632250487c895280eb008403b800b007a228c017801b131a05ec01d88c309de265421780570002001403a899b19a624541ca8279043a04c455e842480eb015c000802100ee002c01e88a3005e006c4c6817b20be00ec46184ef132a10bc5c8828712a643e44a08c6d16da13fa02bc02100ee002c01e88a3005e006c4c6817b08f213bc4ca842f03f624542d38cd32322266c113892a807b01dc005803b1186065c059803d11fa01246d4403d80ee00840058995007a266c2cd803b118602cc0cb801b131a13bc21790110062097c03a8057122a334c02d816903be031c86c897880eb008403b800b0076230c0cb801b131a12fc2608f3f12f2254c87081cd00e1015e0108077001600f44cd825f202226542cd801b0076230c21780571256072c038833321c225044bc8faf067d01c603b80210016265418d832712a62504650873080af01dc005803b11860e54059819700ce049c01e899b04be00c480889950b36006c4c6826711a205a40868be1078e31ca01ec02100ee002c01d88c30166065c00d898d08f213bc4ca842f2252098c4bc88fd098200cc7e087bd15922454140839500ce04c409384ff0dee16ac10c9183135e10842fb861508ce0d542ae868b0412345c333403b8042002c03b801b131a2654217803b110211e40ba8059007a015c4cd912912f2130401985a50a8a169c8a88915136236d439788fd203a0454468892a80af00f4010800b00ee006c4c6803b110205d423c8995085e166c8bd825904be24546da88fc807b002c01080770076220402c801b131a05d423c84ef132a) (q (ReplayFast.packedGroup 6 0x46c45188c9111e002c03788970112228413084750a363ecc26e8893074a073c0808465023a1acc367853b024313f4452411d801644cc01d8fb31126073c44b83a509ba189c037889f0ad6166c1308475085e286c2f0907f0936127c41188210b6a1f1c5918ac90efa229c02a81af111a08943118eb70a260f840ff81ef20ae1992080c4dd113e2bec29f88a70d6616d483f40898016227c44b851b173e01f44478249011215bc69388a281132e7c035803b006611d444f842f020222342d3805b01122ca4397849b13624542080c00b00760374449848b0b7a161444f889704fa44fc61185f5114a228c359860705ea39fa007c00b0a36055c01d8049018e3274554804108620dbc007896112ce24d44b584c70ade183407f887508ea45443de810112d2303c4b284ef02ea2b243ed88b7121202946994101801600ec4b3860d0b362a846f1890919aa22da07fc00b00760124554896b12ce146c063804112c215bc263836f11be01e40588969013222dc2cd847322a64574484400f8a36055c063804100922aa401d80ff0202137c6ad8c0f01f2156c2b1855f001e07dc11c811310fa220443b887f0237131c36a8a1a8227123485e410181fe146c0ab80c7008201245548c9d0076044c08e811b085e048408083011162028449d4121918605dc4c6411da35222e208dc8bf02ee2622080c10110f6078c46f898a8227012401d80b321b2275c218836f05ce02c443e888110f621dc080c60108e23e4207fc15700922aa464e80c7007605cc0bf80ff131224ec5d6898d117a10bc05990d913ae10c44b98d3316fa3a0448740ff80922aa4063803b216e137c6078bf902a203e407f80b305ce231c46088b9117e230c01986c319dd03b61968fde81d3032c0e9851b0b8e18c41f3831305ca1ac470d814e81bb16142de80f281af2d345188d25094e433a069c4e51f75025e02281c1065634b404b8acc80a301ac7048078807700ec43c8051091a122406b897e80a31f8c028889b007621e402280b5014e10c44b8842b016222ec06b897f0a1a137c0d18e052172355c74485390d66248c4c08367121a13b4125856b08e6034a06bc03b0fc621e4028889b086202c445d8971085602d423884f70142260c2c48bd3066e214c578898106ce1acc48682570ad6034e02e87c68163011479680b3151e01840f840a78b16138c22540a1899a1f02028c00b007621e424c873d008a033c06980510b9642e403d81d104de25fc8998983014e42f4050809d00c206a2053c4d1016a1f8c237848f091226044b88569085600dc3e08e5501620f62028c7e3007621e405a892300a2260412580a7091a12244bf89710db20352053c0b50fc600ec43c892300a22604125859b01a6029c0be86d908ee03544b88d45130615a406885e1130e29e42e387ab14d642f206ac4cf1435034e01d8879008a02d418682f305fe260c4a58939038229da053c7e300a2260401d887912fe42dc4b8856b006e11cc05a89230496166c24c873d0f9e1fa402280a711760674030809b1d1201ac03c890d02c602fc1d580d10a1204f43ac8a0115ba1e9406e8f1707e9029e3f18051130200ec43c897f216e25c42b58037085611cc2cd89230f9e1fa405a816f01a2261c28485c71e5e42f403580bf075604f43ad875914022d7c56e87a5174e10dc0538983097e316c49c40d184961b0c1d68e8480a31f8c01d88791246033c05a85850b7a0a24326848f11be03cc5db8983017e0eac4a586b3061a01444bf9099092a25c44c3856f09a6186c1eb4051807621e449185850b7a03cc4a581cf016a033c3268983061a237c05f8163091e0a240288985205234d44868987047a186c71640518016148405a80cf007621e43268983061a16142de80f31296123c5db8e3f11be0a243348c2b0b621c144b88063037e3a24578862d0a3201440d4833b0022271205ac00b12c501de37886168077002c3f1803b130201dc85b850d02a2166c4b184990fa625c4130873d16a200cc21580d1113605e44e48a1913062614313858909ba1bc425e87470cb2194405e80cd05ce0cb42fc893901a61b0c05a898681a705e401982611ade0ffc591874505560372068c00b0fc601dc85b8971006600ec4c087d316a21f3c3f4896304c2166c0a8852100921dec26f894b018a03440618c1d1876142439a86c31489034600584df009242dc4b887d316a2258c063818d182e03ec07c8c9d13060b9c05989390daa0ffc1b988ba818b055c0b38173018e2f6445d40b58b8e143c31181470ce62d2a051c30d16ad01de005897f00ee258c01d898102fe098436987e30ad2120c2cd85e122d620ac53c84bf09a2133454a87ab113625c462580490b16112402d86a7002624344a58e5b05ea3f544914077801625fc01d89811306189c2c489631406020c4b8813f00ee1194079894a8107002c4b186d90fc61f4c2cd848316a200cc50d85e1097e133c415889b152a30ec7dd407780161f8c4bf89830f9e20c44b1817f0076260436c8a030b12189c2418081009a04fc69484e11092119405e8b630026004489981c703a2248c03783a5068616d44c3861d14520b9c17482f3180e2b3449c889b0db60a4c64e8fbb0b5a13fc0d5839b025e086c15d8359021901c64db8e148077002c2c285bd01e6020401d90b7173e01ac02f813712c6) (ReplayFast.packedGroup 6 0x15422f8801002a159c2b4843113ce06168948950807b012419581c1159a03d423c80b3010200ec0cb8953030a030c1d089a30a32171c0cd899b04e217ac01e419b801618b419581c1016600ec2e781150e1625e41cf8d8f020e162c3c18b63057619f43588dcb025d065e024803b01ba05544cd811512f1061623c895301860e844d1862d0a32171c35586af020e184c33283530581041e1cf866321a503d600586b30dae1b1436c86d110a6268c4d0899b0c5a14642e38e130d561abc13883b2813302cc08787ff13121cec04c82a3015e03d435986d710a6265207ac049021e02cc04c832b03822b3411c803b01ea26542618d610fee277c74887af12ea2c140aa894e81eb012408780b301320cac0e08acd04721f3440a803b0fc211e4426808103b218d446484e51dce3014671807f15aa265c2fc8561017a12e4794846d074225d42bf84871326167c46c8b2506ca198204cc099007611e402480f50c4e1624272885319a22b543598617017a1b6c1d0899881eb00ec49e87df10621ffc3a5806d132a328436b84c31ac20c043fa87f113be28b450087af0c86186407a8107129e187c06e82e1075e264c5d38926820f0e9c061813506c20fe207ac7ff0e960c7c07a80eb129e12f40618505020d026601d84ef08f201b40248c9d13ae39a449e82e7063e2654650894f0ff2130c81380c3124e2ea42b381d115c2266203bc00b0102017c01d81ab193a026403b826108f6061445f893d09f601647848373015a26f20c2c03b022a06140c7c11903c506162cd803b085e11ec1308c9d009213bc8b088b91162162c08b860d05ce0cdc4618569204d045623d82611586130427786d91a9614ba04cc00b0102017c0d58c9d007616145e780dd013211d456184c109de061402c8175127a00cc1b980ad137a04520c2c03b116601b40618ba9118e18b46f385bf11861fe44574175807611d402c85a5001600ec27784c108ea16145e7836f0a9a15142a881750fea358429786b30126214c753894082eb26c421b409986de25d445c8973126e252427d805908f218341b980ad22ca0ba408f855119f101de64e80490076262c4c988c1127e11e4277842f00b218341b980ad22ca047c2a887510eaa1e3c82282af12ee0b9c2c5811680bf00ec85b843106de026403b808100be05440a68175132625dc460806d006613ec02c811513ee1cb44cd8bc510a61bc42c94175807642dc1b7826102ea25d445c859b22f505d6130803b216e0dbc0c288bf22f63c242cf872f132e26c4047817513290616130803b216e0dbc2cd856b02e201b4019811b0b32230c46281758de2214a0b8c26122f600ea0a6c00b02a20dbc4b38961116e25a401984fb00b2166c595811480ef002c85b84310132137c286807710ea381424681a302823d5a03bc03b216e10c404c877b0a1a01240a681a310ee21c443e805f10fe057c44088c910a601dc03f8535038211b42b08ce282bf0bd4034405f8b0a017a0a6c77b216e00ec64e8d5700ee05344bc8877126e22e44a489770602057c27d8373015a0e9c36a890b00ba1d3a03bc6270b12214c03b84e8829b00ec6ab8c9d216e0dbc0a68995127a22fc4c98301194213ec05685750daa44ea0a6c03b1aae327485b836f0ef605340a7815f10e221fc440806905d221ba0afc48d1d1101a62b784c700d227b4620414f920e244c482891505d211cc2b586d5224505363bd812d029a0c041748952825b2504096893e829b1dec0a3888112a6266c70283a708e615ac3598b94828f06dc30684c71d4e2304096c25702350266005803b216e0dbc0248199016602c466a8c9d13ae39a4173809910ee21d443e886f10d62204300856f0b4e06dc2638803229e1f0c44180691efe21fa04cc36f0ef6022404c8975126e252448583a704aa169c02d8371036e2764751409988ea02644a089950257245401985a70eed02663bd84c70132253c49e8911074e09541b88ea31d221eaa04cc56f0c0211d403680331cfe27dc35986d500b63d2448940898016259c4b0890912d601b423a803300b627da007c00b0076055c0078089193a02640b3816902b6259c49a8965116e10bc30690b7016610c44b08e6919aa00cc4b589091f5215bc2d391788133012404c809b024602c408e843108ce029a091c00b10ea05ac43d411d8162423c24484308137002c04d88b702be259204dc16b02ba22f204cd0b70ef610c404d8b9f023a123404c411d8016055c64e887510fa21bc43b887110fe0aa40ae82e9074e15ac43280b319aa39a443588810daa2e5204dc00b007642dc1b7877b02ae3274024846708d637e4359809910ea21f4437887710e201fc30682e9119246c444082a91f0d026600581571bf21acc26f850d0a7200ec85b836f08623274058880d0a060504378815d1162230445c88bf1186183418084732271022600581570076225c44f816702d60574431889d110e011474b850d216e123403088a111322dc404d823908d6046c45186270b121374079835c801f002c0ab800f112e022444c90b7009a22740bf817710c6221c03c848916710226005803b001e227c44b81570112218c02288df00f2228404c859b08e6223412b811b1146040444e86d92255040603c851b091a026c03081908113002c01d889f112e055c0b9817f110e227404488a104c2))) (q (ReplayFast.packedGroup 6 0x44a448789130dae066a03bc51b009200ec2d380770b0a2f3c607887712f225cc02d84791ac237dc3f940778b4e00ec21780c7012e02b412b8077110225e48b080410302230a056c0c710fe25dc12a9161008206041764097809211bc05382a880ef15a412b86d5007618042d3842f01122c8c0f181b7216e0634159405f818e146c024803b10fa2654488825500b601744ba90b70b16029c8948df5008226242378993084e060427785a11e2a22fa02ec42908ea131c6258e910e5e1fdc4d88d61011e2b0c6078992809f031c28d803b11be01e40278189015e03f4409811d193a054c218810b01fe0f7c1ed83e100ba26544888975132624f44938999060215d42d0847301a101761b7805d121622e44bb8979126e25244be8375015a1b5430081b713f501760a7812d0c1a0dc40db805d1186266c4a989a3015a1b0c4fd405d8602051a01ec049001e00ec02f803d00ee03d407780fd086202c402e8119131226344b988bd03c6243c300856f098e262c1ba85850b7a0a2424780dd166e17d44a689250d660e9c17a823d159d017601d80fd086202c41b7805f09de045c08f84c1012e065c0d288bf132a244436b819f00ba14bc2c285bd16fe38fa0d2c03b098213bc05880fd06de06942c285bd051238fc2fa85970d6614bc3fb8b5f0f96015469681a71d2a017448241a7a12e230a0d2c4c1033e24544cd86d904ae286a0cbc03b022e03f408f84c109de10c4058805f0092189c2c48bd3119213944298cd10d6617e42978f290fe6277c05287af1a82065c1b38df7034a015436d8d2d0c2d065e45f894f1222264c4938375074e092c1fd40978076130427780b101fa0dbc2478097033e065c313858909ca214c66886b30bf2185c2978f290db61fcc0d288bf015a24f20d2c00b06ce37dc17191af1181067e26084ef0dae14bc3fb8b5f011e23040508992832f13bc4ca88c31282266c36c8e9481fb012407e411f807613bc218836f12ea242c05885a7117201741ba87cb0ea61fdc08f84a10a5e1acc36b885312f1045e024846f08ee11c4053897712160c8c2c285bd01ba2cdc71f89792346252449085b10dae1b7406181cf05ea08f419a8b0c81df012443d80ef08de11c4053887681df045c01d887d10d6169c277842f021e067c3fb87f30fe22d7c3e58afd140201741bb8865110602cc0cb81a51102425c04480ee834b012446484e510a62b5443686db017a01cc62e8884832f002c01d84c1098621dc440858b2252065a0cfc00b007613bc297912d097e1304261888510ee220470e858b032f333c4648292822f1acc36b8853110103d6005805f00ee012401d81d9037e02bc43e887b09de045c053843110ee335423881ab10ca043c1e98e9501ea2b3208bc00b0076017c057887b09de21f40df8077009211bc0878acd17aa08e407a826510fe125c436858b09c637d4353811700e607e4006801110e206ac1a185630b6a22140cb888110a6334436d84ff0c2e16b4383419785ea28d2087c03b09de21f4173833711021804664856f0ad203be43b912910fd02be0df804901dd01de005804910ea259403b896b015e06fc077c06304f62b3451580ef002a10c407ec489014d02be005803b12ce242404c896908ee022204cc00b0b0a16f42478e3f234605042d840898b4e1804277842f0da634842b487f714f2203c3e5820d0bc101de005803b12ce16245e98d451192214c19b896912c2247c3598af108e6166c8958241121100f6005800f00be012401d8081007a259c4b2842f00da11e427780770c4e162446484e510a60cdc668891f0282464c27f86171212070464e80b717aa043c0d54077801600ec02f896508f201b44b3896b00ee10c44b08089006633544fb8059116d01de005803b098613bc23c8967085e01242c591291bea25a4009859b1a42282c3fb891f1d36396c484403d801e017c03b8099007a0464561897303c644a44c5403d8076003c02f8077013210bc059847909de00f405780fd0b0a2f3c06e843119aa065c061812b1ac21fe40cf87f30c5a2b242df890282572504095897883431b141d0419f89de11e421786d71ac20e843f98ac91231065e4a9893112920c040a1c56f1f3d03f6005805f00ee02cc0578081009200ec0a18197017a067c31981d3063e0b843c180fd00fe10c424b84b119aa11b41498d72833f006c36c819b0186254a0cbc479032e266c4cf86d70741065e23c86d903360e844d141438016050c057803b09de020431685190b8e1aac357865d033e065c13081150db2066c4a0895312f21834174858b147e2b843d381d115fa0fac78786631341050e00580af01021c240a1819f863e032431682e10f0607220a1c00b0e161c2435984790076065c130859b033625044a98143074e0ba4742419b8b36098423c8a7d1ac1065e01d84ef08f224fc4cd89510c1a0c043fc90271252159c58040af801611e4024803b0c4e16242728853066e31346688ad50d66185c05e86db05c60e844cf403d8016003c03b80b30102017c02481c106562b34057803d119213944298ee719c601fc56a84ff0ac212e423685eb0526043e2d680670e0d02be024832b03822b3407a8239054600ec2778479001e017c03b8099085e02cc08781d9098618046b08b7b0fee1fd43f989df015e277456487af0e722c143b18c4b0372) (q (ReplayFast.packedGroup 6 0x25d42648037007a264c0248089129e0bcc060805d132a189c2c484dd0ca2302c25e85f9065a033449e80ab0f221d0416c87db117e13b460d405d8daa0172044c00b007642dc4ba836f12ce023c4ca830d0daa0222047c5891d81012600590b712ea00f44c9847312ce1acc02482e7061a0bcc17f8995129e24f42c486f11f66074c0e089e701e62f1c4cb80450b6608e42cf887d1a26324a024c00b0d6600ec01e8993216e25d401b836f0a1a259c024894f03a602244ca85890dca33ac7d98321178e266405e8163075e08e44ea4089801611cc01d84c912ce18d42ba808f1cfe2d7c2fc8ca10bfa1d1449e8997212a07041898d8f117d0126359803b216e25d401e8993006e13241b780c10092265402ec575198a023a024c00b0d6600ec85b897508e60dbc4b388c90dca1bc44938999132e092c1d681cf0b6a167c2ee882b10421f0c3be8439004608aa01ec00b007642dc4ba803709920dbc4b385bd01ba122c5cf894f00d60bcc060803d0d661ba437a8999132e0124027c6fb1329012600580c10076259c179861b0bfa190c421883b169a0b6470a88bf1d2e21f201ec00b0b0a00ec4b38bb70bea21f411c8742801f002c01d800f007a225c44f842f0092218c022804f1142017444c856b00be227428690b9111e092c08d88a30c4e162426e84bd010e03343a38a770642430a043c48d0a1a06440c3810080bf11cc27784c10db2335a02ec00b0076227c44b90b70b16351444e88a309de11dc30080890ad2223466482e715e1013e005803d0092218c0228897001e16142de82890c9a123c46f80dd166e38fc8d188a31126223c35982f5074a073c061804f113242dc8a18adb17c6439c0d484b10966004c0088acd0676271481486dd111a229c11e861b1451013e005803b007a225c02488630c9a228c06e889305ea227c30085bd23461acc2c2848f1c7e165c022842f086a3f1c2b784311cfe19242278471108220ec3ed889d101e0294286880d035e024400a4049801600ec01e889f112e003c024804f113204dc02e889d0a1a017c447824914aa1cbc4d88e9f1146189c26e84bd010e228406e8b9f175e03340a24087801600ec02e889d0a1a227c024889700be223c1248a550e5e26c474f88a30c4e137425e85890e6a20b4217859b0ad6176c50c91610bc216cc2da88a5110e1acc07988a709fa033450a405f8016012401d889f112e23244518fc7212e2d7c420805f1142098408d405f8016232445185cb113e225c2c280dd091616fc13888930bea186417a86b317150176005803b113e225c290811511420374449805d111e232445182f502850176005803b112e148408a88a1098213bc024889f085e01bc42891930d661b44153888c809f002c01e80490076227c2178897001e42dc026858b113a13bc0278465090e03cc45088930b36098436c8f150336221c45186271192138469488492266223c05e8b63002600440e3806f074a41fc8c985b5111a017429680cd0016229c45186271126225c28587eb0ff6187471782e705d2196444886db07360aec27f82a1021204ba02ec7f713be29bc3d7822507f60ff40ff835f05ce086c32c86570cf616b2027c00b007642dc44e858b009a227c44b844b027e12cc45180d3114203742df88930ff2223a024c47908ea227485b8898807b002c0078049007a013c02e887500be11bc23a80a712c1017e005803b00ba017c484807712d6259c027808712c242dc8948965011225a2043c00b0076259c48485a700ee25ac300842f086a131c2b7909708621ef40578805036e24d202fc00b007601744b3842f00ee25ac0278875018e017c7dd8d5b097e138c4b2843112c211c466a9097006622dc3de89b100b2378c39780870b3601bc4b485bf123d017e00581bf0076259c30080490c3218b42ad856312de07e40fb82e7047209f404b89690b3615a435d8a8c80bb01dc02780c7009200ec02f81bf015a1864259862d0c66156c2b18e5b03f207dc173823904fa025c07880b1086a10a42188cd5033e03bc0c680f9014a03d443e805d00b222fa07ac4c7085218042b78069198613ec46040f1910226544d189531256266c36183a90b6a073c35140b1837e01242ad8e5b0c6600ec058887d12ea253c49390b70ff22622058c55b037e01242b181f704fa025c0fc8e5b0c6600ec0588431216e03c4087887a81e3034c4a889290ff2262a069c6d50336078a058c03b085e156c0df80490ac607dc13e881119aa21dc4bb88b90b3605c2056c07700be06fc02780c7009200ec7dd8d5b097e138c218836f19aa02b44ba897310ee25e445c84ef1ac211e436b80590fee1fd40cd87cb145a25dc8cc8e70815b00ec271843119aa0dbc25f81bf009203bc2778471015a1b5c0cf852f17aa16fc3fb87f505ce043c0788a2d002a01543e58e7110a2249a056c03b01de06fc0248881132a230c08a899b17aa0cac0ba40778c4e034a02fc04f00be01dc21a8431015a02bc058888108ea04aa058c049007618042b780b101ba303c07784ef08e2332418082f5126103be561887a8163131c2b786010b4e10bc09681b70602201403487bd22a221fa057c0490382327405b81811e1502b603b803b00be10bc024886b122a11d4263909716be1fdc6b08ac30ef606346078c9d029d01de02f803b00ee21ac48a890b216e) (ReplayFast.packedGroup 6 0x2c265842f0c02425c3de82d9116e26c4412872f0ad2166c23e8a4d1b061acc35d896512da25bc2868631192621d42468f80811f002c2b4803b0c02166c2178ae1178e25bc11c86bb08fa2c8c4b081af009a07e2044c00b007603744b4859b03a610bc2c4832122662f1c2d9846504720d0428f896080bb00ec01e842f001e024404784c502fa13bc05384770db214bc3fb87f50fe6277453c8a2d06b63f9c051893112a6017419688c90111028e0be803b09de131436c84770a5e1fdc53c859b03a6028c2c4832122662f1c2d98b888147074c01d817d09de131436c84770a5e1fd45168fe70fee29e40518ddb125625e42e5858b225d029e01d808f09de05f4262842f015e0354026858b0162037407984650682111c05380132302279c055893e816302bc06a858b011e05f4067803b12a216f40038057224e121c053806b0966022c36b85bf1516247405d8479005e092483040af8076023c277817d098a10bc23880371bb643cc86786d70d8a1b440538589015e24c44ab80ed12a902be0e980dd15c2267a047c03b015e023c06f90b701aa132401b80b1014e18042b78cef0c9211d4420884316be2d345cd802701ca058c05d80dd11120aa205dc95111be21c2058d0b701aa00dc01d84c90176254437d80b08177189c28684dd097a02f4464858903a603747d983211252058c1d58bc701ca08e4599408f815e063c85b80e1011e02ec85b80e312f1023e319859b0b9e1624464808f09ba16ec19086f10cae3e6c06940e3a16e166c2e7803b099618042b48649145a1ea407182a922b221da071d0b7008a42e4433892102c6405a05dc59b007613240348a1b017609841258881217224aa070c59b0076252426480690176254a057c03b03b21acc0578627010a02b428690b7011e13741968949097a24c42648037016202f4055895101c611cc4d48ea8815f1acc01d80af03c61b0c36a850d216e268c4a989790c5a171c35784c9006e11cc1f38ea902c602fc5d140af815e1acc01d842f014e132c30086cb0d7e037c28690b701aa00dc2b780b112a226744cf86330b8e1aac35783e50cc60f9c494810d02c602fc0b0807321e60394460893f0e8a13f41cf8d3d01c2067443f40b1807616142de80dd0916468c2fa887104721522057c6b3007613b424d844f094e129405780a70162035485b80df931603744a640d592ee03744a440b1819e10d401b90970ade2d7c3a2884101c6039c32280bd017e055c0bc86190a3612f42758541091a122c43f40af8076129c22786b3085e078c36186d50a1a42dc4d1895312f218b42e386af006e0f9c0b18b60812300f4007803b05ce0c34048849b09f2113c27784a7015e1acc1f980ad12a6029c4c681d30d8642dc4d189790c6200dc05f8d151d5102be17381d90162232404280ad216e2c7c378892d12f626741258a1a8123002c173803b007a10bc00781d9012202bc05886270b12232404280ad0a1a42dc58f84dd0dca1bc425e86570b2616b430b80bd0bf20704069897712a224a4264803703a63ecc0798a77178e058c2d98001008a0a4c8c682a910fe02a411488c103fe325a069c03b01a6132405d40d3a16e24844a4897d04963ecc53b85b502c601cc016804505523ae443b40bb807610bc01b856b08e6286c5b2824b0b661d5a058c2ff061a0b9c01d8941014e26340e090b712f2132450d823904c22b340228880815f024400782ff061a0b9c01d803d085e1acc1f983f1015a254c4a080a7131a074c2cd86c30a1a42dc4d1843112f2171c31884c9006e11cc1f280bf1d5224ac3de8b5f136201cc5e287450e5e023402a80df110202944f840ad83b2189c2c48c0b01090246005800f05fe0c34173803b01221acc36c86d1014e189c2c48653012624fc308899c814f254c06e899a8123003c01d84c5061a00f4217809112a6074c06e899b08ee354c3fb8b5f14f2028c49585cb225e159c2c5915312f1028e23b859b04962fa42f090a713450246007803b098a0bfc01e858911920244051891d12a22f4c003887110a22522051c8c90b120374079893f125211940e0834114ee25dc022885110fd0246464803b098a0bfc17384771aa61fdc4ee8a7900ba02262c4891b123a1d5c0e081d30b6607d411c85de80bb11dc2cd8589049613cc06a85dd0b6603cc4388d45129100f6005800f0076259c01e8989098a05f4277805d129e03744c984770db2354c3fb89dd01120c3417f8995127a23240e0892714ee13cc022887c8113002c4ef87af007603744c981d312ce376c4ba858b01e62b8423285cb13320d0449383ad174e265202ec00b0076003c01e898909de259c0be84c505e6030402e89950dae025c4ba80890b162dac3fa89df15ba28b43d78e15014621f42568adb091239ac258899914ea171c5778927074e2e9a044c00b001e00ec4b3803d131213bc02e89950dae025c06082f3058e05f426287cd102a07644c985850b7a02ec04487ad1086024411c85f50afa2e7464d861b132e1b744cc409785e605f42388f7c8123002c4b38b0507fa146c1d2846d00fa249a044c00b131213144b38b4d1462385486787b510f90176005800f0076259c179803d131213bc0be84c50b12232449383a50092264c5e9800710fa14cc4ba404982fa11dc36c824b146500f6005803b12ce033c28690b706de))))) (q (q (q (ReplayFast.packedGroup 6 0x13242178715212e3ea4237844f10f6220c0c585f50bda1f6428686ab03de07b405480ab0ce221946c7886e81230bcc01d897712f221dc2c284cb0c02030470a80890e92248442281d10b7e2b8430c8da512f901c617982c7007610bc02280c100e2024446f80b102c60e9c053897912e6132c3008e9702c222e2053c6b30076132401b80e50e922b7442287a907f233fc4c68e970dea230c1bc89a08123262c4cd89770a1a123485c80910d661afc365899f133a18b42e380af15dd024601b856f0c02132c2178e7f0c9228e422784511076203c89d82d9035e029473288c080e300ec2778071133625dc36b809680e300ec17984c5229613bc0be8045019e161414488df01620e9c359809716ea24dc28281c1210a2a2c0fb404d801e02440be858b00ba0bcc024803d019e00ec060804d00e2122456d84b114ea029c49440718b1600ec03885cb03a22b842b2808b0c3211bc24384c5133e266c43f86bf1716035c4214071898a24ac43680711ac10136007805d018200ec179803d012213148a584ef02fa162c02482c7085e087c1d281cf0112013443f888110de16f402b9127090e1b5c8c081c1011611a403f84b3014a02a443280d5227e21ac11e8a2903161b7469a86ab03de041a06ac58b090e439c2de808b038242dc02e82c709fe184c06982a105860b041cd81ef0b62397a069c109160d0136007809102fa162c024803d019e00ec244804d1336029e2de805711be2a2c045404d809a162c244844700222b6c25984b121ce01740e783a5043e003c060803b012213bc0be84c5216e0bcc02482c7007a10bc30091810152029c05880d30b8e1aac3578aef015e199427f8357069204bc46040d3858e267c0de8bb11cc102c62de91a2815f002c2e386ab07661aba053c00b0076003c048817d09de131401e842f230202a436b804d0b161224223801100262b6c25984b121ce01740e783a5043e0bcc8a590b700920b1c06791d300d611ac03c808b1aaa2a2c4cf893f11821c2c1cf80a7159a041c15d80950d620a841a88128814f05f401d84c503de0ac2048c00b0b16013485b800f00ba0bcc02482c7007a033c01d898b131a16f402b9127090e0304265808b08d212cc22390e703a2004c0088925011221ec8d182891cba237c8a186b303fa06a419d89c50cf61b741cf82c313220a5c0f540898492457a024c03d001e00ec04480490992132c262809103c642dc4bc4091801e00ec02484c5099212fc02e808905e6189c46481190a1a42dc04384bd124221dc05e80ae8093003c02e808905e600ec01e842f0122029c0be84ef08ee1b6429780490fee1fd45af8a2d1fce02c446489210ad6454a058c6d909de025c4bc40a7801e00f402e808901220bcc01d842f014e078c28680b1091a42e4069815f0ad6454c4958b5f04961d1450d8cd90d661b3c4618f811341034e06082f30b360b1c4bc89210c0215a41d281cf1bde210441c8a2d14f21e543d490a505a22e9c2d9833502c62bba058c2f30b36173c15480ad02f2098460189790ad24562056c88102be21da053c00f007a0174044809105e6173c16380cf0076189c08c850d09ba12f405e80cd014e092c04382a9015e21dc0568a1b09da13ec3598c1b10c902be125915e815b16242cd803b085e21dc2b5803722a628743de86b306b6302c196886e810f003c067805d058e189c28684dd097a03340228086814f003c067805d058e189c28684dd097a033405e88c9007a022404882f3007610bc490856b006e454c5af874501ca38540ab886d008a0402048c1d9216e024404281e281230134179803b085e05f427784770db214bc3fa87f315ba28b41ad8fe7009202444648d451a5221b405e8e148123162c02682f3128224ac06081c113ca3854440404985e60e9402440898016017401d803d085e003c067808912ca131423b809112c2029c056896b0c0215a417d8c79200a2104421883b107221146f49075005502b60058477007613bc26286271192351448f88752396274427940a7801600ec044896509de131421786b30da625ac3138d45180e21d4196802f239643e449a4091801600ec007803d00ba02244b2847709de13142cd842f086a15ac8a984310f7a2d7c6fb835b0fee015449a80910d9a1b4c360896d12d625bc2c480ec8123002c01d84ef098a033c2978efb20ea22dc43a80b913e10226005803b0182166c21790b712c213242b58473006e454c5af87450f2224d40448b650122411c4b540918016232426e832d123e3adc047c5b512dd0226005803b216e25842648037018215ac217915316be1d143c889350f7a1484359808912d60cb40564089801613243c8893508e6166c217860105f6439436382d901ca129c4b688b702ae2f1427e805518d50176005803d001e01744a380dd12d20224239847712c242dc4b24089801600ec06e8969011225ac2b48601099618cc217808f05ce0c4c49a80ab200a259485b8961006e425c5b08e7f16be055c35d874512de08fc05f80e8811f002c01d80dd12d202244b585690c02132c0e9842f011e15642c58961006e425c82187bd16be06bc16c87f7116e024411c8acd0002000c0228875049a3d6c12c891f12ca242428680a71cfe0c1c49a80f707360814162821d0c261a0c6428feb18d5029e00586b30d76028e1f2896e8123) (q (ReplayFast.packedGroup 6 0x1634860897310ee071c26288df1ec6340a06ac309006a264c3f0898910fa206c26284ef11be123c3da80bf188638ec3a286b30da21b1436b8a6f132e26642db89951a7614647008f2f2182244453a83a300d6071c127822b124d034e048804d061200d412d80850162264c4c4897508f216342c1899500ae1b5c0358fa4816300d405840978ae610b489b409181220c2401a809704b602c661887451bca009400f8d06812f14340268309006a025c24284db222e04fc221887f1336159c85c8c1f1e8e24a204bc091009a0c2401a809712ee21dc46f90b9017e24846f280a7934e39d204bc091085e01342b991370486025c04c90b900fa2e7c43f40999252237c4364097812210bc2b991370486093c11c84c9009a0c2401a80bf1bca1d143a48b4d162a2d7c422833f1a1e426c237844f03ce06bc2a98cb1014a026485c8097125102660008431019e04940298d3110d5025e481886d1236018c8c1892d165a326c4954091809a0c2401a89930fc22e7c245881b00d6445c4ba808510fa237c85c80bf124e379412181cb07561d1439f8add14de28043d4822b010f04f41fe869b0b6d0216184825b180501be28d8b9f0916137460b86fb028a14fa026c06f04ba0c2402686b30db21b0c0428989132215b4688842f0a32171c6f6894d226e0f9c4b987d51a8a21ea042c62704ba0c2401a850d09ba447425e8089017a37943a28b151e8e2b444e681cd010a155489b8921129217244be4085924e26642e4894e809b0214037825d061200d43138087012201346918d110e921ffc493899913be1fb41f4851315da142c4c4846f0a59024612e806f010e01d431385cf061200d405f8de50e8a2b7453c87a907fa0e9c04885e108de04fc23982a908ee248485c89728123159c2b68565124e07544a7408784ba0c2401a8087017e0eac4ea40878002072c10f808500de09741848035012239d47a380871332159c16391088123146c31380350ede1dc45a6882d1bca02f460b84bd09c202247b885e108ee25ca044c56d0af225d2043c51b061200d473a8f47129e15e47ce84e112e9021612e8309006a0214043804d039616d41d683fd0f561eb45378b4d1f9608aa043c0bf075e2752042c309006a2cec691404d80de097428d862700ea021403e846d08de01344a7862901963e740ea864f1869013612e8309006a15b468e85e10e8a20946f289bf0099021628d825d124e24742b6842f1f3a44dc270892080eb156423285cb0682249c49084c9143501be037825d0612265460a80750b8e172c4d1892b0d863efa03ac06f04ba40444ca842f226e25e41848d1112a6305401a80750d661b64361898d134614345fd83e5017a24ac6f289a71c0501d612e8f1107fa220424490bd075e0eac4d1892b00e3146453a406f84ba0c2401a85770daa132c02e8fa7039a00946f2874915ba21143d48647188234e4352861f0fbe20c202ec25d06121b542ec882514f226fc51c804d804a2b42024c1cb00e62a9a022c5830ac900f63088b2080772d7c58a8039213607a201bc3a31bda0e9c28e400f8da2364a003c6b319fd000e0658c34800300ec0ec800f007a017402480450c4e232400082f3000624a4060808910fe35140438977010a132461584ef2296267404b8bcd127d000e007805d00020bcc02288c90b12189c01e803b03b2001c5e9804d010a13140018037065a03048a58089123500de01d81d9009a02142c48007119213bc26282f30182452c04489211236025c61586b31fee24b2001c03b09de131417988772296025c615886f0d662ee444140018016011446485890c4e012402e82c7007600f4217800f12d2247c06085bd000e2f4c4b08875099200dc23a806f009a2594277817b0002464c87c83b9121224d44b781bf04fa0cb428c86e31bda1aac57583eb00060d4c1c5404da18216f42c48075163d0006005803b008a232448f804912d22f4c43a806f0b12001c4b08475001e00dc264805d01820b1c01e842f0a4213bc0bd919321f2242449a81bf04fa0cb457580010006460c6c584ff0bf2463405488b701ee034c10440458016012402e803b007a10bc007804d12d225ac06085850b7a01144b090b700ae449c243808b12ca01ac25981d109de247c03888df10ea00bc23c8e6d2396464c4b6890902824122038c0cf0076059454540458016003c02e803b009a25ac17d803d0c02132c0248969058e10bc0678435086201c443a80450132237c0df8bd500c6058419d89f1017222da038c00b00760134007803700ba25ac17d84cb009225a42de8585007a033c23a8fa919de2d7c7c286b30e8a22dc877815720ea2594245854109fa318a026c04900ba00f4007803b05e60134218807101221324053899b11021614060803708ea385404487450e7e24ac5af879503a216fc5a28ae10c3200a45aa89a2814f003c01d84c900ba0bcc024803d018200dc053887f1c2a26a47d440a7801e00dc02e80c1007a15bc01d860109920bcc163842f0b0a16f40538841108620ec41c8b5f169a1e8c16c87951f52426c072846f08e2219443d81630a1a2e7c03e886d074a0b4430c818b0dd21aac63185ed0cee1452053c0370ade00ec30084c9150e33fc64d86450d66029c3a48cd91c2a0394432887b1106055c27e848b0a81029e2c285bd0c32159401b803b0c02) (ReplayFast.packedGroup 6 0xd473a8d191246243485c807b00c609a44bf8ddf160625c203ac01f0fc601144c0856d0046058c05f804f061200d40368c330b3611ec617882d0f9e3c442ed872f10321b0c4df8e750b71011600f87e30046058c05f804f061200d42de807510f201b46188c2f0e8a1cbc07289bf1a0638dc0e3894b218218cc4c1804509a625c203ac5cf003e1f8c0118163017e013c18480350f9e206403a897f173e42e40358923039639d41d5876f162a2cd43ae87ab010d01d624785bd017e1f8c03a897100ba160c850808b097e071c7b240758ae62a9421584cf00761d12027c7e3061208e412d824f048621e4486892300c642e403d897f1bbe25c455284cf08e21d145af91a48047007c011825b04ba21e446f89808047007c3f1802312e2017428d8dbb009e25fc24284db222e04fc1018f9d1302260c85e846d129621e403580c115e501763f185710ada260c2c68980809f007c3f18309004625c40be802510f211e43e788190a3630cc663882d1246172c03e846d090e26042cd90de804b146c3f188df091201e44c08a751e5e15b42cd8477124603444c34023803e1f8c011897f02fa133c58184711302461446f887880471f8c2b98309006a10ac011887902f230cc23a8715209e10ea011c7e30ae6237c24690b900f2044c4c08f2f124616cc239898703963f7200fc309006a007c0ab817902fa058c011898910fa237c246811300f2027c4c98f2f0b66156411c899921321b0c4ba84731639008e00f816302de05f40bc8309004a008c46f887710f621942b9806f173e122c440807d10da090c89e86b30d96145427e88828047009400f8179085e058c0be8157006a008c4c5897304ba15b40f184c922a6189c50d87c30d661b0c3b789911cea179c4924023885e0c2401a804f091a42e485e809f0b66171c11c802300ea15b42cd805d12f213247fc407592ee266c4cf85730d7e44f2011c09f0472123485e85b3085e146c184803509ba3ecc0c885110e661acc2c9807512ee254449484c90ae6073471b83a50ede2cd43e18023087901d62d980350ada01d42ec876b1ce9013e217803510fe0aa443b825d202a046c3e188810ede3ecc71b8870804b007c0b1851b02fa05e41848035004a0244026848509b604fc10184431f3a42f42b3887f110221c42658c4113de38da026c87b131635140f14025890e237c88b887a803f0c2401a804d0b2e00942a285510a9a013c0428435003e16f42c68583090e015c893808b0be217b403584bf038e08e435981e71a2232dc3b7898d014e2a5423c8d96803f021402785510a8a0c2401a8091139a1dbc5a68a951bca007c617859b08a2262c43f900d1a8a266a048c23904b60974127824310fe244c7aa8928810b013c2a2854f0b2e00d42cd809112ee262c042913708b60d9c2c9887f0472052403189ad127d02462a88545061200d42de80910a0a1464234851b017e37943a2873f162a280473a89cd03ce285c848813d0472071c56c892e8123033c02785450aa202442758035012e096c12180df08a24034440892b091e29d204bc309006a025c4e68c1f12f1024618480350c4e43040e381e70ede2d346f280bf004e146c46f8ce7153225cc43b84a108f2096c4ff404f800215442a2854f0a1a02642cd809105ae153c2a285510132166c048848b0a9a165c184804f047226bc35986f50b4611444bd8e7f1341013e2a785450aa202642cd80910916013c1848035012e27344bc876f0ed23d3c2d380b10f860364359890b1a7621da048c977010a44dc43f8243012102662868309006a121426d82030886445c236855b148e02f46f28745162a39d44e6825b04ba21fc048d0b91251013e25f84c90942132c02789790b36121488b899a809f14342a885450612189c88e84bd017a166c598897710ee16f42c0908c804b009426484cb098a25d44ca8ee31311009602685430eca116c22f8451061200d4027899304ba16840488989013221f44ff8b8317021dbc05580250376078204cc25d061200d485c8927039602646a2899520221b547d3409981123dc44ba4091806a1db467090110112351443e404f809a1ffc3f6845b08be115c2288597061200d42e78091009e262406a8c29176a1dd47cc404f8b7a122c88b8975010a44dc43e85670af6013c7f9409184b6090c06a887d2172249a046c7f70fea277456e8fcb0119013602683090122034c06a80d70472093c12180dd0b7a02ec06f84c501321d143a48b5f108a0af464f891512f222047aa892a81bf263443d89250ae2180446f848f00f6309c79786bf132102ee2178309006a163405d897310f62494264857311be123c03d80bf14ea3cbc6f2850513221d1439f8b5f140210f40119090817716342c085bd098a13bc04c87450e922d7c4ef82bd10ee24842478c448133131401a8d23188602ec04c807d1ad90376026809101a6035406b8243049e08e4184803510fe262c4898929098a13bc031807b1bbe25dc15e84711bb62d7c8068d530e8a266c35986c51886189c2f3899e81af025c06b887f12ee262c6a280dd1335035e04b83091a2210bc01a85bd01ae029c2b88601161606cc06e897310f6243c46f828320ce309a06ec57109960c2401a86d7193e3e9c7d08842814f16f41848035110225e44a9898d11be160c89784c51886029c49540d7806a))) (q (ReplayFast.packedGroup 6 0x11c42158045003a260c272862700ee01e402e887900da30ec0418fc50e561cbc4c08027005228044df90c11a0638dc173894b1c3a07544c38c5d1245017603c80770c4e139405a87e3064606544c088bb0b3613dc8638af91296141455d40258f9e20c444d804f016a1f8c4b8912900ba260404884770db2166c2f0882514f226fc3d5808513060c2c78889cd10f2154c0128a8d218e383c30f40858fc6226c4b891291302166c05a86d90f9e1f9c31a8d4509b245ac43c401d809e02d43f180390ae611c421580451306139403b8079010a21e403689cb18761cbc4df8e37003a252c1738f3c810b01e405a87e30646010c4c08f270db2166c49c82fd22c501e605a825b04ba21e41918980808b1f8c21584710ae600e405a919b099a22ec0228b8e809f02d43f18157009e25fc0bf816b02ee21e403b80c70a3622ec46f89830082011475589810dae25c425f8a1a809f1dec4a584df02ae02d43f1804f223a01dc7a5897102ce260401c857310f2097471b8e0508e61dc42cd881e809f002c00084df0ef614340ab80b5009e25c48948485009637ac64790d90276111429c80c50672031c006887902ba29d477788bb051e13f41cd85ad0c2638a2027c00100161f8c4c1857102ae01d40e680b505e2137c3bd8039009e02f40618d5b17f203ec30c855f0672044c05b887901f2096c0028e370ece1dc458a8795108a1eac1658297130e1afc78983f70bf22cf203ac50d016a0e8c1d383a50752031c0a9807d17f22182027c0390fc615c405a8157009e260412e86d51c6e1dc441684731719013e0e680b505e2137c3f1848b19ea355c0228e370ece1e5426a4045816a08e412d8a8f10f100fe12d803f185d00d605c801480471bec099401f84ba15b42cd84770db229fa001c00b006a007c05a8967000621d40118965008a258426484751f8226c4397804f12d601e417b8075128e25a41dd8fb280f3002c027896b12ce01144b084c9006a3f043e1876f16be1d147c98fb300de251c8dc8968809f002c0228961099211d44b380351f823e1445b87c30ede2d7c42087450ae610bc1878601179619243898f930c321acc48f818700fa179c3c68b9f12de424c0de4045801614344b3842f006a136c2428deb223a110c101911712d6159c2ad846d12d20c3c30084bd00d6097c2cd847b0faa0ad40a2814b19122ff448488b7126a019c42d4023801621d44b3803502f613140118961008a013c4b586270b1a25a412f856d0b362f8480491ba809f002c2778479098a05ec4b38035061e15c48da8ce5016225a4359804e808b002c2778479098a05ec4b380350e8a1fdc691852f0a4e251c35985050c6601147ce84e112d60c3c8da80b112d2013e11c85bd20c501160058035188643741738c0712d5008e000800b006a259c277842f10ea05ec0a4893508f20f0c48481c3098a033c21a8fc10862014c7c288b7017234c2001c00b003e02d44b3842f006a008c48f85cb217201ec4b284c509de013c4b0857308e20af45af80450fee0b9c18782f712d6251c313912f03aa000c2c08165060625a42978a5d0a0a1acc051404f8016259c2448d45217a3cbc4b5816512de15c430086bd184d011600590b912ca13bc262807b0b96259c21780350f7a2d7c3e1835b0e8a1dbc49a8f79188622dc46f8061030602e44b481291a320424484826903860e6c6308d6d026216b43418f428047002c00f80b512ce00d40e5802312d2237c05f804512c213242b9804f12ca143403a8a21126a01e40ab8159116e349c00580b900c2087c4b3842f12d6180458489090506070c07b839b2306082409386131a7d01e6005801f016a259c02289610ae613240e58035004625a446f80bf009e259403a8a21126a143424785bd043e10bc7b88de5047208ec3a287410e92242458a8b5f108a018c0e181e7234a460c2a9844f12da2cb430982d9231a25ac45b80a51a0243f41cd8619069e25ba03ac00b05ce0c3c58f896a809f002c26480bf12ce00d4277816508e20af45af87450fee379486e852f12d61acc2c08092808b002c0118969091e237c2de81cb12ce1634850911712d612fc4b2830f0ae218040b28f6520d2309a011c00b0396259c01a856d048e008c4b2850d008a013c4b08d4509b625ac1878c1f1a9d013e00589670ada10bc01a84c908e646947b88a1b0f7a1f0c18786b30ede25ac6f881e5116e154c16c40458016008c4b2848d0a1a091c4b38157008a0c3c06d896b09ba351429f89610d66286a022c00b004625944b3856d006a380c3b787710f8621140228961099211cc8d240458016259c6a2816d12d61acc2658ae28047002c4b3856d085e00d426284770046055c0b280451546380c4b5876f1a8a1f0c7548960808b002c03c851b048e259c2cd856d061e0bdc4b589471a8a032c4b0815319ba0f9c0474023801613bc23b84c5048e259c2cd856d039610bc01a81111fca05244b6896b126a050430886271a8a258466e91a51ee226d42d985b516be1f0c17382f70a0a25bc3a2876f128e1abc7e781e507ce24240d780bf20b60e747bd401f806a0c2400f87e30046058c05f804f008a26042b6807510f21f3c3f480850ede1dc458a8b4d0eba20b43d580e5010e01cc1d58637027a0ff42918508810f1f8c3e788190b36248c85c897f08ee437a042c7e30612) (q (ReplayFast.packedGroup 6 0x18c00a403f84ba093c121803f22520242012c04f004a22044bc8043091244a4271899b040611dc36c859b217a178485f882512a626fc0aa8b4912810096185860109861b5c64f8cb7196a21040d98b151c6e3d1c0128477233d0096012803f921621dc49089770053018c0218a80804b44a402582eb127d001600e8003000a00a401f806500ba05fc0188479106613bc03388a3004a013c037402580620af401289b10e5e3cc2037c17f08f213bc033803100de25e479891290e6a266c4168d7080cf15c4033406f8a3613bc23c842f02fe013c0338979225201044cd81810b363abc4614067861645d2012c479085e05fc01882bd08fe13040128b5f1362254c3fb872f0c66459c67e86b30d8a24ac2f389a280bb0004001801d000a019401f8029006222740f1898d13160c2c2b8912912e62b0c7d4913d00ba059c3e186b30d7e18643b789911c42179c6bc4065807e00a4018808100ca227403b84e500da059c61780ef0e5e25cc4df804b0b0e38dc353894c80cb00fc0bf8627005200c4040842f08f220cc27783c300ce33f461d8c2f00ee146c035888d111e12f42e584e100ca11b4012849704d6224a033c6270e5e1cd44d889df1c8e019457284bd0a0a118c296813f0d8a25f2032c4e509c2226201fc00b005200c444b8965085e11e401f89690ada166c032896b0c4e01dc7988735152a20b419f8c550bc224d44b686b319310196005859b085e130c8108bfd236a258449a815702d202dc0e2403f801625942778479085e00c42de912912c20af426087bd16be26c456487f710821cbc4848f3100ee031c28d896b00ca180431987db014a00fc5c38dd50a5e24d445b815703860e6c033812907c604c40848b9309fd00fe00586b30d7a3bf44b74029801600c411c825b04be0914128889712ca25a448f89090b7a44a44b08573057a2d7c3e187f70ede00a4359803f12d6189c860858109ca071c049865903ce0cbc0da8934807f002c35982bd0f8615cc23c842f00621b2435e896d12de18b42f3816900da27dc02a845f23060cfc49a40298016130427784790a5e05a403b807d1ada25ac75e8946800b002c018801d0006001411c825b04be094444b896912121dec894894712c211d401086b30df63af44b540218916137c2868f490a6e26bc0cc8104800b00c400e8003000a00a43bd84df004211d401f8fbb00ca059c61d80250e5e254c4d88fa880cb002c2b98031128e25ac63a89e11f5100fe00580310c3218b4032894712d60be40e6803e80cb15cc018805d12a6268c71b83a90ede1d9c3e1879515be009c70f405d8ae60c2c2638bd1108239ba01fc4c718910086001801d000a00a4005804f09be1dec2868031004225844a3896b225212141018c7512d211b43b787710b3611ec0358a95105a178461786b302ae05b2010c04f007e0082027c5710ada01164bc912913350086217877b006200840ab818d00da30bc39789bf1c6e2524459912909f60f144a840218062355c022897902a225dc45c830b0daa0084784404589be1dec24282b71bd643640b682e7018e1acc0b38045186211ec3d58951160a266a01fc77b0062066401f806d02ce0114617847b0e5e26fc71b8185129101163bd803118761cbc39a89bf105a38dc4a48953225205b418589510d66329a01fc19909be1dec28680c71f763d445fc80410c320b9c4be897912921afc6048e368053002c2868031112e228c217830b0ae21804014889909b612141019117088637ac23688a10ab6291c2cd847b0daa45845fe82b500423c444438891111a30ec0ab806707360192014c00b114615c444b830b1f8e11d460c811b087e1afc36588a102ae05cc45388a509162dbc443400580160004286803101020074001862709ba447425e843106de02f400288971132014c2b9847500523ecc037889311420bc40e68e37004a166c3b3877102e61e54416888706da178445386b30d9e048450a4029801611d42b9889700623f1461d80290e5e1cd44d889bf1d1e2d240f2849b112206bc2a88f150e3e221c02a8034804b15cc01882f11c6e30cc3b78715152a467456f40058016137488e80310ef601dc036800512c225240b389c11c6d0016000800b00ee01b43bd84dd223a0dbc2868081004a251c0e6803f02ae056c7a588b712d202cc7ca859b12da16b430384f90e622ca449a805500b63c9c484800507360a540868126807f0004005877b004a251c0e684750ae601dc03684dd223a14340188081185e1cbc4d889bf1d1e31dc71081e5093624d417381af0aa206cc5f380b7230e242402a814d07363e5415d85ad052a0a82012c4750ae601dc036877b09ba44741b7850d0062059c7e28c3b00521cbc4d889bf1d1e38dc71081e509360b9c2a88eaf163e22cc4a88f950b32255200ec0030fc602d444d804f003a25fc3bd84df004a260c88e807700f225c401c804510f201b401f8d051295011644d87e312fe137c4c1911d12e20c8c70287cf13021acc3f384d7143500963f18003113600744bf877b009e02d41858571004a21e40d190b91c0a1f3c4a5807512461acc3f3824307fa1eac3d48b15145a31bc7c189cc804b1f8c2b880b50616000c44d801d12fe1dec027803104b6252c71b876f152a30bc0358b9f1302166c36a8f10803b1f8c001889b009e02d401280390ae6) (ReplayFast.packedGroup 6 0x36ba004c00b001a0074217832300863514218801f0012006c4b2896912c2251c23b856d0b3600e415e81cd0f7a1f0c6fb876f067e01545c28935121202dc0e180148037002400e800d003e35141918077085e00ac4c589770036254402284ef007215cc15e84c105e207341d387bd0f761f0c3ca876f059238dc0f38297049e06bc2a981b512261f6c49f80a5065e0e7415d402b8b3619fc36c802a80130074006801f1a8a010c19184e500ee189c21780c9178235045ed84bd148e2b94004809b0a0a118c04e8239009201342b6859b0cfe017c277847715f222e2026c42f131625dc49f803908e2130462b4049801610bc4b2896912c225bc2b68138808b262c4bb899d02d60af423884c11366003a015c01d085e15b433f816b217e25344a4805f12a1007e00084e50c4e14343bd848d2172068c70281d70a721bc42818f2d211e192c828400d803a0014001801f00560034451898d11021dec85c895312560bc41d28243008a15cc0274045807e268c3bd8953039a381435984df091a14340d18539217224ac0228f7f1336166c2da85d9144a209400b8f00808b002c21789a10e06140c3038a8f161233ca01fc00b0002137c246850d034614e470290b9168e1b7c01f8503051e2a3a006c003003a0014015801f085e0c2c2b88601001a2274431850d091a42e4447824303962c244468063008a2284034859b0daa32e444c81af036a136c1018adb1122044c236855b00e60eac25e80cd058e012451285b5114e1b7c45285ad09f2013411281ff0436085c1cd80951ead013630087810efe28b457e91350cd619b430f836510621f74330404989b6143456d855b097a1234101846d1bd6018c0b68537033a025428189ad073a1a0c16282d30585011685c888f0486123488b889918321acc3658344801b15c4001801d000a00ac00f8045001a16f4024887b10da14343bd84df173e122c438807d074e030c83688850dd218b467a85c30a6e1aac0cc822f0a0619dc4d74049a25215c41858043091e012485c807b150225cc8478063007222f4557890e8093002c46f8571124a1dec5a3891d125e1e6c061906c801b002c00080450ae2000c00e800500560c2c00f804d0a1a1dec26f800d091a42e40d18e05125224740348921040642ac0208113051e02f41d3803f20da1b7c497400d8002002c26f877b0a1a18042b8830b10fe21b4438825d015a172c0e68485009637ac09d8445089632e4398846d001a156c0d9886f00fa356c43583a7018641b444280490dbe184c2d68d8b01d614e4281839b052a0c52024c4df090a012c225855b1ab604ec6f5850d02da139c355819901d6140c339867905890116001801d000a00ac185801f043e090c0e58045009201343bd8485091a21c4056887e8093123c0244045803a0014217800300560c2c30085711612072c121821f003e0114894804900ba243c4b98c190d661b2c69d898e80bb44a4121821f0c0215c4185842f034638146ab86b3151e30641418234809344a443d887709be2e7c01c84c700fe019c6244045843e000c00e80050056007c026850d0ef6137c022887110fe02b40258203089611b42ad807f1f750116000800b003a000c002801f0056013426f877b0a1a10bc18586010ae22c24121821f034638143598c1900ba00fc0228339009101760058001051e42ac4854049848638143598c1909be1dec77083ab009101360f1898a8093010c2b881a30dbe357415b897d017a41b44a440458d66018c02181cb00060074002802b0486007c05b81c3073a00542188203009a044c6b38c51075602f427e867d0d020b0c10d829703fe01243c08a6f15361eac16483fd02ba22ca01fc0010016018c38586130b5a1c0c3bd84df0346171c31681d70a721594281859501663cb409d8f07067100ae000800b003e10bc44b896510ea25ac3bd84df0a1a12340d190b91c0a15c430089470a72247c0a082f90a062c2430980b3151e3cb4030890906720a0c0e1839b0b5a38a200fc00b085e007c44b887512d615c4300802b12c200e415e84710f7a2d7c4d88841104a00fc4b4848f008a33bc35986c90d7a25b44b78d3b0a32242453a8b09123d0116005802b12c20af43de8b5f108226c4412803f12d2123c46f87c30ede1fdc2388039098615c402184ef0a420b9c17c83051e5a251c49a809b01922f0429784b10d661b2453a896d123e34ec0e58fcf121100fe3008571085e166c7f38a4d03ba2012015c00b2252138c2448969040637ac85e802b154631fc48f807112dd00ae00582e705f21e0c0648946803f10bc01f801f1146417c43188990c02327c4208843107620e4422802b1142160c46f805713d201ec447403f89de10bc01c8573057a11c42608b5f0f861fdc420876f193e2204012899b11be123c0b5852f136a003c3598505134229d469d892b236e2452012c25d0db2286a00fc4ef085e013c01f8025005a017489484e3008a220443f830b0c021b5c23b859b003e2a34033c6191f75011627182032252013c277842f091242f4222816b001a007c022806f0c02130c033806508a232a4489401f82d613bc21784770db2166c00f90c700ce127c4a98b2302aa06d44a0406f808a24a430089e880cb01ec1348dde80bb10c44bc88770616180426186d7193e298442080a5162a273411181af1216)))) (q (q (ReplayFast.packedGroup 6 0x18042b78f2d05ce39fa00fc00b0002000c00e8869001a23dc47886d70db223f419188fa803b002c00080050012000c00688f711ea10bc478817f08f2007447d859b0db204548b0819b11e622ac47e84e3009634a42c382030166189c03b8d41017a159447681a1038e075c10f801f147e2c343d5861d14f220dc2ee88070b71007e00580010012000c47a88f1001a23dc00e88fb0db2066c47e807708f205fc08a88f3009634a405e81a1120210bc002859b22c222ac0598d4111da0e9c2c38df5002601b45b1862709de0b9c1748c0711d61b6c27f801f0f561eb474d875d11ce04d41cd9052803f000400585ad000623fc04088f107f62e5c1af836511ce0a54477401d801600040018009001a23dc23c88f102fe001447a84ef085e16f489488f309823a443cc87ab0fee35845ff852f11fa141435986c50c4e13948608581097a2eec5de86511202071c04980bd11da0cbc2fc803711d60a943eb4005801600040048003001a23dc47888f5000a21a423c826111f644a447984c1003a23f46b089b3212d00760058001000623c40028869049223a412a88e704c223ec00688f708f205fc11c88f500ee1394860858103aa23b406181a112021b8c70e8ccb17be0cbc2d58616800b002c00082390012000c00688f711ea10bc4788a8f115605dc00d88fb0496095c47488e7000a23cc2b5805e8037002c00080090006003447b88f122520c8c47980a111f900360058001000623c40068239003621a40d190b9091a3bbc54788e900c6355c125823d10bd006e0058001001a08e400180090ef623b447888f504c2095447d88e72252008447986b30df600cc23a906f11f900360058001000600243bd88ed09be23c447a800d11fa0bd400d88fb0b3615a436a806911e61214221855b1f760074434847b02ce1c4200ec00b0002000c004877b11da23c426f88f5001a23f417a801b11f601a447984850886156c7dd83a70a1a080c236806b0ad2166c85c803f11d224040e780248037002c0008003001223c43bd88ed001a23f417a88f50b7a44a447984c7003621a485c8e05022600fc47486b3018624041b481cf19fe2adc627401b801600040048003001a23f489488f30ade23d42638b9f00d623c43bd88ed05ea1804217803308ea454473f89b10d661cbc7a48157185d003600084df0006003447d858100290036005800109be00340048003003e21a4478807702ce4474479803300da30bc39684750a1a23d4217859b1432378c47f8f951155003600080090006447447985670ad6005447d40098002000c47c400580c60192001c00b003a000c002889f12ce1ffc3f68009001a264c12e801b10fa00c423d816718761cbc39a89dd145a277c3d580270a421dec4a782f1074e030c60e83fd0d861422013c00b12ce059c23d8989022a29cc7038975132a253c02580c91a51006e005801d000a00344c98003113e00244b38027124e42e400d8989122205ac2d080290016007423b896704ba1f8440d899520222dac53d90de804f002c4b3825d0012072c03983ab004e26243bd801f007e253c4ca899905e2030c30d85b50f2d009e005896704ba13bc0b58477004e2654014cd4512ea0dbc044805e804f0c2c51a401b8016018c4b390b900ca26244ba836f011205ac02f400d8016000c002889f12ce003412d824f048621f44888029124d0036005801d000a000c44f912912ea00e41b780090fbe20c44b3800d0ace15ec4ca84e5064621f423a816718761cac39787350f2a26c44ef8015131213bc260852f08721acc3628027177618747c6894e802b0004286822c801b002c00e80050006227c894897500720dbc0048967001a265419190c110fa071c23a8c3b0e5e26c44df91511c4213041738b1f13110036005801d000a000c44f912912ea00e41b7800912ce0c2c263803b0eb61eac4208c9b132e00344c4816b08e2128a006c00b0ffe1fb44b385210ef62e7c7bf894f00d6055c1d380c3027a2c1435f85088013002c4b38077132a00244c9912911be25d41b7887d0072131c2bd825b175645444c487c30ef61dbc63a894e8013002c4b38077132a0c2c28d80c70a861d9412e9011001225d40208157031a06040c48989117e21f423c883d1e11002636a901104ba0c2c01c84c7085211cc50e902f1cfe168465081ba800b002c00e8003000a00343138009112e218c6a28899007215cc00a88a104ba166c239801b113a143424690b909ba223c25e81cb00563ecc0898511112616cc35982f1152100ae005889700e60eac0668025114e171c37283dd004614da012c6c30b6a2892011c5c70a26433416a90ba8037130401240158016351444c85730072225c313842f0b7a160446f848f211a2274277816b057a11c42608b5f0f8626d43fb876f0a0a14bc53a86b3111e024c7a3400980160034313801d000a01dc272800910ea0054286877b223a356c4388877017a0e9c00d802310fd006e00585730072073443a82f1085e09742cd84731c6e1dbc3b387710f861e5441691530592178424f82970d9e32e43988883035e00f44374015801621d4272807710f6005443b91290096161c43f86a70ada166c8638870802b002c000887b09de01dc091887509ca189c21780390ae60af423884c100be1f0c4da887f0ede141428384bd110a032470e8871065e) (q (ReplayFast.packedGroup 5 0x1acc7c088fe802300040048003001a23ec2b380110916445c479856f11fa005626e80148023002c00080090a8e159c001800d11f6001444588f5085e23c447b817d098a13bc00d802d003200bc7d6801710d223cc46f848f0b1a015c8738be311fa3bc403d80110dae39640b088e911d622ac1d58d551202004c11c809514d604a43d681030eba0142009c00b17c60044009805700f6123c89384b30962439c2c685bd1a6a418c4e28a628037002c0008003001223d4277800511161314478817d0a8e159c00688fb0b7a10bc00d886911be123c05f918d015222ac030801d11e616340238057011623f47788a8100d6071c36b8c431de623a40eb874908660eac16388450f6e355432188370c3d007600580010012000c00688fb003621a424788df11ea13bc002888b098a10bc478817d21e623ac2b385bd08e215bc47e90c1003a09dc0ea85f511da1acc1798f7c803b002c0008003001a23ec8608005111602fc47a84c511e223a40eb8073062e2ea448085190dc63f7c317401b80160004001800911ea13bc002888b098a10bc478817d21e623ac2a28567010211e400d88f30862014c2d2805500b6016447388ab038600d200dc00b0002000c23c8005111623c40be800d11f623d42c6805711fa3bc436b8d611dea1fd46328add032623a2006c00b0002000c002888b001223c447a800d10d200bc0bc826108f6006c2b5856911e623f431384e1027e447423188f7097a131427786d90a5e1fdc04689dd05e6324c06588ec8037002c000800300120034434847b000a222c01788f111ea006c479801d11ee136c88e88fd0c023c6200ec2610db23f8200dc00b0002002400188f5085e166c002888b11e20034434817908f609848bd88ab005e132408d81151432454c50e88fd11fe26c435984dd09fa1cbc6498c1a801b002c00080030012166c002888b11ea10bc478801b001a23dc28690b9091a23a4125801d11e63eb4264811b08e6287447e86b30d861b3c31384dd0a6e144448088ff097a008c057401d80160004001800911e2006c00688f7217223a41258005111623d426d911d040623f477881130996180436a8a510c91006e0008009000615ac2b488f31a8a23f2006c00b0002000c23b800911ea10bc277859b11e21b64002888b098a05f429787f70f96015453c8b5f22a6178447982390496377c03d88e8800b002c0008009000623d421788f1001a23dc2778005003a21a400f801b11f6166c23b912b11e6138c6a2820315b6122447e85670986178485e87c7105605ac6a1401b8002007c0048003003a21a400688f711ea10bc8948323003623cc47e88ab08e2) (ReplayFast.packedGroup 3 0x1ac88b88f31f5a132400a855b0b0223f47788601000e21a40bc8475180634f482a8e7f04921d1448086b311d23e4c2f3400780160004004800311ea003447d80150b0223f4300800511e23bc4445848b222e23cc2648fad0a1a10bc00340158016000400180051116002447a800d11f6122c88b88f309923eb428680110b7a10bc478801511fa3bc4300801910d2001e46f801702c602fc0b084b51bca22ac3a4819d108a001c29f401982f211d460183631cfd005e00580010012000c47a88fd0c0200144788ef11116003447d848b222e23cc2648fad0a1a004421788df02c602fc0b08de511561d244228e4f1936))) (q (ReplayFast.packedGroup 2 0x4e00580010006002447a800711ee13bc002888b098a23c40be8011001a23ec21788fd1de2180436b8a5f23022a1c66488eb0152210c516847908e222ac51887a910d223cc030852911be011c2c18a810a0e23a44808a6b0472004a003c00b000200440048003001a23ec002888b11ea10bc4788b9f0916) (q (ReplayFast.packedGroup 1 0x3447d8011000e23dc0be84c509de004c2c0858d11e63eb423890f3086e23ac5af87450fee14bc00786b30d8a23fc04989011fbe2a9418b80c111d9) (ReplayFast.packedGroup 0 0x160004004800311ea23c421780051116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43050 : (runProg 6 (evenMask 217) (s43050,get4 s43050 0) p43050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1805 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1908 := (m.upC 36 1 [37, 38] (by decide))
  have Z1916 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4983 := (m.outerC [13, 22, 35] (by decide))
  have Z5299 := (m.outerC [19, 21, 55] (by decide))
  have Z5666 := (m.outerC [22, 41, 62] (by decide))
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
  have Z6315 := (m.outerC [7, 41] (by decide))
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
  have Z6336 := (m.outerC [11, 41] (by decide))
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
  have Z6351 := (m.outerC [13, 28] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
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
  have Z6370 := (m.outerC [14, 28] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
  have Z6375 := (m.outerC [14, 41] (by decide))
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
  have Z6393 := (m.outerC [19, 41] (by decide))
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
  have Z6410 := (m.outerC [21, 41] (by decide))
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
  have Z6426 := (m.outerC [22, 41] (by decide))
  have Z6428 := (m.outerC [22, 47] (by decide))
  have Z6429 := (m.outerC [22, 49] (by decide))
  have Z6431 := (m.outerC [22, 55] (by decide))
  have Z6432 := (m.outerC [22, 59] (by decide))
  have Z6433 := (m.outerC [22, 61] (by decide))
  have Z6434 := (m.outerC [22, 62] (by decide))
  have Z6435 := (m.outerC [25, 26] (by decide))
  have Z6436 := (m.outerC [25, 28] (by decide))
  have Z6437 := (m.outerC [25, 31] (by decide))
  have Z6438 := (m.outerC [25, 35] (by decide))
  have Z6441 := (m.outerC [25, 41] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6444 := (m.outerC [25, 49] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6458 := (m.outerC [26, 49] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6471 := (m.outerC [28, 49] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6480 := (m.outerC [31, 41] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6483 := (m.outerC [31, 49] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6491 := (m.outerC [35, 41] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6494 := (m.outerC [35, 49] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
  have Z6520 := (m.outerC [41, 47] (by decide))
  have Z6523 := (m.outerC [41, 55] (by decide))
  have Z6524 := (m.outerC [41, 59] (by decide))
  have Z6525 := (m.outerC [41, 61] (by decide))
  have Z6526 := (m.outerC [41, 62] (by decide))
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
  intro h3 h5 h9 h38 h45 h53 h57 h73 h81 h103 h106 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u39 := (R u38 (R u37 Z1892 37) 38)
  have u102 := (R u103 (R u101 Z1908 101) 103)
  have u69 := (R u103 (R u101 Z1916 101) 103)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u51 := (R u115 Z2575 115)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u99 := (R u115 (R u107 (R u103 Z1827 103) 107) 115)
  have good : Claims4 f s43050 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3767,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1044,Z1652,Z2960⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1242,Z2049,Z3198⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z617,Z617⟩,Z1426,(R (R (R Z2377 u102 102) u106 106) u109 109),Z3310⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1540,(R u115 Z2659 115),Z3539⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3826,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z1155,Z1675,(R u115 Z3030 115)⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u41 Z2121 41),Z3225⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z704,Z704⟩,Z1448,Z2435,Z3372⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1565,(R u38 Z2750 38),Z3603⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,Z1205,Z1863,Z3074⟩,⟨⟨(R u3 Z520 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z520 3),(R u3 Z520 3)⟩,Z1357,Z2234,Z3272⟩,⟨⟨Z751,(R (R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z751,Z751⟩,Z1471,Z2487,Z3433⟩,⟨(R u66 Z923 66),Z1591,(R u103 Z2821 103),Z3656⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z5666 u106 106),(R u66 Z284 66),(R u66 Z284 66)⟩,Z1221,(R u38 Z1950 38),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩,⟨⟨Z588,(R (R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z588,Z588⟩,Z1410,(R u107 Z2257 107),Z3294⟩,⟨⟨Z782,(R (R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z782,Z782⟩,Z1520,(R u115 (R u113 Z2614 113) 115),Z3491⟩,⟨Z1010,Z1614,Z2866,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3774,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R (R (R Z1094 u69 69) u81 81) u117 117),Z1659,Z2964⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,Z1246,(R u103 Z2063 103),Z3205⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1430,(R (R (R Z2403 u39 39) u43 43) u45 45),Z3315⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6534 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z808,Z808⟩,Z1549,(R u115 Z2663 115),Z3559⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3830,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1172,(R u38 Z1742 38),(R u115 Z3034 115)⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,Z1321,(R u41 Z2125 41),Z3234⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1452,Z2458,Z3382⟩,⟨Z826,Z1579,(R Z2756 u53 53),Z3616⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3867,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1209,(R Z1887 u99 99),Z3078⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1381,Z2238,Z3276⟩,⟨⟨Z758,(R (R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z758,Z758⟩,Z1496,(R u49 Z2525 49),Z3439⟩,⟨Z941,Z1601,(R u115 Z2831 115),Z3674⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1230,(R u103 (R u101 Z2018 101) 103),Z3158⟩,⟨⟨Z594,(R (R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z594,Z594⟩,Z1414,Z2268,Z3298⟩,⟨⟨Z786,(R (R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z786,Z786⟩,Z1526,Z2639,Z3509⟩,⟨Z1014,Z1618,Z2885,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3782,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1121,Z1667,Z2985⟩,⟨⟨Z381,(R (R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z381,Z381⟩,Z1250,Z2074,Z3210⟩,⟨⟨Z676,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6413 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z676,Z676⟩,Z1440,(R u107 Z2415 107),Z3335⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1557,Z2673,Z3568⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3852,(R u3 Z147 3),(R u3 Z147 3)⟩,Z1196,(R (R (R (R Z1778 u97 97) u102 102) u106 106) u114 114),(R u107 Z3044 107)⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1337,(R u107 (R u105 Z2197 105) 107),Z3263⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1456,Z2472,Z3395⟩,⟨Z894,Z1583,(R (R (R Z2785 u102 102) u114 114) u117 117),Z3620⟩⟩,⟨⟨⟨Z186,Z3874,Z186,Z186⟩,Z1213,(R u38 (R u37 Z1927 37) 38),Z3099⟩,⟨⟨Z566,(R (R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z566,Z566⟩,Z1385,Z2242,Z3280⟩,⟨⟨Z774,(R (R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z774,Z774⟩,Z1504,(R u49 Z2529 49),Z3454⟩,⟨(R u115 Z969 115),Z1605,Z2848,Z3697⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1234,(R u38 Z2041 38),Z3189⟩,⟨⟨Z607,(R (R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z607,Z607⟩,Z1418,Z2341,Z3302⟩,⟨⟨Z790,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z790,Z790⟩,Z1530,Z2643,Z3515⟩,⟨Z1026,Z1643,Z2889,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3820,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,Z1145,Z1671,Z2999⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z400,Z400⟩,Z1255,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3218⟩,⟨⟨Z686,(R (R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z686,Z686⟩,Z1444,(R u107 (R u103 Z2425 103) 107),Z3343⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6544 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z816,Z816⟩,Z1561,Z2745,Z3577⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3858,(R u3 Z151 3),(R u3 Z151 3)⟩,Z1201,Z1859,Z3065⟩,⟨⟨(R u66 Z502 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z502 66),(R u66 Z502 66)⟩,Z1352,(R u107 (R u105 Z2209 105) 107),Z3267⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1461,Z2483,Z3417⟩,⟨(R (R Z904 u2 2) u17 17),Z1587,(R (R (R Z2813 u39 39) u51 51) u53 53),Z3649⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3880,(R u38 Z262 38),(R u38 Z262 38)⟩,Z1217,(R u38 (R u37 Z1931 37) 38),Z3103⟩,⟨⟨Z579,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z579,Z579⟩,Z1398,(R Z2247 u43 43),Z3284⟩,⟨⟨Z778,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z778,Z778⟩,Z1509,(R u115 (R u113 Z2602 113) 115),Z3463⟩,⟨Z989,Z1609,Z2862,Z3706⟩⟩,⟨⟨⟨(R u103 Z335 103),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1238,(R u38 Z2045 38),Z3194⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6396 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z613,Z613⟩,Z1422,(R u38 Z2346 38),Z3306⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1535,Z2647,Z3530⟩,⟨Z1039,Z1648,Z2946,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3769,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R (R (R Z1067 u5 5) u17 17) u53 53),Z1654,Z2961⟩,⟨⟨Z367,(R (R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z367,Z367⟩,Z1243,Z2050,Z3201⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1427,(R (R (R Z2380 u102 102) u106 106) u109 109),Z3312⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1546,(R u115 Z2660 115),Z3540⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3827,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1158,Z1676,(R u107 Z3031 107)⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,Z1307,(R u41 Z2122 41),Z3228⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z706,Z706⟩,Z1449,Z2441,Z3375⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1572,(R u38 Z2751 38),Z3613⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3863,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1206,(R Z1884 u99 99),Z3075⟩,⟨⟨(R u3 Z529 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z529 3),(R u3 Z529 3)⟩,Z1358,Z2235,Z3273⟩,⟨⟨Z753,(R (R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z753,Z753⟩,Z1483,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u51 51) u53 53) u57 57),Z3434⟩,⟨(R u66 Z926 66),Z1592,Z2822,Z3658⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,Z1225,(R u103 (R u101 Z2005 101) 103),Z3135⟩,⟨⟨Z589,(R (R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z589,Z589⟩,Z1411,(R u107 Z2258 107),Z3295⟩,⟨⟨Z783,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z783,Z783⟩,Z1522,(R u115 (R u113 Z2616 113) 115),Z3493⟩,⟨Z1011,Z1615,Z2870,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3776,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1095,Z1661,Z2965⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z377,Z377⟩,Z1247,(R u103 Z2064 103),Z3206⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1431,(R (R (R Z2408 u39 39) u43 43) u45 45),Z3316⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1550,(R u115 Z2664 115),Z3561⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3831,(R u3 Z113 3),(R u3 Z113 3)⟩,Z1173,(R u38 Z1743 38),(R u107 Z3035 107)⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,Z1324,(R u41 Z2126 41),Z3258⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1453,Z2459,Z3392⟩,⟨Z827,Z1580,Z2775,Z3617⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3868,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1210,(R Z1888 u99 99),Z3096⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1382,Z2239,Z3277⟩,⟨⟨Z761,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z761,Z761⟩,Z1497,(R u49 Z2526 49),Z3447⟩,⟨(R u3 Z942 3),Z1602,(R u115 (R u103 Z2832 103) 115),Z3675⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1231,(R u103 (R u101 Z2019 101) 103),Z3179⟩,⟨⟨Z597,(R (R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z597,Z597⟩,Z1415,(R Z2275 u106 106),Z3299⟩,⟨⟨Z787,(R (R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z787,Z787⟩,Z1527,Z2640,Z3510⟩,⟨Z1015,Z1619,Z2886,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3783,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1142,Z1668,(R (R (R Z2993 u106 106) u114 114) u121 121)⟩,⟨⟨Z385,(R (R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z385,Z385⟩,Z1251,Z2075,Z3211⟩,⟨⟨Z682,(R (R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z682,Z682⟩,Z1441,(R u103 Z2416 103),Z3337⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6541 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z813,Z813⟩,Z1558,Z2674,Z3570⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3853,(R u3 Z148 3),(R u3 Z148 3)⟩,Z1197,(R (R (R (R Z1805 u33 33) u39 39) u43 43) u51 51),(R u115 (R u107 Z3045 107) 115)⟩,⟨⟨(R u66 Z496 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z496 66),(R u66 Z496 66)⟩,Z1340,(R u107 (R u105 Z2199 105) 107),Z3264⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (R Z6436 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1457,Z2480,Z3397⟩,⟨Z896,Z1584,Z2787,Z3642⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3875,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1214,(R u38 (R u37 Z1928 37) 38),Z3100⟩,⟨⟨Z575,(R (R (R (R (R (R (R (R (R (R (R (R Z6370 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z575,Z575⟩,Z1389,Z2243,Z3281⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1505,(R u49 Z2531 49),Z3455⟩,⟨(R u115 Z971 115),Z1606,Z2855,Z3699⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,Z1235,(R u38 Z2042 38),Z3190⟩,⟨⟨Z609,(R (R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z609,Z609⟩,Z1419,Z2342,Z3303⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1531,Z2644,Z3519⟩,⟨Z1036,Z1644,Z2890,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3821,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1146,Z1672,Z3006⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z401,Z401⟩,(R (R (R Z1279 u9 9) u17 17) u57 57),(R u41 Z2118 41),Z3219⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1445,(R u107 (R u103 Z2426 103) 107),Z3345⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1562,(R u38 Z2746 38),Z3578⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,Z1202,Z1860,Z3071⟩,⟨⟨(R (R Z508 u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,Z1354,(R u107 (R u105 Z2212 105) 107),Z3269⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z748,Z748⟩,Z1462,Z2484,Z3418⟩,⟨(R (R Z908 u2 2) u17 17),Z1588,(R u115 Z2818 115),Z3652⟩⟩,⟨⟨⟨(R u38 Z263 38),Z3881,(R u38 Z263 38),(R u38 Z263 38)⟩,Z1218,(R u38 (R u37 Z1932 37) 38),Z3104⟩,⟨⟨Z584,(R (R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z584,Z584⟩,Z1400,(R u107 Z2254 107),Z3291⟩,⟨⟨Z779,(R (R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z779,Z779⟩,Z1510,(R u115 (R u113 Z2603 113) 115),Z3464⟩,⟨Z990,Z1610,Z2863,Z3708⟩⟩,⟨⟨⟨(R u103 Z336 103),(R (R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1239,(R u38 Z2046 38),Z3195⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,Z1423,(R u38 Z2347 38),Z3307⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1536,Z2648,Z3534⟩,⟨Z1040,Z1649,Z2957,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3771,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1070,Z1656,Z2962⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,Z1244,(R u103 Z2061 103),Z3202⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z621,Z621⟩,Z1428,Z2382,Z3313⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1547,(R u115 Z2661 115),Z3542⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3828,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,Z1169,Z1677,Z3032⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1313,(R u41 Z2123 41),Z3229⟩,⟨⟨Z707,(R (R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z707,Z707⟩,Z1450,Z2456,Z3376⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1577,Z2752,Z3614⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3864,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1207,(R Z1885 u99 99),Z3076⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z544,Z544⟩,Z1359,Z2236,Z3274⟩,⟨⟨Z755,(R (R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z755,Z755⟩,Z1485,(R u49 Z2523 49),Z3436⟩,⟨(R (R Z931 u81 81) u114 114),Z1599,(R u103 Z2823 103),Z3660⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1228,(R u103 (R u101 Z2006 101) 103),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z590,(R (R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z590,Z590⟩,Z1412,(R u107 Z2259 107),Z3296⟩,⟨⟨Z784,(R (R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z784,Z784⟩,Z1523,(R u115 (R Z2626 u99 99) 115),Z3496⟩,⟨Z1012,Z1616,Z2878,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3778,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1107,Z1664,Z2966⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,Z1248,(R u103 Z2065 103),Z3207⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1432,(R u107 (R u103 Z2413 103) 107),Z3331⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1551,Z2671,Z3564⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,Z1180,Z1745,(R u115 (R u107 Z3042 107) 115)⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z478,Z478⟩,Z1331,(R u41 Z2127 41),Z3261⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z721,Z721⟩,Z1454,Z2460,Z3393⟩,⟨Z828,Z1581,(R (R (R Z2781 u102 102) u114 114) u117 117),Z3618⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3869,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1211,(R u38 (R u37 Z1925 37) 38),Z3097⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1383,Z2240,Z3278⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1498,(R u49 Z2527 49),Z3449⟩,⟨(R u3 Z944 3),Z1603,(R u103 Z2833 103),Z3677⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,Z1232,(R u103 (R Z2028 u99 99) 103),Z3184⟩,⟨⟨Z599,(R (R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z599,Z599⟩,Z1416,Z2329,Z3300⟩,⟨⟨Z788,(R (R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z788,Z788⟩,Z1528,Z2641,Z3512⟩,⟨Z1016,Z1625,Z2887,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3793,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1143,Z1669,(R (R (R Z2996 u106 106) u114 114) u121 121)⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,Z1252,Z2076,Z3216⟩,⟨⟨Z684,(R (R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z684,Z684⟩,Z1442,(R u103 Z2417 103),Z3339⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6542 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z814,Z814⟩,Z1559,(R Z2680 u114 114),Z3572⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3854,(R u3 Z149 3),(R u3 Z149 3)⟩,Z1198,Z1837,Z3052⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R (R Z6351 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z497,Z497⟩,Z1343,(R u107 (R u105 Z2200 105) 107),Z3265⟩,⟨⟨Z745,(R (R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z745,Z745⟩,Z1458,Z2481,Z3399⟩,⟨Z898,Z1585,Z2796,Z3644⟩⟩,⟨⟨⟨Z247,Z3876,Z247,Z247⟩,Z1215,(R u38 (R u37 Z1929 37) 38),Z3101⟩,⟨⟨Z576,(R (R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z576,Z576⟩,Z1392,(R Z2245 u43 43),Z3282⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1506,(R u49 Z2532 49),Z3458⟩,⟨(R u115 Z980 115),Z1607,Z2860,Z3703⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u39 39),(R (R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z324 u5 5) u39 39),(R (R Z324 u5 5) u39 39)⟩,Z1236,(R u38 Z2043 38),Z3191⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z610,Z610⟩,Z1420,(R u38 Z2343 38),Z3304⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6494 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z792,Z792⟩,Z1533,Z2645,Z3522⟩,⟨Z1037,Z1646,Z2891,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3822,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1147,Z1673,(R (R (R Z3020 u43 43) u51 51) u57 57)⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1281,(R u41 Z2119 41),Z3220⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1446,(R u107 Z2427 107),Z3347⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1563,Z2747,Z3579⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,Z1203,Z1861,Z3072⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1355,(R u107 (R Z2221 u99 99) 107),Z3270⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6444 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z749,Z749⟩,Z1463,Z2485,Z3420⟩,⟨Z920,Z1589,(R u115 (R u103 Z2819 103) 115),Z3653⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4983,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1219,(R u38 (R u37 Z1933 37) 38),Z3105⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6378 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z586,Z586⟩,Z1408,(R u107 Z2255 107),Z3292⟩,⟨⟨Z780,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6471 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z780,Z780⟩,Z1511,(R u115 (R u113 Z2605 113) 115),Z3465⟩,⟨Z1000,Z1611,Z2864,Z3710⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6318 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1240,Z2047,Z3196⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,Z1424,Z2371,Z3308⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1537,(R Z2651 u51 51),Z3536⟩,⟨Z1041,Z1650,Z2958,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3773,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R (R (R Z1093 u69 69) u81 81) u117 117),Z1657,Z2963⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z375,Z375⟩,Z1245,(R u103 Z2062 103),Z3204⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1429,Z2392,Z3314⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1548,(R u115 Z2662 115),Z3548⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3829,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z1171,Z1731,(R u115 (R u107 Z3033 107) 115)⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1315,(R u41 Z2124 41),Z3231⟩,⟨⟨Z718,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6429 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z718,Z718⟩,Z1451,Z2457,Z3378⟩,⟨Z823,Z1578,(R u38 Z2753 38),Z3615⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3866,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1208,(R Z1886 u99 99),Z3077⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1360,Z2237,Z3275⟩,⟨⟨Z756,(R (R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z756,Z756⟩,Z1488,(R u49 Z2524 49),Z3437⟩,⟨Z936,Z1600,(R u115 (R u103 Z2830 103) 115),Z3672⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,Z1229,(R u103 (R u101 Z2007 101) 103),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z591,(R (R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z591,Z591⟩,Z1413,Z2267,Z3297⟩,⟨⟨Z785,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6483 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z785,Z785⟩,Z1524,Z2628,Z3508⟩,⟨Z1013,Z1617,Z2882,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3780,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1112,Z1666,(R Z2969 u57 57)⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z379,Z379⟩,Z1249,(R u103 Z2066 103),Z3208⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,Z1433,(R u107 Z2414 107),Z3333⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z811,Z811⟩,Z1556,Z2672,Z3566⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3842,(R u3 Z146 3),(R u3 Z146 3)⟩,Z1182,(R u38 Z1748 38),(R u115 Z3043 115)⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,Z1333,Z2143,Z3262⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1455,Z2461,Z3394⟩,⟨Z883,Z1582,(R (R (R Z2783 u102 102) u114 114) u117 117),Z3619⟩⟩,⟨⟨⟨Z184,Z3871,Z184,Z184⟩,Z1212,(R u38 (R u37 Z1926 37) 38),Z3098⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1384,Z2241,Z3279⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6458 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z773,Z773⟩,Z1503,(R u49 Z2528 49),Z3452⟩,⟨(R u3 Z953 3),Z1604,Z2840,Z3679⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,Z1233,Z2030,Z3187⟩,⟨⟨Z603,(R (R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z603,Z603⟩,Z1417,(R u38 Z2340 38),Z3301⟩,⟨⟨Z789,(R (R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z789,Z789⟩,Z1529,Z2642,Z3514⟩,⟨Z1020,Z1636,Z2888,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3813,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1144,Z1670,(R (R (R Z2997 u106 106) u114 114) u121 121)⟩,⟨⟨Z395,(R (R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z395,Z395⟩,Z1254,(R Z2082 u102 102),Z3217⟩,⟨⟨Z685,(R (R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z685,Z685⟩,Z1443,Z2418,Z3340⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6543 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z815,Z815⟩,Z1560,Z2734,Z3575⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3855,(R u3 Z150 3),(R u3 Z150 3)⟩,Z1199,Z1858,Z3058⟩,⟨⟨(R u66 Z499 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z499 66),(R u66 Z499 66)⟩,Z1351,(R u107 (R u105 Z2208 105) 107),Z3266⟩,⟨⟨Z746,(R (R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z746,Z746⟩,Z1459,Z2482,Z3412⟩,⟨Z901,Z1586,(R (R (R Z2808 u39 39) u51 51) u53 53),Z3647⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,Z1216,(R u38 (R u37 Z1930 37) 38),Z3102⟩,⟨⟨Z577,(R (R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z577,Z577⟩,Z1394,(R Z2246 u43 43),Z3283⟩,⟨⟨Z777,(R (R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z777,Z777⟩,Z1508,Z2548,Z3460⟩,⟨(R (R Z983 u67 67) u81 81),Z1608,Z2861,Z3704⟩⟩,⟨⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1237,(R u38 Z2044 38),Z3192⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1421,(R u38 Z2344 38),Z3305⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1534,Z2646,Z3528⟩,⟨Z1038,Z1647,Z2892,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3823,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z1148,Z1674,(R (R (R Z3025 u43 43) u51 51) u57 57)⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6339 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z403,Z403⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u41 Z2120 41),Z3222⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1447,(R u103 Z2428 103),Z3349⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1564,(R u38 Z2748 38),Z3593⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,Z1204,Z1862,Z3073⟩,⟨⟨(R u3 Z517 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6359 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z517 3),(R u3 Z517 3)⟩,Z1356,Z2223,Z3271⟩,⟨⟨Z750,(R (R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z750,Z750⟩,Z1466,Z2486,Z3432⟩,⟨(R u66 Z921 66),Z1590,(R u115 Z2820 115),Z3654⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5299,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1220,(R u38 (R u37 Z1934 37) 38),Z3109⟩,⟨⟨Z587,(R (R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z587,Z587⟩,Z1409,(R u107 Z2256 107),Z3293⟩,⟨⟨Z781,(R (R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z781,Z781⟩,Z1519,(R u115 (R u113 Z2612 113) 115),Z3467⟩,⟨Z1007,Z1612,Z2865,Z3712⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1241,Z2048,Z3197⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z616,Z616⟩,Z1425,(R (R (R Z2376 u102 102) u106 106) u109 109),Z3309⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1538,(R Z2652 u51 51),Z3538⟩,⟨Z1042,Z1651,Z2959,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43050 ok43050)
