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
private def s38868 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 100065222246416) (lf 1155209) (lf 1155209)) (lf 90673421238059478307651596) (lf 99135754527523827993837576) (lf 136905775325369)) (node (node (lf 26940249612303) (lf 109962437656616) (lf 26940249612303) (lf 26940249612303)) (lf 32439284441139) (lf 7986683991) (lf 70926084087873)) (node (node (lf 12483526811) (lf 139650862661696) (lf 12483526811) (lf 12483526811)) (lf 136901614280873) (lf 141302345441441) (lf 3326247)) (node (lf 123705863954577) (lf 69823350956063) (lf 201218144985134) (lf 3318163))) (node (node (node (lf 319503) (lf 98966247473176) (lf 319503) (lf 319503)) (lf 8781442908838841073806) (lf 565261) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 131952938975276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9002857885867424645268) (lf 66526963769417) (lf 141304224555201)) (node (node (lf 8117288054694580748428) (lf 136354475212896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 138001260109995) (lf 6778560549) (lf 3260721)) (node (lf 55528894341157) (lf 140200686117023) (lf 111225344864161882050265136) (lf 3539301))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (lf 26941055115281) (lf 6510223433) (lf 70927023726687)) (node (node (lf 2080579607) (lf 105565196386356) (lf 2080579607) (lf 2080579607)) (lf 31339772813337) (lf 6510321693) (lf 3490055)) (node (lf 8191210140627843072142) (lf 68723839311917) (lf 66527500738633) (lf 3350935)) (node (lf 100067236446375) (lf 35737953509409) (lf 1675405039932047412) (lf 3277173))) (node (node (node (lf 10537279629) (lf 102265185058846) (lf 10537279629) (lf 10537279629)) (lf 97318524493969) (lf 132506252353737) (lf 70927023841345)) (node (node (lf 84628054144109948558278664) (lf 138550679928886) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524816023577) (lf 15101321375) (lf 3424537)) (node (lf 35736342732817) (lf 106115557073053) (lf 1117024664621220008) (lf 3457357)) (node (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 17114783927) (lf 3416479)))) (node (node (node (node (lf 1220749) (lf 9664380944) (lf 1220749) (lf 1220749)) (lf 8707655931444491223180) (lf 8560262142083443769540) (lf 9445854497302812360888)) (node (node (lf 82209907429028706310520840) (lf 131952670539816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12215287987) (lf 6376054807) (lf 141304359002305)) (node (node (lf 51129237069845) (lf 131954818023496) (lf 51129237069845) (lf 51129237069845)) (lf 136902151184537) (lf 9445746397716005126304) (lf 3457321)) (node (lf 123705863938201) (lf 69823216672815) (lf 16175194287) (lf 3473761))) (node (node (node (lf 581671) (lf 109961363914776) (lf 581671) (lf 581671)) (lf 1450033) (lf 12249124504285802430476) (lf 114852565098911132447113276)) (node (node (lf 151736094490645) (lf 98967723868206) (lf 151736094490645) (lf 151736094490645)) (lf 93696104730989123407855638) (lf 12691792317210438467608) (lf 141303419248833)) (node (node (lf 1302559) (lf 16643981412) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 1908935) (lf 3391797)) (node (lf 12148088997) (lf 140200551866543) (lf 9445818464107210014928) (lf 3244399))) (node (node (node (lf 11342651529) (lf 10469687324) (lf 11342651529) (lf 11342651529)) (lf 62125695672337) (lf 6510223377) (lf 115457138711704186634747966)) (node (node (lf 5838675991) (lf 12080414772) (lf 5838675991) (lf 5838675991)) (lf 66524816023607) (lf 15101304989) (lf 3326223)) (node (lf 18144022470673) (lf 68723570810909) (lf 66528037642281) (lf 3473729)) (node (lf 31339370061861) (lf 96718788228421268288241696) (lf 16712114357) (lf 3277175))) (node (node (node (lf 94568470151309) (lf 123155906297886) (lf 94568470151309) (lf 94568470151309)) (lf 132503030849681) (lf 1810649) (lf 70927023743073)) (node (node (lf 84628054252200188107194376) (lf 12482953274) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107974297) (lf 1843297) (lf 3162395)) (node (lf 53328528744465) (lf 139100905971885) (lf 62129722662957) (lf 3195219)) (node (lf 8560118009301034123400) (lf 9445602264933327044768) (lf 70926621122665) (lf 3383707)))) (node (node (node (node (lf 1613973) (lf 136349106503696) (lf 1613973) (lf 1613973)) (lf 1433647) (lf 8560262142083443769480) (lf 9445854496202495295672)) (node (node (lf 88520417992845) (lf 95669054717996) (lf 88520417992845) (lf 88520417992845)) (lf 93091568025198314593337380) (lf 103367511432038939215052822) (lf 141304358904033)) (node (node (lf 51129505521685) (lf 15033172054) (lf 51129505521685) (lf 51129505521685)) (lf 94902964506261946789871642) (lf 7315726437) (lf 3326251)) (node (lf 106113677861009) (lf 106115691405487) (lf 2089199) (lf 3162467))) (node (node (node (lf 2751602697) (lf 131951596797976) (lf 2751602697) (lf 2751602697)) (lf 62125695688749) (lf 1712271) (lf 141304224653533)) (node (node (lf 12147957909) (lf 11677646894) (lf 12147957909) (lf 12147957909)) (lf 105015642841239) (lf 15101272217) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 138554572243056) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570860085) (lf 2023623) (lf 3424567)) (node (lf 3154452519) (lf 140200551833759) (lf 9445818464106941382832) (lf 3375473))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446929) (lf 62127843385361) (lf 9445881521099734106302)) (node (node (lf 47832447049751) (lf 139650057355316) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542185) (lf 1826911) (lf 3457297)) (node (lf 35736342749209) (lf 106115557187757) (lf 16712081641) (lf 3375433)) (node (lf 89464347826477860678582308) (lf 141300197744825) (lf 69827109511255) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 138549069316126) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766673) (lf 1810629) (lf 70926889590881)) (node (node (lf 7969822186296669536392) (lf 138550948364346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 106390194929471084095537232) (lf 3490077)) (node (lf 88521357631641) (lf 35738356244527) (lf 68726792429613) (lf 3424599)) (node (lf 163830319906859) (lf 1646789) (lf 113643749955258445950943320) (lf 1135006070466068532)))) (node (node (node (node (lf 188425) (lf 86871619387416) (lf 188425) (lf 188425)) (lf 61027123585063) (lf 893009) (lf 140204713140411)) (node (node (lf 7674566190327676371080) (lf 109962706092076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424759972) (lf 53332287348761) (lf 141304224751841)) (node (node (lf 85837127663781805736280084) (lf 16912449622) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399648939) (lf 7852630117) (lf 3457325)) (node (lf 1351717) (lf 106115691372703) (lf 1974385) (lf 3342691))) (node (node (node (lf 4899282953) (lf 86871887822876) (lf 4899282953) (lf 4899282953)) (lf 35737416622097) (lf 1826959) (lf 9335178535360133824700)) (node (node (lf 1286293) (lf 136351119769646) (lf 1286293) (lf 1286293)) (lf 9076653869361651826838) (lf 136904298930377) (lf 3358983)) (node (node (lf 105014032031895) (lf 139654889193596) (lf 105014032031895) (lf 105014032031895)) (lf 35738221977645) (lf 1908841) (lf 3359035)) (node (lf 100617059377319) (lf 35738356228145) (lf 68727597867061) (lf 3482023))) (node (node (node (lf 1946296333) (lf 94568603549726) (lf 1946296333) (lf 1946296333)) (lf 106114751783085) (lf 14027399313) (lf 2105473)) (node (node (lf 12215058583) (lf 123157516910646) (lf 12215058583) (lf 12215058583)) (lf 66524279119913) (lf 69825364418591) (lf 3227925)) (node (lf 53330676293663) (lf 139100906021021) (lf 16712016041) (lf 3490121)) (node (lf 89464347826477860678565896) (lf 141300197728417) (lf 1684415537923153974) (lf 3162491))) (node (node (node (lf 10671497359) (lf 98967321215016) (lf 10671497359) (lf 10671497359)) (lf 132504104607913) (lf 2007189) (lf 70926889394241)) (node (node (lf 32437673631771) (lf 12885721152) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703145) (lf 106390194929471083827036192) (lf 3490079)) (node (lf 88521357598865) (lf 35738356211743) (lf 16108069036) (lf 3178841)) (node (lf 12483657899) (lf 1646665) (lf 113643749955258445145505848) (lf 92368640737296))))) (node (node (node (node (node (lf 1220745) (lf 102264245534736) (lf 1220745) (lf 1220745)) (lf 90673421238059478307602444) (lf 99135754527527676485877768) (lf 141303956054201)) (node (node (lf 26940249612301) (lf 11274993704) (lf 26940249612301) (lf 26940249612301)) (lf 168228903354419) (lf 5973401623) (lf 141304359002361)) (node (node (lf 12483543195) (lf 13422477384) (lf 12483543195) (lf 12483543195)) (lf 136901614280857) (lf 9445746397716005191888) (lf 3375401)) (node (lf 123708011454623) (lf 34638576148527) (lf 201219084509230) (lf 3375457))) (node (node (node (lf 581647) (lf 100065759117336) (lf 581647) (lf 581647)) (lf 8781505959783715651726) (lf 893021) (lf 114852675792889672658419804)) (node (node (lf 1220629) (lf 136350985551916) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 53332287234073) (lf 141303956250849)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 138001260109979) (lf 107598678076773038304034852) (lf 3326257)) (node (lf 1315079681447624741) (lf 105015911309487) (lf 111225898279995991998988336) (lf 3178857))) (node (node (node (lf 10268844169) (lf 100066027552796) (lf 10268844169) (lf 10268844169)) (lf 62125695672361) (lf 7583965257) (lf 69827243729007)) (node (node (lf 30238650343447) (lf 109963242962996) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136309) (lf 8389369885) (lf 3522823)) (node (lf 8191210140077751713934) (lf 68723839311901) (lf 66527500738601) (lf 3375425)) (node (lf 1384489) (lf 70922862534689) (lf 1675407238955302964) (lf 3162487))) (node (node (node (lf 11611021453) (lf 105563719991326) (lf 11611021453) (lf 11611021453)) (lf 132503030849705) (lf 132506252353681) (lf 70927023808625)) (node (node (lf 84628054252200188107210772) (lf 139650191573046) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279021593) (lf 140202833862815) (lf 3473689)) (node (lf 53328528777233) (lf 139101174472877) (lf 1941613) (lf 3490125)) (node (lf 8560118009301034123428) (lf 9445602264933595545776) (lf 139654621749430) (lf 3441021)))) (node (node (node (node (lf 1351821) (lf 123154966773776) (lf 1351821) (lf 1351821)) (lf 8707709976289488486540) (lf 7969930299079227113608) (lf 9445854497302812229816)) (node (node (lf 82209907429036952849072140) (lf 136350717116456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12483723443) (lf 7986667591) (lf 141304358969585)) (node (node (lf 33537051025421) (lf 136352864600136) (lf 33537051025421) (lf 33537051025421)) (lf 136901614182553) (lf 9445746397715736690848) (lf 3506473)) (node (lf 106113677893777) (lf 69823216672799) (lf 17114734831) (lf 3490145))) (node (node (node (lf 9666409167489918418952) (lf 10201251864) (lf 9666409167489918418952) (lf 9666409167489918418952)) (lf 26941189365801) (lf 1712327) (lf 114852675792886373586534460)) (node (node (lf 151736094523413) (lf 100067235512366) (lf 151736094523413) (lf 151736094523413)) (lf 93696104703966975552176150) (lf 12691900407449987498008) (lf 9482770506747171700928)) (node (node (lf 52231030431771) (lf 16912449636) (lf 52231030431771) (lf 52231030431771)) (lf 35738222026805) (lf 1908903) (lf 3424565)) (node (lf 12148121765) (lf 140200551866527) (lf 9445818464107210014896) (lf 3260783))) (node (node (node (lf 13490135177) (lf 123155772080156) (lf 13490135177) (lf 13490135177)) (lf 35737416572945) (lf 7583965201) (lf 115457138711704186634616894)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 31339772715033) (lf 139103322218653) (lf 3375377)) (node (lf 35736342749213) (lf 68723570745373) (lf 62129453998121) (lf 3506497)) (node (lf 31339370061833) (lf 96718788228421268288176160) (lf 16980549813) (lf 3375481))) (node (node (node (lf 1171471) (lf 10604019742) (lf 1171471) (lf 1171471)) (lf 106114751766697) (lf 1777861) (lf 70927023743041)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297269) (lf 53332690051105) (lf 3195163)) (node (lf 53330676293657) (lf 139100905971869) (lf 8389533805) (lf 3277139)) (node (lf 8560118009301034107016) (lf 9445602263833815416992) (lf 70926621122617) (lf 3441023)))) (node (node (node (node (lf 1613989) (lf 138548129792016) (lf 1613989) (lf 1613989)) (lf 61026184060967) (lf 8560262142083443753096) (lf 2056315)) (node (node (lf 97317584773261) (lf 98967589650476) (lf 97317584773261) (lf 97317584773261)) (lf 93091568025198314593337364) (lf 1777753) (lf 141304358904001)) (node (node (lf 33537050976269) (lf 819286) (lf 33537050976269) (lf 33537050976269)) (lf 94905178124558541550665770) (lf 7852597349) (lf 3375405)) (node (lf 123705863905425) (lf 106115691405471) (lf 17114718383) (lf 3195235))) (node (node (node (lf 4899086345) (lf 136349643374616) (lf 4899086345) (lf 4899086345)) (lf 35737416622121) (lf 1827015) (lf 9445872513900345131196)) (node (node (lf 1253525) (lf 123156980039726) (lf 1253525) (lf 1253525)) (lf 9076653869361651925158) (lf 16711885001) (lf 3482023)) (node (node (lf 105014166282395) (lf 139654083887216) (lf 105014166282395) (lf 105014166282395)) (lf 33539064438813) (lf 2023591) (lf 3473719)) (node (lf 3691323431) (lf 140200551768223) (lf 9445818463007429755056) (lf 3408241))) (node (node (node (lf 900812294652559497) (lf 138548935098396) (lf 900812294652559497) (lf 900812294652559497)) (lf 91882494649641645491191848) (lf 62128917192721) (lf 9445881521099197104318)) (node (node (lf 5838921751) (lf 105565330604086) (lf 5838921751) (lf 5838921751)) (lf 35737953542169) (lf 69825498701911) (lf 3490065)) (node (lf 53328528793625) (lf 106115557187741) (lf 16175145161) (lf 3408201)) (node (lf 89464347790445215167578120) (lf 141300197744817) (lf 69827109511223) (lf 3473785))) (node (node (node (lf 3154370575) (lf 139648580960286) (lf 3154370575) (lf 3154370575)) (lf 132504104607917) (lf 2007261) (lf 70926889590849)) (node (node (lf 7969822190145161576584) (lf 109964048269376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 106389051217826615441096736) (lf 3359007)) (node (lf 88521357631633) (lf 35738356244511) (lf 7315693613) (lf 3473751)) (node (lf 163831125229611) (lf 1630279) (lf 113643749955258445950943288) (lf 83572547584016)))) (node (node (node (node (lf 319497) (lf 92369177608216) (lf 319497) (lf 319497)) (lf 61027123585039) (lf 663565) (lf 17047716091)) (node (node (lf 7674638247921714299016) (lf 11543429164) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857885867424759956) (lf 66526426882121) (lf 141304224751809)) (node (node (lf 85837127663781805736280076) (lf 17046683734) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 103916399583387) (lf 7315693605) (lf 3506477)) (node (lf 29140078370853) (lf 140200686117047) (lf 70926084153393) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 1958031) (lf 9445872510601273245884)) (node (node (lf 12147990677) (lf 138550143057966) (lf 12147990677) (lf 12147990677)) (lf 1515577) (lf 1117015867454455960) (lf 3383707)) (node (lf 122606218076311) (lf 35738221977629) (lf 66528037642341) (lf 3391803)) (node (lf 11745435815) (lf 35738356162593) (lf 66528306044981) (lf 3506545))) (node (node (node (lf 3020038157) (lf 95668115193886) (lf 3020038157) (lf 3020038157)) (lf 97318524526737) (lf 16175079633) (lf 70927023841401)) (node (node (lf 12215107735) (lf 12214632502) (lf 12215107735) (lf 12215107735)) (lf 66524279119897) (lf 1576329145255452702) (lf 3326229)) (node (lf 18143888220177) (lf 106115557138605) (lf 15638012073) (lf 3539273)) (node (lf 101716168335497) (lf 106115288670369) (lf 17114800375) (lf 3187075))) (node (node (node (lf 11745239183) (lf 100066832859176) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 1098999269854576788) (lf 70926621089889)) (node (node (lf 155033153011739) (lf 131954281152576) (lf 155033153011739) (lf 155033153011739)) (lf 106115288703129) (lf 106390194929469984315408416) (lf 3522847)) (node (lf 106113677910169) (lf 69823350956087) (lf 16913375404) (lf 3244381)) (node (lf 12483674283) (lf 99135754527527676485877828) (lf 113643749955257345633878072) (lf 94567664025616))))) (node (node (node (node (node (lf 1351817) (lf 105562780467216) (lf 1351817) (lf 1351817)) (lf 6936768500368374268044) (lf 99135754527527676485861384) (lf 136904835801273)) (node (node (lf 82208726765350394861289480) (lf 123156577386536) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 168229171789875) (lf 6376054855) (lf 141304359002353)) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 8302034753247350751392) (lf 3408169)) (node (lf 88521223381137) (lf 69823216705591) (lf 17114734831) (lf 3408225))) (node (node (node (lf 319511) (lf 102264782405656) (lf 319511) (lf 319511)) (lf 8781505959783715618958) (lf 761869) (lf 114852675792889672658419772)) (node (node (lf 29139004497941) (lf 138550008840236) (lf 29139004497941) (lf 29139004497941)) (lf 65425170161715) (lf 66526963769369) (lf 141303956250817)) (node (node (lf 8117414155484147122316) (lf 139653010145376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 138001260044443) (lf 1958121) (lf 3162419)) (node (lf 99517413531813) (lf 140200551866551) (lf 111225898279995991730552880) (lf 3162479))) (node (node (node (lf 11342585993) (lf 105563585773596) (lf 11342585993) (lf 11342585993)) (lf 35737416605713) (lf 5436416017) (lf 69827243663455)) (node (node (lf 47830836387863) (lf 12080300084) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558569) (lf 1567320846489067548) (lf 3326221)) (node (lf 1318945) (lf 33538661785629) (lf 57731139051561) (lf 3408193)) (node (lf 26940786663461) (lf 96716463925156082222497824) (lf 16980582645) (lf 3211639))) (node (node (node (lf 95118293082253) (lf 109961766567966) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 1080987069898621072) (lf 70927023808609)) (node (node (lf 84628054252196339615170568) (lf 105565599039546) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719541) (lf 17114587295) (lf 3490073)) (node (lf 53330676293661) (lf 139101174472861) (lf 68727060930661) (lf 3539277)) (node (lf 8560081976655523119240) (lf 9445602264933595545760) (lf 2039929) (lf 3473789)))) (node (node (node (node (lf 1613965) (lf 9664495632) (lf 1613965) (lf 1613965)) (lf 8707709974640019669132) (lf 8560226109437932765320) (lf 9187586568371679461560)) (node (node (lf 82209907429036952849072136) (lf 138549740404776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12483739827) (lf 5839052823) (lf 141304358969569)) (node (node (lf 18143888187405) (lf 138551887888456) (lf 18143888187405) (lf 18143888187405)) (lf 9150449853405433594008) (lf 9445746396616225063072) (lf 3522857)) (node (lf 123705863938193) (lf 69823216607263) (lf 140203907735727) (lf 3514795))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 35737416622125) (lf 1827025) (lf 139105067180221)) (node (node (lf 10537345173) (lf 105564793733166) (lf 10537345173) (lf 10537345173)) (lf 93696104730989123407757334) (lf 15101272265) (lf 9482770506747171569856)) (node (node (lf 86441664234464075638292494) (lf 17046683748) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 35738222026781) (lf 2023663) (lf 3473717)) (node (lf 1368103) (lf 105015642808479) (lf 8892402629997261095088) (lf 3285391))) (node (node (node (lf 13490266249) (lf 10469802012) (lf 13490266249) (lf 13490266249)) (lf 62126769446953) (lf 62128917192777) (lf 115457138711701987074490430)) (node (node (lf 3691241495) (lf 136351522422836) (lf 3691241495) (lf 3691241495)) (lf 66524279136297) (lf 16980353181) (lf 3408145)) (node (lf 53328528793629) (lf 95509714816837451367415836) (lf 66527500509225) (lf 3522881)) (node (lf 57728186064937) (lf 96718788228421268019740704) (lf 138555110105268) (lf 3408249))) (node (node (node (lf 2080514063) (lf 131951999451166) (lf 2080514063) (lf 2080514063)) (lf 97318390276241) (lf 2007257) (lf 70927023611969)) (node (node (lf 7969714099905612644488) (lf 12483067962) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 70925010329633) (lf 3326235)) (node (lf 53330676293649) (lf 139100905906333) (lf 7584194605) (lf 3342675)) (node (lf 1400875) (lf 1613893) (lf 66528305946681) (lf 3473791)))) (node (node (node (node (lf 882795696851353736) (lf 139647641436176) (lf 882795696851353736) (lf 882795696851353736)) (lf 61026184060943) (lf 663621) (lf 69827377979451)) (node (node (lf 114910844690577) (lf 100067101294636) (lf 114910844690577) (lf 114910844690577)) (lf 93091568025198314593222676) (lf 53332287348809) (lf 141304358772929)) (node (node (lf 51131384569877) (lf 16107044950) (lf 51131384569877) (lf 51131384569877)) (lf 94905178124557991190806554) (lf 7047258181) (lf 3391789)) (node (lf 123708011454617) (lf 140200686117051) (lf 1958063) (lf 3260771))) (node (node (node (lf 2751668233) (lf 138548666662936) (lf 2751668233) (lf 2751668233)) (lf 26941189333009) (lf 1630351) (lf 9445872513900345000124)) (node (node (lf 12147957909) (lf 11677761582) (lf 12147957909) (lf 12147957909)) (lf 9076653869361651925142) (lf 14564270233) (lf 3514795)) (node (node (lf 122606352326807) (lf 138555109113976) (lf 122606352326807) (lf 122606352326807)) (lf 68723570860077) (lf 1630375) (lf 3506487)) (node (lf 3691372583) (lf 9371810785588751483038) (lf 2007157) (lf 3441009))) (node (node (node (lf 1155085) (lf 139648446742556) (lf 1155085) (lf 1155085)) (lf 91882494582086001678942224) (lf 15101206729) (lf 9445881518900173848766)) (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023605) (lf 53332690001951) (lf 3522833)) (node (lf 35736342749201) (lf 103916399665325) (lf 16175145129) (lf 3424585)) (node (lf 89464347826474012186542088) (lf 141300197744801) (lf 66528440148023) (lf 3506553))) (node (node (node (lf 1215997190170869775) (lf 94569274638376) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 132503030833297) (lf 1810581) (lf 70926889525345)) (node (node (lf 7969822190145161560200) (lf 12885606464) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 106390194929471084095537184) (lf 3440927)) (node (lf 106113677910173) (lf 69823350956091) (lf 139104396091565) (lf 3490135)) (node (lf 102816082665643) (lf 5839069255) (lf 113643749955258445950812216) (lf 85771570872336)))) (node (node (node (node (lf 581641) (lf 94568200896536) (lf 581641) (lf 581641)) (lf 91277957943850287122137102) (lf 761925) (lf 16913490106)) (node (node (lf 7674638256168252850316) (lf 123156845821996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002839869819446395028) (lf 48934106505241) (lf 141304224686305)) (node (node (lf 85837127663781805736230924) (lf 15033204832) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015911276715) (lf 7852564549) (lf 3522861)) (node (lf 55528357437477) (lf 106115691307167) (lf 111225898279995991999184976) (lf 3457381))) (node (node (node (lf 40133852274697) (lf 94568469331996) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688721) (lf 1071978771065127054) (lf 2089087)) (node (node (lf 1482901) (lf 139649654702126) (lf 1482901) (lf 1482901)) (lf 35737953558581) (lf 1810525) (lf 3424519)) (node (lf 8191075032088930599054) (lf 68723839311925) (lf 62129454227529) (lf 3440955)) (node (lf 12282306727) (lf 35738222010417) (lf 68727329300533) (lf 3539313))) (node (node (node (lf 3020136461) (lf 98966650126366) (lf 3020136461) (lf 3020136461)) (lf 132503030849709) (lf 15101206673) (lf 70927023841393)) (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 1576329145188270110) (lf 3375385)) (node (lf 35736342732825) (lf 106115557138589) (lf 136905372803241) (lf 3391821)) (node (lf 101716705222821) (lf 141300197695649) (lf 140204444672183) (lf 3219847))) (node (node (node (lf 11745353871) (lf 102265856147496) (lf 11745353871) (lf 11745353871)) (lf 132504104607889) (lf 6376071255) (lf 70926621089857)) (node (node (lf 155035032059931) (lf 136352327729216) (lf 155035032059931) (lf 155035032059931)) (lf 136902151184565) (lf 141302345490593) (lf 3326241)) (node (lf 123705863954585) (lf 35738356146207) (lf 1957999) (lf 3211615)) (node (lf 90673421238059478307651620) (lf 99135164195684672269221896) (lf 141303956300021) (lf 95667175669776))))) (node (node (node (node (node (lf 1613961) (lf 109960827043856) (lf 1613961) (lf 1613961)) (lf 8707709976289488486564) (lf 128107668906121) (lf 9445854497302812360920)) (node (node (lf 82209907356971112272592904) (lf 11275108392) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 102816619602099) (lf 7986733143) (lf 141304359002337)) (node (node (lf 15944730714125) (lf 13422592072) (lf 15944730714125) (lf 15944730714125)) (lf 136902151184553) (lf 9445746397716005191840) (lf 3424553)) (node (lf 106113677893785) (lf 34638307647519) (lf 1974511) (lf 3440993))) (node (node (node (lf 581655) (lf 105563317338136) (lf 581655) (lf 581655)) (lf 8781505959233624260750) (lf 892941) (lf 114852675792889672121417788)) (node (node (lf 151734483877909) (lf 139649520484396) (lf 151734483877909) (lf 151734483877909)) (lf 93694038668630720082395158) (lf 66526426767385) (lf 141303956119745)) (node (node (lf 8117414157133615890572) (lf 16107044964) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227824150619963546) (lf 2023657) (lf 3227955)) (node (lf 11611218085) (lf 105015911243935) (lf 111225898279994892218925104) (lf 3211631))) (node (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (lf 62126769446957) (lf 7584096337) (lf 69826438225983)) (node (node (lf 3691192343) (lf 123157382692916) (lf 3691192343) (lf 3691192343)) (lf 35737953558553) (lf 16980386013) (lf 3244303)) (node (lf 18144022470681) (lf 68723570810925) (lf 66528037642313) (lf 3440961)) (node (lf 31339370061863) (lf 96718788228421268288241712) (lf 139104933028021) (lf 3252619))) (node (node (node (lf 11611119757) (lf 10603905054) (lf 11611119757) (lf 11611119757)) (lf 132504104607919) (lf 2768982) (lf 70927023808577)) (node (node (lf 84628054252200188107210760) (lf 109963645616186) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974313) (lf 139653010940062) (lf 3522841)) (node (lf 35736342700049) (lf 103915996946589) (lf 7584194661) (lf 3162451)) (node (lf 8560118005452542083208) (lf 9445602264933595480224) (lf 70926621139001) (lf 3359103)))) (node (node (node (node (lf 1351829) (lf 131951059927056) (lf 1351829) (lf 1351829)) (lf 8707709976289488437388) (lf 8560262138234951729288) (lf 9445854497302006923448)) (node (node (lf 82209907429036952849055752) (lf 139649252048936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33538661720085) (lf 7986667543) (lf 141304358969537)) (node (node (lf 33537319477269) (lf 139651399532616) (lf 33537319477269) (lf 33537319477269)) (lf 9150418326558640242840) (lf 2900068) (lf 3162411)) (node (lf 123708011454621) (lf 106115691405495) (lf 16175194287) (lf 3539297))) (node (node (node (lf 1677860873) (lf 10201366552) (lf 1677860873) (lf 1677860873)) (lf 26941189365777) (lf 1958097) (lf 141304224719085)) (node (node (lf 10537345173) (lf 109962840309806) (lf 10537345173) (lf 10537345173)) (lf 135802505339063) (lf 16711950553) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 136355548954736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 1958055) (lf 3359031)) (node (lf 30239724216359) (lf 140200551833775) (lf 9445818464107209818288) (lf 3342703))) (node (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 62125695639569) (lf 53331750363153) (lf 9445881521099734106334)) (node (node (lf 5838725143) (lf 138550545711156) (lf 5838725143) (lf 5838725143)) (lf 66524279136281) (lf 138553499295900) (lf 3440913)) (node (lf 18144022437905) (lf 106115557187765) (lf 13282196226605860028456) (lf 3547567)) (node (lf 89462576903014139050622984) (lf 96718788228420168508112928) (lf 2023543) (lf 3424633))) (node (node (node (lf 3154255887) (lf 136350046027806) (lf 3154255887) (lf 3154255887)) (lf 132503030833321) (lf 1777813) (lf 70926889590897)) (node (node (lf 7969822190145161576596) (lf 131953878499386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 70925010313249) (lf 3391773)) (node (lf 87045020344130017658339344) (lf 1564735) (lf 8389501029) (lf 3359063)) (node (lf 32438747504683) (lf 6778593349) (lf 70926620893241) (lf 810733700605444124)))) (node (node (node (node (lf 122889) (lf 85772107743256) (lf 122889) (lf 122889)) (lf 61026049810447) (lf 761937) (lf 207816154382459)) (node (node (lf 6493974569610265067656) (lf 105564659515436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6936804533563976614036) (lf 66526963769431) (lf 141304224751857)) (node (node (lf 85835946946058649289785356) (lf 16643981398) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105016045559963) (lf 7047258149) (lf 3440941)) (node (lf 123708011454609) (lf 106115691372719) (lf 17114718383) (lf 3309923))) (node (node (node (lf 4899151881) (lf 139648178307096) (lf 4899151881) (lf 4899151881)) (lf 62125695688745) (lf 1958111) (lf 9445872513899808129212)) (node (node (lf 12147990677) (lf 131953073193006) (lf 12147990677) (lf 12147990677)) (lf 9076626847213796245654) (lf 16711884953) (lf 3547567)) (node (node (lf 87421577519247) (lf 139654620758136) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860061) (lf 1108016365787725990) (lf 3522871)) (node (lf 1324087980348211239) (lf 1581121) (lf 68727597867109) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 92369580261406) (lf 24740957921293) (lf 24740957921293)) (lf 97318524526761) (lf 16174948553) (lf 9408965512754617893054)) (node (node (lf 10604445847) (lf 12214517814) (lf 10604445847) (lf 10604445847)) (lf 31339638497305) (lf 69825498701855) (lf 3178773)) (node (lf 53328528793617) (lf 139100906021045) (lf 16712016073) (lf 3457353)) (node (lf 89464347826477860678582280) (lf 141300197728433) (lf 69826975031351) (lf 3539321))) (node (node (node (lf 96217938927759) (lf 95668786282536) (lf 96217938927759) (lf 96217938927759)) (lf 106114751733905) (lf 2007237) (lf 70926889525313)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 106390194929471084095471648) (lf 3473695)) (node (lf 123705863954589) (lf 35738356211759) (lf 16913400045) (lf 3539287)) (node (lf 11678351531) (lf 1646791) (lf 113643491687329514818043960) (lf 86871082516496)))) (node (node (node (node (lf 188431) (lf 95667712540696) (lf 188431) (lf 188431)) (lf 8781505959783715651750) (lf 892997) (lf 17047707834)) (node (node (lf 7674638256168252850312) (lf 11543543852) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857884217955877012) (lf 66526426882073) (lf 141304224686273)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 102816351084699) (lf 7852564517) (lf 3359023)) (node (lf 55528894308389) (lf 140200686117039) (lf 111225898279995991999184944) (lf 3506533))) (node (node (node (lf 40134926016521) (lf 95667980976156) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605737) (lf 1712209) (lf 70927023792239)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 8389402717) (lf 3457287)) (node (lf 8191210140627843104910) (lf 35738221912093) (lf 62129454227497) (lf 3244349)) (node (lf 12282355879) (lf 35738222010401) (lf 1675407239156768820) (lf 3195253))) (node (node (node (lf 1206988891270283277) (lf 100066161770526) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 106114751783081) (lf 16174948497) (lf 70927023841377)) (node (node (lf 84626873552489231146975240) (lf 136351656640566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023593) (lf 17114603743) (lf 3408153)) (node (lf 53328528777241) (lf 139101174472885) (lf 136904835670185) (lf 3440973)) (node (lf 101716705222793) (lf 141300197630113) (lf 16712130743) (lf 3391869))) (node (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 5973401671) (lf 70926620958785)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 141302345474209) (lf 3178789)) (node (lf 106113677910161) (lf 69823350956079) (lf 69826572574767) (lf 3293535)) (node (lf 90673421184014633310388236) (lf 99135754491495030974873608) (lf 141303956299961) (lf 98965710602256))))))
set_option maxRecDepth 524288 in
private def p38868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c6e0c889e0932f058c1a28057132e080a3adc5f1090e13c235bc6b70eb51e763dc879c9633023c4acc9590dc12c2e58580e8962f1e243b0c4290d661d8258ac4bf09e5295e52b8130962700840e94b11835207aa038c07102612c3e0738b0d802e04c2585c93f08092c261af83ea960f01f40a04b0587ea1002379c51f03a91aee03280a08d6b1b7437286bb0d6a1bcc3ea8131090e17d24d8c2951362038a581c26500ee2b7a580c36107d52bfe14a89b193621b7a0a5c14b06760f3a57ec93f01d12bee4cf840295f31ee43ab4af58a862bd23bbc4910d6e1dda3ebc7d701ce1adc3734af780da021a57ac5bb0bed2bce2f585a695ab2b540734af182ce039a561c42915861c12577c39d15db01f41124aeb8f1a1b92574c5d115cf16dc2f84ae58a1a10b42834ae3833e0762570c4030a2a0ff256fc09d0002027a56ec5b70c552b6e2148ac30ea5267e4cf875695b325e40ec4ad78dc6039a549c02b15261d423e7c5bd13a11d5629e83ef0886159c2d387b50d621d543e783fb091617e2389c71304052b5649e81d895a7147c4b04ad180c20262501c03514060762567ca4903b12b3638a8704959728cc046496b92d61b82551c43901311f7e31587df079d280e49e80de92df148c55189608e53280c39447df92de1f7a564c2f301b52b1e2148ac58d9a2b0e3f0875c8fcf17cc32687e70f952b0654e862a957f096c04d49d18b4e148c3cd87b28e0f27443834abd879e1d2c378811c93fb1f5c4fe83ce9577274c2d24ab980da257a55bc9a103ad2ad63dc870895671a5426f850a9563139432b4aaf870201b40984aad88321692555c37913bd2aa62b28aa78b7a2a960ec852315471c143cdc7e10f352a864ea83fe953f1a64265850c8da71b4c0ec86b50e152a7652987de95371f843ef4a9980ce049a35cc6b900552a5e34684e30a152a562d38a1909ed26be0368131135e02324efc9df05591fae3e887ea95232a440eb4a938fd21ae2548c70b0d8300ac35a86c0951f0f3c4b681d6951b002c04d4a8b834e07aa544c95b011d2a1e3f38742950b0ab4541c72f0e0529263838a4904052a06075846f01e529fe272843c94fb17e453dc48709f129e6235840c94ef13242824a7589ca165c21e4a73860206940f54a71871e0a2a537c94907f529b613d81e894d71ac437047b1896e1ec2534c97709f1299e13e845f013d0c7618e828c94cb0c2c078498b931617ea531c52b03c129861cb82b894bf1e6c2914a5d8b1e16c252dc1a703c91c4e38986f283ff15a40ff4a598d3a15ea52bc6f314ab1fa43c14a538fc21eca528c07b0449293e2bb820e949b0bbc06d4a4b8f961cbe3f4872e8e030e3c14382b28d5f1abc38047138fd21c4a4cbc997011529263e88716948f062c4f046f98d6a1be2522c51f0bf5290e35b87d69483065c22e809e8de31ad437849b993720f2251fca270b4d28f61b28126947717e451cc6e50f1a1f5251bc19704ee028251ac5a714671b4c3c687ba946311740c98a308e631f443984a3180f6027a517c063143d28b635a86d294570a8414e834f051928a603089e0944f278c3da4a25937e1b72209c40f0856104a511c67f0bf5288650b8748943f01ec04d4a1d89f6286e2d38a198f12285e3dc87b6942b0bd40de855903cd284e13b82ed03c1284603d85950879283e1cd82b89413282427c4a0d87361952505c4d709f128262fc8a0793c61e1a502c7df14071f843e64a01850e0a5a4ffc1f5044527ce4f986f293fb1adc3a649fb8cf6169a4fcc2fb01e927de05989c293eb169c3dec6b70f7927ce3f487ca93e30d6c15049ef93c61b3a4f6c6ef0dbd27ae1b183ea93d3173c30349e78e9627963c6878a93c71f443e749e1812e10c405049df879a26de4db872e93bb1bd43e887709387064c4e149db867a0f1a3d8c0b513b51c7e38f87e90f61276e18180f4927b24f438449d98812001c20849d7880a27562d389d38eaa27463e887b4939f05dc2718506939b09e40f449cb87320ae24e4c39104b207d410f49c780ce0d9c10249c5886610ac28249c3896203b24e0c6d10f721d224dfc7e90de526f601580850d971b2c35c49bb81a20de409883cd13731bcc4dbc7e90e8526d60a7812c936704840938353020526c63f08728935f1bcc365c7e90d9526b64ad80869357021c4ad84029353063c09349a7896a012c20949a58352011400a49a38bf22686384899f8f721f4a4cec2451337023c4ccc203132f1b3438ac7e10e2926563b78490932717442fc4991837a07a24c7c2c9131b17542fc498b92d61f3a4c4c2c90baa034c4c3c5f9130b12443e589838fd21dba4c0c1bd03cd25fe0dd81e492fb009400c81d492f710044bcc70b0eb31e343ac495192a219324bbc6b70f1d25d63dc86d092e715542c482630b5925c638a896f8fc21d124b6c70712d71f443a34969929213e24b3c08d09f6259636887b90f1114be13d852e92c71a74286496183a2006c0ec495f811a256c1ff495d811a256e3aa89598fa21b3a4abc5530811255636789538fa21c1a377c7e10ddd1ce63f4873892a31e0c3f3c7e90fcd1c6635987188a5f15540d4804503ca14bc2d6494f89ea253637087d10f0d252e20289498f0e251e3e88754928b06a415049438b6614942d7494183560da4107493f8eae24f63dc86e2927709b40d38063041d) (ReplayFast.packedGroup 6 0x155c3d04c1b8cde188a60cca270be5305e0cb86a70a1930562fd8c13934207625c3c5710f211fa625787e894bf076428d85a68f47152433d859c8a9f1e8c2a747e9860e1a9c30747e192ca021a3eec405133e288a3edc2df14451f6601183fe8fa325d404747c78482074a3e1c14f0119118623089568f7f148c38e82028f5b19f42fd47ab80b615cc5b1458984c616240dd82208f4b05b4125808e8f4312cc204479f8966103a3c0c4b30abe103a3a0c251170d1c8e3a087228dfb1d0437e46db8e821b6a364c7410d911b163a086c48ddb1d0437647118e821c423bfc7810efd1dc63d687708f331eb43d547218f5a1c8236cc7c70db11c9e3e387268edb1f743b647658fba1d923cbc7dd0f7d1bae3ee86ea8ed71f6c3b547638fb61d8a3cac7db0fb11e363ed87c28e9f1f6c3d246e98fb61ba2392c7db0e491c3e3ed870e8a471d3c29146c38e9e1b0a3bac78d0ee910a63c684288ed31f443b446bd8fa21af23c9c7e114bd1ae63f486b88a471e8429147918f3e148a287c7990a1d1dce3cb850e8ee31e54287476d8f26143a3b5c7910a1d12463b984908ed31dc424844678eda119a3b3c76b08cd1d963b484668ec71d9c23344298ec610a23afc75f08511b0e3b2842880571b0c01546bd8d7a00aa5f1c15717c52566060895897a303145e84709806a1c224aec01912b9259e227896696c317845b04a1d888e28723aac49b0ea92e362608b8c966b0b1459a4c0b84d6302a5efc25917bd2e060c28b80960705fc581470185ca1c024d3c3f1134d087e1cb821e982328143154b5796ae13ea607c57b0b59303650285f4959714cc0f44a53981a16723dccacb0b4d0c6618c828a8eaf1e243dc875716ed1d7621485a714a61d72606c7bb0eb21012605c1a506b6083a538c2b914e20ada3cec79d0a45302650384f094c7298c0f54c078982301a5c9c5ad172616c2603c14d09e5301626a84f2980700a40eb4c0183660afc0eb4bff83660b340eb498d859a26325fec5d514112fee2b585a697f30d745fbc0b7024d2fd635285b096230be45884bf381821b9c37d80e7002e04b2091c0b702452fc612f8bef837607a25f6c78909ed2fae519808e97d313045f3c0e1091213ca4acc14f00da039c4ac808697cb04fc09e839901b12c6658c80e697c7112403684d5010e10942794be180b2023a5efc35103ea08125eec1d912f210125edc5650b4d2f662db8aa497af018c59b471f84da018c04b421d8e3e08725eac95b01112f4e03580888d7f1ee435f802a937326e40984bd1893213544a7c94f01cd2f3e2e78bcd837e14da5e5c0e7091e17e25e4c4d309f12f1e1ff8bc5883e169a5e1c0170115260617389808dc31b843e886cf17691b96074848301bd01de03b81408da31d243a587b90f1a1b44372808d003e2bc25e0c329024d2d161fa8b44977f03040734b45968a2c1239dc7e10e752ef60eb802908052eee036808c8f1f1e3c04346cb8d9600aa5dcc1d7176f00845dac08d083602125d9c02103ad1e3e21083fc8e131e243c787b90e9e1c2437381d7004a039a5d8c08d003e039a512c12d144a039a5d7c44f08052eb60bb850892bb009c00f895d08052eae1c089ae975305dc2824ba786f226ba5d2c3090d4a15443074ba387420502543c5650c45192e1e68a870c952e862aa827903c52e7e1cc8140973b1aa42844b9b872e0892091c35d02452e6622784f2972f150c5524b9587360bb415c472b8fa21caa5c9c69f0af526de15689b7078d2e4611e857f0b492e3e1cb838f03f52db617b8b6c971b11040b28b7e971715bc261805902c200cc22283ef17132b1c0474b878d0205b45c2c5a7084e023a4cac7e913292e0e1af82a09703010c05680ec96ff13dc23e84fa96fb101423fc47f07fd2dee2aa826f03d52de6346865496ef101400e83fa95132a242014b75890a0fea5b9c1e916e300140f14b6f8a66079a5b6c5df0c1d2dae13d85b096d319e4539479b8a461e6c3a949e793ce0f2a5b3c04f14d92d9613a857a958b11140198429158a022259ec0451679259e11c806f02da00cc4b349c78356271a5b1c7e10eba10a25b0c5850caa193c1d2c3a50c391dbe248876f09e92d7e26a8a548eeb1dd4248495189a6254427c4b5d80f22b7a328c6930ca12d6e269864c96b3163c5764b5792ca023a3c5c4870f1a1e2c27c4a55892213e43b7ca550edd0aa614082a896ab056452b84f893bb12444ee813096a708ec1e647eb882e13e2326c4910c9a1fac3b84b5180f62b7a5a7c93f01cd260e0a880c51305292e1568a4b0bf1260e073849113061b725a6c93f08012d2e0eb897908052d2633f85f8968f10045a2c415080528762b584bf14392aee55d8402951f0b4419d8a8e968729144b04b1781aa03aa539c4bf0ade2c5c27d47b784da29ca068c37901a204c2359c6b30f6e169a5a0c5a714420f1a59bc261166d2cfe4f383c6967b09ec0f54b3b80c6026a59cc5110b452cde03b809692e325c41014b3586ee06bc11981cf12da0f12599c96b01cd26c619d80a513612cc626084fa965f159c2d34b2d8baa2cae2fc85130be92c9e2a18b26965312fc2784b278b760b642fd47298486074a148c2810586175414887290be92c963158a9b0f092bfe57f80e4964701bc04646b18d621b840734b21802e00840ea4b1f8bae0ab258ec14501e9)) (q (ReplayFast.packedGroup 6 0xb840ae80e696a719f45a94d95893e316a6c9c70303a5364602c89aa980700746014d8f89aa1dd24c2c5d501a60b244c28b2a9b1b175c3264d8b805e2bc26c4c5d11b0f1dbc20b8a549b0b17cc24085fa8b0b16142aa85369b071d2455a8c66983330642d34d81898201643f084f29aff1afc2484d7d87360f8a693c2491a4d2ade55b85f89af705b465b4b8592ea285c5c24d7988821e0c3a884f1083a0ff26bbc1b1046e075a6bac141028605d40804d738d52116c2854b3b84da2cea6b8c36f02612ec65758a2d176135be1d88d1899c306fc6704b398a7e15a42d045a5967216926b6c53b0ba2261a6b5c0bf092135a622880330805359e0d3826b04113596336838116a9358e337834305c205744fe87ac9ac3018c0218096881f12d4025840e9abf149c2d8435383160d4c1f347ad85c21eb26aec2cf0baa26145964b0f89ea1e1c3c18a6b137e2c3a008c0110006102a04ec18d00ca027254ac1650d022a526adc49716913566336844902da2542586c01916191c263408709197d0e7e1cf8654943b19d450e4d1186ba34426abc48f01cd355625689d89aa70d6c13983ea9353019c26589a89aa3281c2f84d4f898201645ab4d4d86b606ac1504d4b8b0a0e524e5c0d5139535260c38ce69a8f13240c7850c947b133451e4d458bb6181a6a1c4810be5350603389a89a7f02cc258847a9a7b0fc420740c5888a016c0474071818a13640384d3b84d606945314d398352260269bc049162134d63528d2e9a6701240f34d31860a06546594a5b84d6296a679c44919e50e563278655072a1872697c307188134b60d3826b060a01245314d2b8e621b3a5b8c2ed16e2327264ac25f19292e8613581a703c527364e68005174134a61768a609747060c2718ba29a4f015c0454d25814a056c0714d2382ea33e2690c17d1965347e2e582a09a3b05c458b4d1b894213e2510ca21079d346634886549a2f199c2fa4d1584c63362689c1bb0a6d03ce079800301dd34460ba81269a1f019c10740e9814603a2686c49b0cfa263a63dc4b518f5342e0b4803b011934264f28b7e9a0f1324682c4e10a09340e13785b299c70964671438f871e0e6c30f46398c7618e4344861e86d70dac1504d01817210da1aac355051933fe30c865299fb05846564cfb85fe0a8267cc0ff027d33de263847a99eb19bc2d34cf3897e13ea678c7870d9e05a4677ccb7011d33b6264847a99d704841acc359020533a632f84f099cf0d8409345b38b6610bc2d54ce58cde16e42fd4ce3872227fa670c597075e32e266fc5c908f5337622386810b4d2e6e0df8b9a99af335c1104cdb837e33661d6822499af08941c881f899ab1a0c30c863499a709c403289e093f7151c4fd4bf584fa2fd2666c4471999334614383550531333e1d08654999b1c2c38689e50f7a13ec21185a699971c2c386875913ca1ef42d38423083e2dd65ba84f0951b326421a8a8c999315442d84cc782fe2d72662c4d702a613d2661c4df0a1130f62578c3c9983137c6524cbf82d613ea602c15318090d461a880e2997b010c0504cbb8cb2310258bc2f3162d269e4d384b507e214a42054a61837e2982505c669141532e61308224996f106c21284fa94d325e40ea435194d21b9a104c20f04120d440fd4cb5883610842024cb3896202cc07a4cb18e0e0742657c575128532b61a183ce92ff09844bf4cab895e1a642864bf786d62fda654c6850b61329e1f883f7081910de0d38067002910ce21984370a6d089e112822704b207e2652c4c7095e140a651c5e10ca9328613b8c9f8352298a64ec2ed1321326e0dd8a5a993314d429481e4992f01f41ce8140992b2fc40dd8b70992312640a98c90992715bc2db879294bf2ad450b8a5e992303140734c8f8c22149c3054c8d8a7e090c645c19d12c1084e10982150d71317662e8c5a991312fc3388b7e944b03145124593873e164c1124c879492073a642c0310f761ed4516895317660222641c51f12f911fe2a2847f18e9320602d808898ff0354077496989a625a263ec5590bb6183a63dc0b501e107fe0ce81fe98f32dfc63bc425178531d62a2840498e71a942a885df0c1131c62a28b4493530d844d44c6f899226a2636c08f0d9e251c5be420b8aea0d8c1054bb980621b543868bb898d7281c2fa4c698d9e254c633c1d70a2e073a631cc6303a931961cf822498c7147c2fb4c618cb2167262fc67114e5317662a86e694f729ec5954c5b8192039a62cc97709e9315e12081d894fb251c57c87870fa629f2242c48509f10aa62eb82a898ab25dc5218a7c93e30be40d289f098a719ec27c4c5185420a7c172828c964b2c945bf4c4f8b8a18ea536c55514d930f62a88c3c989b0dac31d46d38da6023a625c94909e131262ef860c988f12c40c48c45815e03d2325c66b06f6192a1a9c35306ca1872621c22900d6023218cc31907c5252e4a584f29883183c61fc46d0c1130f63518610955b2ab42cf4c3b92ea2ed261cc3af0ca930de3ea85fa986b15ac337875c92db25b41e34c3380da1ae2618c059010d1c76361871c8d77061435d4c2d985a0762617c30b03cd30b64fa870c98570c840fd4c29880a274c2d04c2783220bec584c69f1611309649e81d68e130b7412687089847016c2b68b8898430c2c3064bc39786023a60fc35b040930764aa81d68f43) (q (ReplayFast.packedGroup 6 0x11a434a8cc2823b038c4f6811c9d6f02e46764eb580b22f0a759c16716313ac649f8af09d5f1b8c5784ead80f62cea5d4c4c91751340e1b18d0294eb01f453a4eab8cd22f225d7c3f5175d020601780c90ea22be43ac86b90dc61c2c62d808103ad3aa624e8b4496a309945a84a3b9476316a753c07901313a9612485a69d4312fc7504ea38cea33ca750c65f09a61dba74fc363099a02e454c4c25984a316a74ec06114793a6e1d886549d33057c5984e9789ca165c1d986549d2b12fc3154e93848a03124e0c9c1079d38964f28aeb02d638940738417091213d2748c1691bcd3a3e22384c11c653a360b48db718aa1b9a4b5c0a512d53a2e25f878916fd3a2601b8c5a9d0f0b8416f881a8abb157413d81e29bdb067c16b8dec9cf3064c73c4ded808237b2716c5c51c5937fe0c98dfe9d0b297c3e94e838a8a2f72515c5c914553a060d48a2a9a37055c68d4d9f8bb6367a73fc68318f939f62e4829c9cf7064473cc04301e939de0de89cc9ceb1a942a886089ce716d46a64e719486361250cca1918a5347e05e8d1e9cdf156c64a4e6d84ee011453149cd8aaa2732735c3470405347e1af8d1e9cd302f40d48b829ccf00b46ee40c381860ab2732c5790c75398e2e789949aaf0b3c59647d79aae2caa065c49f01960b3c3eb8b2c9cc318340bc85df01b5397e34c8c8e9cbb11dc2044e5b8d1a31f272cc4631c71395e1cc83e49cab12cc2ab86109ca7177434586089ca327946294e4f800611ea62bc19b18ad393657d85f6969b16dc5a64a3994721eb23edc5430fb5392e0228de49c9309b40504e47849a0f3c52f87489c8b0d9c0934e438a32361256ccad916f939062578d449bdb12746f64e3f831a2a7a71ec5710f2525ae1e7896b01c5262e4c583c696672ccc1e74c4d8b96313271dc4bb08f538e60c984b10a1938de33f8e269c6b0c0c3084e338d022dfa718c0bb024938be33e89d09c5b1a643084e2b95b611fa3aac67d0ea938a62b785bd0f25389e5b1878516fd389624c8aeb13ca387a711c78713c62caa710c4b31a8b17146a24e1f82d613e424480e69c3b010463a4e1b85fa17246a64e19808638625edc67517b5386618484b70166385e0c880f493f302c44fc4e15824e04940ba81029c270d840c5811e9c2300fc63a4e0f8b6e3612706c27b014301140504e0b809203d2704c2a105120a72703c67d0a8e17e267ec67319f934662578cdf817a337a2c6c58d1a3138161a082009c0702cc0248014938327040424e01892a113427c4dff808632ca655c4c7195537f617d835d01ea11b415041eb860a09e40f54dfb84522b7a6f6c54515b22b82587c0c1161d378e24b8dec94af054c52b4dcb8a82372a6b6c6631ad91c260b587089997113466547dd89421f72368c02f0da11236241848c972f067c5cb478f888a1e3a3f0c1630fc12e162258b84976300bc5d84d5d893e35726a7c1631a9d33c62248cf094bf14fc52f4c55892e315253ec49714f9308e1248c228e83111c3a049b182ba26c2383c2430e0d321e0cd8c868233112408c4dc788c6371a6b2c4d71ac901c61c68070951b10ac5464c71807231c24acc02f12b1377e2238dfa9a070bb46814dbf8aba378a6d3c5531bbd35be1c08dbe819b03346d347c3805e1f0a57ac2d915e9138e2718d6e93f711344fd4d1583723452650c2f9194107fe12181fe980b12646024b3b808a2cea4e5c2ef139534ee17c8d3a9a470e4c6914cd38316334a698c0491a6134d62ae8d34841709cc10549a78096269a613c27d184d1c7e022871e9bf715ac25f8b629bf3068419c87be9bef17ec6e9c99f16ed1236244848d1ba537d622f8ade9be7175c1c482ac9be312dc5d24bcd8bbe2f3259cc2dd0466319a383c53f033a2ce438381d2983f06ac60f4def808a0782654c58b195137b633f83cd0e961d1c3a689e513c631542fc8417090e13d2681c39b0d1209ac1f14cff8aaa340a662c68519fd295e26b8cc50182295a358c4a502d2379c16786b10f0d2dc60de8b709bd714544fa428985120d5c1464de985f62e0a6f3c67119e5379605c80610029378e18586970b8a18426f0c3cb0e921d144ba8a9b1786105c3154ddf88ae329a6eec1bb04ae07926edc4a10b761f726ecc53d07fd36ee2a28dba972f16ec5cb4dd792aa0222664c6a31991352e3498d4a98a7125c6294dd584f216c26e9c4f912922b826e8c27b0b59373e19c8202969b150c2fb4aff95fe03942898b4c8973155c25c840892e325c41e74dcd8ab20c2c0f54c8785a20ce411f8c869b970b642dd87931b93126c3a987cd0802122c2fb4dc784f6161c6e2c6a30b61370e16185fb0b761dc26e0c103023d36fe3368159079936f613a809c9b771dc43b34db98a9a17da6a1c5bb0a860b646a18b2697a3281c27c47eb99221b9c4bb815309aa12643f58bd0839f08ac0cd81ce9b6f00bc0b4849918b5046624c8169019200bc07389590dce10944bb8c04822f045c21281189b6b0cf433b83ce8fc3130402c87e116fd36ce53e84029b07360c1e24db186ee08e44ef4daf86f619b44ef4dad84e227826d5c2351b5300fc0eb4da780e636960da86b89b4706cc16282ac949717545254da1933e17da6cfc68b0c1d36764bc8b44930f174433389868f1f25d457c878e9b371a2c2d849858cfe26123e1c06d0f85366633d85fa9b2f) (ReplayFast.packedGroup 6 0x114650438b8ba60e2c3f34fc585aa19f46c24fc388a22df2554c53f15513f063868a431a8538063c48e009e2f0e5c78b4fbf84e2083a617c559185d12a625485fa96cb1a8c5b24fbd8ace14f42914dbf896e36fa7ddc4c903122b9272cc69d098e39627a7c2f71e9d3ee617b8c7e97a3125c33f844909aa2f423b5c6a3095e181a2a7c76b0a9d2f465e88b2a9db70cf476d4fb78cda2f226b5c14509da35ac5404d09879e25c43a58419084634227dac49b10212d967aa8b650b613ece2dc8efc9a8f12b46a34c45830e31127d8c4bd0eb93ebe21785369f5b177c5384fab861212dc6474fa983222a027d3c5db0b223e962728cce9a37135468d4f67896206547b34fa385b20b5c4194b9785b22e5a7d0c4af0d4e0c240ca8c8f08e62b927cfc4c915c9157e2af84109f3b131c34c8ae49f37096c5184f99815e061407a47cf8cee1f3a787cf0f0dc53e5e2608a949f2b25947554f9389a613c27c8c49b16553e3e2bf8c289f1b05ac33f854105c23de27aec5671eb92b3e2b9823f067e2b3a7c5c6970af537262db8c931b913e26743888a9f0f09d42ba85ac9f0b19d45394f83888611fa3ebc2e10cfa1f5a7c0c4d509f13dfe1af869f07c53df61cc83a10bc5069617c81a506b609ac1028299063a0f82772c0bb1dc92b562a2849d15a93dee2e785369ef3110453e8b7c9cbb11b472e4f77831e26ca772c5cb1dc93dd61758c489ee719646474f718a8a31b2579c753128e1e4c3da8af29ed717242578f6a9edf19945e44f6d9b760ffa7b5c2fd1ed31a9c6474f678d423d962638ae49ec709bc2bd43b582a6282a15bc2b9056e0a1c1da4b5386de05145a94f618cb2250a7afc4410fb93d7629e89d516f9358e2db8d629eb714f41288c6c85330a6423c82969dc715147714a3f8cfa356c2238a3e9c1f19cc70740b585f602d414b4f5982da2d5a5f3c4990dc61e245f34f5789862b025f4c15f08822fa258dc2771635385e05a84b505f6385a7aac4630b513d4e34985aa99db02ec6764f5186d20a82722c0bb099206340328e449e9f17743054c6d888a31b225cc45509713d362618b629e97196474c4f49872e0e44146463b88d218ea7a3c50b1e8b11a428443a3844a08841d181f880e3053c0384f43848615b44fd4f4182c62dfa79fc4410982252a79ec70103f13cee1ae80bb0541353e2248d4e9e7319e449a4f3786d218ec23a82a09e6b0f345c287489dab12fc76a4f338daa1ef467a4f3180f205fc272813c9337056c4cd4379945a10a404784bd028a2b921aac29d06aa0a82061c37901853cbe51980889e5b098445c4f2b850e18e2794c8df057a2332793c30318793c9611581d29e470afc0ea4f2185420a7c174828c9e3f1a8c2854ee3888a1012615c369040e0a7c6158632856b05b412582df0569349e33f8ee282870ec40a14a0592ea349a191c15909f10ad62a68a048287195c15a8323028501de0bf80769e3b009456b4f1b80d637d21c7c38f07c53c660b389c09e2f0a2c159432386461872311c6230bf532b633b815d19593c5600f808c9e27056c4e04d0b8042342a788c68f1a5d3c3e57c83fc9e1b00dc01c881a9bdf2be4582405782c2015a0dcc2f3037237ba785c19319793c261278451007e02225dec975011129761338a5c940b113c4e0c03913821b3c046802300422d2a4e0c039128e254c5de4057867e015c4e04623940a188a783c45b04f606045ae4f05835a1ae2781c01f004e1e3a780c6bf0e660ab267ac56b19e90dae05b836a9dff00cc4ae80e69dfb19c42fd4efb81ce253465f4eed828a05740a88eed108d3be601a8ee103ad24f601a81d7127a2efa77bc277008a278260ec03500de08d460e8d0a944f289c2f84ef586ee0ab21d6c17d0759287e1348a1e9de700cc4ba8ef312ea2be45da802307f925b619c823f05a206c40e7837f12d93bce2108bc29de306c411981d69ddf09a403d8df49ddb018475388649dd71e2465b4ee984b208926d6c0631b592f1633d8bc49dcf1a246674be180ce0db40934b0785d20a821d6c3ad160d2eee0b08be08fb31f640444b8f82aa2eea598c16516610c765c7831c986700bc0608c3281bf029406f49b580da03044da4ee5899a11ea547c145151d3b8e25285f4977f054c5df4ee197621c2a76fcbb10fa932d64ba8af9196a2d1a76ec3390b8539ae02384590135165e26f8455095a3af20cdc05b033639aa1cfc597073d32d665a802301112f162218547094217c43e98af9142e2f145bb4edb8b7218aa74ec0b903163a725a8c45d16a13b660a28bc2954310841ff470989461a040b5803708860b74126854b0e123334211841d18062a824e9c9d307fd288651085a69daf112c4fa8bb89dab15ac3114abb889a125455d4ed380f63382594c4d316513b0e2228ec29da3116c6834d9d8a9a3672767c33913393b3627080da9d970dec4db412b82560f2a764c4df13da10bc1ca46cb89061b2a75ac1611d692f1e385870d0eb21ef45e34ec780d610f25a5c0391695332e24a8cca9d8b12541fd4ec382c601645444bfb888e19d45fd4e8f82ca3a3a760c49b1241268e2e88663134635da75fc4df1d79367601c849b1b3a075a0e8ca4903a13af626386870a053aee05c84c91a813ae612f8c6496a3065c5a84d738cc62e425cecb9d1ae5330e1148bb4973b11a45ce49ed9566)))) (q (q (ReplayFast.packedGroup 6 0x1bf6059800d08d60fc44f080ed01ea241c11480d5057600e4665902911b505be435882f016620340a287d302de2c5c006846b11b63bdc07a88f90616263c494416f8a1e1bf40a287d30f1221ac406882f01662c5c46d816f109a3a3c47c908b84ee013c182800b14c505be41780b3101a051408280611bca05bc4f081dd131e03d425b892896eb12543ac89e516e942262bb8fbe97bb1514168819f17b9364e0d8803913b6364a4c9c667132529be53784f0973f060c5cf5087847a160a842c4570aa6104201ec14f007a039a841c235035d42061858f9895b30fbc2228545007e2b6283fc495088a0fbc2a2803f0496252c2128f7081d3131c2e28ca1095e0aec074847a890b1d644f2848507f541f62eb837b036a277a83dc2d72055403616e853f0ace19dc1a184c3195a1f7c3a4851f201941e61a0819d149141de1f78f5c9c570d0c2618c10973b116c5ce49f389b2199c2e8849f05c2400c4f98b2a8bbb0fbc71543db8d4616a41ed85b0874b177480b83a516f141d61fa8541168d41ce069816d09aa2e9a838c4bf164929ee24b8a7aa0df19fc0b684490496150c8254e23892e388c754506d87ea26546bc506588924192835c3f500662b82834c44902da0944833c5a70f7627945169065996e2f0a831c0390362067c0e9506180f6088282fc53f033e30b282ec3f5007206c45498c70a0b7175c4ca458b88be162c53f49db8072276a53fc07914fd26862a1819f1e46268457a5059806a06c40b582331849415e2a1819f1a8626844b05055927e414e01b8ae0a0a316f4592450788e6141a827c30b01e9398e2688e630c0d3c6612582dd093a3c626bdc1b116711e9622287a5092a35ea6d2c0d31b4929ee4bb8a4314f5413670b893f18b5412e62a8bb8a0930fbc0ce85730e161c143ac871508fe106c101504797f612fc5604fc58b763f1231bc4970cfe16ec16a8a23140e2cc223cc47708f20052319c63308e618da762c1a91a3d37261fa853d1d891d6e24b87850f9a1d6a62bc3ef1b912b360cd8acd18ad29266468243149141160d08792a087110c5bb5011888a2dda567c05d159d402601c87050ea640222c7c58f20212ede5db8c66a083067c7914b87833a2e1a81fc27d032237d46d6843b172540f602a89e09a1f0db413781a70aea343a81dc2e31aed1f3e0d087cea073069c52c503788ae276281ac1a71bb940ce22a855713b140c611e857f0b3d40be0dd8aeea05b161c6ea502b82b6037a501c19f014a056c5014a878cba2a1a7e7c5871f9d40a60d981d6a04f09cc5804319837e099c1cb821f05663dfc18c439187220d3c1f3502585963be2811c30719294086063802f059e039a0d7c2cd035e319a72bc2ef1cad31a600680010819021663480849e2b00bc78a80e0a03f01340dd8a5aa03b156c0268d38a0370b8c5df5019860a012407549db83621ae2330c66113b53c8e0d98f229a23018405b8d10a02f1a3432750158b222de2809c043032236b2808c45f143e09a40318f8b8b5a3e2c2d84a138016284a807c1451c2536662528d98a01b2ad44b05009a0120752805c063183d344e2aa8d12a01300a400d8400a00f2c341fe50058316018404b500382a20e040984ad1808606145684b95837a2e52792c19d1e494006334857f0b493ffe2c3845f08792fd62a8858717e9087610e85a494f300e40d98a931bb1104653c84109dfb16dc77e4ffd89be352a7fdc23113ad390e127853f03b21c3452184530cf6390c6164b6b8aaa2daa67bc5cb19ed306e2b285b718353fe6175860897971c2c3868aeb14862f2a7fbc4af1fdd3fd62e486a51f5538d62e48551096e38d2639c5c918e53fce2e48a2b08de184271ec5b71c793fc670788129fdf17242a88f749fdb17247ba4f278b923c9a574c83515d220da7f5c49d0dc61f4c073848f1f2130f62e483011879304e33985b70a86304c6c24fe98b92154425b8f749fcf172c25b83030d2e323a7f2c3010ab218227f1c5db1259267e4cf898e9fc30ea40fc4fdf905e05ac47c4fdd82da05a44134fdb901a05a44174fd9905e057c4264fd7889e1f7261fc5db0d1630fc6cf4bf588be2fd21edc2730af632ac1ed8ca09fab176c6a54fd388b6154c2568fcd0b521184114856307da2e5a7e8c2290cb23f327e7c45b0d5237562aa8dd49f9b154c22b85b092a30dec4a84c0d981a18927e5c6070bb6223a7e4c163108d3f1e32c8d84852319c41484fbd89a613d27ddc5c50d363eaa3e7c5650f9d3e7e0c78f9e9f3b176c7d24f8d89be1a1c2844da189362df42ea8da08f5b16ec3d64f838fa6285c5ed4ee9872e3ba270fc4991c3d2c3e0a98b0e9ebb110c7ae4f6f87de3e32712c4991c4930760d88c1c9b97067c6e546d182ce1b42771c3ef1dc53cde1f78f829a37113c68d4ef38b963cda02bc24500ad2ebe24a8bae9d931a547644dfd888a3bca0cdc241033502ee05d8dfc8fc311243f04c238896308a4d8c2d313613b6e1f78fbc9dab19cc76d4e91894a3a42754c4971edd030e16380c29c9319d476a42b589420ad2693c2e11a4d385e01b8ea8875b13841d64d57893e355a6e3c5511b8d2a360228a8c9b7b12c47dd4b1b88c636f2027c04f163501460288e169c5b12bc7ce4077873a01da50fc45f143d384e0318e489b3f15446cf4ca1895e38b2032c0651c2531362668c4c8fcf) (ReplayFast.packedGroup 6 0x19ec331866f10d221cc4388d311032035c24f908d208a17dc2e785d5172a217a822c7d315f24112846c2bb05b63b1442e4d0390ce21bc24d886b0a763cdc02787f707ea35a457c87d3006639a42f885d10baa425c83b887310be21c41248d0310b139a643585b50b7616dc42e887105f239a279bc863211a3cda84bc867093621ac2db866f0a760fbc22190430ea62be44a38c930fa61ed40cc85fb0be233d415d85cf0ba21754114887310be298c0de80491032035c17082b90736218a60dd023183621cc33a84bf088e21ac2b285db1aa221941f7886716ea1eec7889096a04721ac29c853d0a7621944378d5187ee01342598d3c983719d425f844710d615946a885590ab621bc43285b707de1284821875315f2251c54d87d30f6a306c2f886430b39354633a84bf088e21ac2b28d5120461eec4f2886709a613c42498499092a2064432804907ee34f2811c59d0afe216c811909790c6424c79b4d518cea12fc223886b10de16dc433849709a617446a884f09e6f03a43fb4c4b888e125401c8c4b1e6d42062ac87e8872b137c1ca501790e2196433a865d10d221cc26f859110c12de6438886b0ace2fec2d085a710d215f432c865d10e6137c430c5db072903a6225908110de425c4358567076e03a484c88570a7e00c4128886110e219dc76b85a7058a1eec42f8759145a02345e1802300de10841ff885b10ca16541fb85571799218643583b701d2426442b853f006209442b3908110de425c43088690d023b5c83485a7058a0b4424987bb10be21743ac8a2d0b8e02345e18f75004610842ab83ff10c92186840886f212e21ac2b383b701d2426442b853f04a212c434c8e2d031220e475a86d512ea1ef43a485a10b4e15f4335887309be176c80b8b790c320dbc430832d078a0aec168860b0b8e217284bc44b076e03a484c8857006209440a2816102da20e443480ad0962425c438869909962b9284bc86b0ace14fc33b85a70f761d64757885d060603d402588651e6e219a757c53f033e425a074c819210221bc225886b0ace059c128886701d2215c29f82dd1dae3c64340886510d21e7e1fb84b3206503a643380c9210221bc0b3802f04a203a4003801307e22854432885f093a37f41638eae81d34204437855901d221941fb804d0f3d03a6433908110de059c017825110d641dc24e8dfd0d0219dc371886901d221c284cc86304a221ac024908110de156443380b3096e299406d8a1516da004c32c841310ca00cc83b509785a219dc6165095889600c4802886910d6159c12785431dae2ee4331866f0d6e21cc43890458b2e219c70b8864a00b05a462ec67b094a21ac29d8c5c9df70fdc435854308ae154c4ec84ad096a21a440c844902d2307442d886720de36dc43186e714ba196453d46bb808a1aec6d388648d77013c4318555008a069c6ee885b04f607940de885f06ee06b45bd82bb08be161c7c388710b6219646e8856310d61aec4348dc7032621bc40c8541094e031c52588668d770aec0a2804f10c601144358441097e28dc40c86bb05fe20e442e833b0b7a2c944334a37818e00dc2518efa809f011413b804f10da15542c3845f172616c40d38dad07bb0f74736404f946e117422c8869009e21925f3c569208928de51b908f10c928de0228277148e20e443585670fce217429e83ef009e21a45a88197146e216c70980550016216473681a1068a08c418387bf0b7621ba027c867008a09dc52388390982110c43583ef0ace1f9c42e8dc90ea62be40278b63028a015477b4a4780c2291a027c4c116c601540278be71031025e43583ef008a10fc218845d08be21a44368dc90a7a159c3a98af9128e1ed484987e704ee2174802883909822d8c02a804f012e20640a28be7806e02945f35093808a218c84686810ab2169c11d82472123216c81a8858a11b218c435886f0a7619f48468867211e219422183ef0eaa126c11d82472086216c42c807b0e3e2cec0a2845d14fa21a2847c04508b20fdc1f8855b0819423633e886b0a760aec16f82d505920b8442b885d10be206402481a914c62604114855b10ca159c22183ef0b4e1eec3ac90430936219a840c86b0ace19f429d82510896169c3dd90811032423416f82d50592215c42e885f009206a44c0855b10ca0fbc0198f5d10cd4236435853b0cfa094422585670b4e1eec3da89e3210220645168eb51072219c3aa8fc51c1e219442e8871096a0fc4772508185c2059c5d8849f10cd317662e8866a08321646968856a05321ac18382fd05e2215c42e885f0a7e4102564c049016603b45648cb29e5712dc8404ceb897e21c25c1c7d30f12159c0a284470252056426a814d09e212f420e84bf1706209c42288ff016601846758126970716646d685790dfa205c429883d1c322144795800b170620ec1828e6c970702cc121819d131a350c4e88843108216d41778b829e57386442880b31b5a20f477b89e1107608a40ce898d1a86274442188410b6a0bbc1af8f2b05351bf605c8061136505be2238789101a05bc0ac84d5029a23e4278884d1d3a12fc495416f905e02cc40681450fa621ac03c816f110e1bf481482bb01d603d406a84b711b6263449450298166111c3e98789199601844268e8f098223e42788e19090e17e44944ccb93c2005404c8229033211644b08ccb120d)) (q (ReplayFast.packedGroup 6 0x218c024886b07de110c6ff8f2b10ce21a441c86c19b9225247474569983620e44358d2d10b215a402787f7165e016c580885b00de1b0443283ef158a130485188688d831b0484ac4b52129306e1828049015a061c07a84b70d812c0618290ab19291ac6358886d18362c04855c5590d81306e18386c09603013c3fb86b110da408c60d88692156219485389470f6a1b3c4358567089600bc64a885b047a01bc04680890b4e05140ad805b0cb220e442c826b160142ae3cf86c0a14f385c4334c1b809e1fdc358886d089600bc4358bf102d20c1c2ac8c1b192a21c442d869b047a01bc5da86d50f7a400443985db1a5d1ac613c855516e2217c7e78869009e1fdc35890a720591ac6063802f0d3e1a9443886b110dd429e435845710ca3f3c43489a9009e1fdc22482790aaa2dc442f80c702d200bc8538b1110ba0b0407386e315f242a68358866a14f09e42aa845710ca013c3fb8b71005e0014000800310d6219c1fa849d07de11141fe8af90dc6429c0a2816902b621a441c84c91365429e433885f18b6408415d82c110de28ac42e4b7b90ce428c40c80c9005e03a40b3886d16f60134432849d1bfa1b8c57882c705c20b4c42f886f1fee21725bdc0e910da059c43380c9005e21ac6d3886507ea111424e90531bfa251c37186cf15e2031415d8859034e2dea851c86710d612c4852886507de428c0198857009234c45648863213205140c4886d1072155402c9091171631b443885411b7e21ba848c239048a4242851d0a510ca111443583ef0962219c0188545214611fc125824f0ea62be4431886d0fa63e840ca8f6708b621bc4388ab31926126c2db8873039217446dc50a588aa269a851c0b3214a428c42e82d105b2218c7d0886ea147111484e81450166429415d8cb30002001c433803110d60fbc23f87590e16251c3678753096233dc438856f214602245b18021097a130c0e98839033a049c1b38858a147016c02c90a310b142964338031088a21ac1f7847f0eb21c2c4a386cf213a051456c81d7033a067c010885910ba022402a8059214720e4850c3670992049a84ec03110d6427443383ef17721adc23f509d8576427424988670936127443788191f42218c07482c505a221b484fc85f1fde217284ec3f90062070c03f886b10ce41ac1fa89470eb22a24367870b00aa023401081d3033206740cf885910ba016405e883906ce1324150812708f206240295041a0822194222886b07de1514074886d049600c40b69097103226a47718dfd17ba251c3c4885d0d9e419484dc6591c69425e0b6824b05ba128c4e0504181d221b42a89037896640c61fb90369a0700c443583f720624104437855720662764434843f08ae21b4127853f212a20640b4886709322874438869b0b8a340c647509587ee155c0258d3ca11b01643ae50418bca410422b845510da2fc44345041816e269c40c5031896612d443780b710310a5e435829710de410405b881907de40c2820c03110d6219c05b88191dc240c643290058096369a770c44508fd0a5e018886b0d4a154443385871f9a16c4432843f07de11fa058c85b046a06c4018886b18ce074c15d81990a3614840ce819f10b22174058886f18e602f451540b186b621ac42d81b1046a00c463382bb00de420c171885f103202c414b828703f6271c102820710720154000857510e2130c6d38ac510c939a6018886b04ce09cc42d8859036206743e34d0385763b8481449a9892a219a05bc03505c621ac2a18e6910c640140b4815b10d220e46818865094e0fbc771875315f21d64371870b016e25f44b08c9301ca090443880a313522162637c45b0d5232ba05bc86b033a067c42c885d00ce0d8405b8c6ea00b00d4171886b212a21b477d8865094e3b8c57c86e318b6219a734c03505c621ac2a180e90496059c4368bb91df61adc43284a71dc5340e25682e310d6150c77d845507ee21b4008856708964254074824f028a056c4318ab3107221cc33185a7190a01542648f7698bb21ac29d85e5094a219c360885705c600d473488631a0621941fa844d20a6317457c815f0fa620e46cc8e9d0b6e21c2734c16b088e3172681c5e50d82215c01a82e310ce129433d886b0a76340c6cc8b271aae16d42db885d10be21c405e82e51d3a353441c885902be2f2c6464d03808e00d443587d30faa2ad45758c8d18b621640a28dac97e3111c4378bf1103200bc80282e30d82215a5f8c0e910c6111c435856710de19ec29d8b2f0b4e1eec3da875913ca28b44f188670d82125c42b906b20ca350c432814510ba2e5602584b513f12cbe0748863049e092482046c19e6e013c3fb886b10de14ec4338e69172a340c432804d0ab60fc484690451032127c2f887d515d61b0415d8db710d212b420946c190d621bc29d8f371cd242345ca88671a0621948228819093e17c43e98a170faa013c3fb802f01920fc42ad804d17e2216c11e806f20621b041f9840d087e2cba818cf37172a340c432804d0ab62fc442d886b10de14ec734908d10ce411440c849f0be21f4c50b80d7009e1fdc0d681b514b6079c42f8859035215a453890310bc221ca822c3f10ab60134822508d972a340c43283f10ab601344338f3710de173c2e885d510e6217c0de82ed07360ae406b9045896a104a5cac86f1e6e39a4433886b0a76) (q (ReplayFast.packedGroup 6 0x36c23481bf072e26cc112805517a5075e02787f7016e20642b48869012e21b42aa8049056e219443381d7028a05b40b18863107209e41828c9d015a036c0754867816e2064024809710da155402787f72122218c1828d2d01d22164117885a83af075c437809710da02dc40c8555056e219443583ef0ad221a44d4804f0fee150480889470d9e2be43c4803320ca031433f88591a5a218a2afc04f0fee02dc40c856910d205b404b886d0aa2410442b80492122075c43282b7896a40c20ebc04f0fee025c4368551016e2064024830b01d2216c037856910d2112443589a9006602343678947215103a61318bee809f02dc40c856910d2025c436886b08be010c027886301d221bc2a8800f1702163c35d88570eb2216c4328545096e1c2c0d882330072075c83182c5213d03a60278863016e20642b480e910d1013e05b88190086025c436845f0ad221a4435804f2026064481f827d10ae21647778cbd0a72154c5238573033a216c02a8865107206c411583ef088200e42608ac303a502de04b886d0abe21a415b886508ae154c35d886f10ce215c05b8b010fed03a633f80e890cf025c436855f10d20adc43286b1809a369a2afc09710da21ac43380c913d621bc24f893f10ae1ac42aa855f10c61fdc170802f16f62bc484886e3009a2be483a8864927f219c4f5886f093e025c436886b006a0b8c05b87f7165e2c040a2886518b624fc63849eb90ce025c436845b0b0e21ac2a886a3095e0f6c35d85b110c6219411489eb0fee11145bd88570a8a3c6215bc4411352037404b886d10d6219c06b83f520a62be43718ac50fee36dc15d8b3d10de0adc42b82dd05960b5c431885f18e6217215bc09710da154415d86b110c60b4c163885d10be06a42e481bd0bbe394c0f18263056d2cf656287f7006e21ac05b8f6f10ae1ac44314ac590d611044d483f520a62be43718037012e21b422f8b3d10de3dbc43186b110ae0b8c62d81451dde2b1442d4b3d812e21b45fa855110c605ac62d82bb05a60b7442e885703522cf25c0c09710da117c2a886bb10ca11044d4886b07de2ddc2a28857001e206443383f520a527ae04b886d08be154435d88650b0e21ac2b486a30abe3d5440c85b110ae3c3413a82dd0a8a21642bd819d159e38fc41c46bb87ee12cc4ec40e9812e21b422f80e910d21aec43283f70aa6355235dc0e910d215a440c82e110d6150401b86bb028a219c3edce1715f23faa35dc0e910d2025c597886c8abf025c436845f0b0e15545b58dd10d3a15ec35d8e1281d3025c436845f10d603a442b804504f6219c847849710ca0fbc2a0844116ee2be43c487d3171a263c41c885f00c206f40508a6d028a0aec53e40e985be21ac2a1809710da219c580886507de00e42208f790fba05140b285bb0b6e20e442e887100c213345fb409790d6159c04b88190ad2157c4348857088e14fc4f58863049a1a042d380e90f6a21bc433895313c6125c16f8ad30fb527ae04b88190ad221a44f587f717e203a47dd901693d7219c43580971032157c42b853f0ad221a422385672026386442c886f048619ec24b85a70f761ed43ac89e318e2350c432805110b903a604b88190abe215c43580e910c6386443387f70062340c127907710c903a643580971032157c42b853f0ad221a42238567049a169c3dd89e5012e206407487f7008615a443484b710ce3a3c41c8f991702132e17b80da812f21ac26588570d62218c79b80e90fee219c8478865006e025c83b82472132216204bc4cb10ae1ac443180e90fee21ac2b3908f10ca110c81188671c2e251c3da909310d2025c79b86590cee19ac4388cc110e5132e85390a3049a218c12787f7099621a462e886f006a08a411b885b00f6090c42c80631cd621944d4886b0a7e0fbc82187590e1640a457c8789088e1654671810313c2000c03288391d3219644f59016a14f219c8518229049e1fdc11b885b00f6090c42c80631cd621941268863099621a44d4886b0a7e0fbc82187590e162be43c486e3088e00d40a2818b18b620e416b8e99214e2172851d0ad10ca0fdc851886301d21fdc22c8047194e0fc42ab840b10de12b462e8868a15b110c435853f006a219c70b83f5093a41dc57c87591bda1b8c385885d214e218c33e82dd0e1219dc4378c5b10d221c4855c1451c59429e05e86590b32132c434867b0cea21bc43890290b920d7c6478d4d08d215e462750a3899621a435888571a061fdc62e8459008e21bc2ab8ca689971ac442b886b0a7e00d426587f708ba065c5a8885b046e219c4f688730afe2de4432909d808e0fdc1f884ad08152de62b383ef0886127461444cb8d62215c435853f089602dc681824f10de219425786a7214e42744a3814502b61ed4572883909962de284cc23b049a215c42d8efd808a156481a4c1b9dfa21c2597c86708c615a440c886b0b0e3bbc42d8b0110ca2b1442b8a598aaa37447098a5916d52c060238da6958b00d4064849d0a8a2d1482e875900d61c2c56f8d7b04fa218a2b4c86b0962219c05990a5214621943fb83ef008637fc0c989c31592036c42b82e905ee00e442e886f1b9615bc2b388711cb221b2007c27b00920c2c6e68a6d001e06f406d84b714c9157e024856921323cdc3fb855f158a21922afc45907ee12d42af4ac58ad242643fb8f370616) (ReplayFast.packedGroup 6 0x16e449545f58a8e244c24d8b4481071d64489849b07ea020c2fa891d0d5e221c01c854d168d1abe22f858714b11aae11981b11b3917d624d83f513ee013c03c8b7b1bea23e413d8b490707153444340839dde244c24d83f50fa61f2c55a88b5010624744fb804f00f22dec6fa88f904f61aba0dbc91309361aac0db85f5124e161c22f83830faa2d8477788b496c32bac1fa81451d1220bc0c9817916c224725bdc45f04fa331a2fac1b70d56244c24d83f5124e161c22f83830fa61f543e58083123a17d447c827d198e2d8602789f7819e363a2fac49b0b0e117c1c187d515d61f4c55a8b7b109a17d4357c8870bef00e42a68ef08beb018422f827b1c1a28a40a2882f006e3652041c5f5007200dc443882f0aaa09ec72c80828beb2be424d83f5168e14e42a68887008a09ec2fb8775151a17d4268806b1ffd17de05f80c913ee20ba2fac45f0b0e1afc4ed81ad110e01145b5827b1ba240e40f243838bea36e432c8b6b110d06de355891309360fd42fb85390a9a221c4068927088a00cc1c188f9036e01bc11c8b61123a1abc46d8c0f81a60ddc0da8f0096c319fc0b685f50f1e1f4a357c58708b61abc137889f00b602243678a6b13c6345c2fa892d0cb2137c5b08bdf098e3e34258814518b620ba357c1bd16e616c41798659105e17d40b38ede836f0fd424d8887124e00cc1c188f90eda1e9c3b9877f0a1e1abc45a85810376098c5b98c0f05460bcc0db882f0192059c5788acb0dba349c68b89951866136a607c26303760fd424d8033070623e42c385e511b6034c4a8891d08b616c42d686590d221a742fa85e30af61f5468981a715d632645788c0d809220ba4a8c0d30066111424d867f02da41b44a884d5125a013c5f8c3b316b10e0e2c38fcf04f2247443488db070622d48178c95009e0c1408c882e8707034c03781b50d7e3c046bf87d306de0e241c184d10bea24b44768671198a24aa5f7c06f047202325efc6911d7a2f4e2d48f630b6117de489849b07ea17dc3e98af903bd2f1606a83ac83bf077c5a346ab9226126c1fa85470bee1f4c57c8d69101a244c24d85470bee1f4c57c86ab178a20bc021908b110e2d1601c8b44978b126c2a385f70fa62be470b46ab9226126c2a385f70fa62be43558e17105d1aae4898bd30936151c2fb87d315f21f545a289130b32126c2f283f5003200e43ba888709a22f1448e84b103262b24282850b0252131c355863d09b61db43be4bc589aa013c5e2817900f237ea5e9c49b0a8e17dc3e98a1715f21f541fa843f08ba0fec726802d003200e401b8775110e20bc84588f90cfa107c3b6891d147e16743d384d3177b08ec2c14bb384fa37d421c8b9c9737331c0274b8188b2269a526c043016611746ff89c3198e29325bdc441094219fc6358b309453010c0c28a28946f11040b58679097e28da59ec179009d2cde647847308ba305a597c3f107ee11643d0463b8b8a397a2b4c5c90d3615a41af863a95971f5457587d300663c0c0734ac588b63322561c307139a14cc69a4a9d8ab230842998c2e93d7137c80a49a9888a00cc65a493f85761eec07a8a2d1db121ce1a082e10ce63032438cb37009d21be16682c9059e0b0c44388f9105e23242aa82791a6d21b60df826919b121ae13c88698aaa2dc20efc0331019077662081dd03be005423c846f0c0d219e2e48ff890cb177c1788c4090c7176c788485f860e09dc5658d2e90bb152c12189d690b705ec0274859806e128c0734857808a40d241cc06f005e08f4229808c90332d6402747f788a6093c0b484a305ae27022f9ce49153a2fea2e3c1b3089e05a425190248ad31a6c2e38c8e8abf1654132807b1735118e0df8ee8852f17cc3e98ab5049e00c45d980de83af129401a8bbe81bf112c2f98c190fa6109c5de40b782ba037a058c04f0376165457740ad836236aa04bc03d009d020e2318f0b00c6161c607404f90d6025c436804f0fee075c42b80b110c6340c0568865045208d41f78545052e216c3a9808310de157c15d81c9059a0b64649885f10ba21c41cb8f7e8107013c3fb809710da02c443181d710ae02b4114829715f21e243a9824110b202dc40c856910d2340c43289a910d60fbc22485510d4a37c42d985db0ac615d4675887316c621c4041865f196d157e02787f7012e21b4058886303ae215c0568229052e2be43e9886b1a0621942a280b7103215a443489a91836013c3fb809710da02c443181d710ae02b4114829715f21f4c11a885b0482216405b88190ad221a468188651352161c435869f0aea250c2d98431085a149c295839f1dd221cc42f86650ba62caa058c1d710ae013c3fb80b7103215a4434809710da157c43782b505be3bec43240ad815a013c3fb81d710ae00c405b88190ad221a4224809710da21ac681886507de26a42a28dfd1c2227043c4894705761b3c8328bc3018a196402c88591072061c81340ad809e1fdc0eb8857006202dc40c856910d2112404b886d0b0e21ac0a2816d02c6218c41c8d03015a21941f789a90a8a38444a387590d9e1c2c73480b1127e219c15d82fb12c2067c42e493f809e1fdc04b886d03ae215c05b88190ad221a40b688631a0621944d4844910d60fbc70887590e16151473480b10ea6058c41c80ad028a001400089b3097a1eac42c8bdf06c23702433c0eb01ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c6d6889f0ada1c8c44381bd14263bda391cd770486160c2d0464d8086404c177908b113e37fc4438f43123916161fa8e17168e20bc01680392116221a2a6c9130106173c24785d10baa094c3b687a7124e110c2a3849b11f219f42a68af9142e410c20f859d177a169a2a6c91311f2020c2e7848f090e17442ea8253124e24b446d85010a1e1b6c221854709361b8c3e98585123a15344958ce5119216e441780370bd303946cb80aa8b730ba46ff45858f1223e433e807f18a605ac7ef804302dd153622e84c70d0e3e3471c814514a914062c884430a8e126c1fa85f5101a2be44a380330dc61e2436787b5075e33d449584ff11f22bc45dd8741105e213448e86871b7913fe2c8839b0d1219547d284df009e2f8c48e43af84520944127823d049223e444388b5113e40bc6948d2d01ad094e4898253110e0ebc114854d0072126c1fa8b471b3a251c01081b10d9e22d4134825d101a227c2228c80875f153401c858709360fd45a3892d11b62be44a387590f121b3c38584ff101a02b445a81bf075e2d64112804f08722f8c2c6891c89ff126c1fa854d00722d1c3a8858708be136c45a86ab13b623e40398b9a89b706fc1d78a508503126c6d942539226126c2aa83f5125a236c0de8585018623e4129822904c609ec13788b5101a227c0378033088a016c0448eb30d9a1b3c4178715128e012417983fd03ce107c0cc81a904060ce446442538aaa030c21581bd0b0e16c46548b73151a1964348892b05e6203448e84bf105e3f7c2228b7f036f253474440c384f22dc2041c91309360fd404187350faa136c493825311f206dc02780cf0186221c140891d088219fc0ac8b5e8503244c06789270eda1e9c24d83f5050224b433384d907021ddc32686fb0b0201cc098814502aa1abc406428188b615542c384df0d222f7c5b585b109622034137882f088a256402d889e8187126c2a686ab169217e44c988b5123a19cc496845b1256137c75e858d0962236c41781b3018506de489825311f2020c3ea84db124e126c140891d08b606dc443854d0d5617e44c988b50cb224b453a85311d2d06de48980830faa094c47c8281123a138426d892708b6161c0db85b509360fd42aa8f07101a00cc22285b9028a05f40bb882f109a032474480590dc62c6457c878f045209141fe806b0b62227c1f6843d0a0213fc0d38e4f193116e648980830faa136c493855504a623e4140891d0b0e1dc43e0874b0e6a06dc5b0892d0cce16e4114826304de22d444f837f078e0d0476e45b98aaa161c5b0892d0cce3c1c40684e108b6126c2d885ad0d3a24ac2bd85b9034e232405e85e9087a01f445a837f047233f41e3884d0652132454c45e980660fd429a8c9916e60124173882f11b603240b38e8906f61b8c15680210f1d0a0648984db124e161c0db85b50bca0fe42748d5b0a7215344438281101a117c03c8b6b008a09ec6e88df501362cec2bd863102f2002600680091c750a0633f8441124e126c1fa803302da0a041fe8af9128e1e243678bc917de24b452c88b4850305b4019867f0882249c2c3876d0f4e126c20e842112ce2d5c45a8581045206ec03e8d1512a2236a129c91301061f5426d89270b0e06dc24d83f50ee6247422085e9009e2dec1298281101a15343718033110e25d457c83fd04f210848178b45116917a6220849b07ea033c26a844f0efe203457c845f0bd217e42018659007240b444345e984fa117c2c3849b07ea14e42a685e91726221c8078d868503244c04187d509b6249c3b9891d0882161c1fa8b7b101a00cc6db882f04a61534443827910d234b4182902f11b6227c4e688b500b606b40378b450d9e034c35e42539226020c3ea84db124e2dec40680330ee6247422083b70b0e1dc43e0850f0e461cd40db849b07ea17e432c86650ce224b449585c309ca0e847d28cc50bc2077c47688db0ea2251c14080d3132a1b3c15584ed004206d40d989ab176a016c129477f819e1354248477389360fd47e78887007215345a3875115f21b8c3b98b9d09a213844ca80cf009d1dce0a2819514a9136e48987730efe126c1fa85471c0e17e447c86630cde19ec495891d1ece20bc0648e170ea22be44ca86e309b63a2401e8147101a3a74426444f82ae113a5b0c45b09be1a447a28bde94ab3a24417458d8bc20ebc2c6444f889e00cc24d83f5019e13544ca8a550ea217a45d74083836e244c24d8aeb0eb227945168083028a2d84744882f028a126c1fa81df101a17a4222803307fa10742108b7f010e247403689f782fa013a041ca2d13ca1d6457581b71226126c1fa80830bea249c0ef876d101a14e42a685e90f4e1114019888707fa10845a2858113ee013c067803d1a3620bc48e84b1159127de516880d168a22d40dd82630b0e2fc44968b5900fa1624817836f074e23e46ac81f9123a069c4fb8c0d1bb92d160378087011208bc11c889f11f23f3c5a24bf1901a139452c88b500de021c044822f0472227c47c8b9d168b34b47ed891c94b3098c0dd8bf093ef2bac064877515e213445ce88f88beb151c0ef40838eb2244c24d83f50106249c2a385f5110e011452c891d089a27dc20183fb009e00dc03c882f0e3e422c47c841f113e091c51f4a59922617d444380450a8e06dc2da849b2086385c1f6882f196634fc17f84c71192) (ReplayFast.packedGroup 6 0x2dcc47c822904c2095c406889f1bfa016c1a0820302ce0664699882e875b02fc06480cf01a620bc02783ad11b507ce48983f5003e24a422185950a9a2474371854711f207cc3f28ca1125615ac2fa892d095e190c24884d1090e1364323804f00fa170430685b50b92170c31245c19226007c49485950a9a2474371854711f21f943a48733194224ac2b587710f82177c299853111b610f46d1845d110e20345b9825104ae227c1a08625078e0af42e044918bea24b4650892b095e04bc24885cf0c19190e32186450921151e2578c9516a23e843538f6b110e20344178f0d1f3e2324064907b109907ce650892b0ad617d449684af03e604bc30685cf0bbe124406988da825f1f9437b84af0a1e1bb42da85c90eee2324261833d109a189430a88ed01fa122402780cf070204bc2a3815510191226270807d02ee19220f9c7e5194224ac2b585f5125a12bc2688489090e1364027807d03e618342da85c90eee2324261833d109a18940bb861511da19261d38cf883e71fb4399856b0b2a084428787110bbe14cc29888db087a0dec22e8da30c922034443861504a22dcc0f985a304ae1ecc44f871500b638123bbc5b50b9218ac2e1c33d1191153610889130eda1e9c3b887c112520fd424a85c311f2153426884d509a6013c49685830bb60ecc62086570d06184c495856b097e1ddc3f28e490c4e0cf42e0477788862be450b87230b46221c11481bb16e515362e188f9092a110c1fa85850f122be4391888703762dcc11482610a9a20322c2c49509f216140b6880c8b87125422183f5192a17f4443892d00721c8c2698af90f1213e42788145083a12fc21184c110ba24ac4268e9f113d050e493844312520fd445a814311f217f4496857f0ee6170c353869b123a24ac24a84d30ad612fc278878915f2285c39185a3110e08f4118880d113e1dd60d38e6c8b8717f449687730afe0fd462088650b9e236c06983890b86247424a8b5a8b8717f4496877307ea3e84257808319423e7c417880d1256213424e803700de08f42b5815b0b862ed23b9c65d0cd224ac650891c8bfb176c3478c408287249c49481430cb219ac2b6cfe31881050e45a89270476110c4948143123a3284495856b0ada17d4496857f06fe168c3dd8a17145a1d242f383cb101a0cf41a1834111922134722889e8beb176c3468c408bcf00cc59145c388861b3c36a89470f7a1c8c2d188870afe396c496456d895e05142a3880d02ce05840aa882f109a013c0598d211b7a13242708fb9000e01244e28d3f0a0a07042fe8fae8a8f05146ff845d105e05440ae8219809e341c4264143876e249c221892907ea12542a384d109121354269804f125a176c6208683125612fc4b3880d028615b45bf414380f2249c495856b0b22176c11d84430f121e0c4bb8a170e9a168c2f3821b04320ddc35c88db006e050c06a882e8a8f1254493823b088624a41fa85470a9a20342c2878912ee2be450b874d0bce171439188870b8617d41e547238072152c5a345f5808a17d444f864d84da2a2a2fac329067e0ce442688c9017225122f3c927125615dc5fd854b110e170c1e58329068224ec44f45c3808a0edc7ef81651e5621322c2c495076e13e42b6cb8d1fbe213425b80431f31153624a816d1bfa38022a3c4950ee21f2449483f506fe0ddc1be892d11b6176402785db0b2213946208683125612fc4b384f1101a1e1c03c8769017e050a280c16d17dd13fe0038eb6875f127441743a3895e18ea1c1c1bf0745094e1d389fe82df17147318ca4810712bc3538b36803f020c489816f124e21bc46d83af105e094c1c1801e875f0aec17182e1110e39dc47c401f89360fd4129888705be23e400f8b7b04fa16140c8804f1bea1d4477780cf00d6276c45a401f84a6221c16f88f910de236c2c3849b07ea20340ef803315f2251c3c486cf003e173c2e885e7125a13fc3498ffd1f4a247468d804e84a721bc46d82bb0aaa06f402480c303ce23e40d482d51191007e1fa849b03be251c3678af90fa61d4440680b310de236c15d82df05b223e4464801f113e09cc0d58d4d06b6347c2da892b0be2196c32c8d7d1259007e222803307ea016c12080c50112051400f806d00de265402788b509a2035464b416f92261dc43e080830576126c2a3844302de24b42e8866304a61eec3ea85f1075e221c17182df05b20b3441788f90b86236c67a864d049e20321d7c5b50ee21f0415d83af105e0b8416d88f91192170c05e87e719ea35344068249113d094e2e8854709360fd43ac85f51c2e2d1c41780191bfe1dd4269891c82df110c2a382bb09360fd412988870a02037402483af0f76285c3ac89e50bea35a482185851bfe107447c891d0cfa05bc27d45018b220aec41782cf05c20b6c46d88f9119217840de839b03521c0415c8d1f0c3a2ac406b43af857602cc02483af11f20b5433e88c90352298c1148cf50b4e24ac2b685cb1ea2227a1d7c0491a62422c696891d101a227c33d856d1d49094e2c884430a8e126c1fa82e305be0b3401c882f11f2236c5a385e115f2251c3c486cf0f6a193440683af09fe33d449540839226126c04185cf091e17442ea8253124e151c221892d11b61644280854d0b0a2be44a387590dc61ed4385864d105e00dc74481450e4601144438d77116a099426d47238eda)) (q (ReplayFast.packedGroup 6 0xe40a181b7101a073441780c9093a073c20e891d08b60f6c47c816708062bc220ec82f093a3f6c6db84039bfa1b8a0e7c55105ba0b2c47c88db0d4a21920e6c1b7101a00e41fa81cd123a12540e786590d4a1a5c47c892b02da33cc1d6cdfd0f11073e24a84b7007215445b68e3511b6232406981b3057e073c47c816d1bfa1e240f9892b0b8a181c2e785db1b5e24b20f9c16d0cf233ca0e7c4950aa20c247dd8df10bfa24ac2e7892d0cbe134c83641cd896e15442c386a308b63e8479385b10b5236f45b688f91192158c42688db00b2058406981b3137a321c037889f04ba22d20dbc45f036e124c24e8495105e24740598dff0326010c35182f70a163b344e141b797ea23e422f80390aa2161c1fa81b7123a1a8c2d88f5504ea15ec2e28ca11c5a3964652876b0576060441784d10b9e260c02741b797ea23e422f80390aa2161c1fa8441036e24b42ed868b187e16c42d482bb04d209d42bd88b5113e17140d88607096e20bc7ef80c91d121b8c36e86e7156a2be43978977039e0ff4464841d10ce13cc46d84871de906de2208bf511f200e433681b704d209d445a889f06fe25b446481cd179225dc3a683cd058a0b7446d8fe9105d07360a28fdf00861ec20dbc4d317ea23e4336844108be15442c385ad0b621a5c495857b097e018c278878712ee29ac3a681b7116a0dfc0e68145197a3f7a0e6c3cd07960b741a1882f145221320dbcbf511f215442c78eef0086051441782dd1d11050e2a88587122608a40a181cd03e620345fa845f11f216c411986590d461a5c34588b5123a24ac496858f1dde125425f84d30086051427a81b7105d07ce11485510b0e1664489876d0f4e0fd41258235048223e445a8581113e1a9443285b10b56236c22d8431085a15d4069891d19c63f54495849511da24b432f838509a636320a1c229007215442c383f502862034125824111f2227c35288650b6216ac46d845b085a15d4069891d1faa12545d7892d0ea2134c82d4143845200e42a8858707ea2fd422f88f90b6208cc32c86a30d2e1a2c45a891d125624b47778495088212fc26981450806252427a412f9226007c49483f5124e110c09785390a5614942ac8887028623e40f983ad123a12543918af90a1e08a41278243046e203444f88b500f6164c5778ee9125a013c46d85d70efd143e48983f5124e007c494812f0ab2221c2218539028623e40f983ad123a125439189470f6a2be43c485250a4e143c36d8bfb12563eec34d882f0a96203474e884d1fb213047558c05125a15367d2804e8a971c8c4a386cf15f21b8c01c84430fee3b0c0b480ab1e290eb62578fa11ed61a9c0418f9f105e2324406884d093a0b5c1d1c24f1e25050e4898559110e00e429c844307ea09340a183a3105e12dc1d682d11192172464786590a9624746ff863b101a24ac2b585a70f761d6451683ff1d6a0fb4676884c8a97093401c83f5092a1c8c57c89470f121b3c3da8b8d0f4a2fec426880d1256151e2668185092301845fb43ad92260e8c417824d0072110c3b687a707ea0eb448e84950d022aec3918b4b15f206c43c4858309a616121d6c4b7049a00e42218dff0c762034495856b0cee169c3dd8c850eb22a821d1c2dd075a1c2433b891d074624aa0a1c559110e0934293853908860aec3028143105e0eb478c87090cd619dc406891d125a24ac20fc45d1d7d050e15d803907ea0c0c17b88c911b6034c0d98c0116961c0c24084950e5e368c48e836f06f627ac496412f9226249c221801f12520fd4097814303e623e420f882f06160c0c17b88871192236c01c854b049a2f1c600441f922607cc47c81430576110c1fa849d006e0eb444382f50602236c464849115f2285c1fe83ed083a107c210854704a2091c11d880d113e215c45a4547806e244c24e80c90eda1e9c2d18eb3101a151c36f86e714d62a6c4bb8747197e24742a683cd06f60ddc2c1454d895e05140ae8e2d109a24ac3bb8eb68a8f00dc24e80c91d1202dc0a2816b02a2213448e804f099212bc22e8d04892300dc24e80c90dc61e247448af1016e387c0a28151101a213448e804f075f0114030845d1d4d0eb624e844307ea152c12687090e46247457c89470dc61ed474485a7028a15ac716892a83e70aec221850f0d920fd418382f10612221c78688db105e152c06981b3093a385c5a5875115f2020411b86b90dc622d40f9807482870aec22183f50cb2050c45a83ad11f2219418388db110e06d42a5823716960c241d743ad8cb21a043358677123a24b4720892a82870aec2218143125a19ac32e866911f224ac48e8b51060e0c24716880d110e20bc0a2824f0a9612744e041438b2a196415d844307ea176c74b804f028620bc24e803703e61b8c4ba8af90e462d1c443859b03761f0c29b880d04c22a320f9c037093a033c744803d19220544406891d16a223e20a1c659096e0c2430388f90b8a19dc495412f9226249c00f8929028604bc32c87730ad904be2ca8913003e24a42a6891d095e32842fa892b125a15ac1d681f308fa120424e882f01663e8447c84910e6604bc30685df11b60dec6d188870092348406d8a64892337fc4068251088625d450b8eb50b4e21342a58c470092221a0f9c913003e16542a6891d075a24a4650892b0ad60fd40f9871915f21c8c4438c950376) (q (ReplayFast.packedGroup 6 0x11ea1ebc5ad07ae16a230dc3f7099e11544ec459b87e202f469e801508da3cec03442158fce06f432085270a4a156c380859b100e00bc30d822904d6097c10a461b8fce201c0de85990aee06a45318001181607e444c821f049208522cdc1bd0c82149c38085250b3215dc3f381a9094e00dc2cd8a630002302c0fc821f0c92186c124823d1121192600f853b0ffa204c3fd856707de110c3378ffa8b3708a42cd4641837a1f9c0d4898103c632545d0802d009a08a410a84a70b37110c2cd461b88a2166e00f853b0ace0fbc4eb8c290cb219bc33d86630afa24e449185e10729085600f853b100e24344578899089633d4037805b1e5d07de15d801f03ee085446183f70ab601348478ca70b4642143ff843f08aa233446588c705c20b3c29d85670cf605a446088bf192a2dc44548229146a20e210ac01f03ee231415d849d07de085446585550b36233456188c1058e22fc2ef81bd18822dcc351869704f609bc46388cf0ffe224c224816900b62da22cdc55505c20b3c46080c3117d08560fb88c50576037410a88cd05c20b3c46088bf037a166c1148b730a4e149453880d715de22a411e82310ffe1dd4449459b803e0fbc29e849d2086251c3da8567006e41dc5bc89fb0cb2198c2be88c711a2164e26f83278bc2283210ac01f07de14f4462849d20861d441fa80370192156410a907716f219642d28c410bb6234210ac01f0ab20fbc29e90430ea2110c2b388c507ea08a45b981ad0a6606ec35c8c411152196410a8a5283ef0aec00f82d305b60b042c9859b03ee245c40888fd11be06f4193890b0c0a08a4124823d16e2228c45c85270a4a272478b4605893a0fbc29e844b005e10144a386cf0ea20fd4064907716f21f0c32c857d009e169449b85c38bc23e922d2c63f0c822652193c1bd089600bc48b83f107ee156c0268ca708262dc45d08455085e124c11488a3124214dc02d81690bc2023c7ca893683ef007c2ac85a30b8632542fe81f711aa240c40388af121e177c432844b047a15fc3f486590d361694482890d0f7612640b489e51d4507de00f85590bfa325429e803703ee235c40088ab11c6159c22183ef093a0a2e11e8f8e83ef00dc2ac85fd192a03742ef81bd1f5a2dc443287e91742035c11483d707a6196434d81f70566186c145832701fe181440489111092128c6a74605a0ee007a2e1c01f0b46156440288f511a623cc01785df037a31045b98659045241da2d1c5591aa1166e2c9801f0b4615642cd8605100a234c47d85df037a31045b986590d461a5c13788f711fe170c44b4605803e156456188dd101e177c0de88650fd22e8432c869b123e228449885c3897e11240b48573068e41422d1c92f0c0a23f22c9c5930b86168c497860590d6237a2e1c04511a623ec2e0c1bd14d9168e2ac8045158609dc64e88dc8b3723d456189148b27423c2c985590b3623d446b827716e1166e00f8559211e166c47988d307de00dc2ef81bd18822dcc32c82291eb9166e00f8559008a423c13b8e6d10be325464e81a70cb222ac44a88d507de08c401b8f5c8b27011400f891711fa242c06483ef04ee39b424e80370a7a2c14523800b15f221444f086e3014a05140704585833e2aa2229c67b08a629ea2b6ca071f6515ae07f804e8a9f0604027454b848e19f419c89fd0f5915261218c2c8a1f15042dd82c31c99132e1fa803915f6263220ec2510cee1ee2201c34916490ade024904e843303b426580f483bf347402741cf85ba127c2a48a391b2904be2a480352075007e00f812e836f06b40148f7b132904be489890707e20fdc097891d095a40cc852845508c22764494882f0816249c29c855b005a011c443880d049e112c0a1814502b6053c10c414385c6127c6ca8ef90dc6008461d412f87ee04bc40684490286249c2a9858708ae369c15b86bb005a01344178fdb1252221c1718db702321b8c373804f12ea25dc7548c89125a24ac2728ca9188610f20a1c12f101a0fdc1f88143110e01343c0855b1252329c20784970cf610bc4178fdb036e0b6c16788c91a72236a0dbc02f1b6e04643718a6b009e25d467888390452094445a902f11f1050e097880d08920fdc1f88031049e050c49484b30aae1e84207842f105e3f6c0648499036e36dc08c8b190dce29ac027842512ee33c47558e330cb224b47ce88f8836f0b2c16b88db1fda23220a1c80d049e00c41f884970cf615246a7884d0172050c02584b5036e05140b680f511f20aec17788db0baa07360d98ab6836f093c24b80310cf6353c4268549089228745c2892b0f121f4c7728c531192121c16c85f8828711244178fdb05c6412a097c3f707e22c048478459008e2cbc4938887194e269c20589290a92111c292882f092611bc33d803505c61fac027807914fe10f449684d10ba228240a28fd900c2332a00fc913003e24a409785990b0e15440a188870a9e2b0c47c81b7123a12540e6880d08be011413d8dd116d6163c32c86970d1622d4495857b125a12fc0d38b3b06fe37340358079105e295c02741cd8882125456188f90aa20fd403f803302da077c57c89470dc61e2436781f30a0224ac45a8dbf0376098c4178b730576316a0dbc5510b0e0fd4351845b1b8e16c42d4880d045209bc0198445113e15ec02d8e2d1b7e0514417849d1511050e2a885871226) (ReplayFast.packedGroup 6 0x7642ac8307051602cc25b8049056e03c40bd80db193a0f7c5b6428b8efa137401981d9158624542ac8863060e32543be83ef09ba0a2c25786a71f3e420465083790c2214cc2398ba115ca226c0a281a118463dac3f884c30fdd0a2e29e8567088a0fbc48888b1123620ac251828a86f31df40ec8ac3122a14f42b383070ab2137422283ef095e1a9c84086110a6616d42398b731db61e4c57282290daa1d4c0a28bb5004637620ecc4dd0efa11141f788830a8a00fc42c89150ace093c4de86410eca20ac462869b033e1fdc74181d91222124c3858f9f06f2016442449bd89ba216448a824f0ace1df401f8545088a0fbc0598fa11f760c2448889190b0a19d44628c2d0b9235340ce889a90b313743be803f0a8a0fbc2c386a50aa221941ed88591f763fd47d585b51337235c48c88c50ade067c3c987051e45216601f844507de20ac48888d7094605a40638b4f1c210f6e22d83da8efb240c1fb85a307e212cc2ab840f2062245426e844b110614fc12786410efa171434d824f0896159c4158903118a00bc1f884b30aae417c25c86071222176c334891a8c8313747b585c905fa02f46a680311056244444d816900b619023bec44b0ace20ac48189191106231401783f120be12e433a891089bb20245978bf51c32137422e8197010612bc3538f6b1c5a0aec183850b08722b7c114891512060fbc3b2cf0d1232220c2c288c48ad31a6c2e28c8f08de15a46a6857889bb202470c8bf5165e244448a882b1206111c29e84a307de2ddc57c878909ba220c2ac804504ee291c42f8f4b109113764048b2f1206386441584a307de2fd448a84470a7a2ddc57c87890dc61d4c01b85670eca1df423386c51336246474e869b10b2212429284c11d32057c33484f31236134426e8327177e26ae16588d69337128c22386751bbe217474c805e90b32cbc4818e191056128c1f78bf5122a111c29e8b7715f21b8c74e869b109221940af88d7018e0b2c42c49918afe16824b7cbe5009d022e02d822f0f561b3404547bf86961efa41cc169107125b612f81bb19ad2326581804e8ae306742b888c88b8301142e049418aea250204ac30b056e03c40bc80951322036a228c145083b19dc228841d0b4e008c4e9496793aa2dda4adc451011125463e982290d65121634084850f76169a0e7c49f05ba00d4126853f039e2f2c569494d86ee24ee0da85d5055924b62228bef12b641aa3c5c16b09320b1c1e689df0f161d2a495c5cf055924a6019816d1d25249e26a815318a5141e18386a7095e141c647491d8fa63e42489c0a501c901060208545046e15fc5bc490781ca039c0a380aa91f315cc0ce822b12dd23b62a88f8a91b7158c464c793201122d60a888a5893a413244fc5430dc61b9c55a8a4318c5221e1f785450f361f92437c4570aa62972435c2731f99219e2a182d9033e093c3378fc103b1215e2e88c18909b155c710482f8896169c5c287bb0f1228b4677480d89a633a23f6ca3d02eb05d402747e587de3b823ecc03112ea2ad45db47c1806205b412580c909320b745788bb10dc61c2c4ba8d0b18cd1ee651f87ad8b4e121c50c47a78a3e36123c0c2fb188919461cd85e10ca11dde60c851f18591dd61f78449094238444a387b50ace093c4fd44b987ee12e22f3c2350bcd1dce02c8b628ee301645638eb48edb01640b08b888e8306cc1628c668e4714fc3a0471b83622ce463382df10651c664118d7b115519260d98c67058a0b2c413461b84b207d42bb82068acb19d42cc84e908ca10fc40683f10c361ffc05e85650ff214fc5ed87bb0f6a27944a989e3191625843fd81990a3e361440885570966172466f8f7506aa12f418182fd16fe1fcc0b588048acb20342b2843f009a156c0d489811002168c408853b0b6e175460c461b8b3213a42328675101a159421f86491022186c82f87118b461fe230dc43f101a006c38887f9033e186a388c80d087e1924408859909d2168c2324649892e14ec7c18fb28c3714fc6588bda87db126c2508910869f02f46a68d1f1e760a8414e834f051a186c194801f07da06f44e686490e221c6441988a31022245c48582490c091c4600f8909126220c4450880f109e1c4448a4719803e085441488350fe620ac40e866f049241da324c0bd053a0a841a7828d1a9a347c79d861b003e06f44e683ef1052242410a890a87db01a4029801507da007c32488750ff62264452883d113611142b7805909861772324c01f0c92220c40d883b111a22043fc87119c2e130c22287ab0ea5192600f8573033a19244858807121a20a4171824117b1192600f819d0ae61924404881110261fcc1718c568c93111402d824104061c6c3ac8a2d0fb1186e19480bd003e0fc423d84bd0c3614e42a9855b0aae01a42678015214a00b4324893110622284407892f109e222448a856f0b6e09040ad819d05c62a9420a81428c93192438888a3103a21d43fd883d0192127c12782e3089601640ad8b188e23007c2b387110ff220443fa87f300ba1bb2388c01f0ace112c02d82490e2220cc4458851033a266a388c2490896007c2b38711106a33d42db866f15811c46124805b0896007c2b386ed107622340ad8beb19e91bb60ce82e31491192600f88831012245c415889b1092093c225805b05c6056c320c19d0da5186e05e83f10c36)))) (q (q (ReplayFast.packedGroup 6 0x17342d3890303321eec1f884b50096005451680f500aa3b622f6c3d3012e220c16c88c505761084298882b01660e8c48884470cf6159c80980511cf6226c481849310b9173615d84210a6220ac05983a31222111c1e9867b0ace025c4418543049e1dd44e889030bda12d40258b1d105d1086298882b01660e8c488844707a619ec2b380971106150c29083ef0842240c4d384b5009611644048031049e169c49f8c2c8a630f4c1d189110cf6159c04b88830a860b8c01a84a5007620242e188490a62148428e83ef182a240c1148047148d170e252803505c6111c33d854302be3a643c48787156a29ac4f180e719063662298c09711060f4c2a183a31222159c252867b00762024171844708ce1b144248e9d123216dc25f8d990fa62ad43b08c8d00bd0e8e04b888307a614c448183ef0072110c1d188490172132401f882b05c6129c70e87590e1632346a0889a807f063c26480b9007e3d9c3208007000234fc5fc85cc8747025c4418531120600e41f785c3074620ac0598640874714c4481844307de0f4c04b88830a860b8c2538e1d0eb21c2c09788b116a20e8c404464187a6025c4418543032a3d9c25889f901ea246417785b71335170e298890308860fbc2b383d3012e220c2a185c310563d9c0218919101219bc261824f2119170e298890308860fbc04b888307a603742538e1d00a61d645a8870b025e22c2298c56707a6025c441854307ee0fc48528455095a20ac205801105c6000402388090896093c26e884900b2056c6428ed719ea198c48c859712351376264818f0a0a13847bb403b8076093c0b4882e87b3002c5fc431f86ba001400082a108e62fe2061cb811205025e1e9831f10120f64415802f09ba240c1f784450a82129c2028af90dc6025c29385250aaa24540618229047a22c4817804f01ae053c694902111ad030e2b383d3094e0fbc2a0802f088a10144a387b50d9e33d43e189fb0b4e246402789110cc61384773891a812f0f6441583d309ba240c25383ef0a820c7c404802f088a10144a387b50d9e030c4888fcf122a159c04b8cf50f86169c2d08919009e1964331857d098e13840c18509123610c418c80d91745025e06189111f9e24541ec882b07a6137448184a707de150418f8809005e11142028af90dc608a411e8b711162235c2ca902f018e0b3c04b452d80b6016444d8d011091030e1ec882b07a6137448184a707de150418f8809005e111420289470d9e2be437181692042235c17680c3192a245441c88b089bb0c7c40483d9105600bc1e983f1009a156c2098da70566124c48a89110ace14ec33d8169105e08f412484cf916240d444d43d987b2411448143df8ab6103a1ecc31f101234b444d805b0ae634c4488844900920c1405983d307de15041f68b770ea6251c5b187b5097e130448c8849030e28f40058a63045209e44fd8914863f0f4c022831f211620aa1e9c03f122d0c7e84789030a820fbc0228277148e1f9c253831f1f9e065c48a8dad1136410c462875306f316ec5f3431f894e15041f78037118a21240fb8911088202940af8b0a86331a542e142b387ee156c22a8d5485172c5c027420d872e1654133869f044a0c642188d5e83b3395c027417b98fe013a09dc031049e319a047c197176500fe26e81d9057600fc0bd85c908e617142368477041a177c14582b310ca196435289150ace112c047890307ee168c35d8413110610bc016853f049e14dc2d381ad0f6a254c09d81d2856715442ab8915011e240a145c6a715ca060c06b88650a563eb2106c82b11ae0b04462417b807e076415d84dd026e0a2c0bd8903011e2454352820c82f70aec2d184b30aae220c30685df02f5023e047882b02d22442145c1d9057600fc34d820d0ad220ac46281f705ae220a106c03f03b22b0c2a8888310ca05ee4d5882a826f12bc7b4408f87de14f441589191222128c82189491d4500fe0ec82bb09ba01fc7d08fbb096e023c29c85270a5214ac29285510ab2155c48a857708ca220c48185670896093c01f83ef026e3eac32c868f0b4e1eec3d98a2d041a05140bd8bb509ce3b1a106c0b301e603d40038005000211ec25e84cf0f56226c1b0811f041e083412c83d303f603fc18f82b301b504de26e808f0ab2220c2a88915049e155c4818539096e3eec7d080b303b20aec2da85c908e604dc622818700020a2c7dc89b2826f159c46288491232244433a8349208d023e25b8fbb0166076415d808f10ca3eac62085b50b9211dc298840f12060fbc145817b01b603c40168049026d0a2e1f784b701660aec07a82b7005a04de44185451335023e25b80b303b20aec26e86590d4a24542b3844b0516220c29f824f0b4e1ecc04780f50096240c1f781370b6a17243c9813b833e231209bc4dd0d4a245422586590ace076415d80b3096e0a2c441853f049e169c3dd8759011e03d40258903005a0fbc6ec83f300fe3e842328001000e03cc3d98fbb08f6183425e84cf0a5a177c3d580db11360d8408f8137027610f2047c4dd0d4a245422586590ace076415d80b3096e0a2c441853f049e169c3dd8a2d0f663eec2bb814502f60f7c1ec808f01e20de462480da811f00b40028001011e083c02d889a86f311dc2da841312060fbc01f8793011e066402a84788517012415b80f102f60f7c5b880da83b3) (ReplayFast.packedGroup 6 0x2524598405180a2240c01c83d28843135c54a43d380a2240c1f7802d007e220c01b803311ea20ac40480b3045a24642b783a3122e12dc2ac830b14ca0adc6ff81791222003c06d84410cf224540de853d053208a45b943a38ade00fc47a83ef0a8216dc33983a31bfe0fb44888441097e2ddc3a98af915361e243e9862b09f60efc2fd43a3807e23d4339854107de0bfc17988c511ae09b422e81930d5e384c48a889b0886091c3e7426d8a821d9c1f783ed1222370c2208dd2845b20ac01f88f507de0a5448b8541045a226c0d3826d00c6298c4f082bb05fe064c46283ed122216ec2208dd314450a5605984b70ab20c2c2e28a651cc20ada116c57308ce1b6c415803f11ea0fbc2a083a30332002c0d488c50b760b5419c879d0e5a0a54053805d0562091c1168915143e22c21d1c5410ae600fc47a83ef07a60e8c20d805d109228a41c5827b118a24542dd81a11c5d0e8e1e985410ae600fc47a83ef0562231417f838b074621221e9c03f11ea091c1168915116215544bf43a38a8200fc47a83ef1bfe298c488822904f6110433f84c10eba24521c5c1a905fe0c762e5836a856316ec6fc429b88b6137c5ef42998ab2177c50a8c21033216d44e8409780f2013a042c45d198101461fb83f100a2220c847855b1012103c017882a80a300c401a8809170220aa01fc0971106014448a803f005a00e46d38902807f014448a83d3012e220c2a1803f10560b8c14c829b118a021417288d7018e0ac418e80e710121b8c5808af912060fbc1c58b76863b00fc41582b1012e220c14d88c50532021417288d703660f4c1718051122a4084371889f156a2be42e990831dc6246c45889030d2621ba158c051122a0f4c24984a5094e2444481845b07ee0fc44ab429b807e20ac14c809711060f4c1718051122a161c2a185bb033e0c7414d88090562240c1fb886f1fa622c4488844918390ac601f882b07a616ec04b8883033e0a6418e829b10120b8c2a183ef094e0e2c7088af90eb21b8c38582b08537025c44183d305c6014448a85870a862c0422f827d120616bc1f784a711b50a660288915053220245bd808f009e054c4884299828a014448a8169029e244402784e11739021614c889b012e220c1e9803f10560b8c0288915053608a413e8267101222c4037805b0362021214dc09711060a6444d819d017a0f4c01f882b05c6014448a85870746246434f85cb06be3dfc7e6829b1e92240c45883ef094e0e2c1158e828747025c441819d07a600fc41582e300a224542c385430b6e0c747e6890307de129c2b8431d812e220c1e9803f10560b8c02889150a8619643548911094a17ec3e987d5156a2bac158c97d01cd0a6605e809711060f4c01f882b05c6014448a854304e60d6c6a681ab053216d42e589190ade0ac40a2831d07c6196434986a91236244425f84a50c4617ec30a87d511d22bac14380e7018e235a18ec14500a22454139809711060f4c17185870a860f547a4831d1f9a22c4805890303622024253838b046a3be2158c1ab06b60a64028891504e600fc415809711060f4c6a983e10cb21aa47a4831d122222c44e3900b094a212440482351a9d00fe0288915012e220c1e980b3007e0aec16c82cd118a235c1d18199033a226c139835b1a9a0a64236842101e60ac41f04421812e220c1d1819d1136404c404803f039210840288915200a240c1e98195030e24441f68d4f10910e8e1d1891907a6025c441803f05b2231415d8051122a4014481838b07de02cc2a18c930e0a1d4c7b68b770052124c1f68e7b0d5206544048d530f8e226a1d1c3d3012e220c01f82d9118a0aec0288915200a240c1c583ef0166150c34f8f670746309c2e583ed101235345bb889b128e1d6402d82410d9e1c2c589808888430f4c04b888305b2231415d8051122a4014481838b07de02cc2a186590bde17ac5bb8753084224641d185cb0f2635342b9889a8843014448a83d30ce2196c488891b08b606544f6403f80a224541e9803f0842116c0ca8f6713da246432d891a884300fc32c8051122a4014481838b07de0f4c04b88830a8624441f6867116ee24643ac870b074607540d681b30362235c45882ef04190e8e0288915012e220c0cc819d033e226c462857505f63bca01fc051122a4014481838b07de0f4c04b88830a8600fc28c856f12323d9c1f68df68717014448a8445088220240478910807f014448a900512060fbc1e980971106150c01f822907160fb45bb8af90eb21f4c3858b270bf6231428f85b705f6075448c81b303623dfc46b839711610e2e1148051122a161c3b3879907a6025c441854308b6023c35481951ece12c44f688090a16250c48c891b046a134421c84e10af616dc4588581009e118c1c588d6807f014448a900512060fbc1e980971106150c5cb88c501860bec24983ed1bfe116c354803f032a3d9c404850d1aa6212448c84bd113601642db8429170d030e2a18b771d061d6428f8c3680a30f4c04b88830a86159c1d189110cf6111c298882b0842014406185491136404c404824f0eea2e5c76b8903118a05145ca4549833a1522061c097110600c401c80c310110146298882b012e220c1e982d9118a173401880391012014448145cd857614c441580b30746244422383d30cf6159c04b88830a8617b4404824f0eea)) (q (ReplayFast.packedGroup 6 0x2e2c42480a7028a062448883ed1bfa1e240f940a78092369c481854107de02cc02f803f11ea014407a80ed05760bcc7eb80db1da2244204ac56f009202cc06e805f08ce1b6c01f88f500a209442258677012a245c2db853b19ea1eec3da8a2d0e56278c75a8b8f1092029c0278d1d02e2235c1648c190bf6124c07a82ff118a0cf45a082a50525025602f803f11ea09442b780b300a2168c25b8903056e0fbc29e845080bf2024060891900be10fc22c845f08ba240c48a8911045a14f42108917105602cc02184b70152220c2ac8094815320ac25b8043097e00fc47a86770ade119c36d8051049a02a202fc809018224642b784670db600fc47a80510b0a244433c84bf045a245c597890308820e8c44180c70a8a20ac02184b700be24542b880a99d5e2f6c46280a90f76285c18187b10de227943a48f99028a05e442484f7009e0d0c095811680bf20242c289110746220c063882b008608b448b8b2f120611041f780c1123212fc01f88f50cf215bc23386c500a215442c788b1046606c42e688d7058a1d041bb870b156a10a43a483c706860d0402f45cd807e23d402185510b1e22c411984b701662cbc481854500a20bdc7f78f9901ea2314547884887471614488822d122e2cbc4818441007e23d406089190cf215bc0228559074620ac21085eb122a28dc2c3827b11ae23b40d38a1487470114597890307de02cc18584b7056e03c40bc800f01b6245429e8571053108b60608919122212fc01f88f50cf2119c36d80510b9a220c84789030a820fb41d1822d1055173606089190b6e00fc47a8051018e150c16f882b1702240c1f78f5e8b0b030448c856f007e23d4028909d12060fbc2e985cd0bda129c2db8673105637fc0c983a30576220c2c289151dde22c411988f9172e17ba2c2cdff0576427448185d307de15bc02884430ae216142a485ef918a11c444d45eda13a240c2e985cd0182246410183ef09d215bc3b18779007e23d402889170956142c48a84430cee15c42d387bb0f6a1d644a98dd90bda220c16e8c028bdb427448184430ade00fc47a86770ba615c42d38a170e9201142ac85eb195a2124250c0610992063425045eb807e23d416381f71a72235a2e9cdbb0a7a150444189151b8e245a2e6d09d12060fbc06089190ade00fc47a80510b9a101457c87d30ba6245c28589150cee15c44eb45d3807e23d42db86730bf60aec1708dff1055173684e89030182246401f88f5082e110c48a850b122e19cc06089190b6e119c36d803f11ea0144116882b1bfe064c1d182bb1dde220c2fd88b10fa62ad42fb450b8b0e15445b2422d8ade0b842db85fb0fa61f543e68af915d62a6c5a3862b1daa009c1a180ab01c9080e1f7856f08ce1b6c01f88f500a2124c25884af1056245c17085410b6e19cc2fd87d30faa1f3457c8aeb153610145a38417004e3b542f440c18a16244422e80c1213a240a060c50b12221174116882b00a20fbc06089150ace14f422185710406196434c89d7094e245a2b8c03f11ea0934123823b1106226c75688b08407142c488845d0182245410184430a7a159c1f784c7045a20ac01f88f500a2275c2d384930f76143428187590df2060426884df1bb2013c48d8023004e400a101c03f11ea19f433589171982246a060c3ef0a162444263845d045a20ac01f88f500a2161c34e8b6b11060b742a285710182106c20c8581113608fc0ce9009159e1c544248203017201840c68bc08b0309d465745718b0e117434e8b6b1106151401f88f505ba131c0288493094e143448b818d0aa221247c3889b0a63067456740c1845a20ac01f88f50b0e142c488845d0d3a2dac44182dd07de014463a8af90eb21b8c3858d7b11623bbc0a2818101ce0304027450b845a20ac23386db007e23d4028816b018e220c847890307de128c2208421122a161c22f8b6b0d2e245c170854107a6376c20280ab15f910860638883211e240c22084a307de011401f88f502d61d9c3cc80510ace14f4340904313ae294c57c8229048e08ec2c187891136282c74c8063009e21240b989e0818f00fc47a816b00a20b7421080c712060fdc1f880471b4e329c20589150a72124c2238681049a297c6668f1d18cd031e01f88f505ba05ac02883ef094611042a28709080a245457c87590b0e1b8c38580e7177e35ec063804f1162235c03c886c884300fc47a845908be240c3848914845b00fc47a805101ba010c5c08903045a220c21088c505a2142c21f845f08ba245448885670d02093482f450b9702240c21088c5033e00fc47a82d10a1624442588193098e141421c85308a172e044818421118a067c01f88f505a215141f7804301660144220850b0a6201e403d88b10466376c5ee891709260862298cb8112061514021803f11ea014456880991092018c567889a8a172e044818441084223140cf803f11ea0b442a283ef008601440a2818510920cec56783d31136245c03184b70b8a142c64782f711ae2cd4458807b157d142e02886590d2e391c48a44218a8e212425289110982172c021803f11ea01441f7854508820f4c48b84b706061ec47f38c8f02f22454341804f0ace0934210891a894b010c059845d1386064c25884c70b723b3428244718326117402180b300c606ac00a846b08e21286551850487a71284220867f080a) (q (ReplayFast.packedGroup 6 0xfc3b188f50ef2017c0138883049602541f784450a8a00a44888023028a059c0aa81611056013c42484b109c236f426486590a0a116c48a85670b4e275c3dd87b509561d644a982df18063db2011c027110602542a2805f088a0fbc01f88f5049601440638029004e220c04a854500be11141f7803f11ea092c3b1877900a217940548ee31eda12ac01182dd018102a60148911095e009c44180950a8a017c222803f11ea092c02889470eb21adc367870b17723ad45c7874105ba212402788d7105602e4053c1891f7100a60138883012a151402f844507de00fc47a824b00a2425c15a816d1056245c25b80291eda251c3ac86b70d9e1ed43858bb90e461d04168891511ae3fbc4624029804e220c02f803f11ea025415a89170a8a111484b882b096e05b4053824b00a2008c0148bb50d9e254c3a08c6711ae0aec16885df0c1a172446240a7804e220c04a854500be11141f7803f11ea092c02880a7056a05b448b8551122a159c34085a70f761d645168f6d00462ed2053c027110602542a2805f088a0fbc01f88f50496014405380a9018f245c16f8bb90d6e3db401180c1980625545da40a9814e24440138883012a151402f844507de00fc47a824b0ece1e640288551095e24542b3841d123218ec15d8bb91dae1ef435b866b0b423db42c18c0312aa2fba053c911004e220c04a854500be11141f783f9007e23d412587630ef201440a2816702aa0584415804f109212c42708dbd09921964282845b122a15842b385e50956275a04ac03f11ea017c013888304961d8c3bc80511206025429c85530aae245448b856708960b7c33e8ed714be30b40b681670fa6147c254409587e20fdc01f88f500be009c441824b081e20ac0b382dd0fb21b8c04a8493095a12cc6c58911122e009422485431df102560138883007e23d41fb83f1081e20ac16e805f02ce092c8188409122a11542b3853f1dae1a044884027814e009c48183f10ab601342094027814e04ac02f803f11ea0254415816708ce1b6c02883ef0152080c48b80270ab224542b3853d083a030448c84a30b8a244434c863b0c0e0aec17a85db11ae246c1bd866b1e69009e028803f11ea119c36d805f012a20ac09580a90406245c0b385870aaa09b4013891108b630f42d885a9118a09bc2b1889b00b60684767402784da1554028803f11ea119c36d805f012a20ac09580a90406245c0538167094637f4371878903e6246406385c50d9e18444a382bb20a6009c6c5426d80a200fc47a84670db6017c04a882b025602a4101891702ce196434b86a31232244425f84a3075a32fa101c3ef094e150406040a980be00fc47a80951056059c1148251047202a448a88b1000a161c2aa81bb03c60aec101891108b616c432c869d0d46246448b85b7094e150456585fa840708a4054800500be00fc47a8251122a155411c88b10376078c15d8587048a226c1f7812b012a20ac0b3805109462b2c101826d0a6e0fcc21583fd0b5a2be42ba878903e62462136c6590576173c2ff8b2b122d080e11480a9000a017c01f88f504a224542aa8239116206ec0f182bb0b0e091444d8095105616c42d98431085615d41128d1312320abc51b88d6814f04ac04a805f007e23d4053822904a208e405489151162001402685870aaa06ec48181e3040612ec3018601045b16c421585368407161c22d82030b621a7448c412b80be1114224890305662442053c46d0926017c01f88f5012a20ac0b384670db60144053804d12060fbc6fe86e30f12030429c853d0a82245448b84af122207cc48c8697018e1b3c4a39053004e2bc415d82c70c12177c46b40c780be00fc47a80951056059c0288eb5018a08b2060c1671bfa1b8c202895d1dfe251c07082d30d9e3ad405540a788d6124c02f803f11ea025441581670a5a2f0c3678a6b128e029c4818da70b460acc48a89171222159c33e853b20d1029e04a882b00be00fc47a805107de414c80880270a7217ac578409580be00fc47a80510092029c0548095092612d423584b1096e240c2968911122e0fbc2a0840502da251c3678bc28153017c01f88f504a202a42aa8914814f10fc22289a7120502560538917012a2464024805f018224546d389030256031c02d8059045b226c6878848825715041f7803f11ea014426384cd12220f4c42440c7814e245c0608915007e23d409580c70cb219fc57289108257029c48b8049018224546d389030a820fbc2aa8587012a246402f803f11ea01440a28bc30d9e251c80883ff07da009c0be829b08b61a74027891b0a060e0426889ae818f01246d38903014e245c04a8919016603d417f82f3118a235c136845b12c5030604a89190166017c01f88f500a2159c33e853b0b4e1eec3d98a2d0e2a3ad45c78849009e13341c58171118a2f8444d805b0342373a053c09512320124059805f0b4617142ac830b1b7e240c54e8c8f015224541f784450a7a004c32c856708f614b47d84095809202cc02f803f11ea014404a89151b4e1554481844501522e2c42480a7122e12dc1858a65056e367c62380bf028a05c448d8911009e135c5d540a78092025448a85550152017c6d38903088a0fbc01f88f5014e124c23584b10a5a24440b68c5e8153017c01f88f5048a08e426740a78b6e012404a89151b4e240c02f803f11ea) (ReplayFast.packedGroup 6 0x32424f8d9701ce362c0a2816b02a2013c0f88807110224141d7884683e303ec3fc8459014d073e4038905108e230c48684c9092103ee159908f1015029e3fc8885213a220201fc5670046070c29f803f054a19f474380a70c02415c175832d0e2e1cf43a387b50b4e2ab421f841b078a073c0a8849f019200d40e681f102ba2584609870b0e1a2bac52185e90bf2264c36b86d909161e543a787250dd21cfc30b8583050603ec0d88a91042e086c0ff83c7062a0d320f8c03f03860a9474380230cfa14fc28f8d850fa62ad463380250bca1c6c3a08c030faa2bac0ce80a70c020bac2b3832d0f6a169c21f83c5039e054420b8aad0fc61cf482b8d970bd21b5c36c874f0e1e1c94374873f0b0607c414180fb1ada191c322898b062a2a1c1a643c590520e96416909d0fe50cb64a989e30f4e2582175c53f0ace112c01884f714be30b424087d314890a9601f853f0ace008c23882a5089600c417586010b4e1eec5168bbb171e013c19683a5105a1e7c41443a585ba059c76b432d921624844288455095a13845d442eb854a112c238803f0cb219dc33582eb065a242c49089350b2e24da196c32d120a248c4268924865b00c4011879f095e243c414890d0b22176c26f80c905ba059c26389eb0c9e1f641b786190dc61d241e288e71b160cb423e8847135e273c02742eb8cee1964152844b08e200fc29f80231e32174c419882d106a1adc2578e2d0b8a323c0a282bb17710a96238803f0a7e008c1758677074a1fcc408880b09fe204c16e8e2d028a0a921d2c66b0cee1964238803f0a7e159c0118085088600e42e989470eb21ed438585a10e8215f42f783a50e36237c49b88b90c47137c2f08c388bdf20b446c892505ba35ec64688b3113a096c26d43a588ba17bc49c88e109be0e922f7c4af004638b431d8ca5028a0aec26f82a5106d0216304890f120a242c042890c85d711c401f853f0046180427f84850c120bac01a82dd0dc629ac55a87471af6009c6338c8d035a17ba27fc811100e1e7c40542eb80461804238803f0a7e159c24280c9006a0b7430489051216117425782eb1186067c013905f016e1c1420a88471c52063454f890c85d712bc01186010b920bac42384ff01290bae25782dd006a008c064860102ba316c8068481121a38b431d818105d6013c46a81b3155518265978459213a24822f7c9051132230c4578e450b2a01ec12d8225108e0dbc0ae83cc890b12144194471807e14fc2b38023088e1a0430085a70f76279451685ed08e220cc3f98485965e20a2238c03505ba389201fc53f0ace008c2388485007e111c34085a70f76279451680a7094a17b60b68c78894b204484a8806814f1a0416f8602807f029c24284710a7e159c011880b120a112c01883f707e2103c2ab803f1241029e24284710a7e159c01190a5100e112c01880a7121600fe33e82df007e30b43e987a6814f121423890a5100e00c422584b1016614fc2b384a50b4e1eec3da8a2d12a62eec5c78741108e013c05388d4894b121423890a5100e00c422584b10a7e196433b8dbd121a211c31d816100b20aec18186d3033e230a242c4710a7e008c22180390ba618044a387590cb219f434086770cd61b3c38580270e8212142588dbd0bda2eec4288853094a21022f6c4b1102620443ff84a5860618ea242c921124617b449244718a7e008c5c08471028a064c0bc8185009e129401c85d30c0212143ac86590cfa19dc335870b1242248c49287410bdb12dc2e28f4f11b112962b38023120a211c22384d51f2d11c60218b810ace008c2f685ef0c02242c16f90571186180c48284b1012a12942388847121a226402e90788c0714fc2b38497088e169c3da895313c62d0a300c3ef00723d722f7c6590cfa1a0433b8921126a12c47b245ed80862e04059853f096e08643d880f501da3ee415d80bf0bda25840cf88bf118600e43a045ed8a7e159c011870b0e1a1d643de85d311aa06cc2f58cdd120917ae011845d012a38b454b8847121a243c1a186770bae3b2a2e9c53f07de110c01c8b7c8b9b15cc0e84485892a11042a283ef0ace0934242422d8b0e1a8c22d8bd283b7161c00080070bb61a2c61f81dd03b608b22c2c49b0a820fbc25f8b750faa2b9c243848b14dd15c62a087da8a5b0c8c02744f78a761dda271c5d10cc63a1459543a189c216444f683a1063210c406c814089af05cc5f044cf94fe0e6c06b82b88977156c80f444d8742013a140c44d093614ec1408d9901ca057c2dd80aa89573a6c027445382d236dc22986e6839b175416681cc8953174426c89dc894f1a7426f8269142214a42d844a381aa013a250c4b114ed119e271804e88c30b9468f445189aa125c1718153144910a6018849702d20b8c51d442184d201ec20eccdb009d102603d8c6484071a2c2578202864713541914405895e02521f9c1a71a0211e4235860687db011432643db88be2daa1d6c58704f601e422f8b3b11d90e8e25b82ae856b09c41b08005041d0abe05982b6854b127406480391d122b5437185211bdd0a4e2c3855107b509b62a8820388b6137c2ed850308e61daa095c4cd17c1031e22e8b5c8183116c6e240a9943e002c4bf409588ba128202fc4e1175901461fb83f1095a118201fc2df0cfa297a014c3030b9206ac7f78354804f0b44571402380a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c59785a30966155c3fc840f08263f7440d802d093233c45358c5b05a60b1c43c8fed10f504f609e85a30f3e221209ec88b0566248208ec3f90896111c0f84115812600fc2b38023027a052c440890b0ab2079c46181150836105c2258447100e241402284af080a073c423882902ba0cec05280c90302047208ac093027a052c4858115105212dc18a4115822a008c09e814b03ce230c049890b007e22042ac80c903020a6442382af02d6059c482840509fd0abe011813d0296079c46180c9007e2204049890b0ab204540c08299108e0abc1948339067a0cac44c890d11ce069c6ee85c5099a335450a88af121e41f446a42af804604f40a581e71186032401f88810126242c2ac811503020a6442380b90ace2ccc51083cf005e145428b874b100e27942028905196e38cc1918d0916d212f4027889909ae243214cc15d067625aa08ac023027a052c0f388c3007e22040168001000601240228829100e03240fb816718b61b4408a8db516661b8c5358847121a0ca44ba8cf1099a049c5c7890502ee013a0f3c093004604f40a5890b007e22042ac8567017a06a418085c903ce0a840168049008a0ca441488070192112c0b38b33058e23547ba84af120a353c83488470a260dac838890c83cf00fc011813d029622040d4855906020abc50a81e7096e12bc46a81ad037620a448280d3115e111c1bb878a8297159c1f7853d0886259a09ec093007e008c2498481090604f41f7853d088641dc24e8495005a006c019814b05320abc40d8885060637fc3fc42af8ab20d3214cc88b124220cc40882ff1bfd052e049803f0ace052c44589211066204446680951bfe064c42882bb05e62b2419d88df018e2d041bb8f2c829700fc2b3814b0fe6202c3fc80b30616299414c8d2101b5052e01f814b103621e444280b308ba02546ff819310760aec17b8219067621ec54b8ecb111d052e2ac82af105a20840a582bb19420fb441a87cf10390abe2b380b3055e299414c817901b5052e2b385a7142e1d24416882108ba025440b833b029628845a0804f028a2a5c063883704c20dfc40f413d8926024c01f8567121622042ac813d0836105c225844709fe24140228095039e211c414815d03020d34461833b014a2af21a6c5c9060206a45b7860c83030b1c0fb8d3911a904f60498023121600fc440855909260c544148499120a04f40168007008a13fc0c082c703ee3fb446a418180460c5441481670126242c2b38115108e132475b8d190b6a1714461890d067a36d43ef8749084a1f4209ec02309260c544148499120a024c485803f110215642b3813d05ea177c50a81bd194210cc30681990352069c48685b508e6230c0fb8899068e06040a281670a0a117427f418192e210943ef413d8046124c18a88290906120423e88d5058e04f40278151155600844dd413d8046124c18a882911aa0b1c24c8905007e2204049890b090604f427f8181018e17ac13081b5115d04f60118493062a20a424c890509c2235416380d90126242c240847d02ce045442384c902ee2b9471685050d1a2434218890f027a192c07f861511cd04560b3802f0ace3ad436786d512ea29ac3de87490dca169c1e78515022a1dc218ac03f00462204049890b0ace02cc02482af14ca073c482831501b605e40b884a50436211a18ac2af028a01242ac80230bbe285461081a9034e16d42e288c3113224341a3907084373ad44b28e8e839f242c157814501660124532830b0ab237fc6908ca1188e17d4252804f01b62434423890f0bbe0d0c02c8381184216d46f04093807e159c011853b01260aec17081cf054a220441480b30092086c2d383150f76124c24b8a2d01ea24140c981890699086e22584470436201c0c98904862b00fc011809305c2073c15288811052012416488d5057614ec2b385a70f7627945168315120a37fc623834d900e3ad44234315809202cc0118b310646077c42342a58a76159c1f784430936259a0e7c53b0ace0a9401140938a7600fc2b380230126073c152c217092e41a414187f91702206a141c3f107ee423c2ad840f0fe5073e0e781450126008c3aa853b007e159c44088290092086c2d387b513c63f1470788c3121a0e2c17f884719660594482421b807e220429d8567087e106c20a844b088e201c48282831bfd073e04980230eaa14ec01f8567039e085c4408829120a086c21f841b082a112c4038dff03260a0e17f8e1311860ac444c421b8046024c3aa803f0ace14ec0e78217105202cc44085a714421ed419489e31f8a36142da88c3035233ea10bc3f707e2085c41683df1109085e85282b31035073e22387b8812714ec2b380230126111c51f816b0f59024e01f80230eaa085c0ff802d0192127c6c581f1100e241422e8eed0046032424f82171b161d5401f81f1100e241422e888103fe005c29d856701c6024c70988990a96086c0e7805d067e25c41e7851f1ce21d3210dce0f068227f2049c0a308ba00fc01188810192127c29d818d0302211c02780a513e6230c487859109be02444d2846b1d7a358c486409181260244546843c842f008c24f87550a7600fc2b386e30dce29ac50b8a430e8e169c5568e0f0bf2264c6ab843f0896111c2be85cf014e07c44038905121a243c46a84c70d0e137c76986551f1a2d4c45741ff8046) (ReplayFast.packedGroup 6 0x31c43ac870b15f21e243a98a9b0a8a00e40d882331de2418c0e987410576066428f851b033a07b42c3845f0372000400180430e36208440e85510b9225042d882a1106a19641948e9483db00fc011892f11ba20c446584b70bbe28a42e4860b109e077632c8b8c837300e41198023092a31c43ac870b0a8a06c40e9819d03323bc415d874120c62be43c481b90e36208438c881d017a3fbc031846b002906e622f85870882008c24a80b3145206e44518851119a018c5c689411e7106e625b855101ea16c40bc86590a5905de049802307ea00fc48f8885105a22cc2c3845f1452010c119884b01f624842a888ed0b623e1c03186590d16248c4f0809b124a0d0c0a2817900d60dfc02783cb019e276c3a140fb85be1aaa049c03f0b2a01ec049891f110a20b422f80390a8a28a4021809b1096018c476889d1242067416f8ace8127165401183f507de00fc24a8441012600b40218ae11062206c57c875908be3bbc2a287890e1605147db883709b6208c0d982c503aa147c3ee88330aa2366a049c59507de00fc049883110363c3422f8a1f0a8a0184031881711da0f4c41940938046125403d859507ea00fc5148093109e20ec22f8eef143e31c40bc806315f2013c47683830efe21442ea884281271104011849500f60fbc01f81650982024c01c85451296135402781791ac2278477788a100aa15cc2ee4093898205942ca803f0046222422f8a1f00aa018c43a88ed0ae638dc445403f804600fc114824d0476094407d80930ff2206c43b8043170228a45188881107622141f784430d81024e07d803f048e094411d824d0452008c1418177008a06e441488af1132024c4858a291462069c29d8847120a298c223863705fe230a0dcc177008a03ec01f8247047608a4011853d088606e440f88911452069c031883f14c637344f082ff1172064c4548637116506e601183f502ee011407d803f048e08a42ca807b037632e411081b9103a0e0c0fc8a29146222541d4883d113a034c453816509821a0424a84d30bae1dba0dcc17700f6110c29e804501f600fc1148023034e1c7c59d8a631bba051422e82bb0ab2078457c87d303ba06e433e849b132629f44928ce111b106e641981b911bd0786221853d00460fd41f783fb1b923b020eec53d01f600fc11480230f121f4c686892110661a045c68a2910a105de07d803f04a20a0c123823b0452008c3fe87fb100e1fcc0dd81a707de14f40248dcd03c22044179867d093620044cf904281f700fc1238251047608a401180c902ee07b40a2816b02a205741e083bb01f6013c0ee80c70ffa1fec3fa88070b2a06ec244807d15da02e42648067024e14f470b880319b60ecc1b38751100220543ff872f055107b60bb803f048e094411d8229004607b43fe87fb0376069c0fa821b100e156417b82bb16e507d6026855b03c907b60bb803f048e094411d824d0452008c847804506060bdc04981f482ef008c064803f048e094411d824d04521fe443b88750b2a01ec0318e6b110214f42218037093a385c3a98af90e761b8c3c487d303fe0bdc07087d705760b4c16383b9077a028c445887910f605dc2e48e450356334466d81bf10760a7443e804f20c209fc07c81ed062107fe01f824d04a21fe411d887700f608a40a2816b15be117444241f5807e091c128823b045207d440387fd0ff6156c64d41f5862a008c064803f048e08ec1268229211e241448588af1132111c340849714f614ec2ca807b0376088411281a70dce1d340fa836f14c607fc47383c900360cac52588c305ce235218ac03f048e08ec11480230566086c022845d06060bdc4578ead11310bde01b82f686070aec64f81f6843700fc12880231022201c01b867d05c215c20eec80b116622740228bd682ef008c44287f910ee21ec75584db111d045659787108127220440388af1dfa226201fc023007e024c32c867d0d0219dc335813d022a077410d802f02ce05dc17b8881121a243c48285591c810bde29e88a484370454049866b0d02196401f821b105a221449284b7061631f210dc03f012619643408677022a086c0a281dd0cfa04f4335802305ee220440d83ef00663d6c6de805910750bde2578559055e0a6641a8d45106d077608a803f012619f4340813d0cd619dc32c80850a7a077410d8299095e0bdc0c987f90ab20aba17bc7f3106a107c41b42af8166012418580f11a422db406d4299905a2214491880b00920a5210dc1e7105a0e8c44241e7895e38b4572888d106a11d415b41dd804600dc0bb88a5028a05740ee84af1c5a2b94264885283bb221449189251016212c2ac85c50bb60114030860713c2073e23581dc82ef0b4c1638177118e236444285c90bbe3f92042c085100d05de25782bb05a618ec64785c9119d045601f80930cfa1a0409e866b0cee1964011888b1242242c49a893707de14f422184c70b22137c08a881108ba140c71c8509092611ac2378833028a024482180c9006e269457c81f715ad045626383ef004600cc5be89470d9e3ad45c78851009e02e46de817710662f840b380c51145024e01f8567076e008c049811507ee0fc408e813d039e222c847804d0ab6204420784131fba086c419849308de11b4428802f20d210dc6788517114629ac02d8c5b133a0aec0fb83291289073e1f883f7076e)) (q (ReplayFast.packedGroup 6 0x30c83a8831116e203c4a3875904961114367870b171e2ffc17388dc84db009c1368023100e00c412580fb105212c41e48ab50fb23bc45ff8155115e0b9c46a43c9807e242422d80230dee1f4c707890d0d3a131c281850d09a2137c0dc8145121e033c557426d807e008c85280511062203c07dc167005e092c6ca87d90dc5009e274803f01f613fc013892f0f3e2422013c24b0062008c028845b0b0e242c25785510d4609b42d4890f0ac60cec414816701921f64371873301ce12041bd88d51fde177c461876b033e02dc01385b508e6211c3858aa500be28b420a87c286f70dec6d1433b80a21a8c257826d121e154412580311c6a2db46de88c311aa211c19d81b306f605846c140fb807e008c01c809301f612bc1e4880f0fe615442c386a304da38d40608b6d102a1ffc114880106f6175c01381b301a62a121e4c4af00720fbc01f802304963b8422289470eb21adc367870b17722e3c3a0814503720e8441888dd01660e621d0c45b1e3d013e1d0804e875b0eb402740c7818e013a02fc05f009d0c6618c804e84333e9c027412982520862129c253009d0f1e783804e8783296402743bd96f6013a1ddcd11009d0ece09486fc801f04a400743b182522b221d7c58b009d0eae53f804e874f2bbc027439d973e013a1cccfb9009d0e4e7be804e86b3333c02743439e62013a195cee7009d01de03b804e862b35d4027431194ea013a173cbc5009d0aa674b804e853b272c02742519a46013a126cd15009d091e690804e820704a408141338266013a11dc39d009d086e1d3804e82e705cc02740d78252035a0c1c183009d07fe1d8804e83eb0e64027413f827e013a0f6c12909cd06e6270804e82ff1394027417d8756013a0bcc393009d05de09489b282e305c4027407d80fa013a0a0c141009d05be1d9804e826b04d402741398272013a090c17f009d036e09480da81f7024c2a2803907de008c40888330496111477089470eb21b3c3858b8f015a1d0402788b9178a237a061c45b0126151401c8023093641d457c89470d6e1f4c3678e0f132603ec090804f02de030c26f8815049611145c7416f898e132440988530496111475a412189c23d1c061817d098e20d207dc6910d3a24e2061c5030a1212c40a287f304962ee2049c545007200fc01182dd1c2e229457c816b02a2059c0ae87d31016013c40787f508b6132402f86a30d3a3fc44084079807e008c049845d00f200e42a280c305ba385c4528af90eb205140a8815d0fa61c2c0278d7b09c2031c7a382290cb2258428f8d85037212bc35185050992213a061c54500720fbc01f8023018620c40218dff057603fc497849b01f641d445b87591f3628c438588a10452322a07fcdff0576064c25880430166117410c8cab0f62031c49888cb045215bc0cf8aa68187030c15d82df05a20b146ff80d59042208c7fb88328187161c2a2803908ba00fc06185510a16030472c8e2d03fe06340ce8acf102d030e06185450072008c1fa803f106602cc02184b1032639644e180951dde24d405f885111720d0c0d882331de22a44824806b02f237d2061c54500721174011849b01f641d457c87590fa61c2c70780c31cb21a742c0881d047e322a061c8351176064c77740798126117401f8023111201e440d8043096237fc72c809505762234285883b0ade0d0c261888b0a8219cc70785b7182101e601f80231112024c22e849d018603540a2815102ba013c41d84e100f202e403084c9163614147a3812110ea12bc348869d01fe15cc445888f111a21f42e885b70c2a21ca06ac023093a00dc064845d07ea039c45286dd0a72150444584af0a161a8c0b740c3807e222422e82bb05c2222c2a88ca10a15024e01183f5007e024c01b849d01862224442816b1ede110444590530aa22be437187891d123edc15d8c3f111d030e011849d006e00fc2a282dd18e222943ac814502d61c2c48f8d7b1dde22ca049c03f0046024c11480c3123e2214416826904ea00e42a288b3113a06c407d819d1242074c82483390682231c7f38922818708a401183f507de00fc24a844102ee00e42a28c7117ba1d4c57c87590f121c2c3a080c301aa013c0ac84d506461dfc7db84f30cf2176421184c10f8a1e5c2df8793033a07fc059804302f212dc10c8185109e09d441e4179925e09d445140d584521d0401f81f503623bc40e982bb033a07fc059804302f207b407580d511bd07fe4188275103907d60dc81ed106209a440f41ed8166010c0bc84b70f623ee445f41b9917209a449740c3807219fc16f80c282ef1104011849507de00fc444881b08be09d4059887502ee222c33f858503ba223441d84cd00c206145688127024201e41ac4177808602cc01f888908be12dc0bb883b030a2b4403c821882ef00fc01188890aa215cc0b284c100ba2da4713888d0cb219b42e28fca81270fbc01f8023012605dc24a84410372222440d88770b0e117c51480431076059426081dd1116154447685b10b5a018c7c386590d16158c4f0888d1662223c0bc8343164a1e0c1bf84d3009e144c4df8b0d1295077622083ef0cfe15043ab8b308373008c24a83ef0072151463887590e1606e416f83d30bee20fc514881e8373008c24a8c7115f21e2401f81b9116e207c45c858708be28a42a8883f03ba16c20dcc023092a) (q (ReplayFast.packedGroup 6 0x12dc71a8b6d120a181c46188d50b9e176c19c80d306ee243c33689b6810b070c013807901262c0404a890b08be15442c380b70b5216c413a857b0b8a188413488af036201fc0118035019235ec385870315d61cbc0618905010a1dac6f985df11a9030e24c816b18b502de0e1802700f2024c58080951216008c32c868b0d2e1a8c487890d120a134c25f80b7105200d4064849902d6253a05bc02701262c040e18079012a242c35189050d2e243425f8659016e144428980fb0e8a2a6c315833d0682230c0148898816f024c0e1802700f22c0404a890b0aa202dc48280c3005a00d42c78485115e08cc0a880fb0e922ad464589611132067c01488c282a3009c0498b01038601e404a890b0aa2030c016858f115e08cc01a8485096e006c00c858708be16c42d48b6d04ea235444c857b06ee322c2e287030c0e1cbc49540c3804e024c58081c300f202dc4828095121615442c3845f0046030c2428043096e163c45781b11de21c0c55a872f0e9203ec2d885a916da09d446a857b01a60ddc15685c513d103ee01380931602070c03c809512161544021858f115e08cc3458697121e24346b7837f167a19843d888c28187009c0498b01038601e405b8905012a242c2a8858708be008c24c816b20b2316c45786e704d225dc47685b11f0e1964345890d121e12fc7de40b78386009c03c809316020254485845f0d46142c2c08e2d1cb222640c68829033a211c01a8ace812b009c0498b0108be070c03c80230a860b7c05b8905012a20a401a849f018636540a281511dde06e406388af1e8e08a40d886590d222adc06ac5d1121d030e011802701262c040e18079012a20a424f8035016e241416f85430b0e117c37186e7156a290c6bd8e0f132622bc48684a7121d025601380931602070c03c80b7120a0b7c2a180231cb2010c258890d012a383c2db86730ade38ac42340b785be150c01380931602117c0e18079016e20a402180c30036035404b8b3d15a2026404f884700aa018c1148899033a0cfc2e640d58186007400c802701262c040e18079016e20a433f8023092e0b7c2a1858702b2135406a8989130e28a446a890f108e136c26088af09ea08cc19687868187009c0498b01038601e405b882901860564011802701262c040e18079016e20a406184d50cfe125c16f85430b0e03545148847098213d43c48787156a278c7788993131e22bc48784db11a9035616f8543004e024c58081c300f2008c11482691bc60df445740c3804e010c16f854301262c0422f81c300f2025c59e8ad1013e211c13a8531113102de33f8023092e0b7c2a180930b0e009c58081c300f200d40b5905901961fac457842111a9024e0e1802700f200fc011890907ee0fc45c08b2f08b2011c418892f213a103401a82dd093e150c48f85250cfe05ac3f58a3b075617444994027807e008c013809305be02dc407906f123d02de04982df004e008c05b80c320de03ec41690051209030e05b858701260b7c2a180270046202c40384970cfe0fdc2a98da7200a00b43f9816b20b2032c51d87fd179e200205bc09305be150c013802309361aac6388af90f121f4c7078993016e202c3fe8813102a2d2433f84410d0a173c19182a8816f024c16f80230936150c6388af90fa6264c70787590e161aac01c83ef07ea161c013824b20de0f2c5ff88b31246249446c816f0bc205fc34286548127009c01f8023012602dc497892110224014224816d0062092c48583f507de151424a907f01aa0f2c49689c109a6196445c82c5126e237c2f082a8816f024c013803f004612dc05b80310496030c48f844902da425448483ef0a8a125406a89c117ba196415d88cb0b92323a06ac3ef1dc212547b88af91dd5030e25b8023200a154406180d51fde2db446388c30d1605b446884d320fd0356061824b0062008c06a83ef1dc22be44a387590f121b3c385874111b222fc84d87a481ab030c802824b0046241446188d5089205b471a8fe7058a1f6432c8e8b1219030e2a89005049600c425b802305a2067c56c8905089205b43ec87490f12030c5b688d50e8241cc3858a2d0a0217b4457866d121e176c15440c38cb21a5c1e7833d121902de04984b7004e00fc011880f094a202c2a883ef007215142208b7d0ea61d6438580b7047e1fec01487ff033e38a4791881310021a5c5b64029896e02cc01440b7804600e4013880b088215141f78b7d0eb21c2c24a803f101e2f743a087ff1fde2002049c03f016e0354061880f0fe615440499037100d0356013803f123e20b42a88093206e2412061c24b007e008c224816d0f8220c42a890371052151483f849509a6270441b82bb187d02de01380231242204441984490f81009e01f84e9004e14e42a2854309fe030c05b892f00a2242a05bc24b006200fc011879f095e2424414845b0d46080c0b380c905ba243c3ec86e30dee1ccc578848108fa0dec46a8fef0bbe230c3b580b708e6211c02f806d2005030e01f90a504da242c48482d10675009e01f8023004e0aec16282d105be0b7406a80c304da0fd41f783cb101e0f2440843cb8072092c0aa806d088a257a1e4c4b10aa21a8c71a8b6d117d09b6852890b11863c9c48440d581aa20c2061c1b9016612c44fb80ef0946237c1d088dc804f00fc011802704da00e4049849b0d56) (ReplayFast.packedGroup 6 0x9c44480130046014422d88810066150424d907515f21f4c7078993111a223c26384df1f1a3af40a284b1114a206a009c027007e008c04a80850026222403c87f9088a00cc012887b057a0b1c16488791036222c0148fe71e4e38d443a888d110a196402d8245097e12547ac4025812a0214013801300f21fe4222803f11120aec011802510f20b4c16a881b111612dc2a885df16da183432c86a30d2e16d4442888d02da15bc19e9070804b009c0098095010a01e43fc82bb004602f4012888b1f12017c44284b102e205140aa817a82e3009c0098023012a021403c87f9017a00944458f8900be221424d803320ea251c3678751137e1504222803f11120fbc1fa8bef10ee0b9c067815100da0ee409884a909a21634447405f893600cc83a89470d9e2be43c4844502da379c33f81dd12522f8c27d888d107621d40b884bd17c1009604a8085004e004c03c87f9088a00fc44482bb004615442ef8fef1fee30fc6208493096e2214447865920d6206c0b58968802700fc012801305c20b1c0fb80b70352017c46e880f008a260202fc01303ee02f40d482c705c2009415d805f0b9239f415081e306aa2004144845f0af614ba0f1c2bb002607dc05e81a9004a0b84163805f0b920a841948e7d04fe30f401f80b7187e02540428023093a00dc1fa81bd0bbe0a1c5b9855d1882200c131826f0ffa205440586590d2e0dc43fd84d3102607bc6bc86150e720c4a02fc8110b82237a009c02500260aec01f88310fe615542c3804508be09ec53683ed11da06f441982c9104500960098095010a00fc011802503c620c42aa8023012a021401281e3047201bc019844500260aec125906b125a1d4c4a3816102da05541df83c315361b3c40b882d0112132422d8427084a017c34e86a3106a2b74419424b8046124c24d8495106620b431d822c83c700cc24e81671259009604a8085088a004c01183f5057600fc012849d05c2414c16381f702ce2be44a387890d9e02dc07d88b7117222ac61f8ff7117a3edc45940fb806606ec5b9822904c6095c06288a0816f15542ac892e804b20c440f85550376098c5b94013812a021415d80490026155407480b703c608a41378025112203ec0a2816d196622ca07dc57300b600cc22283ef004631b428b8541133a22e41a08dbf1175009600981e304de08a404a8085016e00cc222855500920aec07480b3004603ec01281b503d224b4249849508fa03c41198247047f128c46c423386fa26ba0f4c049016605140b6815519660a2c46c40fb812a021415d80fb0045078e05b80130aaa012415d80e9012a021401181e914c606b40de81a9034e078c07dc233028a32cc07d423380de00cc22283f517de1b2c49641e391560af445440fb812a021401984450166008c1fa82bb01ea03ac24980bf20d61d444a386b90d9e01bc4598929112102de009804901f602dc22f827b167a025c04f40b781f602dc0098555009202cc40884b714ca0d3425187ff057a200207dc0b70026155402482bb01d202540428023019e03ec13d87fd102201cc6df8c3f045a20544058441092a359207dc0130aaa012405982bb03d2298c0de81a901b603c425b8f28816f004c2aa804905760b2416a80b704f629b453181bd035222fa05bc8011a721ffa009c0490166025404283ef00460fd415d803f016e11dc009846b14c603d40788a9d0452051449785410592126c46e84a302a2203c6ff8f9901f505462228033157102de02480b3007e054440780b7031b015402d80150303069c45040b78576012401f8151101e078c04a8085016e063422280b300460604119891f092a1304835884f128e10dc3678929114108ce01984450046091c623806d109e021c26186cf1262251c650906b093624ba0f1c03f028a05b4659891e831b00cc222804901660fbc01183f5007e14442b983ff1142251c0d38ddd086e1b3c45b884f02c22fba0c0c033088a02cc1f780230d862d8c36a875320d6124c24a80f5123e051457b89f682a302dc02480b3012a02141f782bb007e008c1f68dff1142247c2b98441092a05440c08b630ea62ddc2a0892f096e0a5415b8931028a2da20c0c03f057602dc1f688a1009202cc02a805d134a213c4658f2b05aa24ba0a8c03f057637fc48f8049097e1304498884f052a151c49782d5119502de02480b3012a02141f782bb007e008c29c8559125e0b2416a849b11ba232c0d48a631c0608a402a80b7101e37fc72580fb923e077442740b7806631b40a2815505150256013803f07ee0fc404a9005081e156c44440958126009c01f8f890d6220c4170892e81270fc41fb8027007e168c3d084571111021615d8027007e008c44089090aaa0214414818105c20b1c0fb80050006011448588d5187a17247f782a11cfa201c0ed81bd120a124c1948287089205b448781e311ce3edc336822906ea279a042c027110200fc48485550092021448582c905aa235469c88c2810b02cc0138881009200fc48485550576008c6df822d096e2434482834d056e12fc33c856f1186051419e85bd057a2c9446a8449037a2d9c40340278386009c03c8093160202544858085058a0b4416e88d511863fa424240858126070c01380791602025448585510b0e117c01180b70b6216a4114826904ea22bc44c857b0362171404284851cb2)))) (q (q (ReplayFast.packedGroup 6 0x4c01f80230012203c022908f12120fd41f7800f123e12542208017106202cc013801900be213c0c28a291e56098449788b70a8219fc01483fb05161d4446e872f1299017e004803f0046004c012880f211e2424007891f0882005c418849507de01140b281dd016e24bc14a830b12620fb433c8a7300ba2282013c009007e008c0098025101e423c484800f123e110400b8831092a0fbc1fa804507fa2be43c48027125e3cac14a884f126219e45c64027801200fc0118013004a203c8478909001e247c2208017106212541f781dd0a8219fc2c2884f1bb624c41c588ca802f12541fa803720aa030a007c009007e0094407908f12120114009802308ba003c2a781b9012e384c04c80c71e8e228403082290cb2213c19f8017106200dc064849d02ba2cca00bc03f0012203c22e8025001e153c70988a10ae6031c1148045012e026402a908f12120fbc6ff83a305fe24bc46585410561003e01f8009101e009400788310962064c1d8400f8046033c004803f004a203c8478909008a004c24e80790a72145c2898541125e12bc202834d109e26c44654009804a004c01185550b0e003c1fa800908b6005c0138bd300be02444088dbf0b8a32943f9876b09a200dc24e85cf130502460078009002e00942aa845b0b0e009c2d882630ffa004c5e9805f00e60df401180cf07ea150424d80790fe612c414d83b1102a05142544079806e22d202fc02303723d1c652814513ee20443f98541006e2292013c00f0012005c1f7802307ea009400986a30d221a7440888151026150424d8e0f0ade1f4c3e68af9153610045bb8e17005a006420b87f3130e3b5426c87ff05fe091a00bc45b0b0e00942aa8013076e008c022827b16d602a46e383c70d5e374454686590d221a7427e80cf028a064c048843d0af601ac0d383ed03ca11e40d681bd061a005c47188bd126e0ddc2a0849b1495005e05e8023019e0fd400984d9070204c44dc86f70dea0ca435f8731053e00dc13f82a7104500262c380250d62155400b802700be011422f827b012e0eb46e88b3b013e026c004857a80bf009c32c8017001e0094011880b00f2017c3fe80af102a134c04a40af88821964011868b0d0a20442c28812812b003c32c80950882008c24a80250aaa004c1bf85d70ba2200440881bd05ea1a5c5b98813045209bc25f87fb09e20d0459f409580f2008c24a83f5004a004c4ca8d870f9605140b580950fe60e8c408405f804612542c385550376098c03e83c11032093411088150436200426985d703f241b40d38e66804f005c0078587004a008c1ed880b00f2017c01384d30ffa0f0440a40798882008c24a83f5004a004c05f80d30192006424788010fe62b8417980b300922be407887d3096e025440840278046003c24a80250b0e0f6c2aa801300be134c243881500f2009c57c86e30fa63a243f9809510220c2c61f40958cfe3e4203cc023092a0094009814502ca05ac27687f50fe602bc024828b074620044088377036a1504525405f8046003c24a80250b0e0f6c1fa805f028a05940b587f50fe602bc024828b10020e8c4c2881080bf003c2208023092a00942c383db0026009c57c86e30f123a2427c87f30cf219fc4098dbf1021009e2208023092a161c1ed83ef07ea155482983fb0fe61504408830b1b7e12dc61f860f102620542e78ea0802f003c1f7802307ea161c01280cf002e0f6c40584950882056426a80270ffa0df40398029026219e433f86f71026204457c8dbf20a61fca013c4d5092a033c1fa85870aaa06ec13185b1085610c468982250b9e0dbc3bf876915f21bd480340178046033c00783ef07ea00940098027007e196402f8079092a11040ac84d51b0e0c8c3c487850f0625dc57c89bf0e9a0fec1fe85110a82005c5868d65025a03441b985d90f921f1439086eb01fa13045b1805d021609541e740798aaa202c45980450151017e32c8023019e003c1fa8587004a1554009837d00e600a4405804508be09ec6e8805f1242150403c8ca9124a136424d898680f300940098023124615ec70781a70f96079439781bd129a236202fc02504f6117c02286590046033c2c38555002623b434586971c261edc4928923028a231c26c833d137100a624a805e801f161c01286b10aaa008c403804508be2dac0548659115e00a44828079075a003c02f8499105101e601286b1005224140228555015222bc2c3845f16d6196413d8a8d1ba20edc011890b092e017c1d780970d5a027c04d80098c6218bc59e800880bf033c0ac837d00e613545aa8131082e316437d4029804a1ac40228555015222bc2c3845f16d6008c6e383c70d5e1a4448580cf00e6064c48789f310510096013803f111200943fc807916022202012c03f004e2224012888b00522214257805f028a0554042c1b90741017e01f8027111200a4442845b004a222c2a885870d4616a42b180c1045212bc0498881006611141f7802300be120c24e847d103636f45b6883b10f61db42618ba713ee079a02fc22900661114835892d128e21dc367825d018a21d2014c027004a222c04988810066111401f8889004605b424a892d20d621dc57c89470f121b3c7db8be3111e176c34582a8804b00fc01388890026008c012888502da19fc2248a7b0dce36dc40d80b3200a017c4404025807e) (ReplayFast.packedGroup 6 0x23cc0118025110200c401482ef05f60c2446a88c31216125c01fc5d5134100a600488f3016600944408031089203d40778001063e128c51e88c311aa243415f84bf005222641b08273023e04e41f040298ade2b3402d819b0a2a1c72012c3051c15004e2a184970ba23024573400f828a002447984b1173a1aa47cf81b90292211a004c0250012003c358802900ae241422d8013028a05840b38155108e20a40dc84a0802700a4012800f0d6200fc485802300e223542ea80d300ae241422d85870012004c04980951052012402f88af036a36c204ac02f0195024e0118025001e1ac4014807111aa034c02b890508b600fc48585870aaa002400986590cce16c44878263053622bc258894d10521cd40178aeb1b2901c600780250d6200a402b890508b600fc48585870aaa00240098023012601c432c86670b62243c114829b0bc2119c258806d105200bc3708d9480e3024c00780250d6200a402b890508b600fc48585870aaa0024009802300e220a4017849f1b2a1b8c373897514862cac2e785d1121e1a4423385b100da330a049c2a30052009400786b10012059c41482f303d101c601281bd001e1ac40148057120a161c2aa80090026008c059804909620bcc14d80f1048e311c5b9890f017e01b41c084d9108e09bc4dc833f1131015e0148025001e1ac401f890b0aaa0024009802302da1124038867f14f620a436a805711aa06f41798b73045209bc5e1805b1131015e0148025001e1ac401f890b0cfe004c004816d0046112453d873701a625342ea88af17a2388c02b4079809202cc0d482ff1302172c704403f8052009400786b10aaa0024011803f120a05b42248071105201246df84b7069a2434461856f097e19e42de833d164901c6004844902da00a4012800f0d62004c011802f023236dc24c86e30dce25d44bb8bef1f6e22bc02bc3c1121d00fe014800f0b0e009435885550012008c22d8203018212bc61e86a3045a243c114826304de230c2d482af194a22bc44c83390ac620a40dc807100b606843894029801e0024012801300461114014803f028a05b40aa8057074620b40dc84af0741015e02b8009007e05540b681610046004c2228029004a01e441688b31242212c05980490472150424d81df1352236439980d3129901e6004803f02aa05840a2802300261114014803307de003c2c380250aaa116c5b081b91e8e1a7403c80b3009212c41458cb30a0a0bfc264884110a2210c42985bd0a82368203cc02307ea20dc41988350a82126c2e885b71c99015e004803f02aa05b40b081450046004c2228029001e161c0128555076e06ec131807d049a20645b98221043607e40d38ddd00060004024882d102e0304264812706ce0c3201fc023002600242228029001e161c0128555007e1adc835849b092a015c0dd826300f22dca02bc0230012111401f86b720d611f424084950936120c009802900660fd40128057117220cc490806f04720124607823311be0bcc123405780460024222803f0d6e41ac23e8481092a120c2498013005200cc1fa802500ae20b445980b3009229940378239181e08cc11f405780460024222803f0d6e41ac23e84830926004c0148033001e161c012855508b61a8c11680c1055e3294114881f046606e201fc0230026002422280290066009400785550daa2fbc02b849b092a00fc459881f117202466df822c807f008c02b849509361b540098009088a00a40078587004a155401f826301f601e603c85b108b620b4185892080f300940dd800f0aaa024403c81a71bba012441986a3105902460078587004a1554215845b0a6e17fc4904079801e0094131858712e623b42bd869d1241015e004844500661b545f7874d001e161c01285550026008c8358af90f121f4c02b804900f202440dd826301d20794179830b034e024c4b985b10af6196434285e31a2610d4110822503f20dbc10d83cd0646091444e4093885610c429b8221044a3f842f14091801211140198bef004641ac57c87d300ae01e43c4800f004a22cc49481f31f6e224445d88bd0aea1a1467f4079804a01240048033088a003c2c3855508b6017c03c85b11b7a08a45dd883e80f3003c00980230d461a7445c88bb0a82383a02fc5550376098c4b981e5207216c202bc009004611148358af90fa600cc5f780130052003c2c380250aaa207c1318057105a116c06085b110661964348869d0a822ba202bc009088a00cc5f78023002600a440f906b15f21e24007802517c63edc1e08836805300cc1fa80c9093a3ac4829400f8012004c01f8023001e20c40b3802f005224241fa83ef088a12747878e888053002401f800f106200bc0b380250026008c049804d0ab60acc4978ca7123e19fc6ca843f004f29ec373400f804a00fc00790451211003e012804901660024009803f004600cc00784930936125405b892f123e0e8c1578a6513ee062432c80db00da213c02b81811429003e0048033088a009401f802320d6251c367800f123e12c4013815500da0ec4043818900b2213a013c03f001e247c0048033088a008c1fa8025009202cc4fb824707460a2c17f892f11ba232c00bc5d50a1d003e0048023088a41ac4a386cf15f21e240198025007e05b45f189290a023edc45088b7126606ec2ca825700fa05bc1124009804a)) (q (ReplayFast.packedGroup 6 0x10e46c284730fa61f343ec879d153608d41208199033e18ac457889911860ca46718f20815f00c40148025001e00244798023013602bc485849f1b2a256437186e7087e112c3ec8a43121208a412085870d52357c4a188990aea24347fe80d5169902be0188029001e002447982931ed62424461844b0a7e093c0cf86d28137002447982e305ae242c7b588c2811b008c01280cf001e00244798d9501ce242c2498f6b1f3e230c81588468053009400488f300aa016442380b9031e13240bb4025801223cc012888100620234487809b121602bc01489050372060c5ce8f471f423dac7168909087e20a4461890d0ace093c16b865d20bd00a6057809b1216023448780251102003c00488f30046112407480bb01a21e243c385390a2a14fc288897514d6219448480c311aa389c06580591052211c42d84b7005103a6011808d121e134c22480af0136242c0128881001e002447986690cbe242448685511f76219441488d50932032c37186e712ea25dc06184f281a31124057809b1216023448780251102003c00488f3004602dc484855110ca235405d87890f0e25d453580c3019620a442d84b71f763eac71a8029121a16d446188470ade100a065c2cb1b6d030e22480251102003c00488f3097a109425f84c1178624344238241017205d45f0889881770024479802316fe2f2425f8499121a3eec41440b7889200c42b3824f170a169c3c487bb16fe28b463b40af8136242c046890f004a2204018800f001223cc01186590d4a1a9c34d8909120a2434225853f049e2e1426984bf17d9026e046890f004a2204018800f001223cc01185430ba2026c32c80af120a112475484970f0e024c4f1890915ce1a7c48640af81361964046890f0046174401288810a8600c4007800911e606e40c18b9d0d422424486844b0ace093c5c285b710ce3b5c0a187d30be2230c15d82cd1052124c05e817b11a9026e01288810a8602344878031001e00244798023013624140dc8183173a3d1c484843f0862093c33182eb02860b3441488d509460e7204dc08d121e008c2e880251102150c007800911e6112475484970cca388c3c3842905b20b344f1882911862354573885b03b20d7c486408d804a2204018800f001223cc011844d0b2205fc0468905013e242c24b809312121a4c2a683270b9e23540d982cd113e3654414885b0135027e347821881371644018800f001223cc0118543092e024c4848693064e23540d982cd007e230c17d8d5307d20f9444c82290652016c2b9819d03a1024e2a18567049e19ec417408d82fe1644012888100620024479804f03060c645ce8fa11ece12c47648ab311aa2424485890d0b9e10fc1668567049e19bc27b4025801e002447980250452097c13c826b115e242444c844b0ace016c5e186d50f7a0234485853b0b4e35cc33d890f120a34c4027c183009d023600488f30ab2218c4879001120a06e40c18506804b002447980b1115e01bc012890b15860c1c2ac890916e6218c5b8844b047a06b4299890f11aa31042bf83890cb20872012c00911e602c4457800f004600940c1885b120a125c046805f0cb219943388909205a243c486858710d210c4216844d198a036418a4025801223cc05888af001e008c0128905092e017c48485870aaa023432c86650ce237542d5890f121a10b422686530c5a0f9a046c00911e6003c011849700be242443488d50aaa112404a88291a5a012444c8b1100b608bc4618bc3058629ec36a405f8892159c11e853b0cf6419a012c06f001e00244798d31009e3f3c414890f121200bc2bf86630896159c11e853b011a28cc2ce400f801223cc0118145001e20a40a7816902b6241442381b9009e13245ce890f1212112c2b38025118601c4485853b05b616ec33185d100be0a5c114823d110202c445740718d4e12bc572405f8a760b6c2dd866310ad0096007882902d224140a2800911e6053c0dc8b9d1212159c225804f121e056c42384c90172008c7b5835d17f2048c485800b00ce15ac29d849f0cc6174444c8c51049216d451385a6801f051403f800911e602cc02f88c3001e22046968049004a06a42358015017601a2007c07112160024479805f11860bec007890901660514011824f012624147b384b119662434077831f0cde211c1758149059a128c46a4093801e2424127853f006201c4485800911e6017c46182fb01660514011815702c619ec24b8847039a0c7c46a84a301d501c600488f300be230c17d80b3028a3e843d88905063e3f2202fc00f1212159c22580b3028a0024479805f004a2204018853f049e067c038890b1f763e8448689050cea055c6168399057e2352038c19f00620024479802305b2219c721890d1ece241202fc00f1212159c22580b3028a00244798023092612c425b8469120a242c0ab81630cf614ec2dd884700be220480c8d2d0946226446a82490baa0b0c60c400f8166051400488f30046161c007890502ae058c4238029092612dc23684691216015c46185bb00be220480c8d2d0092155413c84a3113207ac5c988d50342002c218842d147a049c128890d06520a44473405f8166002447980230062150c16c803f11aa128c02f82ef000203aa02fc031016600244798a3d1a92243444c856f1599015e5fc82fb00163cea014c0b30012) (q (ReplayFast.packedGroup 6 0x2344828cb301860bec6a188c2811b19ec301408b801e201c00488f3005200d44149013113215cc70c890b0a860644059802d00460aec16682d9039637fc07a8fa911aa230c482849308da11a4251805709aa211c260814d01162424223867b143613ca045c029006a20a40078807057637fc482802d001223cc7d48e1912160b3446a84a3032202cc07a846905b2230c2368057108e053401184d50926007400c845f14ce40fc61384390a4e24346a586711b12243a014c00f100e00244798029011a2fd4485854301160b3417188d51052157c80988af113206c4792408b801e201c00488f3011a2fd4485854304fa00a404588d50abe22bc0d881d50332067c0ce88c3113202f41728063183e0d6c50081fa8117022c4828023001e201c00488f3011a2fd448584970a860ef401481b30baa227c0ea8c91033a20a48098898811b00a40078807001223cc484853f011a01ec2ca855f11aa06cc04d8c8d03aa22640cc819f00c6338c461828d017a0d6c14f8fbf0b9615da04dc00f100e002447982cd0596242c70c8484811b242429f8029001e201c00488f3115e06c411b8d7703a60aec0cc819f033a230c44c8d1f00c609c42bb8208811700a40078807001223cc5a8808f115e242429f8d770576026c6ff88288053003c403800911e61c343de8029120a11745a88197011e22bc4f68909046e243c2b3853f0afe167c32e8663121a38b448540298e162794575800f100e002447980230052242c70c8bf510522424223808b121e027c6028c91097e0aec16b890d0ad2230a045c447004612640078807001223cc75584d30cd2057c2788847097e3a7448640298e1a290c3de800f100e002447980230a86125c01483bd012e24242b384470cf6169c3d1898d045208dc2be88d5083a22ba014c023092e150c38589e515d61c140078807001223cc80d84d51052404c44c819d004a243425f8671192610542784025801e201c00488f3202622642b9802309aa125c38589e50e1a3a7442384c1029a13cc20a84470a4624242dd8c271185003e0118025005224140468881006202ec4858497001e1c2c4f28a2d17c5003e011800f00522414224808b118602ec485808d1102150c16c80cb121a009408c8829001223cc0188497007e235417780931212067c4b081d5046a06b410688ae8197125c2b68c8881770234440803100522414012806d001e002447980230196046441480b31f7612dc184890d015e24246cf8ba5121e177c32f80db0fc202ec07740cb811a220404588c300522414007800911e6008c16b82bf105223547dd84b70bbe24345d280af121102360458029120a009400488f300460234065890b1f7620a40fb81188197032c48485670116230c01280230052241426a8449001e0024479853b092e19ec62985bb0f121e1c50b89e30b4e17ec12481f7113234b441440cb811a022c4618029120a1124012806d001223cc01185871586155413c869f10d2242c81685b311aa036c21885630aea0b0c4b68899023222bc0d08829045e265c05990190177061c423408d8116230c01489050892003c00488f3004624340468909158609e4434890b11aa19c424b8c890586281c596408d8116230c48685bd0052241425f856f0892003c00488f30046166433a8577164a0ca41a48331068e211c4738899034e019c30d8d66811700a44828449004a01b4007800911e6023441482fb017622040d48d2d0092347c44c8a63121a016c2b9822904be09e425f8bc3115e242436a808b0cea37aa05dc00911e6023441482fb017a00940118029120a1354224806d019e003c01880bb121a3eec2e58d1f121635340cc8543092e024c44c890900b6090404389af0d9e0dbc4a98f7f0f8e099c0d888ae817700c400488f3011a20a417d8025004600a448284d5089201b4067800f0ade12fc05789091fea242c33885b719121f840098b250f06211c4878329137e061c3498d7107c902be29f8675016d02360148905004a003c00488f30046046424c82bb011a220417182cb1216235463989090ad214fc1278a1d1219023601489050046009408c82bb005e02f426a844900da033c007800911e606a468f890d097e30143c4878312ea26fc043812d00aa016c02c80f71132211c4f8835b08e638c2014c00911e602bc4408d31105200a415d81f70352347c05d4029801e002447980af110234c4414802f005200940368fcf1212112c04386cf14d6008c6ca808d0d4e242a05dc00f001223cc05788811a6220a40178029004a01b47e789090896021c3678a6b00463dac17c890b093e085481088d4815f00a4012806d001e00244798031015e20a405981951f423d9c485890d0ade16dc06180bb05760b3416c8cb311aa230c002831f108e130c06580870d9a2a6c3158329066e02d414388e6819702ec15d80af105202cc00488f3032a32cc7d0890b05b2230c18f88471ece24342db856f0a8600a420a844b12121aa46a98899048206743df40bb815e20a4061800911e63e844858f67121a16dc2a1803100520094036800f004602ec6c289ef010d030e00488f31ece24347d0890b0962065432d866f121e242422d8ab28177002447980af10523e844858f67121a16dc2b7854309620654059800f004610fc20a844b082e27b4484890f0b0e1aa45ce865b15ca) (ReplayFast.packedGroup 6 0x23ec2078453104d009e00984490046125c01380950ace14ec33d84530b4e1eec3da89e5145a278c8328d85165605140ab81630b6a16dc2dd85cf090e174427884bd0176206c41d805710f102ee1f883f7009a156c2078ca7106a20dc217842d0655025601384490046125c1f883f7012a0134358855b1a7a103c2378831019205a4017818d1631025601380130892008c24b88890b0e369c802802d103603246db81690dce2c6453d805b0cb221ac43a4027802611240118229017602543588587200a3f3440d86591b6e05a401340bb8452004c2248023092e0fc41fb853b0cf6114c124823d0176103c4d3855b0a4a14ac218887510ee3ba41d3887b02ae13545fe40c38ba2388a05dc81b103a12ec40f40958452004c1f883f700462224026855b193a103c65388dd106210bc08c81690162025445b86590cca08bc49988a10a9a14cc52d401388920fc41fb80090046150c00980c311f602ec32c8e8d106202cc025840f134e12d4292852b0862039c1148235048222dc45083a7044a118c06d83d507a203aa073c023018611242a18e8d1062002447d8031092e353c82b884f0f02232a061c24f011902ee05d8229018502ee00980bb0062008c24b83f107ee0234418804b081e269c25a85270a4a14ac21680e7028a055c4fc829d119600fc46e40e7804602342a1803108922ee44bb8ea91266153432a80cf09aa0dbc4d740c3802602ec22483f107ee008c11a824f116e20c42ca840f134e149c295842d073e0e9c49981570ba2199471140bb8a8600c422480090046114c08c81690286307474688fb045222dc3328595074e24cc29982a88027150c01884490012008c2c3900500263f7441381431fa23a32009d00508ae154c2c3854300621124011801314ba3f341148273017605a40a140bb8062207c40e806f00b6375c64540138a86112401186590d261a7c7468837106a134c25f8012804b003c0048023004a1ac42c38b0100a2154c8189005206e124c41988fd124220444458db702d2112437186e70fb225dc1148fcd0cb21a4c5e48936804b003c1f883f700120094304813d09fe00c405d879f0f42155c259891f11ee10fc217842d0826159c29f824f0006030c49180e3185a196432e88611249038e00488f7033e06744638e1b1139030e2ab83f10966104c0018023212a1e7c41680c9001223dc34d85c51caa11ec17e84cd118e280c42540bb827a00c41f883f7001223f4490892f214a11542568567089614fc12788330022102c00084dd10a201640ad86d30a42067c5c488cd098633dc49a4025801e0fc40048029004a02ec06188fd125e21442b380e31022423c0238e9d148e379444589350452066401a853f0cea30b2071c00911fa008c24c81191b6e05a437186e712ea25dc41c8eab1d4622e449b89350b2a01f40b7817f0656094429982268187008c24c83f100122cbc2ab84b30826000c00080c311f6203c42781191b6e05a40ba809f0dce28f449989771262134c58a40c38966155c2d18b2f0046038c32c86690cea039c08c8db702d2030c37140e7902a351440940e38ace155c1f884b3082600040018005005a0fdc3d085a3165e002401187eb01c6045440287f50a7e05d42a48a3d0ff6204c2bb83610aca08a410740e380461fac24c80091b6e05a437186e714d625dc6788bc919e6093c061887f111e1a2444640bb804a003c01483f10012008c05d8b2f0b4642542ab84b3104e1fcc418881b102e104c2b380310a7e093c05c80d5016e417c0a2882105fa0c7a06ac6590cd219d414c40bb804a003c01483f107ee002447e8833125e21445c080b30096103c25a8567030e12942ad85270a4a31144fc80ed11160bbc46680db0062093c82f86590cd2153449b4025801e00a41f883f70982009406a8833125e2e042078567094a14e42ad805902c6222c018824f017503562608b2f0b4642543f98831103601640b1824f0ace00c429f80bb8da614845c44025898204140148009004612640af80250dc61b9c4ba89771d323014279865909a2134c05d8b2f0b46155c06188fb013e24ca061cab50012030c402887f01a3093c3ec40c3813e2194447881511c606cc09d40bb8cb2037400488fd125e24dc22686750b220c9c329893501b218640808315068601f4408809b907222e2014c3f107ee10fc22387a1125d00960af8023093203240048c5b01c636dc01a80a5022a233447e88110fce222a007c009004623cc0078807004a22043f3804504ee230c8458a471052211c06481f7014a00a44858ac3060e1564484808310be218c4828659121e111c24c815f09a60d42014c0251102003c403800911e6011484588290fce230c13b8a47108e02940fb8023019216ec24f8029121214ec045890508ba2d440cb8a41173627b4457806b028e243c071838d0cc61ad2045c4470cf636645038e9880530094440800911e6003c40387e7008a422c41481f704ee291c4238023011e0ef42c3855510d2241426a83db015223542608659115e0e1c5874025801e201c00488f3005200b400d8035105238648098191121622642a18573033a022c04d8909011e0ef422f827d1dde241465e8a47115e0154423822b03a2322c1a580251219026e045800f100e00244798029006a20a480988991c32242c0c8802d00463234121870d1486))))) (q (q (q (ReplayFast.packedGroup 6 0x1c140a28aeb1b5a039444e819d0dda38f4087808b1245030e1328a11119210240f640bb845208dc12188b3145e2272046c0350046127c06484e3124a0eac06b808d11b2157c1cd88b3057206c4097807305ca1c3454888c71486122c57a408d806a008c24f81cd036619bc6128923028e022e74e884a803b003c012801307ee008c045853b003a10fc22a8431085e10b4405808d124a02ec0618217110a00bc2ad8537037a06ec46c88b30baa01bc11e80cb0a9a0cac32c89230b6e037a065c0c9070e1f0c695893a8187008c1278031014e196432a8359064e0e7c1b780cf11b222cc49d8a83035d02ee009808d124a14ec2f283f107ee008c29385e1081e0364416849f005e030c442824f028605140a780ba81870fc41fb8527081e20b401780230bc2236406980d90a66013475c8a5b1166227411e805b163225640a280bb87260502046c53b0ace004c2f280230c7a174433180a7042e2214046849f009a156c2f185f912a23272053c24f05d5023633180230ba214ec00983f7042e221424f855b0bf214dc3e981bb142e35cc459401d804a003c045853b00260fc41fb80230186127c046855b0a4e149400e82290176029c442802f095a039c008840b111e00042e8866309ba28ec0ad883a8177023429585250a4e008c04580c3093e14ec00983f107ee00d4065880b095a102c00080bb01ce20542e8866320ae073455b8a3b0ffe20040d881470e0207d43fe807d044d039e2cb80d18d2a0e52065c0c3006a008c24f853b0026112c175814309c619640a7815b0a9a24946a38854811b008c04580c3093e14ec00983f708222764634802d009a12b4442880b049e112c0a1814502b60232061c9a70026008c10b882d074a093c175866f0cc6030a00ec00f134e009404580130046007410b882d074a00c4127844b05d6138c33780c3906e165c41a401d801e156c0128013003a00d401780a6803b1494293800f0ab60094045801307e20fdc011801d00aa000420584ad110a202c127844b05d6138c4ac86590a9a249200ec52b0a4a003c2ad8025011614ec0098023003a0514046815b028e07c440583a7095a2acc3fe89a3102902360458013004602ec225808d109620ec2568ab3049e138c42a408d8026008c05c8a3d011a2214491824f0cde0baa046c4ad09b90076007855b004a022c009802318b61b8c00e80bb01a22214046883a8177202c3fa808d895a02e426e401d8046316c36f86ef0dc62ad42958525001e156c012808b0a76007400983f107ee02340f8880b1aee323425687fd0ff6004420583a71392001440180f90176045c05287ff19ee0d6c52740bb866e0cbc4098cf70ffd023601180c90896016458c8959049e08f41d388768117007400983f107ee008c407891f0566429422a84ad111220c400889d9081600c424f85250a56000426e884f00b2056c62d86e30dba1b7c3ec89bf0dde08a411a8241116e22841d389c912b223bc20b80f9136a046c26c83371266165c498401d80260fdc01186b100a2154c22b90311b4e4014442880b105a31a4249846908de00b42a1801d0452099c13988b3113a06c402d8573033a30940e8814502b60ca4093884a803b004c3588051110a150c6d3802d0aa640c4237846909260fdc22b8c69200a20b42c380231f9a2e4c32c8693124a174451d814502b6339c425401387ee008c24b8013003a022c046880f0d62161c2a984572062369c80287f918d211a4237802d0fe6150c05d8fcd1726196434988150ba228ec0a2815f19ce1fd205dc587004608a413382730ffa06c4612814502be1fd451e8127013315ec1eb408d802600740458023092e0fdc8478b0108b2011c5c08095111220c429c85250a5600d4046822904ca22dc0d8893d184a048404b815f01320184427408d806a008c064849717361fac0eb86650dc624cc20488b7036201cc44f848b0d7d022e0048805160223ea00ec0130012008c00e808b100a21fc22c8047011a08dc1218229115a28bc44b408b803a19ec29d80130046125c1f883f701162e0420789a70ff214942958431011a08dc12182290ffa1fec1d382251dd2033c1b788010366292a045c01d0cf6111c00983f70046009c22c8047012a149429580bb019608a4523808b1036205c11b814d103e030c204883681171354067867b088e14ec2b3849702a60d443f58c55006a2fcc41d81070212022c28e8e268197135433d84470a76159c04685a710361eec0a98e50817719ec22380230242025c1d58b9b013208a4030808d1076206c447815f0185009e33d84470a76159c2cc85e500461fe43f98027006a02342a485c30c421fac11482370ff61fd42bb87fd06c2019c0ba8595074e08ec10783e1037e06ac187409588b2011c20840278cf6111c29d856700461fe43f98813006a15242e187eb0ff61fd403380b90fd9007633d84470a76004c011849707e20fdc004908f009a156c14188051a7a103c65380c908da11a4218842f085a009c62a80c30dce205462d801d012a204c3448057064e13546ae8800812b002440284470a76008c2b280cb04522c443ff4057889a1a24193865301b2186418a4027885a10bc2188009100a1664011814502a6057c4b787f50ad634043fd896d0af21ff4118856510260d9431c401387e20fdc00480230026009c43f86b10ab6) (ReplayFast.packedGroup 6 0xec16682e3005e154c293852b0006203c48f88fb106223742248031092e02cc02584b501ea311414e8145109e13540368d808007004c012803b05c6004415d800f0012008c00188f7100a209c24b8031012602cc02584b51639000e01780250076150c00982e305b2000c00882bb001e008c026802d000a00040258407104220b43f9834f092e19ec127809308e6353c0a28bf9102d0136009802500760b8c16c80110576003c011804d0ffe231c4108031092e02cc25a80f5028a024a026c0250076150c00982e300220aec00783f1004602f402880151a3e015402f882d0fe620d424b84470cf600c412784bf186a353c290881700ce013202fc00f005e154c00982bb00a2347c2bb83f1017a005402a852b0a4a149c012803b0a86004401189a7096a03d46228c7b087e10c40a2885b00d2036c1ad84630e0207ec103822900be125c33d8a1d016e204a02fc80b12463ccc5e14051817a159c017852b0a4e004c012803b05c6004415d800f033206ac02689a7096a03d46228c7b087e051442d80db0e020144405889d109623ac018824f00da016c1998999176901462b38543004619ec26a80b718a61fec3c482430d6501362b38543105a1fcc40e84470cf600c4127805b0b4e1eec3da8a2d12a6022401087c6805f004c012803b05c60b6400181c300220aec00783f107ee008c207801d104220b43f980bd092e00c40178831012605140b18817063e34f4236846907b23cea017c0bd07ee00ba01dc003004a004c15d800f07ee002447e804d1f46233405e8051007624bc017c587005d00ee02880030026009402688330596237c7d188cd0022248440881690046126400488fd0576003c1fb85670a7e00ec05786590cd224d449b8d1f0b220c9c002842d082101460018013004a013441982cb11be004449080230932002447e88110576003c29c85530a4e1494295892f0ace00ec32c8669126e0e6c2a680d70571013600880031242002447e8811004a004c15d800f07e20fdc01180b3200a012c20789a7096a03d449785390a4a10b4078814510b6036c05b86590cd20c9c49b4003804a004400982bb001e0fc41fb8009004642543d085570966115c218842d0826000c000804d105a1fcc418882701aa093c29f85fd016e20dc0a2815702c625bc40b856b063e28f44128821106a18542de85f2809b003c2ab83f10966104c00283f70f42115c012801100260aec004802305ae0b2c028805f093205a404580af0ace14fc01d804d11fe19642e28e548117232c7f688dc809b008c24c85670a7e013401d405f918e3fb446c40518ffe3fb4400404d8bfa196433488651fe62342012c0130576003c1f883f70046009409e804d00be014424c888b0ff21e842ab84b30bfa11240b48457085e104c4478889000a000c755878912ea20e443b8bcd10f628ac160887880bf017c44590951035017e1f883f70b46156c2078832809b002447e85a310fd009600783f107ee0024012804d10fe0f7c413404d8046003c0128217092e004c15d83f107ee022c02686b10ab60a0c64a8d3d081e1044224881f08da11a44188431085a08f402f85670a7619ec2d3814502ae058c3d9896f102e1c542b58d01104a15e440e805b03de0804046c329066a18e441a408b8046003c0128217092e004c15d83f107ee1fe440d844901664014025840f134e12d407a8889188a149421880f1028a216c33d883b01b6017c03684d510ee13e42318789140a21d2012c0130576003c1fb82db059e02340288879017a009444485870aa600be22b8da71cba00141508d4d1a3e0262012c011001e0fdc00982db059e023402888850ff205a401788790046127c15d85670a7619ec012882f111a092468f81ab10e9009600783f700260b6c167808d00a2008c24f8011004a022c447408d801221fc460901d11a5022e2c8866f0b6e003c08e853b0ace008c24f8013059e037400882bb07ee014444287f910f612fc748875b005e05a42f0839b0f122a6c5c2805f164a392411488770652184c53083e10cae035c09a4051857601342ad81f71a7606a42cd40258cde003c08e853b0ace008c2e88ae70fa61f5450b89e50b3a15fc59480130576003c00488f7110a39bc459401180260aec00783f107ee008c27482b3097201448528455095a00444ec840b0a72149c292852b005a0014000801d01ce1374012813d042e2224447883b05b60b3c24f85670ba2198c43c887b19ee0d3c380888d0b6a21f42618ae7066e18543e68a9b0c510096007845507ee0fc4256840b0002004400982b30972429400e84dd13b2149429380e70a7201447d18025102224bc419893710a22334225824f0ace056c02c8cf7178624d436a865d13e90096009800f214a0fc425c8fa308aa0fdc256840b00020044159801d09ba2764292852701ce0014016852b0a72014427482bb059a0b8c41183a5106220dc40b88210e02112c12785670cc633dc1a788250b4e20d42da83371ead007600488fd10fe0b8c4134013801e002401180250026007447b82b300a2429422a887f11f6209c84e849f006a2014225824f014e138c33789010b2e23fa00ec00f004a004c1fb8023003a01fc5808459008e2e0404a81f1078a427429c85270a4a14ac064849f006a247c2b380bb011a105420d80c3116606c40978c250e16)) (q (ReplayFast.packedGroup 6 0x251c3da8af90f121d4c2b38443001219ec4fd8229145221142608b7f16c6051481e4025801a000c29e83ef0046126c82189470f6a1d642b38025005e012469883052116202c4fd822914c606640d487910b761ffa017c025001a000c29e83ef0046126c82189470f6a159c221802f0ff22214021819113f608a451489e110760154260875e804b0034001853d07de008c24d9043128e1ed43678af90fa61e242b384430066009401788850cf627ec2c28be30b3a08a4124823d111a216c2be887510ee0d8c008823b165a0aec1f0402f801a000c29e83ef0046126c82189470f6a2be43e9856708863d9c446866f0b3a15f40144025800600cc29e83ef0046126c82189470d9e2be43c48d311a5a00945f1806d113a092402d895a804b34b41828d310092000c01980b30a7a0fbc011849b2086251c3da85670886216c14580f508da3a0400789fb0452092411e80b11121003e011800309360fd446c8017118d0036001853d07de008c24d9043128e1ed436784430012003440d8827001e205c012882d005e1fcc01980590062013c41b86631722052c40f8229016100c60a48af6805f00944168009104e000c29e83ef0046126c82187530fce01140cb8dad10420de440e4025801e205c0048827000614f41f780230936410c57c87890ea6159c221867b09822dfc5b1814502c6015477b87f2801f002441380030a7a0fbc011849b2086251c3678af90f12110c009814b0452003c4168585106a3a743f9803317c608f4058881e801f004c0048827000614f41f780230936410c57c87d30b32063c007883515d22b9c2e78ec8801f063c26480b90d42003a009c0b90012209c2cc86590cf619bc41688350992063c007cf9f06ca2f842368e64801b000c29e83ef0046126c82189470f6a2be437187530ace110c00480c9006e003c17b80e5028a028c017800d108a21fc0128805008a01844f08229054a27ec67a801311ee131c47f40258012000c1f784430ace14f4011849b20861d4c17b803701922be437180e5005e211405181450fa6114c47b84c90026052c6c282490b6e225c5f088fe8027000c29e83ef0046126c82187530b32002432c866f11fe2f8444b8579189a0de4460400d80060fbc22185670a7a008c24d90430ea6003c17b803701922be437180e5005e028c0a28013004a19ec3378663006200f401a800d147a248c0278938801b00d4001853d07de008c24d9043128e1d4c2b3844300aa0004006875f098a1dec36c80ab0b762f9c680889d009e229a01ac855009e212a018c0a3000614f41f780230936410c3a98567088600c42dd8da10f262f9c0cc80350002003401d8e6d00c20bb4421403b8fea34043fd40359dee204c51e87f48063159c001844307de02ac36c877b098a2d8c02a8ef70ffe204c17c8ec4805f04440868b62804b003c00180370046032429e83ef0936410c57c87d30dc61d442b3844307ea052c5298f911aae3614114857d0ba216ec10985830f521b644838281002222cc02788bc8027008c001800f05ee051429e83ef0936410c57c87d30026052c7c88d571b0a08a42e8887b0b6e16ec447839b111a21e4344835f07cd004e0118003001e0bdc0a2867b0cc62214447804f13da053c22e87f8801f000c01b82bb05b60b3c00780250026221443c887b005e1964331888f0b22164a017c0030a7a0fbc011849b20862be43e985670886052c52982290afa00a435084c706be172c1c786348053008c001849b111a2b9c2e785d101a2223a009c2cf0576000c01b853d07de008c24d904315f21f4c2b3844303ee06a40098d1f0cde2b9c10a8a530b9e174446c857d01a2238a012c00f05b6000c01b853d07de008c24d9043128e1ed457c87d30ea6159c221800911ee21fc01488ff0cde33d46498ae714a608a401281a30ba20c0c37f80450e9e421c402402985b6002446080bd03520b3c46982bb000600dc29e83ef0046126c82187530e2a159c2e5836b05422114194836906ae225c472805d004a0a945bc82010cb2198c2be81ef1202188c4564025801208a41248303008a2012007c2db0576000c29e83ef0046126c8218af90f12110c004867b1d321614007887f1182211447f81a90639003e0118003088614f41f7849b20862be43c489270ace00dc33d8a530afa251c3da89fb0452161474c82cf05b6004400988791076223405e800f02ea13345f0887480270b3c15d81f70352347c10a88e080230e9c05881bf10f5003e124823110ee1f9c3fe4003801e0fdc1f880130576000c03f908f165e11640238b81012a4274205801d0a721494295849308da11a423780c30022159c01281f11116206c43b811d0cf60b6c43c8d4d10ea08c42d387bb13ca3a6441d818b07660eea012c011001e0fdc00184590026423c5978b81003a427404a85250a56030c02383f1081611bc236852716020aec7d180250c12121401488b9119a0b2c01a81b11a9a237c45187070afe133c49b40258026003c0018b81165e3e8c008856707ee1164847801d213a0254292852b0186011c1f8840b08de11a423685270a722c0403f82bb059a0b8c41183c5103e208438084470cf608dc6a688250b4e15e440e87b3033a07bc38a808d03f90046007800317022cbc580908f002624bc44482e31061000e00982bb001e00240118011004a) (q (ReplayFast.packedGroup 6 0x16842be87590e161d4401c83f501ba032424e8ded009e16944688f6b126e0b8c5ff812f191a238c45e8463114d004e00881b90006110c29e85670046002c2e989470f6a093c2d0857d0c0219643ac870b0ea200e41fa80090026209c32480c9093a234c2d2890103fe328a009c0110046002c001824f0c02196401c8567088600246de84b113ee21145728059097a1772008c0230016000c12786010cb2174c4a386cf088614f41f783f5001205443e18149001a209c6de8844801b008c00580030c0219642e989470f6a110c29e800d002236f47b3885119ea214a008c8330026205a006c4af1f423e7c40b400b8006110c29e83ef0046003400b800b111600443fc80331f862be44a387890d9e00940368035110a3e8435384af10363e7c0a78c31107500d6019849517c5009600580110ff2008c00183ef0a7a00cc7e18af90f12003444580170886027c4478035110a125433484d3004a13c440d84bf1f76223201ac00b00221fe4011800307de14f40198fc30ea6003444580170ace110c35384af03062b947cf84bd0ee620ea012c1691d550046006800b1116005c2b38003088614f41f7802307ea3864786881b1bb2032424e89470f6a009401a809f1736223c217845d110a19a4269859d20da15fc2eb801110ed00d6001844307de008c1fa800b002e00344458e191e1a376457c8789103600d443b8b51110a301425e84c1107600ee0c583b2806b005c006800b1116386406b800308860fbc01183f51e1a376457c87890ea2206c24e80c900e6033435c887b035a177c17882b901060e6c44283b5111d0096001844307de008c1fa800b002e00344458e191e1a37643a8881b093a03242b3853d045209947ae8c2910ee1694447809f0bb6035c03980cd0d7221ec0d682f1141d002e00b80030a7a0fbc01183f5001634c401283070ab217f43f48083026e3254299847316e601c411481450306054440a87fd0fe615fc01b8b78804b005c0058d31001a000c0118833004a20443f3804504ee065c0fb8a47018e0bdc0a38850804b000c0118017001634c40068833093a110c1fa9053128e1b3c57c86e30192166401288b9006a097c05888a304921f0a01ac1a704d602c401e82bb03ee0c0c68f80010aee302a012c0030046127422183f520a61d4401b80c9002e003411e806f0c0a1ae40da88de8017005c00680030046002c49081e1092a1d4c57c89470dc61e243678025102200cc5f1802f114634b413588330162026a017c44307de09243d58f5d09de0312012c023000612543f3804504ee23348458a471066214401b80a517d1002e2b38003088614f41f78023060e15642fe8c95004a00bc8218af9128e1e243da8035001620543fe86690afe1672005c559060e0114736885f0016196477b81451f02048201ac0030a7a0fbc012802f2086251c3da8559060e32542fe85670886202c49288b3008a15fc630885e805f000c0118495093a20b470c880a804b15641838c950bfa159c00184430a7a0fbc01180331f86251c3da8025092a2494459823d13210096011800307de14f40198fc30ea615641838c950b32009462086590d36052c2bb8229049208f444888bb1166069c10480551bbd0096011800307de14f40198fc3128e1b3c57c8559060e32542fe85670886173c2998b73174208a47ae8c29004a00bc334857f116500be001803300460fd441b8925114e01246b580c4804b159c001844307de00cc29e8c2900463d747e189470d9e1d441fa80c90b4a249441c88bc802f0034001844300460fd400488fd10fe156400b8827093a414c57c86e30f120094402802f11ee3f747518db71d5623fc15d89010d06176c620402f8012009440280030046005c413849d0ab212bc01780bd0b920c040d48f7506aa184444b86590492052a017c4af0012009440280030046005c413849d08860fd482989470f6a2be43718753153600dc06485670a7a0fbc46081f705ee34940728145108a38b426488ff15ca16f471486590d1a0a3c2ce89010c861892012c0030046002400b8827093a110c1fa905315f21b8c01b80c90ab2011401288f7095e10141a68845118207dc4894025808a000c0118009002e209c24e844307ea414c4a387b5006e156429e83ef004a05140a9815f108a01844f08871045222b47ae8bdb2002196447f89010b8a176c0e78606804b000c0118009002e209c24e844307ea414c57c87890dc600dc2ac83ef18b63aac15d8303120208a42ed8cbb1eb9005e2ac800308860fbc0048023016612dc1d1830b0092051400b88051cf23e641f6829511ee211444b88ff092a01747c240178746051400184430a7a0fbc004802300663f0c4a386cf002e00d447b40178046000c1f7853d00663f0c57c87890746051418584b70886002424a8ea31d5623fc73f8900801b159c00184430a7a0fbc00480230936410c57c89470f121f4c36787b5001a009443f8049005e2014019801711ee19ec4fd8be30b3a08a4124823d0afa225c45681a700fa298c20e82bb165a234a00bc0030066002400b8145006b27dc0c4806d1862211200bc4b1009202cc011800309360fd400483b119660a2c17f88d3002e2302017c049000614f41f780230936410c3a98009005e23dc6ff819308ba0bfc70988c106f2225a017c0030a7a0fbc011849b2086) (ReplayFast.packedGroup 6 0x25c00585d3128e1ed43a8872f0072159c221853d07de18042ce885d045208dc2be889715be22b46b0842d083a209c06c88d3019205040d982cb06de05bc15685d7120100ae012800b0006008c22e81b90a9e3d1c063865904521802012c00d00120094402802b11ee00bc47e84af0076209c0598043032604a201dc025001200bc47e802b11ee008c001800b0ba61d4c29e83ef007623040cf82d71c520bdc85588fe8077000c011849d004a002401588f7005e23f4257800d100a033c00585d3128e1ed457c86e30ea62a6c01c8567088614f41f783f50b9200ec422814718b6038415d8c8f0c76196434688ff0b3a2404261864316c6044c313403b8b9212bc202800719d900be0068009004a201401588f708ba008c001800b0ba61d6438580390386159c1f785e51b9623040178827003a04bc64682f7115a225c0a3807b04b60274422402f817a010c2dc80db138500ae0068009004a201401180030016174c57c87890dc600e4221853d092a1354015901b0cf6314c4138043170500ae01280090006110c011800b0ba62be43c4849509aa301c42280b907ea1dfc0068805019e1b8c01c88fd0056209c0218185096e04a2015c15319223aac07082d7059602ac2ec878d0dad009601180030016174c4a387b515f21e2437180390ace110c29e859907ea009424a84d50efe301c01586010b4227ec5ed86590c7e011c01d802f10a2214c6f68c9110820aec2b4403b8006110c011800b0ba62be43c48025092a135460389470f6a159c01589fb0a7a2f6c300865907ea1dfc2d0863f008e00ec74e84bd08e624d46028fab1069011e00685990fea20444098815017217141b284cd19aa313c70a80670af100ae00184430046002c2e98af90f12009424a84d5180e0034121802b0fea1fec05c8067008e1fcc0c38d49147a12f440986751895011e0058237001a00ac3fe80230006174c57c8025092a0fd43bf85cf0dc600e406e8c9101ae0aec1658a61100100ae0058243046e08a400184430046174c57c8789004a125426a8c070b32011c602802b097a157c01d883e808f011c51480611d3a291c40e85770569011e40b9013107900be40b8e1910a100ae01280230006002c2e98af90f121b8c01c84431922301416584bd098200ec42140258046033c00680030016174c57c86e30072004c11b8243004a202c459889d0b2a157c03d901311b2338c41682cb0206127417b80e5028e028c032884a804b002c11b82290046033c00185d30ea200e40e1859907ea0fe400b819708ba2d4452689ed15be22f440f806b087610e421a84d9093a1ae47a381b70d4e158200bc00b048608dc114800d0046000c2e98af90dc61d6401c85670a7a0fbc3fe87fb002e1e442da8025102212bc7b58fa1026e1a9c7cf87ff0fe60aec3fa80a5093a0392012c0030a7a008c00585d30eb2159c1f787910b6a00343a980391b96324c3ff8813017a06ac1ad8de918a21a8468f87f307220aec0a282f6802f002c11b800d0ffa165412187fb0046000c2e986b70072110c29e83ef07ea147c0cf81c9038a1ffc0158f6b00d620442318da11001004e00680230006002c2e987590e16251c3da8039088614f40098017004a06640cf87ff1ed6204467a8bff102611844004025802e003401180030016174c3ac870b0ace110c29e83ef12c21e4415d8af30b6a04dc40840178046002c00186010cb2110c29e85670ba6251c3da85a10eb21c2c01c83ef032e11745a88f4713da10e456f8271002e067464681d305762bcc0d880831171005e453857f1121004e00680230006002c2e987590e1600e429e85991016004463381d3057606640cf819d118e22741ad8d1f00c64222008c1b3036223642af88b2801b008c001800b0ba6251c3678af90f121d44221853d07de0fd4004824f0c0219640068011019e01b401a81510f8629e478489db11ee051441688d900b622cc177889d072e09641f44011801a000c221853d0ace008c00585d3128e1ed412785a10afa180432c86cf0ea600e41fa8009002223dc3ba8495005e3b0c5ed866911fa225c42288ff1202176c1b680b900ce13340bf865517c204cc0924011801a000c221853d0ace008c00585d3128e1ed412785a10c021d442cc83f500260044064849d1bda169400b809f124a23445ed82fd0ad224e200bc0130022002c12780030a7a008c00b87750b8e181446f40178046002c001824f0c02004c00880c907ea174c3a884430a7a159c4a387b50b4212742d2800d0afa19643ac870b007224844928bff02fe0c9c46c4013801a008c0058003049e180432c85d30eb21c2c4a387b50072159c221853d07de02cc42d8013002e24846e58cf517fe231c49188d906be076200bc00b049e008c00185d3128e1ed436787530072110c29e83f50eea12540178ec317b6228c49a812b10a1004e059800d0046002c001824f0c0219642e989470f6a00e42b384430a7a3eec7d585b50b92221c0cf80e317b6233a008c00d0046002c001824f0c0220b43ba86691066027c41b400d8046002c001824f0c0219642e987590e16251c36780390ace110c29e80110026060c00b800d00b2177478484bd098600840388ae50276074c25882bb1f46066441a8d1f1041005e011800b0006180432c81b903063d1c21884430a7a159c2e989470f6a)))) (q (q (ReplayFast.packedGroup 6 0xb401c803310fe20142aa80a8801b1654001800d002601f411d896d003600ac1338cd7044614ac0fc8b93085a0944017803900661fe2017c02b1726116c21f8003004600bc3fc87fb10161fd42b984c100ba1772017cb9308b610fc00183ef004600bc43a889d107a151424a80590982058c4a585dd09a6158c7a988a6805f0fbc2b9805b004e221441d849509822b6c835402787de009a015c00b00060fbc01188a1101e222401980278a8a067477089790f8d006e2ca801300fa25b4006800b00060fbc01181ad003600841d3822904ce2284407888900b6111400bcbd51dc1004e006859500060fbc0118013035a006c010802704ce005c66b843908622e4c47685390a4e00ac3fc87fb102206cc2b988011b96087c79e87fe8057000c1f7802307ea11141ff8af9128e1e243678035005621d444e88a3173a065440e82e3028a2292015c003088a016c0448087048205145ce8884804f002c011800307ea2284407805b088a00944188027123e12540ab89ad15c1009e2b9800b0006008c6988f671f422224498892f033a16dc443402587ea1274829814f1359004e01180cf001a002c00183f500262284407805b088a00cc03686bd0d721b3c3c38751010e00d43f2814f123e222469888308027008c067800d0b2a000c1f783f504ce005c009829308b61aa45c985af0a7214ac2bd8cd71ece131c03584391e1a140c01286b909261fe43a89010802f099c2ca896d0aaa10c45c9401384ce008c067800d0b2a000c00b806b086223b401288850882004a012c02300060fd401c86b90ea21f947da8c70802f099c01180cf001a165400183ef07ea335c1c1852b0a662e4c21f80130072151423f87530ea22be43ac86b90e1601b43fd880b100206742b984950efe1e4c0ea85d50b6a0aec73a88108027033c1fa88850ff21254019806d152641aa006c59516a209942af807b12da335c0d6852b001a004c22f8b928027008c067800b00060fd448f88891142237424a84d5007215140ce8c710ea21d644ca870b0baa175c0ea892f12660aec2fe400d84ca165403d8cd7035a25b45a8800b0006008c1de8121123e22244508013092a00e42a2819d057629a4638400b804a00bc0218017001a0aec015800b0027099411d8097173610bc216822307c204fc18d81f8801700ac00980270046000c00585d30eb21c2c01c853d115622440d9819d0e5100ae0098027001a005c01780250016404c13880d9173610b403b88ab0596207a009c00d0576005c021802f0046000c00585d30eb21c2c01c853d0b3208440d882370c02074c32c81990026018c138820907d60d8c2bb4013801606c400180390046174c3ac870b0a7a08dc0e9819d005e004c3008669128e1ed42b389fb004a00aa013c00d0576005c021802f004a008c001800b0ba61d6438589470f6a00e42b3853d03ea009c0d882370c02004c4fd81d30cb219a40ce83e904e200ae453809f1145009e01780170abe00ac01280230006002c2e989470f6a00e42b3844307de22cc24a8027112221747a18669008d009e01780170abe00940fa800d0576010c005901304e2207c1f082d706b622a2006c0170056010c01780230006002c2e987590e1600e429e85991aee3234006855f11662244809806304e236b440f800505ee057c104883f1d3a15da006c0230006002c2e987590e16323401c853d1aee009400b8097008600bc00688ab112a232411d9013085a03640a0400d8006002c01c80230ba61d64385853d1aee009400687510e5e110c1f783f501a629e40d98b2100ea067c3638727004e175c02082850555009e0178025002e002c00180390046174c3ac870b0366319c1148b9b085e003429e8d7707de0fd422180d314f201d436487af1642147c6d08c8d128e1ed42b385830b3a196401383a7008f22f404f88b8804f10b42178017005e009400581c30a6607041ac8077114e404c06c4017805e009400680230006002c2e987590e161d4439780390a7a16641fc80271aee32343fe87fb0b2a01f412c8ce308c60e9c4018801035a14d4069804118ce205400b8465062101061c28b1e804f009c0598043005e0094006800b0576010407780f50946001440082cd057e204451587fe8083009c059802f001a008c001800b0ba6251c3da80390ace0fbc25884b708da202c4088f431b961fec6a687fe804f00bc012800d0046000c00585d315f21f4c3f98027102a01043fe859500fa08ec023881100920b5c16587ff1002177c0df8701044d01260178025001a008c3f980030016009c40a80410ffa08ec03e85950192174c3ac870b0ea21cbc64687fb19c6118c401822710020e140d68b1e808f0b8c33185d11f21009e00687f3005e009400581c3013e013c408880b05c6009a021c02f004a003401180030016174c57c8789088605140c1885b024205d43f9880b0fea127475585c30077205404f8810805f009400680230006002c2e98af90f121b8c01c81c308860024402802b11ee12540178145167a05cc7558827108a240462d8e990b2205fc00e82cb0cb2176c25588d2805f00240068805005623dc01280230006002c2e987590e1600e429e802f0cb219ec33488fd120216440bf85db0caa0aa40ff88ad11a608dc3248c0100861ec4460402f8046000c004800d100a00ac47b8495004a) (q (ReplayFast.packedGroup 6 0x251c36780590042004c1f78d311ece12c47d08889126227e4497856f1b96232a012c00b000a203c006806b00de22dc2ca82530476040409f4021828a2bdc0c140178016000c011849b093a009449740138016001440780590006111400683ef004641ac3a98af90dc6004c4188f67126215bc7a6401380020fe406e815b00a63a240d281f6800b003400580030046404c1388831019212740098889002e0014010802b004e247c22e8b5115be22dc035905c805709c40318e9d06c2293a013c00308820084005800d202620c401b807f002622240268af90f121514011849d04e20fbc427815f09823a64452894b180a196415d84d1012e25bc1f583e9062e0402010c0030016004c4448545001a404c4188037004612741f78145032e04840c5891f09aa3cfc42740178006002c0069013106200dc03f80131112013457c8789004612746d68cd3032e0484427891f09aa110460340138006002c0069013106200dc13880630046069c0228ef7060639b40a28307114a1504497400d8016000c006802d007200cc01b8013002e203c444908b1061005e0098003001a00dc0198039005a0fbc01183f5002e1fec3fc87f30ae6006c7e78ac30aaa09e40f5880b10222c440cc84410a821ffc1fd85bb0f35005e2c380130006003401c802d07de008c1fa808f08be09f45c98a470a72155441d8875110a01742b984950882130456d83fa8027000c0068037006600e400583ef0012008c47d8897100a21fc41385870aaa15cc22f83db04f628a42d688ed0cb221142bd88fd00ba1a7403c854111ee230422084c10b762d8c3ad400d801a002c011800307ea00240098021002e009c47d88050b0e155422f83db04f616b447686590af623f434e8ca9093641d447b890115f2110426985d10f1213e43bf8145012e37d2013c00d0026008400b800b00060fbc01183f50036009c450880f0fce011413b88cb148e422c0d0884f106202941a280c906062bfa013c00d0026008400b801b00060fbc01183f50b0e3f3c561855504f221a45c9843f08be10b41fe8811101620043a880d30baa143c4ca87ff09a60be40d48815139a347c2998d4a8043004c006800b0012008445b88ad0ffa22442b9819d0055008601380210006151400983ef0012008c0398047033a08ac0e9870b0eb231c423f8e170936125421f804d0096201441388fd11ee2cf4655850a809b008c0018c71092a126c2a28e1700160fbc407892f123e03fc418404b877a012640882931015011e00580091142225c1de87fa804f004c006800b0006002401180271142225c3fd8891011e0ef444e80cf092a4172013c0030a8a002c1f78009004615cc0ce80270ffa22dc456802b800615141f78023011e2fd41de88b31172125483a8dcb0ea62be44548c930dc622ec80d8c27103d009e1fa822b0362364c0e9848312f5005e005802300060fd4004888910fe1fe443b8587011e2fd41de827d110a222c06784d5092a110483a875115f203344ca878910f61744603888f10761a4c328839b06a5004e006800b0006008c009802b004e012400b804711110126013802b0026000c222800d07de008c1fa88751122151477081b1046a257c3a889470eb21ae40a286cf0e1602fc06480891b52418c40e80590576224c059883d063e2a02023c003088a008c02d801710ee08bc04486cf128e41ac24d84950087222c017c2931109005e02d844507de005a013c02b001a000c011802100de21dc01388908057004c0018445001a002c1f7802307ea006c8358753005601bc03688b711223f3c561827910d21eac45988b91156130425f85d50a1e20fc45d88a902ea0be4584402b8046000c2228013003641ac3a8800d00160fd4015805b1142224413c802e8057008c00184450026006c83589470d9e1d44006800b07ea0224043822900562284448802f90d2369444a402b8452008c0018445003641ac3a8875300160fbc1fa87ab045e22dc7e78ac310d222cc45c88ab09d6175406989948037002c00180230936125424e801b125e247c012cfa11061006e0118003092a126c7e78ac31241004e0018445001a002c1f7802307ea002447d8897115a08bc02d806f01121b3c4a387e520d60ffc43f849b092a127429c88fd11ee0244413400d80060fbc0048023001a225c009801b100a111402d802b0042009443f80178482005a012c02b004206b4004800d112e006c402805b00061114009800b11f6165401183f50aaa098c5b982bb005e1624112838303f2234c10d83a9004a240441385d705fe0c2c46088fd0b76150424d8e4c805f00ac0d6800b0012003447d82630aaa2dcc15d80030036201422280130b2a008c1fa8431086a01f447689730b62344c47e857b0b9e150424d8e4d0d3a113c47b402b801a002400d88050026225c00588fb0b2a008c00183f5004e21fc0dd855504c62dcc15d802b00d610c421a807d11da16c468980cf11fa19642e786bf123900ae004800d0046000c009889700362014013887f0376002c47d82630aaa2dcc15d859507ea1624112838303f20dbc469821b0752034c03689010bae3c0200dc00d0026002c00488fb0b2a008c00183f500f609a422f838311da234c47e80d30a82126c2ea90750ea22be44ca87d309a23ffc546852910fe16c432c898c8027002c00488fb0006) (ReplayFast.packedGroup 6 0x23046ca8e45028a21140a380c6800b003400183ef00460014007843f088a106400b80110026023c7e786a90fe61fe40598195096200e46e5850d0ffe11cc17d8d4c80270044001800f088a004c006880b202620b2008c003002e150400784450046004470b40178006003c2228013007a0012007c013000a000c1f7801b0ea600a400780270a8a005c416892101663eec7fa80e3124638a446340178006003c0138039005200d400b801b128e1b3c00282930d5200bc4198dbd10a20164018400f8052006c57c87d3001a001413985870006008c2a0849b001e116c3548c6f1abe3ff40158835106e196c574402b801e0034002827318de161c22d86a91abe3ff44a18563004600bc067808f0006126c00d87510ea60fbc1fa8195096236f45ce850d09a212f44ca8b630ba2205402c8854801f008c001849b0a8200a400d8af90fa6004c0028587001a20b46968885001e0aec16682d911b2231c1ad81ab016a347c14389230c3a194449285d10cb62b9a007c00300260034014882d1a5a221401c90131016150400d87590e162be43e9875100460fd405688b3001e01ac03e802b019e1ae2015c013001a34b444280230006126c0028587035a06cc4e488d905de0834491861d169a19442e88924801f000c009800d005220b46968885007200142c3846319c6003c146835b035602d2014c01b0eb21c2c4a386cf15f21b8c3a88013001a001413985870046000c1fa80c9093a00ec2a080110052010444282e30056020405681ad074e22ca020c029000600ec2a0803700260034002827307de008c43488d9001e0b3c6d080bd05f239ca014c01b0076004400185410046127406489470d9e2be43e986e30ea2003400282730b0e0fd47e7845b0d5231bc0178d5f00563ff4014888d0cb6223a008c0030a822be43e9800d000a09cc2c380230022023c7e7845b0d5231bc40987f91abe16dc1718ffd1b0a196c40a4011802600142c3800d1016018c008888507b6069c1ee8ef68023000c01b802301922be4371875100260034002827307ea0b8c0088d950d72051478d403b8026001401d803d802e023c5fa89208077000c013854500461274064801b128e1b3c57c86e30ea2004c00283f5005600bc49085510d4a219446c82cb03660202017c1b903062e72015c03d0f86071c61940278026001401389211f9e222a013c013000a2b0c017401b8046000c1fa801b093a414a00dc00307de008c00d906b16ee150401a80168037004c00280030046126c00d8035002e00cc3f28042802f004c02480048027000c01184950882004c25f8021004e00ec01a802b002e2524406403b892a0fd48298949180900ae0118003004e009422080130042001401a8811102a00ac2a885fc806b00140068bf5202620ca015c0230006009c01284410026008440883090fe5009e01180030882004c01084bf0ade1254002800d07de0ef400b87530ea22be43ac8b630e5e1e243858055101a00d402c802b06c200ec0ba80268077001434986a5126d00d600283bd007500ae42a809f10a1009e00283bd001a09cc00183eb07ce0aec0fa8179089a08ec0fd8205034e009c44788bd0a8a02b2013c0230ffa200440180351029005e01180030882004c0108495000a31c483587f915862042009c0030882008c24a800d000a09cc00980b906c2019c00b8027077a05d4409811f20d615ac3a888f10e5e00ac1f583e7057607d4226823b11c224e445d803581a606d4020402b8046000c24a8441001a001400980b900ce005c01383bd102641ac57c878906c205d409384bd0cb21a4c27884d31271009e0068005002602e4033801704e6000c011802510262fd422f90130316019449a8adf106a03dc03580a11e1a11444464025888212541fa803320d601b40ab878f128e1e243678034802f0d8434f8575099a18cc1058e15064a0492009c0030882008c24a800d000a09cc2c383ef07ea004c26a80170d3e15d44a185ab08be14e41fd8af9128e1e243678c07006a1fd200bc023002613540018441092a0fd44298c070f122be4638906b15c2414c4468813005a422c41a4013800611040118495001a0014139858707de0ef4009881310a600cc835805902c613043a98af9128e2d8c3c486cf0ac62e645bf808709a2134c32c806f127216ac45d8527073d004e001844100461254006800504e6161c1f783f50d3e15d41b18633128616ac21685390a4e15441fd835915f2187c371878902f20f8c1f382bb028a216c74488331d5220da002c00b00060fbc0118005101e11140198013123e1254835875315f2251c3c486cf006a005c427805902c613045b1808717862e642b7806b00de08a426884d3126222dc01289330b2a216c02b40178046000c0058013123e00144078445092a41ac57c8789128e1b3c01a800d0172019c0ba8a3d1262005c49780218ce2161200bc00b000a203c009891f0172008c0018445092a41ac57c8789128e1b3c01a8175001a019c51e893106c2049c25e846908e6005c418809f1f5624cc32c8f92802f008c0018445092a41ac57c87890dc6002c0b48e891d222dfc15d8f73125d004e0068ebb0016001440780230006111400b906b128e1b3c019884f00b2008401881b9002620c40ad8087178608a40124013802e002c002880f00061114019802320d6))) (q (ReplayFast.packedGroup 5 0x196404b814511fa17545af40078016002400288fb001a09bc0d385550006000447b8441004612542c383f515c21d44003880508be0f6c0228b3b1c2619640f2806b028a1234782400795f21e243a9800b0012001447d85550006000447b84410046125400683ef000e23fc2b784bf004220345b188fd1202015402c868b0bb6076c1f98844800f000c0028009000223dc220800b11f6003401185751a1e33fc422865909823d02000c00b0012001447d8587001a000c011845b001e2014019801111fa150424d907515f21f4c009800110fe15542d685b10aea196434888ff15ce174448040018046000c0028009002223f424d8541001e2014019844507ea070c0008145002a27dc0c4806d1b222112000c0050012008c00183ef001623ec22d800f100a00cc00888fd093641d457c87d30026006c46080bd03861d443a98541088a0fd400080150962009c00b8cb301e6001c67b88ff0b6e324c01488d3094601b40a881c50d7100560118003000a002400888fd0936003c402803320ea2be43718827003a316a000c0050012008c00183ef001623ec22d800f100a00cc00888fd093641d457c87d30026006c46080bd001a06ac0e183f9000211ac258882700a6056c00a8067108900060028009001e201400588fb08b60004413814f02b606e453b884480030014004802300060fbc00588fb08b6003c4028033002223f424d907515f21f4c009801b11821504222800d0166009c65980f3000e000467b88ff0b6e00a446984a3029242844224029859a3682013c0050012008c00183ef001623ec22d800f100a00cc00888fd093641d457c87d30026006c46087590e16150422282bb05d2234c0d986f31b41006e6e58d430ac63d8200bc02300060014004801111fa126c0078805006641d457c87d3017e034c064848f11a6209c57a80f305d22302009c02300060014004801111fa126c0078805006641d43ac870b128e1b3c3a88541088a002c47d800d07ea09bc12e887f115a01bc2f380ad13b6051415d801d017e12c4079401180060014004800f100a00cc222800b11f6161c00683ef00460fd42a884af018208a4137825d10fe22b42a28ee100de1d444ed895f019e0514042400f8016002400288fb0b0e003413a800f158a23f2007c003000a002400588fb08b6003403182751e16209c01b8023093a17942a0907515f21f4c008887f003a003c2b185191f8e250a008c003000a002400588fb08b6003403182751e16209c01b858700460f6c02286af0cb20c0c0a28570801f000c01180050012002c47d845b001a018c13a8f0b104e127401b907515f21b8c1f78dcb05c6) (q (ReplayFast.packedGroup 4 0x1a5c34288fd1202132c5938ea911a623047ee80bd03560da42e58b068027008c00180050012000447b8011100a009424a800710fe31c457c87890882002c47d8587002a23f400988ff097e2034480817f0bb6193c32a817d0c39004e0058009000a23ec00a88fd0aa2161c0068575002616aa00ac02300060014004800111ee004440280250882002c47d8587001a008447f8575002616bc2188015118202f40d583690b960a7c319820718560c8420e828c802b008c00180050012000447b8011100a009424a800710fe31c43ac870b0a8a00e400588fb0b0e00fc16c88d3015a107445640138016002400288fb001a15d400888050006008c00088f7092a001c43f8c710eb21c2c2a2803907ea08a412e8ec3115a21148318c4d1181004600180050012000447b8441001623ec2c3800d0046117c13a80110b6216042a888ff004223f2008c00b0012001447d800d04ea018c22f80030046000447b8495000e21fc6388af90fa600e41f7800f11fe1a5c4a088fd00362302007c00300460014004800111ee1254003887f18e22be43c48441001623ec25f8021101a23f43458900800f000c0028009000223dc2208023092a002c47d8587001a0fd42aa81a704de001c0168019006600dc53181e5100a209c0de845f07b62cec709830b11a6) (ReplayFast.packedGroup 1 0x3e008c00480030016003400288fb000223dc24a8441000e21fc2a28c7115f21e243e98011100a004c32c800f11fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38868 : (runProg 6 (evenMask 217) (s38868,get4 s38868 0) p38868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1816 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z5002 := (m.outerC [13, 25, 42] (by decide))
  have Z5777 := (m.outerC [25, 42, 61] (by decide))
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
  have Z6370 := (m.outerC [14, 28] (by decide))
  have Z6371 := (m.outerC [14, 31] (by decide))
  have Z6372 := (m.outerC [14, 35] (by decide))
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
  have Z6442 := (m.outerC [25, 42] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6444 := (m.outerC [25, 49] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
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
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6471 := (m.outerC [28, 49] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6475 := (m.outerC [28, 61] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6481 := (m.outerC [31, 42] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6483 := (m.outerC [31, 49] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6492 := (m.outerC [35, 42] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6494 := (m.outerC [35, 49] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u107 := (R u106 (R u105 Z2101 105) 106)
  have u42 := (R u106 Z2117 106)
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u51 := (R u115 Z2575 115)
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s38868 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1119,Z1861,Z3088⟩,⟨⟨Z361,(R (R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z361,Z361⟩,Z1255,(R u41 Z2173 41),Z3284⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1454,Z2480,Z3506⟩,⟨Z812,Z1582,(R (R (R Z2810 u39 39) u51 51) u53 53),Z3756⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z1197,(R u38 (R u37 Z1931 37) 38),Z3158⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,Z1359,Z2240,Z3306⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1510,(R u49 Z2532 49),Z3548⟩,⟨Z901,Z1608,Z2863,Z3783⟩⟩,⟨⟨⟨Z161,(R (R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z161,Z161⟩,Z1213,(R u38 Z2041 38),Z3219⟩,⟨⟨(R u3 Z517 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z517 3),(R u3 Z517 3)⟩,Z1416,(R u38 Z2344 38),Z3347⟩,⟨Z775,Z1534,Z2642,Z3613⟩,⟨(R (R Z983 u67 67) u81 81),Z1642,(R (R Z2970 u42 42) u57 57),Z3847⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6370 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z284 66),(R u66 Z284 66)⟩,Z1233,Z2073,Z3268⟩,⟨⟨Z587,(R (R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z587,Z587⟩,Z1432,(R u103 Z2417 103),Z3434⟩,⟨Z791,Z1559,(R Z2680 u114 114),Z3675⟩,⟨Z1036,Z1672,(R u115 Z3043 115),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6316 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1144,Z1884,Z3100⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),(R u41 Z2183 41),Z3294⟩,⟨⟨Z678,(R (R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z678,Z678⟩,Z1458,Z2485,Z3512⟩,⟨Z816,Z1590,(R u115 Z2820 115),Z3761⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1201,(R u38 Z1950 38),Z3183⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,Z1383,(R Z2245 u42 42),Z3310⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6542 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z724,Z724⟩,Z1519,(R u115 (R u113 Z2604 113) 115),Z3564⟩,⟨(R u66 Z923 66),Z1613,Z2887,Z3821⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6357 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,Z1217,(R u38 Z2045 38),Z3233⟩,⟨⟨(R u3 Z521 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6444 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z521 3),(R u3 Z521 3)⟩,Z1420,(R u106 Z2368 106),Z3390⟩,⟨Z779,Z1538,Z2646,Z3617⟩,⟨Z1000,Z1648,(R u106 Z2988 106),Z3855⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1237,(R u106 (R u105 Z2144 105) 106),Z3272⟩,⟨⟨Z591,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6469 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z591,Z591⟩,Z1442,Z2435,Z3441⟩,⟨Z795,Z1563,Z2747,Z3699⟩,⟨Z1040,Z1676,Z3063,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1148,Z1888,Z3104⟩,⟨⟨Z381,(R (R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z381,Z381⟩,Z1329,Z2195,Z3298⟩,⟨⟨Z684,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6527 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z684,Z684⟩,Z1487,(R u49 Z2523 49),Z3525⟩,⟨Z820,Z1600,(R u115 (R u103 Z2830 103) 115),Z3765⟩⟩,⟨⟨⟨(R u3 Z147 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z147 3),(R u3 Z147 3)⟩,Z1205,(R u103 (R u101 Z2007 101) 103),Z3198⟩,⟨⟨(R u66 Z499 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6427 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u66 Z499 66),(R u66 Z499 66)⟩,Z1398,(R u106 Z2262 106),Z3333⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1526,(R u115 (R u113 Z2615 113) 115),Z3575⟩,⟨(R u3 Z942 3),Z1617,Z2891,Z3826⟩⟩,⟨⟨⟨Z185,(R (R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z185,Z185⟩,Z1221,Z2049,Z3259⟩,⟨⟨Z531,(R (R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z531,Z531⟩,Z1424,Z2382,Z3395⟩,⟨Z783,Z1547,(R u115 Z2659 115),Z3652⟩,⟨Z1011,Z1658,Z3005,Z3861⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1241,(R u106 (R u105 Z2148 105) 106),Z3276⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R (R Z6475 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,Z1446,Z2456,Z3456⟩,⟨Z804,Z1574,Z2752,Z3719⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u106 (R u66 Z1772 66) 106),Z3073,(R Z5777 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,Z1166,(R u38 (R u37 Z1927 37) 38),Z3135⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z401,Z401⟩,Z1355,Z2230,Z3302⟩,⟨⟨Z694,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6532 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z694,Z694⟩,Z1497,(R u49 Z2527 49),Z3531⟩,⟨Z883,Z1604,Z2840,Z3774⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z151 3),(R u3 Z151 3)⟩,Z1209,(R u103 (R u101 Z2018 101) 103),Z3209⟩,⟨⟨(R u106 (R u66 Z503 66) 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u106 (R u66 Z503 66) 106),(R u106 (R u66 Z503 66) 106)⟩,Z1411,Z2266,Z3340⟩,⟨⟨Z762,(R (R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z762,Z762⟩,Z1530,Z2628,Z3589⟩,⟨Z967,Z1630,Z2959,Z3830⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u38 Z262 38),(R u38 Z262 38)⟩,Z1229,(R u103 Z2063 103),Z3264⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u107 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z562 u67 67) u73 73) u107 107),(R (R (R Z562 u67 67) u73 73) u107 107)⟩,Z1428,Z2401,Z3415⟩,⟨Z787,Z1555,(R u115 Z2663 115),Z3658⟩,⟨Z1015,Z1667,(R (R Z3021 u51 51) u57 57),Z3865⟩⟩,⟨⟨⟨(R u103 Z335 103),(R (R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1245,(R u106 (R u105 Z2153 105) 106),Z3280⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6483 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z621,Z621⟩,Z1450,Z2460,Z3465⟩,⟨Z808,Z1578,(R (R (R Z2783 u102 102) u114 114) u117 117),Z3725⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z1837,Z3077,(R (R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1121,Z1862,Z3097⟩,⟨⟨Z367,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6394 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z367,Z367⟩,(R (R (R Z1278 u9 9) u17 17) u57 57),(R u41 Z2174 41),Z3291⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6492 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1455,Z2482,Z3508⟩,⟨Z813,Z1583,(R (R (R Z2813 u39 39) u51 51) u53 53),Z3758⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1198,(R u38 (R u37 Z1932 37) 38),Z3179⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1360,Z2241,Z3307⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1511,Z2548,Z3551⟩,⟨(R (R Z904 u2 2) u17 17),Z1609,Z2864,Z3793⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z178 66),(R u66 Z178 66)⟩,Z1214,(R u38 Z2042 38),Z3222⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,Z1417,(R u38 Z2349 38),Z3349⟩,⟨Z776,Z1535,Z2643,Z3614⟩,⟨Z989,Z1644,(R (R Z2971 u42 42) u57 57),Z3850⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,Z1234,Z2076,Z3269⟩,⟨⟨Z588,(R (R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z588,Z588⟩,Z1433,Z2418,Z3436⟩,⟨Z792,Z1560,Z2734,Z3677⟩,⟨Z1037,Z1673,(R (R Z3048 u107 107) u121 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1145,Z1885,Z3101⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z377,Z377⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),(R u41 Z2184 41),Z3295⟩,⟨⟨Z679,(R (R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z679,Z679⟩,Z1459,Z2486,Z3514⟩,⟨Z817,Z1591,(R u103 Z2821 103),Z3762⟩⟩,⟨⟨⟨(R u3 Z113 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6337 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u3 Z113 3),(R u3 Z113 3)⟩,Z1202,(R u103 (R u101 Z2004 101) 103),Z3184⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,Z1384,(R Z2246 u42 42),Z3312⟩,⟨⟨Z740,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6543 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z740,Z740⟩,Z1520,(R u115 (R u113 Z2605 113) 115),Z3566⟩,⟨(R u66 Z926 66),Z1614,Z2888,Z3822⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,Z1218,(R u38 Z2046 38),Z3234⟩,⟨⟨Z522,(R (R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z522,Z522⟩,Z1421,Z2371,Z3392⟩,⟨Z780,Z1539,Z2647,Z3618⟩,⟨Z1006,Z1649,(R u106 Z2991 106),Z3858⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6378 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z300,Z300⟩,Z1238,(R u106 (R u105 Z2145 105) 106),Z3273⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1443,Z2439,Z3443⟩,⟨Z796,Z1564,(R u38 Z2748 38),Z3703⟩,⟨Z1041,Z1677,Z3065,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1155,Z1889,Z3105⟩,⟨⟨Z393,(R (R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z393,Z393⟩,Z1330,Z2223,Z3299⟩,⟨⟨Z688,(R (R (R (R (R (R (R (R (R (R (R (R (R (R Z6528 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u114 114) u117 117) u121 121),Z688,Z688⟩,Z1488,(R u49 Z2524 49),Z3527⟩,⟨Z821,Z1601,(R u115 Z2831 115),Z3767⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z148 3),(R u3 Z148 3)⟩,Z1206,(R u103 (R u101 Z2014 101) 103),Z3206⟩,⟨⟨(R u106 (R u66 Z500 66) 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u106 (R u66 Z500 66) 106),(R u106 (R u66 Z500 66) 106)⟩,Z1408,(R u106 Z2263 106),Z3335⟩,⟨⟨Z753,(R (R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z753,Z753⟩,Z1527,(R u115 (R u113 Z2616 113) 115),Z3577⟩,⟨(R u3 Z944 3),Z1618,Z2892,Z3827⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z192 u67 67),(R Z192 u67 67)⟩,Z1223,Z2050,Z3261⟩,⟨⟨(R u3 Z532 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z532 3),(R u3 Z532 3)⟩,Z1425,Z2388,Z3397⟩,⟨Z784,Z1548,(R u115 Z2660 115),Z3653⟩,⟨Z1012,Z1660,Z3006,Z3862⟩⟩,⟨⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,Z1242,(R u106 (R u105 Z2149 105) 106),Z3277⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z616,Z616⟩,Z1447,Z2457,Z3460⟩,⟨Z805,Z1575,(R u38 Z2753 38),Z3721⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z1784,Z3074,(R (R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1168,(R u38 (R u37 Z1928 37) 38),(R (R (R Z3152 u109 109) u117 117) u121 121)⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6411 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z402,Z402⟩,Z1356,Z2231,Z3303⟩,⟨⟨Z695,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6533 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z695,Z695⟩,Z1500,(R u49 Z2529 49),Z3533⟩,⟨Z894,Z1605,Z2858,Z3776⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z158,Z158⟩,Z1210,(R u103 (R u101 Z2019 101) 103),Z3210⟩,⟨⟨(R u106 Z504 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1413,(R Z2274 u107 107),Z3341⟩,⟨Z763,Z1531,Z2639,Z3591⟩,⟨(R u115 Z969 115),Z1633,Z2961,Z3831⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u38 Z263 38),(R u38 Z263 38)⟩,Z1230,(R u103 Z2064 103),Z3265⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u107 107),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6458 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R (R (R Z564 u67 67) u73 73) u107 107),(R (R (R Z564 u67 67) u73 73) u107 107)⟩,Z1429,(R (R Z2406 u39 39) u45 45),Z3420⟩,⟨Z788,Z1556,(R u115 Z2664 115),Z3660⟩,⟨Z1023,Z1668,(R u115 Z3030 115),Z3866⟩⟩,⟨⟨⟨(R u103 Z336 103),(R (R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1246,(R u106 Z2169 106),Z3281⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z640 u5 5) u9 9) u45 45),(R (R (R Z640 u5 5) u9 9) u45 45)⟩,Z1451,Z2461,Z3467⟩,⟨Z809,Z1579,(R (R (R Z2785 u102 102) u114 114) u117 117),Z3745⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z1858,Z3078,(R (R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1142,Z1863,Z3098⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,(R (R (R Z1279 u9 9) u17 17) u57 57),(R u41 Z2181 41),Z3292⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,Z1456,Z2483,Z3509⟩,⟨Z814,Z1585,(R u115 Z2818 115),Z3759⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,Z1199,(R u38 (R u37 Z1933 37) 38),Z3180⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1373,Z2242,Z3308⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1512,(R u115 (R u113 Z2602 113) 115),Z3553⟩,⟨Z920,Z1611,Z2865,Z3818⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z179 66),(R u66 Z179 66)⟩,Z1215,(R u38 Z2043 38),Z3225⟩,⟨⟨Z519,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6442 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z519,Z519⟩,Z1418,(R (R Z2352 u42 42) u45 45),Z3380⟩,⟨Z777,Z1536,Z2644,Z3615⟩,⟨Z990,Z1646,(R u106 Z2984 106),Z3852⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1235,(R Z2082 u102 102),Z3270⟩,⟨⟨Z589,(R (R (R (R (R (R (R (R (R (R (R (R Z6464 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z589,Z589⟩,Z1440,(R u103 Z2428 103),Z3437⟩,⟨Z793,Z1561,Z2745,Z3679⟩,⟨Z1038,Z1674,Z3052,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6318 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1146,Z1886,Z3102⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),(R u41 Z2185 41),Z3296⟩,⟨⟨Z682,(R (R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z682,Z682⟩,Z1462,Z2487,Z3515⟩,⟨Z818,Z1592,Z2822,Z3763⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z141,Z141⟩,Z1203,(R u103 (R u101 Z2005 101) 103),Z3193⟩,⟨⟨(R u66 Z496 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z496 66),(R u66 Z496 66)⟩,Z1385,(R u106 Z2260 106),Z3313⟩,⟨⟨Z746,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6544 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z746,Z746⟩,Z1522,(R u115 (R u113 Z2612 113) 115),Z3568⟩,⟨Z936,Z1615,Z2889,Z3823⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6359 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,Z1219,Z2047,Z3236⟩,⟨⟨(R u3 Z529 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z529 3),(R u3 Z529 3)⟩,Z1422,(R u106 Z2374 106),Z3393⟩,⟨Z781,Z1544,Z2648,Z3619⟩,⟨Z1007,Z1650,(R (R Z2994 u114 114) u121 121),Z3859⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,Z1239,(R u106 (R u105 Z2146 105) 106),Z3274⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6471 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z613,Z613⟩,Z1444,Z2445,Z3449⟩,⟨Z797,Z1565,(R u38 Z2750 38),Z3706⟩,⟨Z1042,Z1731,Z3068,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z87 66),(R u66 Z87 66)⟩,Z1158,(R u38 (R u37 Z1925 37) 38),Z3109⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z399,Z399⟩,Z1333,Z2228,Z3300⟩,⟨⟨Z690,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6530 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z690,Z690⟩,Z1492,(R u49 Z2525 49),Z3528⟩,⟨Z822,Z1602,(R u115 (R u103 Z2832 103) 115),Z3771⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z149 3),(R u3 Z149 3)⟩,Z1207,(R u103 (R u101 Z2016 101) 103),Z3207⟩,⟨⟨(R u106 Z501 106),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6429 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1409,(R u106 Z2264 106),Z3337⟩,⟨⟨Z757,(R (R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z757,Z757⟩,Z1528,(R u115 (R u113 Z2617 113) 115),Z3578⟩,⟨(R u3 Z953 3),Z1622,Z2946,Z3828⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z247,Z247⟩,Z1224,(R u103 Z2061 103),Z3262⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z544,Z544⟩,Z1426,Z2389,Z3399⟩,⟨Z785,Z1550,(R u115 Z2661 115),Z3654⟩,⟨Z1013,Z1661,Z3009,Z3863⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u39 39),(R (R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z324 u5 5) u39 39),(R (R Z324 u5 5) u39 39)⟩,Z1243,(R u106 (R u105 Z2150 105) 106),Z3278⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6481 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z617,Z617⟩,Z1448,Z2458,Z3463⟩,⟨Z806,Z1576,Z2775,Z3722⟩,⟨Z1070,(R u3 Z1793 3),Z3075,(R (R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1173,(R u38 (R u37 Z1929 37) 38),(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,Z1357,Z2232,Z3304⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6534 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z697,Z697⟩,Z1503,(R u49 Z2530 49),Z3534⟩,⟨Z896,Z1606,Z2861,Z3780⟩⟩,⟨⟨⟨Z159,(R (R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z159,Z159⟩,Z1211,(R u103 Z2028 103),Z3211⟩,⟨⟨(R u106 (R u66 Z505 66) 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u106 (R u66 Z505 66) 106),(R u106 (R u66 Z505 66) 106)⟩,Z1414,Z2329,Z3343⟩,⟨Z772,Z1532,Z2640,Z3593⟩,⟨(R u115 Z971 115),Z1636,Z2964,Z3832⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1231,(R u103 Z2065 103),Z3266⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1430,(R (R Z2408 u39 39) u45 45),Z3432⟩,⟨Z789,Z1557,Z2672,Z3672⟩,⟨Z1026,Z1670,Z3032,Z3868⟩⟩,⟨⟨⟨(R u103 Z346 103),(R (R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1247,(R u41 Z2171 41),Z3282⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z643 u5 5) u9 9) u45 45),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,Z1452,Z2471,Z3475⟩,⟨Z810,Z1580,Z2787,Z3752⟩,⟨Z1117,Z1859,Z3079,(R (R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1143,Z1883,Z3099⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6396 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z375,Z375⟩,Z1281,(R u41 Z2182 41),Z3293⟩,⟨⟨Z676,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6494 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z676,Z676⟩,Z1457,Z2484,Z3510⟩,⟨Z815,Z1589,(R u115 (R u103 Z2819 103) 115),Z3760⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z1200,(R u38 (R u37 Z1934 37) 38),Z3182⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,Z1381,Z2243,Z3309⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6541 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z723,Z723⟩,Z1516,(R u115 (R u113 Z2603 113) 115),Z3557⟩,⟨(R u66 Z921 66),Z1612,Z2866,Z3820⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,Z1216,(R u38 Z2044 38),Z3231⟩,⟨⟨(R u3 Z520 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z520 3),(R u3 Z520 3)⟩,Z1419,(R u106 Z2367 106),Z3385⟩,⟨Z778,Z1537,Z2645,Z3616⟩,⟨Z994,Z1647,Z2985,Z3854⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6376 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,Z1236,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u42 42) u45 45) u57 57),Z3271⟩,⟨⟨Z590,(R (R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z590,Z590⟩,Z1441,(R (R Z2431 u107 107) u109 109),Z3439⟩,⟨Z794,Z1562,(R u38 Z2746 38),Z3697⟩,⟨Z1039,Z1675,Z3059,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1147,Z1887,Z3103⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z379,Z379⟩,Z1324,(R u41 Z2186 41),Z3297⟩,⟨⟨Z683,(R (R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z683,Z683⟩,Z1463,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u51 51) u53 53) u57 57),Z3517⟩,⟨Z819,Z1599,(R u103 Z2823 103),Z3764⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6339 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),(R u3 Z146 3),(R u3 Z146 3)⟩,Z1204,(R u103 (R u101 Z2006 101) 103),Z3195⟩,⟨⟨(R u106 Z498 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1393,(R u106 Z2261 106),Z3328⟩,⟨⟨Z747,(R (R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z747,Z747⟩,Z1525,(R u115 (R u113 Z2614 113) 115),Z3572⟩,⟨Z941,Z1616,Z2890,Z3825⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,Z1220,Z2048,Z3258⟩,⟨⟨(R u3 Z530 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z530 3),(R u3 Z530 3)⟩,Z1423,(R (R Z2379 u102 102) u109 109),Z3394⟩,⟨Z782,Z1546,(R Z2650 u51 51),Z3620⟩,⟨Z1010,Z1651,Z2999,Z3860⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,Z1240,(R u106 (R u105 Z2147 105) 106),Z3275⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z614,Z614⟩,Z1445,Z2451,Z3452⟩,⟨Z798,Z1572,(R u38 Z2751 38),Z3716⟩,⟨Z1044,(R u38 Z1743 38),Z3071,(R Z5002 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1164,(R u38 (R u37 Z1926 37) 38),(R (R (R Z3126 u45 45) u53 53) u57 57)⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z400,Z400⟩,Z1354,Z2229,Z3301⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6531 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),Z692,Z692⟩,Z1495,(R u49 Z2526 49),Z3530⟩,⟨Z823,Z1603,(R u103 Z2833 103),Z3773⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z150 3),(R u3 Z150 3)⟩,Z1208,(R u103 (R u101 Z2017 101) 103),Z3208⟩,⟨⟨(R u66 Z502 66),(R (R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z502 66),(R u66 Z502 66)⟩,Z1410,(R u106 Z2265 106),Z3339⟩,⟨⟨Z761,(R (R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z761,Z761⟩,Z1529,(R u115 Z2626 115),Z3579⟩,⟨(R (R Z958 u17 17) u51 51),Z1625,Z2957,Z3829⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,Z1228,(R u103 Z2062 103),Z3263⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u107 107),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6456 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u107 107) u109 109) u117 117) u121 121),(R (R (R Z560 u67 67) u73 73) u107 107),(R (R (R Z560 u67 67) u73 73) u107 107)⟩,Z1427,Z2392,Z3412⟩,⟨Z786,Z1552,(R u115 Z2662 115),Z3656⟩,⟨Z1014,Z1666,Z3018,Z3864⟩⟩,⟨⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,Z1244,(R u106 (R u105 Z2151 105) 106),Z3279⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1449,Z2459,Z3464⟩,⟨Z807,Z1577,(R (R (R Z2781 u102 102) u114 114) u117 117),Z3724⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u115 (R u103 Z1816 103) 115),Z3076,(R (R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z1196,(R u38 (R u37 Z1930 37) 38),(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6413 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u114 114) u117 117) u121 121),Z404,Z404⟩,Z1358,Z2233,Z3305⟩,⟨⟨Z718,(R (R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z718,Z718⟩,Z1509,(R u49 Z2531 49),Z3536⟩,⟨Z898,Z1607,Z2862,Z3782⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z160,Z160⟩,Z1212,Z2030,Z3216⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,Z1415,(R u38 Z2343 38),Z3345⟩,⟨Z774,Z1533,Z2641,Z3601⟩,⟨(R u115 Z980 115),Z1637,(R (R Z2969 u42 42) u57 57),Z3843⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1232,(R u103 Z2066 103),Z3267⟩,⟨⟨Z586,(R (R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z586,Z586⟩,Z1431,(R u103 Z2416 103),Z3433⟩,⟨Z790,Z1558,Z2674,Z3674⟩,⟨Z1032,Z1671,(R u115 Z3034 115),Z3874⟩⟩,⟨⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1254,(R u41 Z2172 41),Z3283⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1453,Z2477,Z3488⟩,⟨Z811,Z1581,Z2796,Z3755⟩,⟨Z1118,Z1860,Z3085,(R (R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38868 ok38868)
