import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27929 : Store4 := (node (node (node (node (node (node (lf 72329) (lf 16515252936744) (lf 72329) (lf 72329)) (lf 8737020457) (lf 15187874321) (lf 34560402145)) (node (node (lf 12336655) (lf 14183085677640) (lf 12336655) (lf 12336655)) (lf 7664855577) (lf 33880905884) (lf 210231)) (node (lf 5119330266396242964) (lf 34006726325) (lf 34020383437) (lf 218023)) (node (lf 86693) (lf 20746823) (lf 9024343486091448) (lf 19357289488))) (node (node (node (lf 36367) (lf 17477865628716) (lf 36367) (lf 36367)) (lf 32392961705) (lf 32405562001) (lf 210183)) (node (node (lf 4902734447180520456) (lf 16520353210446) (lf 4902734447180520456) (lf 4902734447180520456)) (lf 16255308313) (lf 34284084895) (lf 211273)) (node (lf 82465) (lf 17062723119) (lf 34288819919) (lf 212349)) (node (lf 47799463) (lf 105037) (lf 34560404189) (lf 20431022104))) (node (node (node (lf 44376713) (lf 14180401323060) (lf 44376713) (lf 44376713)) (lf 8457467243090064) (lf 126615) (lf 208149)) (node (node (lf 18977863514133) (lf 33317512294) (lf 18977863514133) (lf 18977863514133)) (lf 33470902953) (lf 119493) (lf 205139)) (node (lf 13027783185) (lf 25684696735) (lf 9023792654438576) (lf 23112230956)) (node (lf 48847019) (lf 58038925) (lf 8989227831901374) (lf 15414130688028))) (node (node (node (lf 18427031861261) (lf 17341768328246) (lf 18427031861261) (lf 18427031861261)) (lf 8597930391455892) (lf 13043542605) (lf 208165)) (node (lf 5046004109876406280) (lf 8740173341) (lf 61182633) (lf 204131)) (node (lf 30249665181) (lf 34544646841) (lf 66448053) (lf 34124385364)) (node (lf 32124526223) (lf 8389164252630158) (lf 17345864289) (lf 16513910759454)))) (node (node (node (node (lf 76429) (lf 11980304309292) (lf 76429) (lf 76429)) (lf 15183667757) (lf 28105872017) (lf 34559353537)) (node (node (lf 23529857679) (lf 16519547904072) (lf 23529857679) (lf 23529857679)) (lf 16257413687) (lf 17071128095) (lf 219447)) (node (lf 25409436309) (lf 34007775917) (lf 62233261) (lf 203659)) (node (lf 12341799) (lf 54104263) (lf 17625670340792) (lf 17474107532304))) (node (node (node (lf 9223120956693512) (lf 13767279153198) (lf 9223120956693512) (lf 9223120956693512)) (lf 25950509737) (lf 88663124) (lf 218375)) (node (node (lf 28097987217) (lf 30094704724) (lf 28097987217) (lf 28097987217)) (lf 25952612009) (lf 6345578553394896928) (lf 218441)) (node (lf 13027786269) (lf 17062194719) (lf 34154340046) (lf 219517)) (node (lf 10417878186084360) (lf 24418885) (lf 8918858818762940) (lf 17062862840856))) (node (node (node (lf 52777609) (lf 16516863549492) (lf 52777609) (lf 52777609)) (lf 25146780339) (lf 25471513) (lf 211225)) (node (node (lf 24200163477) (lf 17349552956528) (lf 24200163477) (lf 24200163477)) (lf 8738943295645864) (lf 125605) (lf 201055)) (node (lf 25946308253) (lf 34275679903) (lf 9023792384942256) (lf 14180666612790)) (node (lf 5408123594653059084) (lf 29139535) (lf 17347443297) (lf 17338278667292))) (node (node (node (lf 23260897933) (lf 17067426243642) (lf 23260897933) (lf 23260897933)) (lf 5586648824694721558) (lf 13043538461) (lf 216361)) (node (lf 11015690987656) (lf 16794286645) (lf 17074703667368) (lf 214375)) (node (lf 30249665169) (lf 34544640673) (lf 16271593015) (lf 11564229349392)) (node (lf 8386960926004366) (lf 10892382737) (lf 34560932601) (lf 11842328483880)))) (node (node (node (node (lf 101029) (lf 14041888626732) (lf 101029) (lf 101029)) (lf 15179469329) (lf 30253882057) (lf 9059872259817664)) (node (node (lf 27690344591) (lf 15420573139020) (lf 27690344591) (lf 27690344591)) (lf 8739121689) (lf 59096783) (lf 213313)) (node (lf 81439) (lf 97855) (lf 15195754063) (lf 214393)) (node (lf 27021863) (lf 14320680929416) (lf 66188986) (lf 11840181000216))) (node (node (node (lf 19145225) (lf 15416546607150) (lf 19145225) (lf 19145225)) (lf 32397157037) (lf 43541) (lf 206093)) (node (node (lf 7330465535302796) (lf 33855431764) (lf 7330465535302796) (lf 7330465535302796)) (lf 33468804777) (lf 15491736379552) (lf 212301)) (node (lf 13027786257) (lf 25954186911) (lf 12956660217206864) (lf 19354134544)) (node (lf 31321318057) (lf 28613133) (lf 6886012574028586078) (lf 11565839962140))) (node (node (node (lf 13766483845257) (lf 13768352895030) (lf 13766483845257) (lf 13766483845257)) (lf 92725) (lf 31769161) (lf 218393)) (node (node (lf 14433815) (lf 17488603052146) (lf 14433815) (lf 14433815)) (lf 25685227179) (lf 31247943) (lf 211297)) (node (lf 30241275545) (lf 5769115597764849712) (lf 58931) (lf 26870327368)) (node (lf 8316454742345868) (lf 29138447) (lf 17347437153) (lf 12390742124574))) (node (node (node (lf 27560065677) (lf 25799731264) (lf 27560065677) (lf 27560065677)) (lf 5588619561984085014) (lf 16801634845) (lf 215341)) (node (lf 12665898739848) (lf 8201198109) (lf 15195216429) (lf 199021)) (node (lf 84517) (lf 9020487663444128) (lf 65400503) (lf 12526302030864)) (node (lf 6589012521) (lf 13040392777) (lf 34560930529) (lf 12804401165352)))) (node (node (node (node (lf 19977) (lf 23115385900) (lf 19977) (lf 19977)) (lf 23802501777) (lf 30253882001) (lf 215971)) (node (node (lf 4901607445747996680) (lf 17344721118284) (lf 4901607445747996680) (lf 4901607445747996680)) (lf 16255314457) (lf 34284617375) (lf 220481)) (node (lf 7824008820896918) (lf 8740695599) (lf 17074802255) (lf 221561)) (node (lf 27029031) (lf 15970888681608) (lf 6849983639570143292) (lf 13214570545176))) (node (node (node (lf 5509489161) (lf 12531133869108) (lf 5509489161) (lf 5509489161)) (lf 32392958609) (lf 126687) (lf 215313)) (node (node (lf 7121154581) (lf 17072526517344) (lf 7121154581) (lf 7121154581)) (lf 24877814425) (lf 58983) (lf 216399)) (node (lf 8732817937) (lf 34276212407) (lf 12956660217192496) (lf 20964747292)) (node (lf 8175441434724488) (lf 62235341) (lf 9024756340350174) (lf 13215107416092))) (node (node (node (lf 10346570253) (lf 15417620348982) (lf 10346570253) (lf 10346570253)) (lf 5552520258781471764) (lf 23655631333448) (lf 220445)) (node (lf 48053911) (lf 33737762475) (lf 63296201) (lf 218465)) (node (lf 21650289297) (lf 5769115597495361568) (lf 16271059509) (lf 30091558996)) (node (lf 23802498703) (lf 62759631) (lf 17346916929) (lf 14177448533022))) (node (node (node (lf 12329487) (lf 17068231550016) (lf 12329487) (lf 12329487)) (lf 8668436843023510) (lf 34015124125) (lf 219439)) (node (lf 48838811) (lf 25953662645) (lf 25030561142828) (lf 211313)) (node (lf 24338846373) (lf 53842629) (lf 13238136269760568) (lf 14038130530320)) (node (lf 15179472425) (lf 13040392721) (lf 34560918209) (lf 14178790710312))))) (node (node (node (node (node (lf 76425) (lf 17065010324520) (lf 76425) (lf 76425)) (lf 6588486161) (lf 15192072721) (lf 34560402113)) (node (node (lf 20725263) (lf 26873473096) (lf 20725263) (lf 20725263)) (lf 16255315509) (lf 114271) (lf 213303)) (node (lf 5119330266396242956) (lf 25953659549) (lf 32408705709) (lf 219505)) (node (lf 88741) (lf 27038279) (lf 17625670871224) (lf 16512031711248))) (node (node (node (lf 19991) (lf 12392889608238) (lf 19991) (lf 19991)) (lf 25950510737) (lf 8459670569717904) (lf 211867)) (node (node (lf 4902734447180519432) (lf 17070110598222) (lf 4902734447180519432) (lf 4902734447180519432)) (lf 25952612021) (lf 17484870425758) (lf 213321)) (node (lf 4437326361) (lf 17062723103) (lf 34288819887) (lf 213919)) (node (lf 86569) (lf 24420941) (lf 34560400093) (lf 15413593817112))) (node (node (node (lf 52765321) (lf 24189118516) (lf 52765321) (lf 52765321)) (lf 91699) (lf 33075858582) (lf 197911)) (node (node (lf 41235093) (lf 33855431782) (lf 41235093) (lf 41235093)) (lf 33470902937) (lf 119461) (lf 206163)) (node (lf 13036175897) (lf 25683648159) (lf 8495820645179568) (lf 23380666414)) (node (lf 48848043) (lf 8318658068973708) (lf 131713) (lf 20967902236))) (node (node (node (lf 41230989) (lf 17479207806006) (lf 41230989) (lf 41230989)) (lf 8597930794895508) (lf 16802691669) (lf 211241)) (node (lf 24870465173) (lf 16794286651) (lf 33483510473) (lf 207203)) (node (lf 25946305169) (lf 34544646817) (lf 33888004788) (lf 10464717713424)) (node (lf 32123999911) (lf 107089) (lf 17345864257) (lf 17063668147230)))) (node (node (node (node (lf 84621) (lf 12530060127276) (lf 84621) (lf 84621)) (lf 15179471377) (lf 32405562063) (lf 34559345345)) (node (node (lf 27824824975) (lf 17069305291848) (lf 27824824975) (lf 27824824975)) (lf 7664849433) (lf 17070595615) (lf 212283)) (node (lf 25409436301) (lf 25414687389) (lf 34019318445) (lf 207223)) (node (lf 13836767783) (lf 102985) (lf 128635) (lf 10740669364248))) (node (node (node (lf 70153) (lf 14042157062190) (lf 70153) (lf 70153)) (lf 23801975441) (lf 47701) (lf 220423)) (node (node (lf 6203464102779016) (lf 29936724) (lf 6203464102779016) (lf 6203464102779016)) (lf 25952611993) (lf 34553052833) (lf 221513)) (node (lf 4437324305) (lf 17062190623) (lf 32275012782) (lf 221565)) (node (lf 10418427941898248) (lf 28613189) (lf 9024618093459644) (lf 17337741796376))) (node (node (node (lf 22722978441) (lf 17066620937268) (lf 22722978441) (lf 22722978441)) (lf 47802547) (lf 31763017) (lf 213273)) (node (node (lf 77335) (lf 17486992434288) (lf 77335) (lf 77335)) (lf 16525325851) (lf 16799288625316) (lf 203103)) (node (lf 30241275549) (lf 98881) (lf 60019) (lf 24454408246)) (node (lf 6626779844921484) (lf 21274127) (lf 17347443265) (lf 17475718145052))) (node (node (node (lf 45431437) (lf 13769695072320) (lf 45431437) (lf 45431437)) (lf 5588619561984091174) (lf 16801638989) (lf 219433)) (node (lf 12665898740884) (lf 8740166173) (lf 121453) (lf 216423)) (node (lf 6766484524183696) (lf 6803665794982048) (lf 17076899383) (lf 11839107258384)) (node (lf 8386960926002318) (lf 15192072783) (lf 34560932593) (lf 11979767438376)))) (node (node (node (node (lf 13491068016776) (lf 14179327581228) (lf 13491068016776) (lf 13491068016776)) (lf 15183667729) (lf 32401365705) (lf 9059871722946752)) (node (node (lf 27694538895) (lf 27410353228) (lf 27694538895) (lf 27694538895)) (lf 16257413685) (lf 66962143) (lf 215361)) (node (lf 12767215131) (lf 8740697655) (lf 15195754031) (lf 215971)) (node (lf 14442023) (lf 8177095005538440) (lf 129661) (lf 11977619954712))) (node (node (node (lf 10760713) (lf 23383821358) (lf 10760713) (lf 10760713)) (lf 32392960657) (lf 22317589) (lf 208141)) (node (node (lf 7330465535302792) (lf 34124391508) (lf 7330465535302792) (lf 7330465535302792)) (lf 33468804761) (lf 17622443341984) (lf 221517)) (node (lf 13036175903) (lf 34276212411) (lf 12956660217206832) (lf 11565299945496)) (node (lf 6486041818646664) (lf 5984586550283110412) (lf 6886012574028586046) (lf 11840717871132))) (node (node (node (lf 72205) (lf 14043230804022) (lf 72205) (lf 72205)) (lf 8202250789) (lf 25465369) (lf 212253)) (node (lf 19111270166551) (lf 25416263323) (lf 27037223) (lf 213345)) (node (lf 25946308241) (lf 5769115597764849696) (lf 125557) (lf 27407198284)) (node (lf 89647) (lf 6020685853485730830) (lf 17347437121) (lf 12528181079070))) (node (node (node (lf 14041899671693) (lf 15418962526272) (lf 14041899671693) (lf 14041899671693)) (lf 8668436978558102) (lf 34016180941) (lf 210223)) (node (lf 79387) (lf 16793233965) (lf 16805829165) (lf 207213)) (node (lf 7125357093) (lf 100933) (lf 66973367) (lf 12801179939856)) (node (lf 8737021485) (lf 15187876425) (lf 34560930497) (lf 13216718028840)))) (node (node (node (node (lf 36361) (lf 16515789807660) (lf 36361) (lf 36361)) (lf 32392961709) (lf 32401365649) (lf 218023)) (node (node (lf 4902733345654839304) (lf 17482160596044) (lf 4902733345654839304) (lf 4902733345654839304)) (lf 8739115545) (lf 66961103) (lf 222127)) (node (lf 7824008820896910) (lf 8740695583) (lf 17074802223) (lf 199555)) (node (lf 24607806119) (lf 86547532) (lf 6849983639570135100) (lf 13764326363160))) (node (node (node (lf 9808650761) (lf 13218328641588) (lf 9808650761) (lf 9808650761)) (lf 32397157009) (lf 114327) (lf 216337)) (node (node (lf 11416121877) (lf 17347405472864) (lf 11416121877) (lf 11416121877)) (lf 33468803753) (lf 92857446) (lf 218447)) (node (lf 13027785233) (lf 25954180767) (lf 12956660216668208) (lf 21233182750)) (node (lf 8175442375036040) (lf 54893197) (lf 9024756340350142) (lf 13764863234076))) (node (node (node (lf 10346576397) (lf 24457563190) (lf 10346576397) (lf 10346576397)) (lf 5552520258781464596) (lf 23655631333400) (lf 210207)) (node (lf 78361) (lf 33737762459) (lf 63296169) (lf 220075)) (node (lf 25946307225) (lf 25954185905) (lf 16807930421) (lf 32241667156)) (node (lf 32124526247) (lf 54894223) (lf 17346912865) (lf 21236328478))) (node (node (node (lf 20718095) (lf 17343110505536) (lf 20718095) (lf 20718095)) (lf 94777) (lf 33881701068) (lf 197939)) (node (lf 48839835) (lf 25953662637) (lf 66446061) (lf 213361)) (node (lf 45437605) (lf 103109) (lf 34559356601) (lf 14175569484816)) (node (lf 8737021457) (lf 15187876369) (lf 34560406257) (lf 22578505768))))) (node (node (node (node (node (lf 84617) (lf 17339889280040) (lf 84617) (lf 84617)) (lf 15179471401) (lf 30253883081) (lf 34560393921)) (node (node (lf 20733455) (lf 15420036268104) (lf 20733455) (lf 20733455)) (lf 8739122729) (lf 17071128143) (lf 214327)) (node (lf 5119330266396239884) (lf 34007775925) (lf 66443981) (lf 221553)) (node (lf 92837) (lf 27041351) (lf 17144231350456) (lf 17061789099024))) (node (node (node (lf 36375) (lf 12530328562734) (lf 36375) (lf 36375)) (lf 32397157039) (lf 8459670569193616) (lf 214279)) (node (node (lf 23798817423) (lf 17344989553742) (lf 23798817423) (lf 23798817423)) (lf 24878344857) (lf 115297) (lf 214345)) (node (lf 4437326353) (lf 8471211551) (lf 32409231023) (lf 215421)) (node (lf 5334235587691431944) (lf 28615245) (lf 34560391869) (lf 20431031320))) (node (node (node (lf 44380809) (lf 15417351913524) (lf 44380809) (lf 44380809)) (lf 7933291059) (lf 25471561) (lf 200983)) (node (node (lf 47526549) (lf 34124391526) (lf 47526549) (lf 47526549)) (lf 33468797593) (lf 125677) (lf 209235)) (node (lf 13036175889) (lf 34275684015) (lf 9023792654426288) (lf 14180393458740)) (node (lf 88621) (lf 106063) (lf 17347443321) (lf 16513642323996))) (node (node (node (lf 45425293) (lf 13768889765946) (lf 45425293) (lf 45425293)) (lf 93751) (lf 13043542557) (lf 213289)) (node (lf 24872563351) (lf 8740170285) (lf 33483510441) (lf 209251)) (node (lf 30241272465) (lf 25952608929) (lf 126583) (lf 10739595622416)) (node (lf 25681546895) (lf 13040393801) (lf 17345856065) (lf 17338547102750)))) (node (node (node (node (lf 84629) (lf 13217254899756) (lf 84629) (lf 84629)) (lf 8737018385) (lf 30253883025) (lf 34557248193)) (node (node (lf 27829019279) (lf 17344184247368) (lf 27829019279) (lf 27829019279)) (lf 16255315497) (lf 24068753505822) (lf 209815)) (node (lf 7753502233798796) (lf 34006719133) (lf 122479) (lf 211321)) (node (lf 14438951) (lf 11545981419554824) (lf 25992905942074) (lf 10878108318744))) (node (node (node (lf 6562313) (lf 14179596016686) (lf 6562313) (lf 6562313)) (lf 32392960681) (lf 43589) (lf 206089)) (node (node (lf 7329364009621640) (lf 32242196564) (lf 7329364009621640) (lf 7329364009621640)) (lf 33470902967) (lf 34553051809) (lf 200011)) (node (lf 8732818969) (lf 25954186935) (lf 34154060974) (lf 210303)) (node (lf 10418428882209800) (lf 20220429) (lf 130687) (lf 17475181274136))) (node (node (node (lf 27017945737) (lf 17341499892788) (lf 27017945737) (lf 27017945737)) (lf 48851123) (lf 22319641) (lf 214297)) (node (node (lf 8139287) (lf 17350626701426) (lf 8139287) (lf 8139287)) (lf 16524273179) (lf 31252071) (lf 206175)) (node (lf 21650813585) (lf 17331155489) (lf 61043) (lf 24991279162)) (node (lf 8315629705185420) (lf 29146703) (lf 17347441265) (lf 11566108397598))) (node (node (node (lf 53820045) (lf 14044572981312) (lf 53820045) (lf 53820045)) (lf 5588619561984091158) (lf 12504570397) (lf 220457)) (node (lf 12664958429320) (lf 16794286637) (lf 16806894157) (lf 219495)) (node (lf 7894515137984656) (lf 9020487664496816) (lf 13167629952672822) (lf 11976546212880)) (node (lf 8386960790473870) (lf 13040393745) (lf 34560932577) (lf 12392084301864)))) (node (node (node (node (lf 7689) (lf 23115376684) (lf 7689) (lf 7689)) (lf 23802501801) (lf 28105347729) (lf 9059734283993280)) (node (node (lf 27694546063) (lf 16520084774988) (lf 27694546063) (lf 27694546063)) (lf 7664325145) (lf 59096735) (lf 217409)) (node (lf 5155429569598860302) (lf 8740697631) (lf 17075330639) (lf 217465)) (node (lf 13838868007) (lf 15969948371080) (lf 16805837373) (lf 12389936818200))) (node (node (node (lf 19149321) (lf 16516058243118) (lf 19149321) (lf 19149321)) (lf 25950507665) (lf 30714389) (lf 211217)) (node (node (lf 7330465535301768) (lf 30094707808) (lf 7330465535301768) (lf 7330465535301768)) (lf 25952610969) (lf 17622443335840) (lf 210255)) (node (lf 4436800017) (lf 25954184879) (lf 12955629021863984) (lf 14176640080920)) (node (lf 8175442375036068) (lf 54893253) (lf 6886012574028577854) (lf 12390473689116))) (node (node (node (lf 6047408653) (lf 14180669758518) (lf 6047408653) (lf 6047408653)) (lf 15718443557) (lf 31769113) (lf 217373)) (node (lf 41759383) (lf 33738290867) (lf 12604128897043494) (lf 215393)) (node (lf 30241275537) (lf 5769115597764845600) (lf 16808995413) (lf 27675633742)) (node (lf 5444222897855679502) (lf 54894279) (lf 17347428929) (lf 13215375851550))) (node (node (node (lf 73231) (lf 25799740480) (lf 73231) (lf 73231)) (lf 8668024526163094) (lf 30257027741) (lf 215343)) (node (lf 7926987291) (lf 16793233949) (lf 25030561946156) (lf 209261)) (node (lf 39203131429) (lf 11428729413) (lf 34156441270) (lf 13213496803344)) (node (lf 8737021481) (lf 10891858449) (lf 34560926433) (lf 13766473846824)))) (node (node (node (node (lf 11791) (lf 17065547195436) (lf 11791) (lf 11791)) (lf 25950510761) (lf 32405562057) (lf 220075)) (node (node (lf 4902734445166467080) (lf 15420841574478) (lf 4902734445166467080) (lf 4902734445166467080)) (lf 16257413673) (lf 58564255) (lf 204101)) (node (lf 7824008820894862) (lf 17062723127) (lf 14925209135) (lf 200059)) (node (lf 45699239) (lf 106189) (lf 6849983639568037948) (lf 14039204272152))) (node (node (node (lf 9293627408785417) (lf 13768084459572) (lf 9293627408785417) (lf 9293627408785417)) (lf 6767586187497616) (lf 126663) (lf 218385)) (node (node (lf 11422413333) (lf 17484844950624) (lf 11422413333) (lf 11422413333)) (lf 33468803737) (lf 121577) (lf 197971)) (node (lf 13036175901) (lf 34276212399) (lf 34557239985) (lf 14178787564584)) (node (lf 8175442375035016) (lf 58038981) (lf 9024756340341950) (lf 14177180097564))) (node (node (node (lf 18422732693517) (lf 16517131984950) (lf 18422732693517) (lf 18422732693517)) (lf 8597930794902692) (lf 23655628181528) (lf 199973)) (node (lf 7659074071) (lf 96829) (lf 65393353) (lf 221537)) (node (lf 30241274521) (lf 25954181793) (lf 66450165) (lf 33317506132)) (node (lf 25682075279) (lf 54365839) (lf 17346912833) (lf 15414399123486))) (node (node (node (lf 6316368399) (lf 17480549983296) (lf 6316368399) (lf 6316368399)) (lf 8739122741) (lf 30122809500) (lf 212277)) (node (lf 80413) (lf 25416264365) (lf 63298253) (lf 215409)) (node (lf 45437605) (lf 105157) (lf 34559349433) (lf 19357280272)) (node (lf 15183667759) (lf 15192072777) (lf 34560406241) (lf 15415741300776))))) (node (node (node (node (node (lf 101001) (lf 17477328757800) (lf 101001) (lf 101001)) (lf 8737020433) (lf 32401366729) (lf 34559353569)) (node (node (lf 10615537167) (lf 26873482312) (lf 10615537167) (lf 10615537167)) (lf 8739122713) (lf 13044063775) (lf 217399)) (node (lf 29711743643) (lf 25953655453) (lf 66443949) (lf 201079)) (node (lf 85543) (lf 54366919) (lf 17625670865080) (lf 17336668054544))) (node (node (node (lf 36391) (lf 13217523335214) (lf 36391) (lf 36391)) (lf 32392961681) (lf 58965) (lf 216327)) (node (node (lf 23798817417) (lf 17482429031502) (lf 23798817417) (lf 23798817417)) (lf 33468804789) (lf 17339563553) (lf 216393)) (node (lf 8732818973) (lf 17062196791) (lf 34288279215) (lf 217469)) (node (lf 10418428882209828) (lf 21273101) (lf 9024618900871356) (lf 16513105453080))) (node (node (node (lf 52769417) (lf 24189127732) (lf 52769417) (lf 52769417)) (lf 21043475934259) (lf 31769173) (lf 208151)) (node (node (lf 47528597) (lf 17074674001008) (lf 47528597) (lf 47528597)) (lf 6768137019150488) (lf 125637) (lf 199001)) (node (lf 21650815641) (lf 34275683999) (lf 9023792653377712) (lf 24185972788)) (node (lf 14645746213) (lf 21274183) (lf 17347443313) (lf 17063399711772))) (node (node (node (lf 53813901) (lf 14181206629434) (lf 53813901) (lf 53813901)) (lf 8470160919) (lf 16802691661) (lf 214313)) (node (lf 24872563349) (lf 8740170269) (lf 33481396905) (lf 210279)) (node (lf 30249665177) (lf 34544644785) (lf 17077431911) (lf 10877034576912)) (node (lf 32123997839) (lf 15187877449) (lf 17343758913) (lf 17475986580510)))) (node (node (node (node (lf 101013) (lf 13767010717740) (lf 101013) (lf 101013)) (lf 15183667753) (lf 32401366673) (lf 9059872261923008)) (node (node (lf 27829026447) (lf 17481623725128) (lf 27829026447) (lf 27829026447)) (lf 8739121705) (lf 24068753234974) (lf 211265)) (node (lf 7753502637238412) (lf 8879681321920668) (lf 17075330663) (lf 213369)) (node (lf 13838864935) (lf 15970888682692) (lf 34291971771) (lf 11565303091224))) (node (node (node (lf 10756617) (lf 23383812142) (lf 10756617) (lf 10756617)) (lf 25950509713) (lf 59989) (lf 198925)) (node (node (lf 7330463521249416) (lf 33317512276) (lf 7330463521249416) (lf 7330463521249416)) (lf 24878338713) (lf 17622443342032) (lf 203083)) (node (lf 8732818961) (lf 25954186927) (lf 123505) (lf 211867)) (node (lf 10418428882208776) (lf 24418829) (lf 17347427903) (lf 10878645189660))) (node (node (node (lf 27022144137) (lf 13218597077046) (lf 27022144137) (lf 27022144137)) (lf 48852147) (lf 31762969) (lf 217369)) (node (node (lf 14430743) (lf 17488066179186) (lf 14430743) (lf 14430743)) (lf 5660817894048293914) (lf 29150791) (lf 207763)) (node (lf 25946308249) (lf 5766898775895334944) (lf 63091) (lf 25796585536)) (node (lf 8316454338906252) (lf 24944143) (lf 17347441217) (lf 11840986306590))) (node (node (node (lf 53828237) (lf 14182011935808) (lf 53828237) (lf 53828237)) (lf 5588619149531696150) (lf 16801638941) (lf 212269)) (node (lf 12665898740872) (lf 16794286621) (lf 16806894125) (lf 221543)) (node (lf 7894515137982608) (lf 9020487664496800) (lf 66974455) (lf 12388863076368)) (node (lf 90673) (lf 15187877393) (lf 34560930545) (lf 12529523256360)))) (node (node (node (node (lf 11785) (lf 15416278171692) (lf 11785) (lf 11785)) (lf 25950510765) (lf 32405562061) (lf 213919)) (node (node (lf 74257) (lf 17069842162764) (lf 74257) (lf 74257)) (lf 16255314473) (lf 34284617423) (lf 219457)) (node (lf 7821947101064334) (lf 17062723131) (lf 15195741743) (lf 219513)) (node (lf 27024935) (lf 15970888682632) (lf 6849983639570143324) (lf 12527375772696))) (node (node (node (lf 19157513) (lf 17065815630894) (lf 19157513) (lf 19157513)) (lf 32397157033) (lf 114375) (lf 213265)) (node (node (lf 76309) (lf 16522769129568) (lf 76309) (lf 76309)) (lf 33470902965) (lf 17622442811552) (lf 215375)) (node (lf 8732817945) (lf 25954184863) (lf 6633810031209914416) (lf 20427876376)) (node (lf 8174891678910600) (lf 58041037) (lf 6886012573489609790) (lf 12527912643612))) (node (node (node (lf 10342375949) (lf 24457553974) (lf 10342375949) (lf 10342375949)) (lf 5552520258781471780) (lf 31756825) (lf 218397)) (node (lf 48050839) (lf 25416259227) (lf 65397481) (lf 217441)) (node (lf 30249665183) (lf 5769115597763797024) (lf 16808995381) (lf 17070110582862)) (node (lf 25682075303) (lf 58565327) (lf 17346916977) (lf 13765131669534))) (node (node (node (lf 8135183) (lf 16518474162240) (lf 8135183) (lf 8135183)) (lf 8668436978551958) (lf 34016180893) (lf 216367)) (node (lf 25140476571) (lf 16793229853) (lf 25028950530092) (lf 205711)) (node (lf 39205230629) (lf 43508602949) (lf 127609) (lf 13763252621328)) (node (lf 6589010449) (lf 15192072781) (lf 34560926401) (lf 14041351755816)))) (node (node (node (node (lf 19983) (lf 17340426150956) (lf 19983) (lf 19983)) (lf 23802499729) (lf 30253879953) (lf 222127)) (node (node (lf 4902734447180520460) (lf 27678788686) (lf 4902734447180520460) (lf 4902734447180520460)) (lf 16257413657) (lf 66961055) (lf 206149)) (node (lf 7824008685366414) (lf 8740691487) (lf 17074789935) (lf 201607)) (node (lf 47796391) (lf 105676) (lf 6849983638762731580) (lf 14176643226648))) (node (node (node (lf 40182409) (lf 14042962368564) (lf 40182409) (lf 40182409)) (lf 8457467243092136) (lf 102039) (lf 220433)) (node (node (lf 11422415381) (lf 32242196582) (lf 11422415381) (lf 11422415381)) (lf 25952604825) (lf 125673) (lf 202067)) (node (lf 8732815889) (lf 34276212383) (lf 9023792654438608) (lf 22575360040)) (node (lf 25144679083) (lf 62241485) (lf 9024755801373886) (lf 20967893020))) (node (node (node (lf 18427031855117) (lf 17066889372726) (lf 18427031855117) (lf 18427031855117)) (lf 8597655513548948) (lf 113245) (lf 207141)) (node (lf 14955031) (lf 8740173365) (lf 65393321) (lf 197987)) (node (lf 30241274513) (lf 34544647857) (lf 65399477) (lf 33855425620)) (node (lf 32128197295) (lf 62758543) (lf 17346904641) (lf 21236337694))) (node (node (node (lf 10615529999) (lf 14045646723144) (lf 10615529999) (lf 10615529999)) (lf 7664855593) (lf 33881701020) (lf 214325)) (node (lf 5119328341847451660) (lf 25416264349) (lf 63298221) (lf 216433)) (node (lf 47534757) (lf 101959) (lf 17625670871272) (lf 15412520075280)) (node (lf 15179472401) (lf 13040390673) (lf 34560406209) (lf 22578514984))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x514548706a9441520c0ee05043870e683860e852a32af92a151fcabe131547b0d6803e51dc1421d3813151cc03e0d6546f26d8a9151ac92a0ab8969395cd363954a032398a021e154672398a0a1e1544f0a5944d518c92a0a58965517c96a5018965516cc122a454572b99435487c58630494391dbc2ce2fc89261db921d514c93e5144d1f0b08d1d514c67e08e544f208944b23a944724a8961510c92a221543f2af89951dbc76e25a543b26b8b0d390ce463908b3550dc92622154331a3823933fce2633f542f0c18025394ccae394542b13892421a854270bd8e891a9c63a13e86a5508d38605151db4768b35507cc0e26b8a91184ca0e184541b2f3828a505ca761d88145504cbde2918a81503c576502c0820de54071db873d384c73e1d08eaa357c7363578d7f3848d7e2144eab25c8ea93abc69208e4e9301f81860744e8b26d845a0de4e7b0c884060d64e6b2f88b7d1ddc4f61dd853e144852614e8e6a3a2818a39e808a4bf873a3a4897242a4e7b1ce8e7a25c8ff13a2c73a3a2884e4204e6b1ce8f3e25c8e691ddc73a3ab873a21391451dac7761da8025500c7da0a2813d4ffc08e07653831fa80621d9938204e53fb47686a94fdcae22c353f30458161342c4e20ea8d0a3898ce94fac4e226a93ea3435233046816103fc0fe0ff87a648c8a714fbc68e2e053eb3808dd5355cd561e9532b14785ce4ca53e710085da1ac42f311582f1337c43e33753e3209880e1cf53df032815d337c112055439333783914f6c81e20d873d355cd6a3978d41184c6120e84c3f30f8d554f5cd0232453d318e869d4f3c6321a753cb205882e1cf40d303481694f1c44604481614f0c6f21cc53bf09393bb17386b14edc07e4ab52c701f92c5353ce0235353b303d81414ebc54a0754ca336d8ca14eac96e1eb8965059cba628a8a71058c16200081654e9c0c605653a318e93412dbcba61918b6e1ab539f29c8c7a050539b2cf91da1ac53974df84b54e4c2ce48852672bc8cfb4998cf94e3ccfe3898e49476d1da390538b06584e14e1c7664e0cc6e3918d6148bd3522cf4ccf0b985ca12d4ca748b8ccd30bcc2e3298209484d2120ea4d4b1c68d4a29c537f33e8e46332537b30d83a94ddcad21448af14dcce322bc51f32b4831e2bc8dcf47c8359334ce023344c473118dce26a53372fc892e25a4a6326a9336298536f1f58a224ce536b1d28a714d9ca1e4ce53633968c694d7c6364d0535b18d85121ab535729d93534b98e414d3c5862c1534b3918e4148cd23235a4cb738a8af1310cc42014422b03b822a32d81414d1d1f22bc534349184e14cfc822202873d4cec9aa29c933748c8dcd4ccc0ee314cc520d6532f0d689aa3318e5e3734c533358c3b0148c3a314532b1ac91d60d64d1f20888ea25b4b6f2db8e5a3475327204882a1cf53233408cc54c7c81a20c873d338ccce3388391250c94229387c10bcc5760bc8379196c65a126531b11d883605a5317162923d4c4c76a1ca530f2af8b11326c8ea1e14c3330c8c994c2c47620781654bdc0ce0b192f54c1c58a0765303056816a11381294bfc1ae07652fb06284c5151c54619a84ed4bdc15a05a844604a52f32ff92ef2ae8b114bacc761ab52e73918df54b8c18624052df3068969340ce5e34046df18886dd338ce2633852db05987760554cbb38f8cb938ccc3e38c52d716281dd4b4c92625752cf037839932bcc3a32b52cb10f83360db52c703382ca20c81694b0c3360d952bf06180254aec0ce20c82d211a816931ecc7a36d8e054abc81a0b292ad4adce2634252b320682d24abc11a05952830329281494cc7a49486a94aacc3a31e52a706292a313184be17c849d4a7ce0a29c529b3888df94a5cce631a52931ca87aa1cc528f26f83794a2ca724a1cdfe34a472727087254a0c11a0574dff3808dfd33bc60e0e84c3730d8ced339ce5e339527f19c84ed49cc2c649c527b0b1921949dc2ce49cc556077526f05787be2a1526b0328025499ce46387438717d83850f4c37e0f4526315a81e1497ca76382cc3e382525b1c889821cb52573888c71494cc3a34b524f2b28afd484d2123394db336d8db1388ce26388524b05587b605a52471ab92434848d0148fc2ca077523b1be802548dcce648cce5e37c4d4b352922f3898df948ac2be20c896d489c29624c8965488c57e077521f2fc8926259521b16181dd31dcc763808d2947ec05204c91fa31052171c3871d484ce5e347520f348920b3918cf9481c9be480cabe2c251ff05087a631a8e5e35a4cb732d91fb3978c6947dc1321e5814547cccd23808e2947bc41e1e451eb3358d5336d8d5136ecc3e36e51e746f81412f5cbd629f51e33808c75477c4422a14cdf33791db3918d21475ccce3898d25474c27a14e86b1473cd261ac51cb300896d471c34e00c835d470c1421c68d4a3898c7146fcc7246ece2633351b73918ca5396ce5e39651b33898d491e4ca761e48a6546bc3fa46aca2e29c51a711582f603283a1) (ReplayFast.packedGroup 6 0x155927d2dcc7ea02c8145199cb722df86662c856774ad8c7159cc4520bd836959bc0aa04f42370a482354a1d2861ac4c271d681452d4cb562d48b1e309566b23f878517cc18a12f84c607685f206b849d598d6620775667486966300181d5597c292087554f0dc843a1b4954d596c6f602380252b0c60a2b052ef2fe92ed595c9be16092f1594caba593cade2f48afd03fca2e03f564b10586ea230942103ec26203e40730a08071591c2c2240407301c8141477ca4a477442f17284ad0f4c42e0f4564334084dd58fc9c24a4563b162953a58dc882076465f0b3865d58cc1ee08c562f09c83d908dc1ee08d53bb14993b958ac9ae39156272318951588c1aa578561f20b8c99586c0ae0824c0727d8c062a0ca921ec8a81585c9fe0e853234c884dd197c586305864a48643d319783d1584c29a337543311182d20584a8f2a2897a2a34ac32b08b5524cc93250c560f06a92d54fccd2a1ac42a70a993f1582cafe2649239581c9ae50f523b0339239580cbe22c3529f4a78cd9192c88256044d319284d157fc36e0de85620d0543f0c2943d57ec2c657dc07e05a479b1e68a7157ccd2a1aa54671be946557bc6ee34e8d6d0f6c5de1ac43830f583da10b838157ac1ae15255e70aa94e9578c11e19d82390c5c3f20c555df20d847627e9459576cce20d255d70178e0637e92aa46e947351c8139574d34a2cc55cf31e8a6d51ec05e31f8cda51e55cb1d68cd6571d2aa52e55c32e18b0d56fc4060d7466b19a8a59329c9ae329528b4a286b1038ca1211482fa038528f160928d56ecc1a11889fe20ec9b220e8a9156dc2425174ca73038b110c5c316289835a329936b4da8a6556ccc0e26b941e56995af29f844e29655ab2b9868a2df55a72498bea25a559f1618c165678969568c5ba28288e62fe8b5555ec5de55e559f21c9581566c82e472c8e647255974aa8131539c82e539559326e871d563cae2221558b305855a561cae2560cb0e55fc97e2c154e711b94e555ec8de08254e727e94e555dca1e352557305b8209268c332068863631289a2138556f27e845a51b556b47586a1559ca7e1108926296554320f9541558c0ee310530f15b930d557c57e2708375034c2b2034555b3938b3d555c5de08255531629425553d49a0d0554b2b78aba2c1554730d8dad516c9ae5165543026815954bc9ba220952e4b9542302c89e2508553f4788dfe370553b1628b09371caba37154bb52e814554dd2e607655332b78b0554bc98e2c2552b0be8611549c41e0d64dbf1458dbd548cade2bf551f0bf943d546d1be0d64e5339482094a6d29a2bc54c720a8159506c5823058b0d4c4c57a0754e5f4c493c138fc5720784e3b15e8b0538dd34a2cf4e270108719380c83e37bc0861c84ddf0958141376c83a26c871d375c5da2cf4dd30a2841a0514dcb2738729371cbf62c44dc3109941936fc31e0d6422f06a822d367c87a1ca4d1b06b81dd330cd1a3304c833468c81319cd1a3194c8f3468c8d35ccd9e35c4d3f3678d3d318cd9e3184c5b3678c59366cd9e3664d7b37b8d7934ecdee34e473738f873536dce3e38e4d7738d8d7535ace3635a4c8738d8c8533dce3633d4d3734d8dbd1d9cd361d947a736d87a526ace0226a4d673808d65361ce263614c4b3898c49315ce5e3154c433978c4126acdd626a4dbf37789a9362cdda26a4d8737489a925dcdca25d4d83371897535ecdc225d4d7736f8975214cd8a2144d73361885135bcd822144d6b35e88511e9cd761e94d6735c87a5356cd6e1e94c5735a87a51d9cd661d947373568735014cc560144c4b31280510f1c4420f1549f153949d50dc42a53140ff1f780fd4bdc73a4bd4e7b0178e7949bcade50d481f207926d474cbca4744ccf1478ccd4c5c0964c552c302794b1154c5524b045f710b85f5532c2ca5324a0320b8a013a4c2b23a4545706b94554f1c2a64f152b311192b14aec0824ae520715d92052c6ca9e2c64adb2a68ad93aac84e3aa551707881de007887e1c852e721f87290ddc45253143670d989860dd4d631d98a764b98d61038c60e03883a1544c0f24e0465b22f878513ac4ee19684e9543c57e078801a26f94b20de950b0dc843a0d0550752a873d540c04e0d654ff0c684fe0d646df2e185ba1b754fb0c6851a0d654f71cf94ea20c92f606a946a1b381dd53cc1aa07454ef1b386b62df40fb03e813d4c6c0ce4c654eb20c80ce05a54e7306946d538c9da29d52c310e92c1537c66e08c54db305945d535c0ae05145f717d837e0e554d32b3932d533d29a29954cb20f8961313ce023138051531c2f60de54c31c694bf1d58a7552ec02a04f52cf1bd8731281cc761ac43c726d8a062a182fa0db83c64b354b721f86f21c854b306b855e07754af20893c152ac9b252854a70cd84ed528c8264f052eb19192e9152c54a06281d9527cae2481549b15893f54b4c8e64b45497172869d524c192009548f05b8025391caba2654d173918d1548ac8ea48a548b06a829e)) (q (ReplayFast.packedGroup 6 0x265582f30489ae2c0582b0248731609c9ba60453e34f880924f0582311c981f0c09409606c906315479f36c92aa1e789514a7d29e0d6521318f92121aa471f21e871d4a6d6aa2e692994c6c2c601f9319605c12608e5813021882a1cc55bf20889fa26c8dda306886e2a486ca51754eb02194e94b6c1124b64afb0b995bd285ca161be83062ae8b562be8995603c4565ef580b037846657d556f20b956d025c0963ed57fb2f397f9601d20a37d58030c189955ffcbc64a2478f34c86b10c7ca222b4831e0d38cc63368c46382878e5fd57fb1f592895fdca2229c57f333597ef2168d521c657eb24a97055f9c07e0ac8e9206a93015f8c6fa0c096115f7c9fa1be96055f6c8ea0ae8186258887607457d702494ad210c8420b295a50a4c07e0a457d30c0808248e537f4df835d5f3c83603387855f2ccfe33357c71108a5955dcba655d5263062926153dc07e53d52f701f92f50a4c18a0c2923907dc21e086829207d542f064942d33eccfa12c55f720d95f54afc0da4af57c311c97bf02081695eec83251957b7056978710f812950bc0de1be942d5b8c0de28483060e856cb10d81254f3c57a1314def2ec962d30acc7604c46f31bc8ded2c7cb7e2e08b1e30a479f1e781410f9c3e64f3446f15f846e0de54c7033808653151073a89105456ceb64564efb3988ef90bec9b60be410f0fe810d554c08a554402302280214fdc5664fd40fb09780f9592c7f65b252b706c96e117cc7ee592456b15a85f1268d2b6268542310594215d3c08e52a4dc31fb8dc15ccc9a63d055db0b995d95c0c7d65cc553f201953d47cc51a47c56ef21397855b5c1a25c04ddf0168ddd567c2ce5675517023951558ac9ae5d353df06c96ed0b0c2c25b549c702093dd198c80e27142371988235511c2a2511561327d9629547c9be5474097025961154ac5664bf44531149529557c09e55755430b295413a8c84e3a84e632138e613a3c84e3a34eb72138eb539bc84e39b573b21397393a9c84e3a9448f2a8848d5eccace26a57af1ce81aa0a881d25a994460618c02240524302381d1135c6ae49084d5541d3e226c808e1cb870e54157ab4f681615e9c53609b81c15e8c3220198c5121ac27a2ef88de1778d2e3488cae4d2957a21a8b3d5e7c9be160808a0dd579b022858a07853af06b93ad125c496180849d2f5c9f62f555371aa8d2a34891e24d294ba1d18b3d269c84e26940230de802200695355e5cffe5e4c84e39f573731f8e0a31c91b25cd578f0a289515e2cebe3b0964e5e1c9722ae8ebd5e0cade3b0577f2e18baa2ef8ec25dd8ebd3a8c9723a84e6325c8e610e1c3862c4576f155976d5dec4f614b84fe457976e42b57772ae952113acae215684e94fdc9ae4fd577325c84f614b84fe3ae8e965dbc9ae30493f55dac91225457672908bee2a35253303895d03ec3f603e863e494544b09082720978f7e5128fb55d8c7a6362575f4ad8d595d6ca4a5d4435f147835d0bec9fe50982fa11691de5d5c55e0d0836d5d4c9fe10d8a855d3c9f62fd8a915d2d31e303972d0e4c3921ac57472908a8d5d0c9be1628379576c51e1728402576573f34084d55cec9723a54eb725c8eb55cdc71a2678a7147ad1ea1c65733288841e2f38a7135ecd7a35b4e8318f869d39bc9723a049a725c8e6d043c63e0438a2e099890e2f387d61aa8d2a30d8d660ea89a635e50874218e8f25c8e8d438d0e225c8e9d5cbc9fa5cac47251b515345489723ac43570b883555c9c3e25c8c2e60d2571f0c697175c584dd5c6c5d22ee86b1212c84a34a570730397055c5cc3a34446d715f84521b5571311792495c3c9fe265570b0fb8075480cae2480407701d83595c1d3ca0a889695c0c1020c98c415bfc31a14284e14cfd33e49655c313d95c15bec5b6126526749984b134fc7561bb89f234f8de55bdc6b248384b15bccc423244ddf03b8ddd5bbcae61a384ed0bfc2fe12f550300d95015bacd261a756e711a92d934dc3de2a3405334d80515b8cae61a3893213c8b7a08f82965b7c5b607c484b4788141211c84a1ce88455b6d29a29d56d730288ee259562324896215b4c5860b381d559bc41659b432b18c832a0ea52df4f292dd5b3c3a20e6837e18756cb4788dfe50551ab0fc91a92a2c4762a256c74ad84d95b0c2ca4c796a539fce7e25c8ff55afc3120fc83595aec9ba485c6f648556b724d8a422f7969d588cc1a205896924ec93a0a796214f7c4564f755270c895253a9c9723a956b326b8c0e5abcafe2628a7d376c6f637643872628a810bdc2f611483855aaca2a2e68a71055c0ca01f81555a9c92225a472b02387292a2d3da2a256a324882be2068969591c96a591895d5a7cade2df4c4b3128d595a6c01e00187213c7c9ba4a44e673c78972399569728c890a31549cb2728bde2b796931628b0d5a3c64228d83a95a2c27e5a1c862070410b1c2832e0428c41271c9c648556830a381d559fc606597472f1c7800e1cb56330a3963159ec906221527f) (ReplayFast.packedGroup 6 0x4418bce01f826639f83022288eba26f858a5d08372115843e0c3834213281ae2b894b254a949a3a4953a090816e2a98aba3088b5a24d88861bf8d7225c8a9e39b96ee39c89e217580b62338e522cb4d7335e8d7240a905e38589e22898ada298426701f8bce107985a3ae992a25c8a9a50a997239c81863a4952a06581aa5ce8e760c682664d759732a58bce1078a9e65196ee01b827a4f3993950ac51e1428e8e50a97394f3c5ba1738e8e0c2818a4f3592b1078d7a530851e142908642b942b06295293a5c73e24888fa438915a3be91060b2807e5b0931e2588e9639f94b21ee942a4b8cbfa4b8979950ac73e248931e25888be2e18eba50a8aa225c8a962a68a9e5ce85122bc8e1e386934a34099223af8bda2ba8ec2221863a06584d950aceba1cf89224c789622e18d7a42b87060cc8ad250a8bda240916203189da4928a6210f8a26417542b3ae90ae2b485122ba91662218a1e18e81964fa47bb01f887e1ee81d200481593a5c2ca1cf89224c789625b08b8601f841e6168eba2fe8be224081863a4952a078819606a84f615e94c242191563af8ec23a58e761748a9a191831a50a4ebb45789723ae585b01b841e14e94c24558a962a696da64d875638a90d33348d4e540871923ec73e1bd98f21c3808e4cf9292270925a204992a65c884e65e88fa22390052d4d85a4638bce43c48fb1cf86f663c870e023933e4a489c2496881264a9972017884e65e9962230897e25e8986223918e43c953e32a8862216942240e88fa06180d659648fb21390f223e8f8e02b820a170957a16e90d22d49199658c2420a282760988f726588fa965ec84e45b90e63fe917245a99772f192cd65cc84e65bcefe65ac88e3c25967090827a0998eca3b3996306181aa490592b1cf870e023925a20486f64a489c24cf98f239f90e245691523be841a2f3828a64a91563ae8a962a6853a656592b017828a1068972457853a51e992a54952a70c28abe4a9595f016819a558555702b9555635c53654955c74978cd61d895c54b3c4260c8805e14e95264a78cda2668e32217993520fc83e4b34b3b2ce8b362a998d5081c2065238201585c30618380d6585595b51e8e3264d59570d6947a3358c3e309d2aa3098719654c7ea01b993638a91e23348d4e01d95021c6803e1d68139653c0864c9815d652d32253f594723394e24d4992112ac4aa2cf535764889da4d5594352e875630f8c721c691ba54054c301b87e61c183220d68cd63368d5238294c164fc24252e52874a18a7564ec41e1f986b234a8cd23538dfe54094c164dc53a2bc59330a2806e107807664bd47a64accd638292aa370525f1fd925e51e59271779399505d47a3358e0a4aa9415648c9da2cb591f40e83e241b591b01f892d49ac75649a591701f830226d8472157836e4ab8341644c63a50a54bf31f973638294bd18cc63250a58cf09c98cd643c41e1088ee9642cbc62eb90f5338c2e6338590713f8c51640c26252e45e31788ce163fca7600e98fb1d8813963dca1e43e58f30238f1d538c7ee2ed94e111fc07e0ac80c6056924a046847d63bce0629d57470c0974149ac75a576492f0c19269052cbea24b8a425d1896a05287c1058cc1a0b4847605887be2a358eb2898f25639ca260fc98e15d1cbea5d158e33118df24da4ce3338834d637c0ee09291f9636cc6a04d58d72758995632c41a5498bba33498c9634c24225a58cf02b94b9632cd2a58b58c34c798c1631c11a27158c304687c162fc3de4ce58bb1088359250c11e2505233111923162dcbc2108964962cc1160564bd72908bd54e9c1164e942a74f682a562bc302020928d502c5820c089be11a940962aca4a2a358a71028ed5628c9ae5c3c3065c3589f2c88b81626c43e0d08371625ca4e1a48b7d624c0ae3e2413f201842604f4c2b30a86b1623c41e4a7588b03d842605056f35bc9685621ca0a27e91915f8d7e2446548f029948d4b3c9ba02192cd620d87e3cc85423f9587f14f853a399585b2f28bc243b54cb24598591dec08e1c8409b0b2883202681de21d887e532877a1c854932168d49264c82220bc9ba02392cd1e0c6fa20b97de26b8c0e32989fa5608a7e2a489922b7887a21c8a5a1cb895e11380a21e088ea524561f1be80ce0a488325ee807e0b28ac648f81e2618887600689d2258877e26540db036961d273c08652a43e731d83e5027c9ce02757c726f882e30389fa5608a7e51b8ade5f157b761e97b55f5c9c25f5409f02783711e6c7d61e78952381879961ec1aa0a6966161dd69661ccda2254586f0a781aa599586b1a38b360cd8b162958b81619c6fa27e89ae5f38dc623f446f0c0808a11b586320a9515608c9b6608585f173928903fc90e03f585b3158e19615c2c601f81e111bc9b611b58532738b0d613c9ba2c3471f2af86fa26e871d612c9ba2c258271be9825611c606063c18e131471f50f8b0a1dc871d610c46a607583f26f8c12526583b37c8a7560dd69637c583327e89b2))) (q (q (ReplayFast.packedGroup 6 0x23b92253abc6ea0178426213889646087065cd957635298ce35c919e2898f8e3f1893641b81aa0a3811e3ab51a7213910e65d9115045c03e21388fa1cf81163c191121ba807e213889646391a640081560f783ea41a92ae3ac51a701f884e0c089be16297460dc843e0d081ae4c58eb3222916d055c84e45f870601b83221c68d52335835a147850a42495ea42e411700f884e23e873e0458b862f38bba2f18ba607f96c23bb8f023c28f0e3c486ea1c18aba2b7964e38e958226f8ede1598ed20558ee107fc84e442917245a917645e86ea1c18aba2b7964e38e8b0626f908a1598ffa42c8157107806e47a94fd045c03e21388fa1cf811605581fe3ac83de1078ed202297453acc84e3c087063ac8ed20c0808a26f858a0dc830e4698f0e2ae964e54e8f122b29365469c84e23589da29d8df64d2885e2cf85ba1748ede2af92f93acc84e3c087061ba806e530957635284f6147850a3c48a1a2898ede3b88ade24d8eda0c28abe06284be38e868a1248bd262741ff00f88fa0458156213873e01f81fe0f7841e0fe97463ac8d632228ff907fc03e23e8116055884e35891a636c888a07f52375e6960e0618f5d07fc07e2138ffa0c089be16297420dc987a115843e0c38fba40b81fe41851a701f884e1cf89220b296c24c78bfa2f88962240818654a979a3f7979640383322b587064d94d6301f803e23e8116055884e02e8d6236cc88a45a4d635308513147850a2228397213908a57a90b102ec34601f803e1ba884e1cf89220b296c24c78bfa25888be24081fa061847e078838a13d94c2360918631889da02e8d61055c84e1cf8eee01f851244281560f7841e5d18fe9055c07e213910e0558fea0c089be16297420dc987a115843e0c38fae407905207fc63e04089e228983aa48d8a75055c84e01f829a07f88c2218885e055429b147850a41e95ea42841ff01f910e29d936a53889e22878a26446901e44790522ae8bd259380ca10c8ade260924a2c181ce646415744383223818dfa37c8dfe32b8db246e8cfe3398d2a0d6834e540802a0b891a60468156090829a0ac86ae1ac89523eb8f76089862a16e85d607f90ca40780a60df84320e5415701f8fd641e8cce407843205551a70d1910e0ce9052289832a0ea98e642886222b2856606b84ed3f5c18a15e81e1144c07e443873e24882ca5b0931e2fe8be2258890244780c60618a1e492952a5e681e20f790a23fa84f60cc8ad64a780364ce411700f884e1cf85122258f0a0458dd72229171045c07e21381160f783fa4ab906d045c9220b2931e1ee8dd62138fd6401936a2178115375c84e4608a1a28998c241b4117213807e0b294b242f8e3e42584fa248931e25888be37d8dfe4d28d2a0458f8e03188ee603919a40e89da375411721385ce4ef86a23f1862206a811608e4e3f0628e3d3f5c84e460807e10794c2147850a42595ea42f4eb32138ed24ed8fd5144c03e21388fa3bb91161448e172239109144c07e2139116443873e24882ca5b0931e25887ba3858fea52c90a20cc8512389c3de0fe8b4b4ab9051144c84e445910e4288ad21448b4a3dd88ee44689da2aa96d92d2d11644390a22b485121cf892207e89022f68b462d2911e2ba91a6221901e06585d66444e17213910e107853a353911e2f6945644690a22768aaa2b496d9353c3222878ace4a78036638462f2af8616131460306182ba5e641d715981ae075426709c94d500fc26623e873e438915a44184260188d4e3ae8e1625c803e2e18bce2ee8ba63ac96ee3af8ec25e0964e5608e3a26f85664218e7e5ce94fe33592aa6338d7239c8e7623b946100fc9724418062456812e00f8e7e0c0808a26f858a5d083721808846454862e39c818654a93060d0887621f83b60ec87c118bc28a26f808a2a78a9610988d202b98ce31b91b64d299225bb963a4f39571180c58a26f808a0c08a9e2a5897210992ee1808ebe31b89da4d299222cc88e216e85d239c8e8e061947d180d8ce35c8e7239d82ba583403f2a78a9625c80621098e26454828a54f994634a96ee3af803e13d851e142942a3a3973a00280061318ae216e860238e86aa3a68bd218b8ec100fc28a018842664c925e013803e1d591c1389ca9e2a58972018842638984f6147850a50a8e8e5ce800a0018abe1318ae24eb8b0616e82422fe964a3af8e4e2768b31389ca9a25c8aa201884263898e7206182ba4d7819606b81aa5ce8e760c684de097964a343535f2a68aa24c481d642185665ce831a53f8cd63318cda4aa8d0238298fe1374e27018827264e85de5bb93cd385cd4e06d8d6a3638e162f388b5385cd7a3538eba018842652f98ce35c8f7e3ed818606a828e5e681d639f84f65304d4f01884262f1985a39f808a3858a962a68e965b68af21d8875638a91e23538e2604e4e971448526394d73a57a8e8d385cbc66168e7e02280621098d7a52f98ce3df818635c8fb606a828e0744d730979481099ce9623e873e438915a4548efa) (ReplayFast.packedGroup 6 0x45907938ec0d61868e3a460888e45a4e3b02386f64a4898625f856a1c387221ed87ae18680d6108805e0c88e3a3ac91724258ba2467948a3f180ee098947631c91ba53f90be06b8ae62214eb3108805e2f08b9a422917a14b948a0d68fba33580ee4aa813a02980ae59681863e04e3b0c8808e1bd9292261897e15a870e1c887ae18680d6108805e38e917242588c23ac84f613f90be06b81de22182420a78ae65928fc64678dae5da4eb30c88422017835a0c58cd6336906e4aa8e0a24e8a763f187626404e3b10881162239089045cab214b835a4a78cda266937102dc0b60458eee3fa88fb01f85e30b1815711a857e078801249241171bd808e18592922708ed102dc1560c88116161861a3bb807e0b18602615927a41e801206181ae4928f7642883de11784fe40789e20b980b6178461b1bd98f1055d10e1858f01045c116055461701f86f61c393261c841570558e1644546030b1807e49841571c3808e496881265b41170b380d63bb911601f92b25b092624148bf241e83f2447852e2e18d4d035c70e023880a49640bb1cf910635e86f61c3808e4a498f2496933e270898625f8eba1ed88124548e7e15a8efa2f0805e1088322421852e353835a4598cd652292aa3ed80ee098947500fc03e21388fa03590ea43b90d61c186ea02e80621c68d4246c8d5237e8cd604586023f9830202289be16297460dc83de0c38492055953a4398aba53890f5180d0ea1c184220c8807613d849205590e653890f62ae8b062e18bd263d9369055c1562e19581124d0ea2b28ade63d8c45055d0ea29d936a2768a1e43d90fa2ae8bfa54c4117213811643540bb00f884e23e80d64358eea01f815602e8fe60c089be16297460dc843e0d081ae4c581fd02ec03e035884e23e90d602e81ff22290e5034c1ca2c140bb0d1873e00f80d621388fa43581563ba807e43b89225b0931e0b28b862fe896202e89020f780d211f4157213811722590f1035c03e21388fa04580d644488964638eb22138156400808a5d183de16289be01881fe4bb8c6e46491b6235886212486023e2449309c9555055c0621ba884e45f87061068322055871a00191b23548c7233598ce35c80763e28fc213d81aa5a041ff21398ce35c8f8a4d68fc1035c11600f88fa1cf84260358aee12486161ba80621868b862f38bba2e981fe38e97961c1871a46c8c726338d724694e3b21389be16296924bb8ade468461b01886ea2138e3a5e58db216289be022842621392ee186918631f88d6276876602b86023e14e3b01886ea109884e1c195765cd871a6338d7246c8dfa3708a761d889da52e91a6090808a48d46172bb884e3fa89be16286162e18bce2ee8ba607f92ee44646174be84261858a764428e060a292aa38e52fb0c0858a02289be0dc89e240789da50d911a0d08aba2b89539489d10e4da94e228791eb44696524474e3b26f808a0c098ce52e8f76029818658e898e009461716289be10992ee44689da29d8e064aa98ce1808f75124caee109884e01784921ba86162e18bce2ee8ba607f8eae43291864628aba2b78e3a560908e15990b653f8cd635492aa1c68d721bf94863ef50cb1c191ea5494eaf21384f614295822b88ade43146171ba805e109884e18589763308eae6338d723e18fbe06a90ca061828e4c481d642394fe42d50cb3358cda3548e0a1c68a7601098f93abcc7231f91b246e8e0a1c68a760139502278835214782ed186c84e6338d723e1935a3ef46171ba805e109884e1c19736530871a35c84f614291b237e8a761d894ba090966206b81aa3e944930178aee109884e44383221248b862f38bba2e981fe446911e2ae8ade2c184f60d68cd64aa98ce35c8f764898fad124c84e443805e186849244288c20a2953e5088caa4078306218862a13d851e0a6907a0018abe13185ba185961a3dd462b0a28322017842664b8359124c05e10989223ab84f6147850a0a6907a428800a0018abe12f93ae131849209082a216e90ca5928fae18a95f13abd10e0c8805e109835a0c5929e33590522868a1e4aa911e35c8ade3eb869239a461b10987561d68a7638195d64aa851e142829a52e907a428800609093ad035c116109803e21388fa1cf8eae03586ea018935e1c19576186871a2e18bce2ee8bc646c81fe46792fa466535f2138896460535b06182ba53c461b01886ea109884e1c195765cd871a6338d7246c8dfa3708a76276861a2259171186c84e225919e3e38fc61869199469c84e3fe900e3d88f9a402861b2f69225035c84e4458fea385884e4438bc610980d609082a20ae8fae3dd98ce31f91e23828d2a4da935a2878a26428911e41481ae1578ae61a294a5035c08a2138e3e0358ab241e40d7022910e2f1842638f94b241e90a21498ad24dd96da38a89da27891e2446901e6338f7606188ee035861a0874eaf109884e0d1805e46986ea3ab8b862f38bba2f18ba665e919a460919e1c1871a46c92fb31c98ce35c8f8e3f19227)) (q (ReplayFast.packedGroup 6 0x10881d6441805e2a68aa217c804e01288fa59881ae5ce851a4c894f923ec04a0138a9a2a884f615595024c8973917cc8fa59881ae5ce851a17c48fb13d855617c9739185c55634645f30178a9a2a8831a53e8cd63318d524aa8d021c684de1d6803a04e41d7108805e02380d649891524218bc214b8af2055d6da38a87624788cd251c40bb2a68a9625c884e39884d201f86021859086441852e01b86d64ac96c23a18b864d196bd02dc03e02d80ba018815623e81d609082ce36c9156460979645a979e17c903136cc2ce1c18db202291a73588e7d36cc2b60a782ce09092fa36c86ea46983de35897463754db339f8eba0c089be5539745075c0b648981d6460921a5e541d71ba92fa01887061c68d424a88006022900661b96660758f9a0658db23f752a301886ea1c1871a35092fa4c4888a4a891714c4c65e346966242f819606a83325588fc54bec58615f90054a8d50e3fe522739f8eba486c08a54348fb00f80b623e82ce3b9c8961b548fb00f80b605580ba23e83de0ff8ee6479c8964554ee702d80621c188963b94fa3006801240286123f44ee71cf8e7e417830215f808a0d9855224e81e20c390ae3ed818606880ee3df8c4202b824a63648fb00f80b605580ba22588f936cc33255848fb0188d7a39f870615f808a07881863df80ae022857e346922242b819606a83326378fb5055c03e02d80ba10888fa00280060558ee61ba8fa209082ce0a782b6469870636c51a701891a61c64fa310880623e89182161986e07591a24a88fbe42d916a42380ee09891e653f4fa310880621c183221c68d423548cd601d84f6486922661b966607592a20658c4203b8fa613f8fa1489c4f61c191724898fc648dc1aa598522701880ee09891c1486d66206581aa31080ee3f191a330592253b9c0b610880621cf8d7a3ae87060c8858661b8fb603b904609082ce05091c23b99151411c58659981d606590ae4a88c5213f9085055c03e02d80ba225815538ec1ae598415702d88a245482ce05584f6146966206b90ad055cd7a0c880b61c18422018873e01d94c20558cd523ec03e02d80ba108806223e90461ba8e3a1c191a21c682420a782b6469d1b24708c7203b94ba02b8f5d468d2621ba80621c183221c68d423548cd601d84f64688dd661b921a0658c4203b888a3ee51a31978d1a42594fe42f504702d8422018873e35e8eba1c18322161865e61b91523ed80ee09894764708ee731a8c7e52f87563108e0a2e18ba229a81a24598a1a42b893619c969d23ec03e02d80ba22580b623e82ce1b548fb35e832202d870610880621cf9262421852e01d88a25308cd645481572e18bae2e68d524aa96a64ea9162459871a1ed88ee522875a3df8fb609294b902ec0ba055864b022807e3b441571cf803e02e84d202d864a05582ce41141571cf84d20558ed25438f09055c0b61cf8156401865e358464b00f80b61cf80ba22584d33be88fa39f448b00481e102ec03e02d873e01b80ba1ba864a0028006000807e3c087061c68d423548cd62258f0a12282ce405448b161986e3b38d023c0832259981d60658ee25b58eda4a88ede13f94fe1028ed617d8ee612284d13acc3de10286123b5464b225864a38ed1821978db1192c8961ba806e1c183221c68d423548cd61928e2e0f7840a4118e3a16181e2004924a4054e3b3c2903a0328e3938bc06e0d6835213d82e238b94fe0b98eb2411c2c6405c88a3bf4eb3078801238e921a06b8ee25c4901538ecf0a5c4903938bce2e0b18ede3c28abe15a4e2f49881e24258ede004927a61b924a0658fa21118c420409045192c65e3c292b25b0906e2e18a260fc8d4902ec06e1cf8d7a3be87060c8807e0b18602421864a02e8eba161927a61b985606581ae3ed801242b924a13f8446314810241740bb01b852e02e86d72289151192c3de102924a032902902ed2b25b0905e2e1831502dc73e02e864a38e8fea0c0857e02280b6445845326f9746553950d02dc0b6385910e022857e0b38d1a38f81e259890a241e816e004818606581aa0cc8ad21418ab23dd8fae23680ae09280ee1b58af22168bae446845240789e24e1966d1b5ce2a38b8e1a4788cae340966e08284e240785ba18886d538ec73e1bd808e035861a4a489c2401888e3fe464b1cf80ba02d8e3a1928b8646880063ac911616191a6489c58656088825b44eb32e184220178bc22eb8b9a442911a44782ce24896a60b087aa1ed8f76515948a02b90a23eb8eb253e51a32e191a2445858619791a74428ba22ed911e5529119468cb864438322108805e2f08bae2e6910a446911e0b389225a982c249887b63dd907a52280ae14b8fae0d68eb303b824a33592aa04d464b1cf80ba02d8e3a4438322108805e045910a230864a2239115192c58661b8fae03b8262592947636b8c7e2548e0a244911e2b78be655f9225045c2ce3ac800604591161618c161929665045d10e045907a4eb90a221791f13acc2ce443865e4989116) (ReplayFast.packedGroup 6 0x2e180a60048dd626b82b6130974658a952a2a18fda4038ffa3d8900a3f789d6173886a1a9481f00f873e0db90061198d61144d5064458eee3fa82ff01f82fd0e4c03e1cf875201b85123c091824f6807e26b84660ad84c2083916a423918a40c851e2ea84020b985ca1d68392419475b172840214783125c9864255a45131cf803e1d4806e1ba87060c8871a3508d523398cd61d68512002807e0038f0a58490161b7c81624882ba2409251144c73e00f875201b83221ba87061c68d423398d52335875a20786de1448359207c73e20589220b282ba3c289ae30392520ad93f62408ede3b8962a0f794fd1d6c03e1cf875a207807e405481f1d9835a1b7c3de0fa840222286dd1d9c4f6147850a078818a38e90711d6c73e205892225896a65698c0e300919e3c2890201f824a031906e05683ea03a968d1d4d50644391163bb89ae4f6807e08382b60a6901e41e840217282e6119910a130911e2ea86e641483931138a4a046824a2a1815e09089d602983911b9c32219086a234a8cd230d835e00a968d130c9ae2b78a422f796ad119cc0e5b0422f013803e541873e4388d7a4418efa3ae807e26b820e40a82b6421822e39f82ff11c974508bc7060c8806e08b42b72af818a15e96362c2422f100851e0d68cd6354926a1c6420f27f8466032881d013c03e54182b623482b6225804d039d8ce35c8f820a38fb9013c2b600f9506385822e00f95063fa808a0c082b6083812e01382421cf88160ae82fa3dd901e03988da02b840e17598ce31b8c7e46d820a05b886605f80261d9907a26389e615c82fe131911a4bf84950adc20e08b804e00f9506438910639f86d6022830200f9506441806235e870604b82421cf88160a882ba0be8fb63df902a03980ee02b840e17581364708c6e1b9875246d9572009422f013824200f9506083822e0ad9506130853a23444c354188d20c8805e090841a51e835a30f8cd622392aa35c947652e80421d6871a44282a23eb422f01790e235e910614e841a0c88706655420f013803e083822e13048d322590d5130c89613046df3bf906240b93da01f9281130d506385422f54182ca08b420f013803e54191063be82ca1b5404f1cf803e013820e130889617c46830228e3d17cd5064358fea0228e3e41e85262ac8e16541808a38f907a205892225896a630097ae0be88be2e1911a3eb901e174825e10389e64e644c354182b60178322225845354190d614e841a0d68cda38c888e44288165a995a63008b86447911a2b38aaa2bc420f013803e1cf820e541822e541824a0db88963fa436f01f830211c89b65d59821083c04e00f950608382b7225910d092c44e04697a9083c04e00f9506083822f2258eed083c322013889601f803e541873e435853a223910a02d83de0fa8b49052c0c662c8fad02dc07e4f695061cf89225b089622108b86300911e44689022b38aaa0318af2492815a38a844e03a8c365a39051013c03e541873e4388d7a441804e3be80b639f808a052840e40a82fa20586d5052d50644186d60228e3e421852620596a656997ae52c8b864598fb642b8ace191825e0cc81a24d040b700f9506441804e3be806235e87061cf841a0c8853a0d688a2335915235492aa205892225896a6569871a0998d722e18c02459875a3df8fb64588ace04e818606a97ae65480ea03c800a2a98aae08e822e41790861a08686083849e130404f00f873e01f804e39f830211c89b660897aa0db855e0468341013c03e1cf804e0f783ea5ea811a417404f00f9506441806e14e8d7a0c8807e4f687061cf835a2288cd633487ba4548d5234a814a24896c225897ae1c691662e18c022408fb61b9864645881861a8892e1769029012c0ca5c4403f00f873e012915a3ad804e463858602d9002075c302022845102dd17e013918e18691121c186ea161986e3f0806e0c8871a35091b23548c7233580b603b8c42065966609082b6624813502dd17e0c8918e18691121c185863c1807e0b198561978e2e00483de492404f0138896444404f035888e45b404b00f873e02d884e25c8a962a7804a09082ce0b1829e0ad91523be8e7639c80ee02b88d20138eba161861a441806204d8c6a31b8e5a4d281d60928bb6648424b25c884e5bb8ebe2ff8b05075ca9e2a689722138ae25e0973a2e889121948b69013c84e01282ce454804e5e481d62289105075c08a1bd963d013c84e01282ce4548bc20b18efa0908a9a2a5805e62d88a238a8ea22bc86f6023929214b898625f856a3a3404b213804a3ae9226161861a599910606581ae01b973a0138efa10880ba4a98e8d02ec31a2a68aa213f9949013c31a2a68aa2213807e1809856421801213f924a13783de3438cd253f404b25c884e02e804a5e4857e0228e3e0789086007818639c80ae58f9106018857e078816e2a68a9625c8aa22138616488973a06581aa1418e7603b824a04d8c6a31b8c72340920a38884da12c86de2bc404b02e8a9a2a5884e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a8884e4f6807e119820e130942a0ad915239b8ec23a3977e10085ca1d682e612b8e8633f824a34982421ac404f5418ea201b8a9a2a58972213853a0058e6210699523b98b862e7881624896a63b082a22908e7635c8c7246e835a53e83125ce95aa3a1401714e95063a88a9a2a5897221393da01f80160f783ea1008e864a08e6d005c06e3b982ca5b0824a2e18e862bc8312373400f00f873e03e8076003846e05791a5003c07600580fa003803e01390e23f990f21ba89b6022858a554847a371974640690e643d83de11080b227988c2544904d01dc01603e803e1cf807605782a607f83de10184d222284890e1c9ae3048385122ceba1229029134d17240b848b26b8c1227f8a8107fc2a61cf803e01d815e03e801601881fe460916a161921e5db986e2b790b63ef918a0eac1a20988912194822907fc2a601d80fa005803e1cf87060c883aa07f43d73ae986e3ed43ab018888a3ae89ae30485865db930e61b90ae4218fb6068977a4cc41ff0578062454917207f86ea161921e470888209096650a9c73e00f80760578ee603e41ff03c80ee418893a3ee407703e8016018800e00f873e01390ea43890f21c186ea26b871a3508d523408cd601d8dc61b781fd01dc9ae43a83220d184f6159807639e970a427833e0f7901a41389fe29294125d48a8243e87aa1eb87b62bd8ad60f588861889389005c0fa00f873e00582a611b815e35884d1005c03e1cf80160f7848a19583aa3c289ae30485860e143ab4f6807e0b183aa48c804a161991d207cefa1b58eb91efcefe45c86d716183a9195c0fa22580fa1cf803e122815e1b5448b00583de03e806e003803e1cf804e43a90e23ba90f21c186ea4f6807e26b846658a871a13082b608390e643d8d4643e907640688c22ad8b9227985e638d401703e803e1cf82a605780161228dd616183aa405448b03e889600543ab0b193da11d807e12295f9005c73e00f82a605780fa01b8d7a3be91521c183224f6847601f82c64c295fa03a801600490460acc8a23ae42a703e800e00f873e01390e23ba90f211981fd03ec00e00f95061cf90d6441910e11b8fea0c880fa3bb805e057910a0a9911626b8c12161921e5db8b1261b8ade428898a3eb911e0688a82098891219483de08a42a700f950600390d61cf9106385815f0b3962103ed50611b8fea44393da11d807e0b1930a57e816248c97660a9804a03a87be031910a414911e3eb901e2a38f7623083e228d86562448b8609483aa5518951003c03e1cf8696013815e00380e60ac80fa11e881e103888a3fe955240b481f00f815e003869601380e61cf82b211e80fa22286ea26b8ffa022858a55497461108dc640b906245d80b203c88d6279938111ec9ae018873e20589225c18c0e49486de4fd88ee58a92ee0f7858a5e58f9a3f78f621c1833206880ae63740fb00f873e1a5804e057800e0ac89ae039806206d8d7a2148e7e1c18c8e0c0808a162955227297460ad8372371902a45983de11090860c3834245886de02c8b9641785ca13294b245480f203e81a609091f90acc0e63ae9006375808a46087061ba806220597ae0be8fc640e825e03b840e47040e754191064458fea26b8302022858a55489ca5d182b60dc8dc6407911e0f7844241e834244680b217689e62e5905252c8ab6190824254d400f0578696013803e10682b200386ea207847a222841a017916a1c183221c691b23548c723358d72039835a3ee84f648d447b26b805e0d1812e297873e205892230392520e486de22f82ba2c98aba27d962a4bb8afe29f84f62b28a1a292847a0e2886635d90663e18de203c80ae27a9381219c7060c8932d207c41a01791821c183221c691b23548c7233598ce35c835a3e38fc613d81c706a828e598400f0ac815e0178696013803e541873e44589ae071800a003961244688d61b7910a20784f6147850a41e9202428481f2ef828a106881e40789fe62896062a9886a41e481f2ef828a02c88664f946df1b78391071d506443841a017829a071910a20597ae3038fae4fd80ee35c90a22688c71071c9ae54181c62e18baa2ef911e5dd9119071c28a230950626b82b641e829a443841a017864a40789fe20787aa1eb81c644786a641484362a08bf64468ab621ac5d24e686b21d8886734a91e237441c727f830654189ae0ad907a2b78bde54888862c38a822638aba06a81c610d80264468fae41480a617480f9207c9ae44384c244786a65d690511a9c322106805e03c94764a5968d192c28a10680b21728a0637443932058c0e5a942b30578696013803e54181b635e910635a8eba36389ae0ac84f6147850a421920242b42b30c88706106805e01d88b6335828a08bcd52309415f1a5804e08b8392192803e0e485120578ed23c2830226d858a55489ca0ad97460dc8dc63b58f123b783de11083423c385ca2e58eda52c88d62ad89e619082424fe8b3d057c03e1cf93da207844e292811a4ab824a2a3815e09082b2) (ReplayFast.packedGroup 6 0x3c68242520447b10887f63d28d4e29d8f5a1d8993e4cd415f003815e114c04a1cf880e26c92150fcc3f610390525d6901d0f8c19e4e843930c8841a0d643871c38dd9057c00e05783920e143ab2248f490e4c89e0e4428709f82863bf43932238f450e1c00e5cc836f22a91510aec70e0219326496415f003873e057804a1cf800e1c3880a496805602482ba0e1836e2278f490e1c89e399436f0db83862278f4d0e1c7f62278ec50dbc89e3d382fb2f18ec64b38f4d0aec00e61f97324568d7a39f8efa09f98d61088bc61fd9415057c016012cf36010c89e441401f10483fa40798c641440171bd870e380400f1cf800e1f1804a005801e2138ea21f89151007c016007873e00387c6012804205782ba1fa87e21ef90e50aed10a43591161fc86d63bb415f1d3874a05787ea1f88efe45a917201f89ae0ad820e422902e0ae82fe3fe42bb01b8322576415f1f1804a44287f21d48511010c0163b98041039c44e62a40772aa9925010c73e00387c60128016442803f2239105005c01e1cf800e1f1804a057803e2138ea243887ea39884663ae801601d979100fc73e007815e003803e1fa80420398eea11990f1039c042003803e1fa873e248801e1f180e63c08f0a1c189ae130970630386de3c48ece4fd89f637186463b88a7e13d83320688ad628693e9039c04200f873e248801e00387c601f84660b296c25eb9182258824a3008fc61c1836e41b8902401832e0fa81023a4806e1d981963144043010889600f40b72b3804f3618ce9010c00e00f87ea1cf801e05790e235e8efa1c184660b288423ae824a459836e4178ace39f832e0fa8a3601b853a4cb403f1cf801e057800e1f1804a435803e3bb80423fa80e626d804e2ec8b9e4468bd6447404f1cf801e057800e1f1804a43580423fa808a0be901e00f8eee443910603985f20ae8f7617597ae3eb80ee103824226d89221d3874a013895e24089f64778a7e4148a1a0cb9211013cbea300911e44686462aa9535010c73e00387c6012803e3bb801e05790d644391061d3804244589ae1308c0e0e486de447824227d86a629f8a4a414404305790d6106805e4438322114853a09082a20d68fae33580ee565403f1cf801e057800e1f1804a435910e441807e11982ca445824a0db90523fa832e0fa829a02d401f1cf800e1f1804a00f884e00780421f987e245b401f1cf800e00f884e1f18922007804e1f987ea3c190020b296c225888964b8918d013c73e248800e00f884e1f1804a1d2910e4448fea1fd808a3bb85e20b296c24358e3e52c89621ee8b8641e90a20138e2607f92e244541ff2ac94ce4dd404f4438a1a28998c2414404b1bd870e1de404344487ee442401f1cf800e00f884e035801e1fd87ea444401f1cf800e00f884e1d3874a1f1801e01087e601b917e3c190ee01f82ca5b0860256792b2185804a2e19092463906a42e90362ac83e247c4043035910e4448eee435832201f82ca5b0860256792b20128c0a41e9116414901e446852e17983f2338401f1cf800e00f884e1d1874a00787e601b917e3c1832201f82ca5b08b86010889646387663f58bfa0d69092464885e33285d238d404301f83de0fa92ae41a401f1cf80d6003803e21387461d2910e4448eee107807e0b296c22e1801e4458fd62f88bfa41e911e44685d22878ab62cf93524da401f1cf96c22e1800e1f182ca1ee892225880d600f884e01f829a444841e44383221a583462bb89d200790a22b4804e2f6911e2ba8a1e22198e24da81aa00d804237e89a23eb404f1cf800e00f884e4438ad201f832244483461f1911a2408aaa031847e47c924a00d84326399051007c1ae51581d2307801e0068b462d0899500fd15a1fb87e645480d6441400f00f873e003884e25c8a96013979226d846e02290e207f8eba162955227282b65d198223718e6e3b08e8e0f784423988ebe1b780b21728e862e589e645486420a2953507fc84e11b90e202295063a8807639881fe1038e6e0be88163b941ff5418ea201d8e62213846e4388ee65418ea2018808a26d830225c884e20597ae0be8e9639d8e6e0978d724788d2a07f837a0dc84423a1834218f81ae1a7854a1728e8d07fc55e15c973a3a3863652540775418ea260899163b9404f00f95060038ea225c884e1cf806e01390e2057915201d81fe3ae8586487976e61b83865e0973a39d83de0ea422b19481a2098822907fc73e00f800e213804e438815e5418ee63a840fb5ce8e1a0c681a2590407705795063a8884e3b9881d013c03e541800e3a8806e2a78a9625c884e1cf804e3ae89ae01d8e6210680fa454828a5df81fe3718ebe23382a639c81860718e7635c8c6e4d28b3616e85da1748e6e3a3830651f42a763385de3908c6d07fca9a25c8aa221384f6159973a0c684d6188863a5ad8ec103ec41a26b8a9a25c8aa2213873e20589225c18c0e1b784c239d93f63718ec235c86465ce84f631a831a5cf407726b95063a8806e2a58972)) (q (ReplayFast.packedGroup 6 0x3cd873e2058922303896a0528eee0bc90d60cfd64637186ca58a42f30168816130911e30389ae44382f23fa949a428850e0cc819e2b5863a13893d65a242f320589ae0fc8922303896a09084c2447910e0c886a614d905229296b229f8aca2b889f6428911a067863a2e59341052c04a005873e445801e20584c24478922303895e25a910e441800e3cd82d25a880e60aa90d624090523eb89f658a832e040972a0f7968e3fa8cf23288451007c04a00591060038f36178804a00591120cf8fea44589be1cf800e3cd910600790d616098423bb87f6016965644689da235910e248941a5628c162b28ade22090a2591930e2c4911e0cc819e1ed907a2a98a1e2e3817a140814a0708c9e3248c9637f8d024d28a761388b3e0f7862216e86d9052c19e443833209082563eb95e208e905218880f20ff8d09007d1120078eee178814a148850e41e949e428414b26f85f2109827e1fd805a052911a2768a761228e05052c9be14c910d007d112178808226f8922206801e05285f2180907a181852211e82f1181c8be23689620af8f7511ec9be4438aa62ad847a446460302089be0c08576503949e62645f32e98bba47a42f326f910e0bc911a14ccaba11ecbfa593949a2bf911e42883e32b283320f842f302089be276939a17685d240782f241e414b090826e096814a3dd433f01280164449116441800e3cd873e11e8eee178910e14c90d610887f601989225628c16428819e1458dbe3358ca24aa9686377824209a8fae25a8f761ec87b60b08236179911a0cf8b8e4474533108806609f853614c447b01280164449116441800e3cd873e11e85e3224910911ec922206847a435847f30582d225a447b443806614d95261078cd63368ca238284522e18be24da8a1e4474453206892201996a225a8f760aa81765e9819a3eb40171cf870e005814720389b21cb40171cf814600586110c5cba22ed900e5949009005c73e05185f219d86f600587c61ec87ae202847e1808f1e26e800a0c5847a13d851614a8892421845242b447b18f86062e18ba22ed847a4629652461447b0c8847a224905e1789165181c2820198656108832257183590c5c9ba1bd916e0c584f6145852a42c8452422431745a832210880660d68cd633692aa3828dde3ee83162e185e645e8a1e2e38a6a45d89d639145e719f969d0c5d16a4a7831628790621799179180c73e005880a181814511fc73e005880a204860a051440b2e88bb63c496523c3411f2f9969d005c73e05196ba45786021cf96ba4608322463814601985f219d870e24880164cf840a5a6872e3c2800a25f87f611f835a0478cd62e192aa51a8dde3f1447f13d852a11f9095047c7f6460832201983160d6929e41b8cc6286899e1f0995e0478fc519dd0e243c96ba202889243945f3051873e17c8613184880a19d889218ac6f63ae862a39f46771bd91723fe862b0248f1d184c70e5ae815e40145f31bd853617c86063c780860a1860a184863e18a8657224915518fc89245646131068536019915245b916a14cc532635460b3be88923bf46074578603224917117cc536019801620296ba457918e3c291820e4841e09f8533335848b32892aa1229689051c6f6003873e3d38f523c789ba5ae8056001800202480861f187b21eb880a3998ec63d185323cc81462e88bb612acf5a5948f55051c00e5cc8f4623084223d2832217c84f64bc88f63d589da5388e0637e8df64aa91ba4d28352051824209d82623c58f1a59f821e3ca85ba12a41472309476051885e03b80ae2cf8f1a3c585ba59745f33d283164a78f262878f5a179cbe6178c67a5a745333d2862a13d851e1428f2a3cb84532af8ae2612404b0038452012436f1189615012c04a0db433f443834601983160cf905111ec06603c83ee54680710e0c89e454436f11e889e0db433f578867606c833e0e045132279159135c89e3be44d322490e111ec00e3d1888e5cc415f1bd80921c9404b057800e11e8049122c03a51d447b1cf892200386f61c3880a1c8872e5a6800a024897e11e848a13d9882150853211f8fd9122c47a1cf880a1c386f61c8809201580161228b8622784af4568d7a4388efa39f87f60c8946a108835a3ed8cd64aa8ddd122c47a1cf880a1c386f61c8809201580162278489102c73e202870e1cb897a1bd8722000800a24883de102842210190ee40d86120e8964618386c62408961102c3de1cf880a1c3872e25e86f61c8800200280162488f063ba84ae1028eb23b596461b183a112bc3de1cf8922202896225a870e1cb897a1bd8722000800a0058f063ba840a3028ed633b8901122c73e4568d7a3be8e7e0c587f60c88422353905e4a7835a459899e33189426578fb511ec73e202870e1cb897e1bd8722024800a5a689220038f4e3998f3211e84f614b8f2a11fc4c6181860a24096461b1896111ec0163b1880a1c386f61c8809239984223d283221fd8056248835a3358cda4aa8e0a11e8b8651a896a) (ReplayFast.packedGroup 6 0x3348dfe5af835a29a8e860c68a1a56a973912bc19a2a68c9e34381c205c8e8e153973a18d96fd0cfc41e1f98972213993a29d85ba17785d61708dfa3af8e6e3a691ba283830603296be0e7837e3a141632a78a9625c884e25a89622e18bfa22f93563af404b15b853100ec6f60218f1d005c01600e804a2268489012c03a005889a058873e2488816012822e00e867a005404b058804a00e8016226833d114d01a10d904d0cfc4f6438853e1488eba1a99085012c03a005889a01286c600e404b114803a05880161cf8816248804a08b889a457422f30689ae0cf8969012c03a005804a2269155012c03a005889a01240f34018f623f78fda3f4830a153862d012c0161c1873e0588816114803a01280624388eba09f89ae30384c2459822e39f949a42b8332067863a2b584e23438c4e03c905e29284422a3422f1c180621fa8392106822e335445300e88ae00541832b38c4500ec00e0059732114800e00e8f320059732058873e205892230688963d489ae25a964630186ca4bc403b005800e5cc816200e845213d88963d489ae3038ca62c38abe2b88f2a13e8f2d00ec01600397321148162003873e005804a5cc88963d489ae3d287061ba80621fa88162488c0e25a84c20908f5a1c68d423548d023358392399949a3cb833218e8ad61388c4600e8a1a34d91c1058c016058889a060447b2af86090f8c332311426719b86723f34183060801605886ea01280621fa800e3d28f4e1c1871a35083e213d847a3d484523d28c1656295823cb8332099447b005889605843e300581621ba800e3d2870601287ea0188f4e1c68d523358d4206088963d48f4a1c180622228f46305958a3cb8332099958216098ba39942673d28aca2b78c462878f59060c162005804a003873e22686ea01887ea3d28f4e3cc8706109871a55d91b23d68c7237e8d723708f1a3d1818213d826639988963d489be2b79601099c53a11e8f51060cf4a1c186ea55d8f5a24d801e39988963d489be2b78be20fc989663a9491058c01601287ea00397324568d7a2148c82058818209985421458eba42b958a1224183005804a00397324568d7a2148c8205887ea060826739f870622988ae4548eba305958a595858242b916256083322768aca2b791662878b8e29841831cf8016012800e5cc915a35e885232081621a5870601887ea04b834610883220d694c222988ae3358cc63368b864548eba354995e382892212b871a3ed87b21d585e629a8a1e4594163438816219f853e148850e3ae908652790ad058c16239f87ea018842622b8eba26f827e22991521b594be59283e209981423278d2a458803a5c6818207046d72e98bba4599652458416309f842601887ea63595ca432404b0128162005800e11fcec60fac89a3be4163005800e1cf93da0fa816211f889a1b1c48a005447f11497310fac01611f83ea13d9822226867d1a9cabe329467f438853639f43eb11f801622683e919dc922303962a25796a224043eb005847e438848a00593da1cf83ea39f8302020867619ec8ae45743eb1cf892235e801601a93da22b8eba26b8c0e13080e65a8895e45983ea417447f0038f3211f84f66088e66620851e1428f523ca8f2e26b920111fc0160039732114801600397324f6873e11f8e660c0808219d88963d4467711c89b630380e657f447f1cf89220038f4a5cc93da005806e2258f5226b8c0e130895e03996a23d68f260fac90228d83ea2ae924e219404b005800e1cf804a226847d184c6063b48c1656289be3b8930e1408edd182cc1626f8b11181c5421458f0a5628ee1178cffa11a8ffa62b917114cc30a2af984512acc6232f445726f9651046c08211589c604695fd11fc0161cf800e012915a3be847e43888ae3ae82f2122447f005873e11f841e0fe841239f905e40a811a271931e122447f00588ae3ae847e14d852239f8602421447f1cf801635e88ae3ae87061f9806a11f8b862f38ba62ee91524599162248881a2b78aba25a8afe0aa89be3ed8e7e066832254990ca3148cc633687560408d023828a6a4178a1a2668e6a56a862213890ad11fc01611f848b229915111fc73e35e80165308e7e02088ae3ae87e62068602421847e0f8916227685d24a143e326f8aba2fe964e5268afe45983e242b447f1cf824209b825a3df93a63ed404b5cc8f4e3b1804a3cc88963d484520bcc922206847d012c8963d482f213d848a0128451122c3de1078e6626f981d012c4f61f986ea11e8e6626f86024bb8f2a3d588d62ad83f2012447b3d2870601b95763d68be23ab42f33d288963d487e61ba801e39982f2114c88a3d142f302089be0c0881a1808f2a0fc82f20f7841257f98c63c843f32e98bba12a42f30bc8f562358ab601242f320689223d28aba2fe964e25a96a23d682423c58a1e617404b27685d248b8a75007c06e4324017003804a0058f36441801e178414b13d851614a90a241e8abe2b8982d007c04a005911600789ae441800e))) (q (q (ReplayFast.packedGroup 6 0x44d41572008147216801d031c1021cf89220038ea6005912e18690fe449807e20682ca5b089622f88bfa240913606180c6287979a54a81e24928fee42984f60f7811b2b58865040c00e3a9873e005912e18690fe015806e0188fee3bc83021629746039c9be035c2ca3469899005c00e3a9873e1e28d5e005889e3ce40cb09196f102bc19a095968500eca260ff9491005c00e3a9873e1e28d5e005889643f40170038ea61cf878a35780d62239121003c01602b8eb600389a6213803a44180ca1cf88ae3ae848a248881608b40af005884e00e9106032800e26980ae22b8eba12280b313d958a5ce8516140979211e8e8d02bc016213803a44180ca00389a61cf88ae3ae80ae122806a2a689722a8884e0bc958a398973a06780b259597920c684de3438cd262e40b32488b863af96462e387b23b0978219940af005884e00389a600e91061228016213873e00389a6032803a44188ae3ae8a9e2a68a9625c8aa20bc958a398973a06780ae0f78422105979239b8302160965618289be4a396723af898a000830e27683a213785ba5748d0502bc0161cf884e00389a6032803a44188ae3ae82f2398892201a897202b96560b0979239c826a04040af005884e00389a6032873e00e910622b8eba562973a06782f23988c1624887e601a8a9e2a68a9625c8aa23af96461ec87b602b81025e4858218295822af898a22097823a380b24788dde52e8b7239d80a639b82ae57882f502ccc9e3438e4e07084da648817219488be39c946239d40af3058242095826a2598e7639c88be17982366488ec23a68e4a19396c500ec00e00589a6213873e1bd870e02c803a3ad866220380e500ec016213873e00389a61c380b2046915213d897200e8b862e88bc23b08eba2b7984d00ec016213873e00389a61c380b2046915213d86f603288aa3ae862a00e96ba3c789ba39887ae1ed800600092f210880ad046c6f6213880a56480e70578eba150979102cc73e1c3801602c81463ad40b3032800e00589a621389721cf82ba39887f602c80e64548bb62e88bc23af8ec23ae8aba26e964d039cb86016870e1bd897221389222029592057946a3ae979239d8b9a1088dde3b08c7246e96be53e8e865ce8a4e56a40b3005873e213800e26980ca0ae8e621fd805a1bd8a9a2a880e6454828222a8eba18a96ba3c789ba10887ae1ed800a001800202b8aba4bc89961568a0e5ce8e6e067831a02c84de59d94b902bc2821fd8a9e2a589722138ebe23d89da2338b2e39391e237794ba39d80b202b8e6e39c860e08d81f5039c7f61c386f62a68a96213880a564815e3ae97922bc842205540cb0038016269884e039910612280160328e6221380e644187ea00389a625c8e9e09f805a2a68aa21cf8922063811a3ad881622b8eba26b8c0e130895e25a8ec208481ee2e596ee3af8afe23b8ae239c973a633819e18e8c6a34084d9084c3de103941e27f8e6d07bc97221381ee39d829639c89026338aba4788afe34a8ae21ab863a5ce41ef4ba8d71063c84e25c8e9e14f8522143867e3ae81633a3949e5ce411b398892221391061fa89a625c88ae3ae811a2e18ba62ee833e3b097825bb8ebe26f898625e89825609792028816239c88ee2d5896608582120094163109827e016897221398ce31c91e246e84ae5af8e766258e85046c4261fa827e0168a9a25c8aa221381025e489be04696ee3af964e2fe8ec2526973a067863a49184d9046c4262a78a9625c884e0468e720588d2a34891e24d294ba1d79921058c3025c686b23a385ba2af8576063411b23882a5040c7ea497947a1d89941039c016213800e26980ca39889723a7873e1bd80e6454811a0408eb619888aa3ae411b14f853618a4103005884e1cf800e26980ca39880e645489723a78bce10987f21bd827e0168a9e2a588aa3ae862a3c789ba002800600081022ae964e2658ec22838e6e02c864a52e8e8e4788d2a1ac86ae16e863a131854e5ce41033a78bce10987f23af88f627688ce0a9939a39c85ba171821a0878e9a07b82dd039c70e1bd884e25c8e9e09f8a9a2a5880a0e195920578eb63ae979219f8bc61099959032c01621389723a7800e269873e0ae910622b8eba032852219f86023a340cb005884e00389a622b8eba122800e269884e01a89721cf892220680ca3ad89ae303867613080e65a8896a25783de11c8ec23a18e7209082aa24097920c4864239d89f6371810229f84ae2869379032c81a2488a9e2a589722a8884e03297920c0808226f86020468e8e39b89e210485ca058833e1ac8d263488cfe4d284b22cc81723af8e722fe96a10cfc9722138ba62ee9789058c24209b825a39c93a639d40cb1f9806a25c884e107816209082be0aa8e7239d833e275875627689e25bb8ebe39b8bfa0c180ca12e993a2e9978256090d212b44bb25c884e16e85ce1708b4e0e8839e3a38e9a10c85b23a184ba5af8cd212b433f10787e601a8972213833e2e18ba63b0978256084ae) (ReplayFast.packedGroup 3 0x2bf83de13d858a2868aca2198fed057c00e3a9801644b80c644a89ae1cf861a43f807e11993da08382b644884c2408907e44d8baa05782fe3fb415f172800e3a9873e01b84021d682e61479056471824a33482424fc40c70038ea61cf801644b861a43f878a35780c6040c88a44840c70038ea61cf801644b861a43f91261c1878a35781020318ef21098802057818e3fb858a26f95824bb8ade44c91362ee8a1e524418f0038ea6005912e1cf861a43f91261c181020318ef21098802057878a357815613d850a5608ae2429415f0038ea6449873e1e28d5e2e18be25248a1e)) (q (ReplayFast.packedGroup 2 0x3ce801644b873e1e28d5e5ae880a2249121031c00e3a9801644b873e1e28d5e18690fe03190da0578101063c586075415f197800646840c70038ea61cf801644b861a43f878a35781020038ea61cf801644b861a43f815e3bc8062031912a26b91261b78c0e20589f62ae962a3718a7e) (ReplayFast.packedGroup 0 0xf0038ea60318f3a1cf878a357801622690fd005c00e3a980c6)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,204),(7,1044099342986499092521),(8,8176611681718937),(14,310019588775272783678284296),(15,26875314760),(16,26875301913),(18,33470900893),(19,10668988432157734),(20,1090343112990701132808),(28,2510507408733730251278),(29,158759128887561259496945762333),(37,1617139932989762349086),(38,7930598238794385),(39,4492669954760984729),(43,5047026106740515336),(44,8776396466582041),(45,5462839493475994662),(46,2073594617640791048),(50,205848472182761753853565960),(52,4620463864860193431),(53,1097667603622645262000776),(54,8495681722747037),(56,14113442189981),(57,1177947833831429230633608),(60,794724793926112301305884),(62,3480494038089151828511),(63,1182630666071321624081),(66,14538234394323976),(67,1894722463088282417782303),(69,37449563610180216708952107216122694664),(70,600756972303860291883528),(71,8989158034473662),(79,2510796238411228519436),(81,1044099519390066962473),(82,1178095696573553067708953),(85,1044099518907954516497),(87,33479295641),(88,17133862677556),(89,6633774842803683888),(96,7444423329519012902),(99,33470894745),(113,24737823385),(127,158749419720808088650544605744),(129,1342962821206963189201434),(132,2300969038010447585809),(138,600636906584015535612424),(153,6803733828133918),(161,7891210270425625),(164,27562160785),(166,1847435403261211079209),(172,33311467593),(173,17142335746696),(189,8316798071296652),(190,152306587656454803090893688820248),(197,2300804897485692912168),(199,310057460265078927942242852),(202,2787443567430671031822),(207,8776868913013313),(213,10425920378915848),(215,5334552591577925640),(217,12668050427016),(219,32397154973),(221,8176061925118600),(224,30096539673),(228,5335890423424754184),(229,4040617833809603636),(234,10460688073301),(241,4348802501205906056),(244,8387168560831118),(245,3483263367010363422),(246,2953789297323547836445),(248,14539269361929271),(249,2519153616882480470560),(250,19346502160),(252,2300804334535739474456),(258,2300804053060762780176),(267,2842890548417974000164),(276,4348237618891217964),(277,34291970729),(283,32397152921),(287,10464717738512),(291,41085856819),(292,1952638433382020800872486),(293,34006723763),(298,150285),(308,25795264537),(309,19359085072),(314,8774196118244502),(324,32244031513),(337,4438345217149324438),(338,12599997836424),(340,6803183009876104),(346,8598273985163912),(376,4042025830397296680),(380,2300806023385599742017),(381,6803457888831628),(384,33467749009),(385,2078740561595916890640),(388,2300679677336206193168),(389,13287462875784),(396,310042849668344103852330006),(399,32241664537),(405,15327609369),(406,8317833030211677),(410,8953282165046967),(416,24337793177),(437,4493756883328608321),(441,158763879191060546850473660964),(444,14321218587793),(455,17138717126837),(458,15969948371097),(459,31193141958),(461,103062604),(470,1182881739960753607176),(474,14389928339592),(475,17553719394969),(477,17069965345337),(480,2300969037885119484056),(483,7750699433538379808),(484,12956660216667696),(486,851689283910185471111602696),(487,1037863712466391569327464968),(489,7732053711886519310),(495,2226874687262154080272),(519,8492717099231248),(523,33474843289),(526,9023792383103664),(527,33479299729),(528,17555872101009),(529,16522794078352),(530,5785439974145137672),(537,1090343113199282311688),(588,4601600700818730126),(605,107013222),(612,17141402538649),(616,3884897401402203839496),(617,39904792),(618,14961481826995238),(626,17556950045337),(627,32400315025),(640,8918237785196684),(645,4566418877397955245),(674,9023792654418577),(675,17624595013808),(688,9024617015509685),(694,25718027251254),(702,5334235931826463240),(710,50767394362),(711,617725588172578563230366907),(718,1796642622404173272496188),(724,8742242756125793),(731,307625441653030234414399519),(778,309792518055551174650107912),(779,7515245268157343756),(780,215833),(781,217903),(782,15098911095528456),(784,14535961142107144),(785,14539269361929254),(786,520328754023386945428488),(787,14958173607173128),(788,646646540568830155784),(789,7443823335734807566),(790,207625),(792,207629),(793,209677),(797,164625),(798,189201),(801,199447),(806,4259328853174991500),(808,219929),(811,219933),(813,14926986130024504),(814,201509),(816,209701),(819,5552520601974100500),(820,217897),(823,3158476914537339016),(829,199475),(830,6795513755935728660),(831,215861),(832,211767),(837,213819),(838,12668987585160),(839,9022688704430749),(846,205637),(847,8535866903084),(850,605507135251090922037256),(852,219977),(853,5930613860938320910),(854,7569924125301181454),(857,7659996117848591374),(858,102032468),(859,104916052),(860,4902735617562780168),(863,104129620),(864,105964646),(865,14820744338639910),(866,15067034943261734),(870,207711),(871,17004902058120),(877,201595),(878,221025),(882,8774747891520136),(886,32405557958),(887,9575653216891409),(891,2953735113390531033617),(895,217969),(896,15488912033937),(898,221041),(900,54044750),(904,215929),(910,24744116377),(911,12460950106760),(913,8918789024483492),(916,10532363725876),(917,221053),(918,211839),(919,15970486029448),(920,37807632),(921,22588444696),(923,45147692),(928,2952652102613715402783),(930,8492101321181320),(931,47244852),(932,21112368273),(933,5392571048952377),(936,52487752),(938,54060622),(939,4620455597157151273),(941,62973552),(942,65073236),(953,58782281),(958,37791760),(1000,1783287258481026422824),(1057,47228980),(1080,50374720),(1089,52471880),(1108,58769492),(1110,62971988),(1130,6633810027175763497),(1131,6633810027175772719),(1132,215881),(1133,213789),(1134,215849),(1135,152337),(1136,378463888191997815823368),(1137,20348493910564),(1138,8918237785987744),(1139,7570555448443559968),(1140,2953662211372099850781),(1141,164649),(1142,5787134127510698044),(1144,217873),(1145,16270281801),(1147,6633810030933869097),(1148,1182775451409721610760),(1149,4902699262808430600),(1150,331009061333201575221256),(1151,266408322059974804597120008),(1153,33484794537),(1154,213813),(1155,164661),(1159,17144230544025),(1160,6802218919734408),(1162,17622438853265),(1166,14109543309960),(1167,7929148678414984),(1168,13834129845396),(1173,193297),(1176,13287194440328),(1177,605581067608315995120660),(1179,17556945865878),(1180,6803180052095624),(1181,7929771181026440),(1182,8774192083837576),(1183,4602340262916207254),(1185,605507099221742801936416),(1186,605507135250539820900384),(1187,8774195175835784),(1190,600858701129091710218288),(1191,605507135249919731059720),(1193,8774196252994201),(1194,219921),(1197,2365784844818789777038),(1198,15489447580305),(1199,7226287348593288),(1200,13837221052569),(1201,15489443115665),(1202,4185791242926367368),(1203,605580977080647821840913),(1204,9024756737482957),(1205,8772543756709000),(1206,3699156191356461704),(1207,16591651177120),(1209,15969947823752),(1211,17419508761272),(1212,17419508744888),(1213,7332462832726673),(1215,12668985747592),(1216,2226586914768984283272),(1217,8772542816397448),(1219,17625667175093),(1221,8776393255365777),(1222,16588959199889),(1226,605063385444503617813000),(1227,558255673852479427333128),(1230,605553307212064814030886),(1231,30251781256),(1234,213885),(1235,9024343486071449),(1240,196369),(1243,605553306965361758330918),(1247,5568739772201191432),(1251,195381),(1252,7929769301978248),(1253,5354361875177162772),(1254,310076377491656525620469792),(1255,605507135249367821458440),(1260,4902736579635716616),(1262,2953789156585656827933),(1263,2953787185642344562205),(1264,15970889732744),(1265,14319601139345),(1266,63292113),(1268,2953769171519117484064),(1271,17548210687135),(1272,16592586248873),(1273,2953789297323547054624),(1274,558255673852892821605398),(1275,4602484649933500063),(1277,17625669529241),(1279,13837351070868),(1280,2510507374718526692364),(1281,58041038),(1282,33470894737),(1286,8777844838990505),(1289,16586135392904),(1290,4490977799091548713),(1291,7225189044662408),(1292,7930803321119374),(1293,8175442241868424),(1294,17625670869688),(1295,17142886009013),(1296,16935242251926),(1297,15491464773273),(1298,2079012923823886713361),(1299,15489449672349),(1300,8985299258256526),(1301,17553717554841),(1302,8777501774021296),(1303,17622443334816),(1305,17416281234060),(1306,17622439658143),(1307,9023792378634409),(1313,16935242251929),(1314,17549412348558),(1315,13491064809997),(1316,605507135427494221996040),(1318,17625667169961),(1319,33468279465),(1320,16592586248840),(1322,32400315016),(1323,15973171434120),(1324,12598389060232),(1325,14321218563720),(1326,9575653217149452),(1329,14114512511630),(1330,3479502962294064168462),(1332,307639580955416898738342920),(1334,8776400382821024),(1335,4005999650098984086),(1337,16591646720681),(1338,7930598236700817),(1339,4602343360534246065),(1341,7930665878237841),(1342,10422896589558280),(1343,10418360835658248),(1345,63279769),(1346,2143305577917848045704),(1349,14320677240985),(1351,17142876564137),(1353,5336244879697662472),(1354,17135751735432),(1355,17138175782536),(1358,8777846451425945),(1360,7930316908207244),(1366,7642617173179938876),(1367,13838564283033),(1369,620110290868134710007653033),(1371,9023790901451433),(1374,2621692453423137695756),(1376,34425138360),(1377,34425106615),(1378,33479295671),(1379,17140998041238),(1380,17139119787204),(1382,17418433174176),(1384,8918790096394813),(1385,17555872129184),(1386,9024754723417775),(1387,1211272905901513775866513),(1388,2300969426219290935441),(1389,17622443334689),(1390,16591645672109),(1391,4349400708284777145),(1392,17144228151865),(1395,4922442172809125936),(1399,17143550018193),(1401,7930594876793480),(1403,15322880069),(1405,4348694953206293132),(1406,7331635915989644),(1409,17143558146229),(1410,2365677497989689582216),(1411,8772543758283400),(1412,17419511105700),(1415,2291727651378212975249),(1417,3248937204707033915424),(1418,17419511111856),(1419,2953789297323547834897),(1420,4005894371725882006),(1427,17557489051880),(1429,34022458025),(1432,24738083478),(1433,8774196247212694),(1434,2328549046956206405772),(1435,2510795638902516621838),(1438,33069542495),(1441,5047026106874735624),(1442,2584077685028480885256),(1443,2787749812204392434702),(1444,9024343482913433),(1445,3811544110498599177230),(1447,9024756204027070),(1450,6633775396988952112),(1452,8777846050374352),(1455,10422346967699976),(1457,7588217796536591382),(1458,8493613687578767),(1459,610414865711957646804859020),(1463,33735653531),(1464,27564007597),(1465,3699753913361439880),(1466,7568338626843533344),(1467,33484503155),(1468,402047797232024732310536),(1469,310033404935378227391643668),(1470,33735927451),(1472,6633281576681374249),(1473,8777500301278873),(1475,16799959713965),(1477,557885891766096045284360),(1478,2953734831915555643424),(1479,557885891766096447937544),(1480,2731128797301850786824),(1481,2731128797233131310088),(1483,9023788619747985),(1484,39888920),(1486,47769142),(1488,8773026003890824),(1489,17134816408200),(1490,8777500296827537),(1491,32400315033),(1495,5606354687767645198),(1496,558255674698557793258510),(1499,17143546867353),(1500,4348268538627385897),(1503,4493756881713801281),(1504,17144334568532),(1505,7260166721970831),(1507,3248936219338187244049),(1508,44099112),(1512,951270301320586996750),(1513,2583716550777935243272),(1516,7660596111632796710),(1517,503887648750117375621535880),(1518,17416280416908),(1519,7330466747196044),(1520,8493750049383052),(1521,4494080152119373993),(1522,7588147633545564692),(1523,8495681051658385),(1524,27559012497),(1525,30252831401),(1526,7930804927017608),(1527,33483496117),(1528,2300968333780513252424),(1529,4348802567504208524),(1530,17143555243673),(1531,15099947538222088),(1532,10455610422496264),(1533,6633810030263049776),(1534,534643733669019583012896),(1535,572450569870452304404512),(1536,16799288625325),(1537,189237),(1538,8493544427827857),(1539,7330260588765836),(1540,15970486028433),(1541,2051306255284115942544),(1542,7447800269292473358),(1543,15967660888721),(1544,32394793617),(1545,33474056849),(1546,15970888681641),(1548,8601575750994084),(1549,3405715740876989041678),(1550,14504772588576816),(1551,17143546867369),(1554,17144231334584),(1555,17625670849208),(1556,9024343474794665),(1559,310019653248276113020436509),(1560,7226633631117969),(1561,4494080083260160145),(1562,32369273983812391854745579287350124525628),(1563,17137102044825),(1564,7426442463963815968),(1565,158763879486822210076136718350),(1566,24737821329),(1568,6766964746019897),(1569,16314063185008),(1570,2510795641243408802312),(1571,605507135250539280092168),(1574,2143143377617846084232),(1576,17143962110125),(1577,3103550942411510288),(1582,5336241646656299528),(1583,837041588771075766914086),(1586,591339909172754705031688),(1588,17622443335713),(1595,15067722541998128),(1601,331073895717695645031432),(1602,8879673251783793),(1603,6765310376174121),(1613,6777925770117415465),(1619,13836275227788),(1623,14535961144472081),(1624,3627660029253141009),(1625,1856659056776397996560),(1626,8735635208972816),(1630,1173364539032740503527441)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27929,get4 s27929 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27929 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22810238f94b206581aa41e90a23eb833214181ff19493e9045d10625c8322017842204540b70b3800e1db8a221ce870a25c97d602388224cf9516498861621b84f65178b861b386c25b880b63b4900e3f78fd21f78ace0cc84164ce40b725c80b610898a502dc32228889720448ed63b78ee20b9831d01dc9720038076445917243c8f0a5f5808e20887de40197da52d805e3e382726228c7246e839213d851e076818a42540772888972297800e1be80764548efe44290e61f7808e2f1842629c997a37f83022708d2a4af87323e0876a09c818a4ee908901dca22003873a1c289721be80760c097d602292be1c490d63bb8f762f1842603d87de09c8a7238192aa1e9988a24180324ce8aca2b4888606b90a101dca2225c800e1be80763b48fe63fa87de2f18426023882252b8a725f689863818dfe3d892aa34a827252e80a65198026402818a37b85263f6407728889720c8990e01d90d602d8eed01dc972643800e0c88a2202388225f680763dc8eca02dcbc614e811101dc00e023933e21b882252d8322288897201d88e6519895e51189620048b862f682424ff84f60448ece3c489162b38b6e3ba407725c990a003808e52b898620894b60c88a2225c86fa02d81fe009818a01d8eea41d87de017852e4a7407702d808e00394ae26186fa25c8a220c8882252d81fe009818a0a5897a1e188be05b870a1d0853a17782ba01d928a1ac838a1f78d2a34b8d263488efa3b789aa32b8cfe4d28ad255e820612c8b3602f859a1238cf631742bb023800e52b89861be8026062816e25e933e21b887a20897da52d8a5e1ce824209c824e545945e3b78ece1648c1e24c868e049823207c82aa3b596ce0df83b20e785a613c42ab2778cce60191ed07fc00e037801249093fe09084f601d8eea044c7de017929d01dc5de4a287de3be8ed6277807502dc97245890f63c387de4b3404f0788a22003873a1c289721be80ce02d97323cd8f523d197d6208981238097ba399897a21b8f560c887862eb8aaa22f88ea3c5804e0b494ea517845e2fc8f223d689de17b97b2556404f021800e03386fa6048986009882225e878623a819212889723c5816e3d497ba3d58bae5f58e660c8973204b8a5e1d08f32620841e177804e01d86b22778d2a34b8cd232b834e55e82ee12a80bd013c00e1ce89723cc80ce1be8822604897a1e188ea3c597d63998322380886e21f887a5ee8f52090824e531945e3c680ea30781120918f263cb832a2b4804d02dc00e0338a221ce870a25c807e0a480b60b194f645c910a422882a52d951649c922257e84f642c8ffa0f7845e0cc8ad240b8c460b98cc647140b7003829201f80ce25c8a5e1ce86fa02d8eba445917243c90965f58822380809a52d95420b297ba4b197da21e886e13d859246683de3e3945e23785d22ee8ab630782463f1812a09384324e689de40e40b7288897200386fa02d81fe3fe910a0a9c9c260441ff003829201f80ce25c88320b297ba4b183de0a997d652c980e44190d641e911a428901e2f189de07f42a700392c60f7807e03388320b2815a5f697ba0a48a5e1ce86fa3fd8fea3f98fda587900a3d88e0252d8bc6149859221e886e5178c1e0918f9a04a824e10c80762778fd102dc00e0a4807e033812e288870a25c8a5e1be87420d18322095915244290e6422981220a94b62f1841e14e8ab2261897a3a480261e18f8205b88be23f85ce2c980b61ac8d2a34b8d2637f8cae33f87920828cce27c80be3188de502dc00e1ce897220a807e52d8e923e086f221b887a4398292033824209395160568fba16480ea0448246418917a02d968d095c346003829201f80ce29786fa1ce961e20c82ca5ee92c65f684f6164815a2b181ae074816e006824a1c489d25158996307877e25b424b0f7800e03397ba20c8346297873a1be9812380897a21e886e1e1945e22f8b86307824604a84320f083ba2e08b160928f7e3dc8f6a3e48f662aa85d2333938e2cd424b09282a60a582563938e5637f8d321e489de0f690190a9d16243d8fca40f909a2ac8cce48393bd092c24a0a582563938dfe1e489de406824e3e742972aa8aae42142572cb8b3627785de406424b43d824e3f241e3003873a3aa913a3cf913e003873a3aa8e1245191025f5808e2088ff24cf97da52b94b621e886e3de898625f824a3bd805e1088256437876e49d856a45390aa4208b9a0784257108800e1ce805e3aa91461dd8bc609c83926328cd24528d2a51986b203785d6409424b003873a3848eaa5f68f7a4518a5e033961e0b297ba0a492c605684f653d945e45283de43785922e18c1e0918fb204a824e10c80762779025091c1121a38a560ce82322e096de13c42371f2871a3508a221088c56352894e470422f37796aa246421b5398f05085c41e29c420f1bb8d4907dc06a01b8e65005c27200541ef0189491078cab247c41d746f9889070ca2252441030229391031c85a1c640772378075005c5d602a8c29) (ReplayFast.packedGroup 6 0x657889e00386fa45690e23ed94aa51380023df8a0237b91610c7c00e273851108bc04e003809a08b884e3a891523ae97d65e4832a0f7841e10890e20c78e610cac00e5f5979201985422088a9a2a58972213832a39880f61f7838631c8c7e3888e0a2bc96aa2e18bae3b092d23af43870038142377826a39d944e39c43831f78bc609f8af249598890cac00e5f5979201985422088a9a2a5897221381b61be80ce5ee98120218e023af898625e923a21e887e2eb87862bc88ea38a8e2239c81923348d265af94fa0d6824a3a1973a0c38546438422f013822e010911508bc09a013822e06082ff227915508bc22e0aec38245c422f288800e1c297d6208822e4018322019832a0ae84f614d851643c90be0bf8f0a03d87de0df8e0629c8b8651a8fc66578c6a377437f4aa8c3a06e81410bfc00e5f586fa1ce8e020b4887a21f886e0bf432b00397d640183de107842243c8f0a0c7c2d253a42bb00397d640180660c88822288870a0d68cd63368cd24aa8e0a34a82ba0c78f090aec00e208873a1be80ce5ee9812380919a25e886e1e188ea3e3824a43c82d253a945e1178b8640e89de1e4424b2ee824908bc2f20ae822e10884d508bc2ba01985420c8835a3358cda382889e08b431f03d87de04487a60508b8624198d108bd2aa288870a35f8efa36580f61f7822e1e942bb0ae82f10bfd4ea51784461af82fb0ce84ed0bcc00e5f582df2278ff50aec00e1be8e0221b887e21e97d6288873a1c2832215080660ae82d253a945e0f784462fc86ce1af932e0ce8ace2b484ee43142bb0038066150832220886fa033981225e878623a80865ee870a0ae83de10794ea65395e6438824203a8faa06696f10aec06615083220d682ba0b0c89e43842bb3348d2a1508bc62278f7e458824b09b83d9026c04e003873a3aa9146003873a2278e11013c00e013809a07481323a8974e3ad4133003917e5d3910d026c04e01d800e1ce86fa25c870a0268f363d48f4e3d197d620989fa27394aa3768e660368ec6015800221e887e21b83223c580f65198f5604c8c1a56e95be4b7946a20e8f220908f1a0f786ba11280aa0ce91fa13b81a23cb413339989723cc988210683924758ded026c04e01d800e1c289720788246026824a441911204c876e0b3846e4b7911e5668fea21d8a322b3911a0c8966226a8aaa2e284f632d413300386fa27e93ca1ce89723bb90d604c8fea0c089b602289960ae8ac62398c0251b956625742bb06285724bf837a0dc84420d042975668e3e2b1413300389721be89fa0368f76017841a14e83923358cd24aa8d2a00380f61be827237b813244680a6280424b003873a1c289725d397d602388224cf94ae4568f0640097da21b898625f80f60c88f8a09290ee1db82ce15a9196545945e4248a322b397b213d8b862ac8cb5092c00e0178972106853a09c83923358cd24aa8d2a04c8dee02994664644247003916e5d39109078c00e445974e463409b00392c60f7873a0b294f603397ba20c829225c809a444907a44690d6210980a5f0844e14985d22ec911e4078fea41482e61b9409b00392c60f7807e03388320b2815a1ce94f65f697ba0a486fa5d397d6380809a52d90ee45690924648f8a400887a21b84f61648ab205f8bb25178c1e0918fc204a93be10c8d265f2903501dc00e1ce8eaa3cf91425419101013c00e078804e02d81820748076092876e0b382ba2138ea23988ec25f5808e20895161f78a2a2e6979218584f601784220a597390aec24a0b3800e1db910e3c0918a5f5808e20895161f78a2a2e68ffe18584f6017842242d82970c6929d092c00e092884e2a58a9a3a88e623a797d602388221f78bc63a597925f68af20178e7238a82724789889092c00e44390ea3c097d602388222f1842603d87de3ff97da017853a3e1801609c903262280de478946634a8dee46141d32698f4901dc182003873a0b294f601d41833ae884e46040b7454884e45a4077003829201f80ce20c82ca5ee80762138aa22a58a9a3a88e8e3a78ebe52d85261748bc60748af205b8cf901dc07e00380ce20c82ca05697da4b18292455910e43a908e3e197d602694b6149817e3ff824a164404f078800e25c804e01d8f363d48f463b197d620887de3998322017842202d8f320608b862e68bae3d692d23d541831f7800e1ce80f6288870a25c8a724ce8e062b392aa1e98f5a05089062fc95b502dd73225c8a5e0be40772888972003873a01d80b644591723c297d602388224cf82ce401886e5458322108945e13d81172e1811102dca22003873a1c2897229786fa02d8efe44287de02381163fe8302270857e55792be3978d9e4b9837a0dc902e3e0886e48883de1ae843a0c380aa09086d229594ba2df8c6a0609179045c08e1f791522888422045851a14b8395045c05e0c8808e03d870a25c932e314835a2b4819633590b24aa8556050824207740b7288800e1c289721db82ce02d8eee44787de2e68ace0458fea)) (q (ReplayFast.packedGroup 6 0x2a68a9625c884e22b8422269876e4a68ec103eca9a2a589722a8884e00393ca5398c1a5e488ae269876e0b391ca4b7946a3b08ebe21d8e762e296622bc855603e422f0c684dd073ca9a2a589722a8884e00380ce5ee8ebe07390e22ec822e5e497d205b88ae2bc89a638782924828e8e17484b108bc84e25c800e03397ba3af8bb22a78a9a2a5873a1c5871264d8e2a3878cd237f934a08b8eb61f3841e22b94fa5aa89a65ce82bb5158ec108bc00e03397ba3af86fa27e80da5f38e7222f85de2cd41cf213800e1ce82d253d88ae5cc40c700380ce5f4982211c81ce57d409b02691720108896454409b013804202680c601a83623d440c708b84f64608eba1c080c646387ce288889a2168f521c682de35091b23c28c7203d8c560c782ba43c431f003876e0b3919e598891606a8fc50aec426622869a52440c708b84f60038eba1c086fa27e80da3e382ba3c280f61f4889a21588622168f5203190f209c83ba401830202282f23a283de0f142bb00389fa13d873a0b782563d49006145853642f90f230682d20ca422f003873a4608eba1c082ba3d4822e43c8362216831e46387ce28883a21c68f0a35080f610981ee31591c22e1890656d431f0038eba0ae8f520d8885a218885608b90f21c086fa27e80da0c78f8e3c280f61f482720ee90060bc83de11683c7050903a31b80aa1758c2d0eec41a4704363003873a1be805601b80624018f0a0c080ce20c97ba0a482ca4b182de0568ac610f836204a89961df94450e8c7ce003918208b90f20ae8f523ae870203397ba4b1919a0f78bba070431f00380ce5ee82920b292c62108256602919a425844e467900640e906e2e5875908bc00e1ce82ba3d491823ae87021db82ce46794f628c8f0a03d80621f480c6463885a1c68d423548c5633589160e28fc608b9005031c00e1ce82ce53d8f0a1f4806203d91821db919e28c8eba1c092de2418c5635080c50aec89a3ae409b010804e22b8099086c00e1be90020368f6107fc4f207cc5b62c8409b026831e07f82ba13d800e1ce87021db82ce598819621d81ae06a92de5178b8607c821a42e8fc245f91960cc8ad2041839f28c805107cd1e607c808a498889642b850642141f307c839e0e888963fd43a31f38702108851a07090ad0e7ced21468ee107fc31e07f82b90e2c32262e41ff47981fe003838a5398896456438b07f82ce003876e22587024568efa3fd91664b780f61f4832228c8ace2419761086c00e01b80620868ed107fc1fe479422f06a810107fc2ce003876e1c08a2208b808a040861606581aa225916642b8fb62b3833207f422f1c081f22258efa3fd9166108822d0cac4762a286e219c86690c7c00e1ce82d253d82b90bfc24205042fb10981ed0b7c00e20c80ce1ce807e0b2987a4c0800e20c80ce1ce807e0b292c65ed961d026c09a479420f34a8e81026c09a08382ba22582dd0bcc00e4f289fa1be830202289b651b89960de8c0215c8ac50b7c00e1c0874235b915a4388efa34e93ca03d80621f486ee51291c2106840e0fd8ff640a905e02283c5083c70228887ce08342bb2259731083c1f2225800e1d08d6e4388efa34e8bc6109820d07cc0622258ef9026d1e6026889607c425700389fa1be97ce20c80ce5cb895a5f0422f0c8838907cc00e03397ba20c8f4245690e245882920b292c62108bb242197c2602844e4598ff640a905e01b8759026c8961f38a2200387021d08f4235b90e201f82ca4b1825634e8bc60f78ff61bb8a7252c8d4a37e90ae00c8ad2361404f003873a3848eaa4518896010c00e1be804e08b809a010884e25c8a962a78ea23ad91523ae97d620889fa26c89ce03697921cb94a23988e7215080661bf800203d826a51987863af88be07c90e20ca8c1a56e946a0f7844a39b8e763a180aa066831247e41f31068bb217791da37b404301382ba026822e013800e010911646397d6376900621e887e21b81f213d853614590f242f832a0be92dd07cc00e3ae86fa46389fa0368f8e05d89ce3c2826a03d91825f590060c88dda21b94aa015870a5bc819a0678fc642f81f243c82ae4b741f300386fa1ce918e52a800a60c882200094662b184a227e878622f919a2a989ce3c280f646097d640183220368f8e376886e01589b21d0841a07c834a0b78b862e58a7e46782ef29181260ce92b50b7c5de005939a0bb89ee0b0ccc237a41f3003873a20894aa000946646686fa27e80da3e385de5f590062738f0a106878622f8dda21b887e3ae8cd63348cae34a957a080869e58b80aa07986222e1903a08f96ca20e404301082fe00397d60b782f20f7800e1c2831e0c8854201982c20ca915a3c180f610183ee40d906a037830617d96e21838f8a07c826a5bc8196066819e3f090ba24a82ae537432b27e8c1a20e42c3135841a0b042f30ca82f10bec6ba11282f90cac70a0c7832215080660d68cc63348d2a0ca84d6657889e00388224568fb630694690e2ca32534432b0c784d6) (ReplayFast.packedGroup 6 0x1f487020568042455917e2268f4a046831a42d82572b881ae159822722196622559581046c422046421f22681d1010c00e1ce87161c4801e1f48702010915a08790ee5fc8391087d15a057820d010c7d203d84222888041083c89a3d3415b0d1800e1ce87161c4802e00787d21c080f61be89fa5f789ae4f28c0e036804e2a48a7e0f78a1a0108d8245590ea4238f86366817e173827205091fe31b91e224191b634a895e1ac869e22f8b5e080822624640431c0832203e88663148cd62b2819659e87a5007c00e1ce801e015812a0108ef603580e601b9101039c00e1ce8ff1010c01e015812a01080e63bb412b00389ba52b40e7003873a00780423c080561be806a01b8ec63b4815e0c089be16297463ba92be5f192ee0f78eca3c18f0e17787ce2888bba4a28242093960e3b34043015800e1ce80ce60988325ee80d61c4804244691063fa80663cd815e0a482ca4b197da02690d641e815a3dd911205f8ab62ee82aa407843204a892a61e94862bd945d010c00e1ce98261c480d603397ba20c803600c805601a806e07d8ffe402815e0a492c65f6809a3f98fda0f78f6203985ce1f38a222ee928a4ce824e2b294863e6401f003873a010801e3bd90de609809a4509102035800e1ce8ff2003873a38480ce5ee914a2ee87421cd8c8a44f870620c8322549841e3328cc6334920a34a814e3cf807e0a482ca5f6815a4208f7a03a817e1738ab64ef8c421a884b213381a5053c00e1ce889a384401f010800e1be801e0538eee3c08eea26489ba5f588224f08ec63b480025198f0e0838f0628895261078bba3368cd23828d2a299824a2758c9a3b2420f003873a20889ba4f080025198f0e1cb886e21e800a5f58ed22648ec63be8eea1be89fa5f78c0e036943a2a498325ac8ede5178eca16383de2a9817a17382420b582ee3c48a5a2e584361ac8ed6072d7ca349414f00380ce60988325ee809a435911a444814e3fa80d70c089be02080ca16280d65d1414f003873a4438a222ee870a1c486fa0c89526107932e4a78cc63368cd22b287963828d2a3108a6606589d649b94421e1911e3eb88ea1918f7617786a1007c0421c0801e3c08eea3be814e3b181ca3c187ce28881463b4830226f808a16297424bb83de3c38bba52441cb003873a010801e0538ec63c087161c489fa26b93ca3038a9229f83de28681ca2198ed2073c58a5f141cb30393f63b893ca26b8f022b28ad62c38f1249b81ca569414f010801e0fa40fb0c88359007c00e1c0874203397ba007809a03e915657b9732456916243892c61f38a222ee83de35240fb026801e00380ce5ee883203e8f4a45f918643a807e0a492c65f6908e3e1817e0538ffe0c089be16280d5053cab60f78bba1f387020aa949240c8a2e10c906503ec09a007800e1ce870203e80e61f3813a0b292c60f781c22e1945e21d89264c5900e2e98fe504ec0ca39940e70038f4e400858a01f92c60c080e503ec09a007800e03397ba1c0832203e87ce04092c60f7811b5fc8359040c7ce1c08f563cc8bba10781c103ec00e1ce832220c80ce1c587121c08f4e01f82ca4b1815a0f780ea314819648f926e159919642e8a32046409b00388321ce89fa02682ca56c401f003874206d809a032889a45595ee4568ff643887ce00740cb0038832033873a5f48082180819223a82be25897be056892a5e1409b00388321be873a27e97de26b974a30387820368a9256c8192163814e2b89609010c00e1ce815e0108ef63cf9826003873a384889a4404043305815e562800e01080ca3bb8ec63c08efa3b88822347870a0cc819e51a8eca0268ecd032cc16057958a003982620c922a44390a23cd910651a8f761c283320678fae026c1060324043057804211f404f305815e003873a27e89ae4f287825168a7e1b2844a5698a59010c00e1c08c16057958a577940a20c82d251a896a249804e0748f2e3d38e663c68f5a0c881a2010404f1c0889a45590ae4568ff63ed91660c8819e010cad62888106014402f010804e026884e4548eba00b810203e90e1040c53a14f9792269808a3a540fb13d88ae26982ce59881ae5ce851a14197921a08e8d00bc00e2138eba2a6897203e805601a806e00b803201889a65e48e620a482ca4b182564ae94b203397ba3a383de10f8eb6438973a3af85d23a18bc618c40fb003873a2138eba2a78a9a2a589722a887161c481ce39880f61f480fa43881023ad84260e08bc62698af238a8e1e4788dfe345814235c813a46b96aa090827239d80a63a18ec239c81aa24a869208c945623a818658c821e079973a3a685ba189859d040c972213800e1ce87161c486fa27e80da39c827222b89a604097920c089b60bc808a26583de11684420a5814239b8e860a891e2175820e39d41032a68a9625c884e106814231c91ba38894fa2bc973a2e782b903ec7d200380f62a68a9625c884e1c080fa3ad82de5e488ae269876e0408ec206a8a2a2e68e765328af10b7c7d2))) (q (q (ReplayFast.packedGroup 6 0x18d8fb1001c02e007800e1be804208380ae03c800605789920b38fea444830226f808a16287de10992be17c92ee3dd911a09c962e31d988903cc00e44197d63fd400702b800e00780f62bb81760b3823226e97d620893c21cb8ffe4008e6600180021bf87de109827e51982de622900a31f91e22ee8e0a34a8a7658b971a27780f108cc0ae05d82ce003873a00780f61c4910e3cd91121c2827e28887de10982de62291fe4288c722418c3256381965a14177003801e03d958a305817626e97d6208872e3478ffe3d88e663f786fe09a82dd05dcc16562800e1ce801e03d910e3cd8fea428870a26f941a0b7887256d40af003873a00780f605d80ae057899244390d6444870a5498a221f782fe6068cc505dc01e003873a441915645689ba208872e21b82fd02bc00e00780f60be8176443917e07490ea26e88224f084221f7827e00081425198c72478918630c8d2a02b824a3ef944e3e141770be800e1ce801e03d870a0c8831e26e88224f0872e002800221f886e51982fe43b8f4e464827e5bc819a3f0944e3e2817623782320b790b908cc00e519873a00782fe46490ee3e285de106832203d86fa0cb8b862f8962e005919634a8d2e40d8c3632b8a125a382021e1906a079895a1a182310cbcae2003873a00782fe46490ee3e2841a0c8834604b8b0e2bf854e2a9898a424832e47d80aa40d834a120836256a91962e593290d8ca520ed83c24ad434b003873a5b8839a5b3861e16b8126168823d0cbcae21778c6e47891b64828d2a08084b258b869e07984862e5862246584f208f969e0f383390bfc32203d842228887de0e281123358b864aa82fe517431f4358f36444952609f81d71f781d50bec00e00780f65628c160be831e44381d242d88221cb8d1e067831a1bf8f8609a96f10c7c01e56282fa305800e1ce80f61c283220c788221cb946a21b94da090832a3d38f2e3c684220688c510cac2de5bc819a3e9431f3cd9112428842206797a10bec0f626e910e3cd9112428870a0c8821b108819e314420f010802e00389ae083831e08682fa4f891050c7c00e26482aa3fa42fb05682ce00386fa27e80da30389ae00780f608693e2526910e3dd8f36428870a09c82dd086c15a0b3800e27e89ae4f28c0e2a483de29f86fa03697de297873a00780f604b8fea08687824f08dda163800a21b9612517900a0b582ee296900e10d8b960058fd10b3c00e43597d63f9420f00b80422bb820e35a8d8e22c420f0d189ae303800e4f289fa29f815a2a497de297801e1ce86fa083910e04c81d243a93c23768782002887e21b858e60c96122a982cd083c00e27e89ae4f28c0e2a483de05686fa03697de00780f608389924fd907a3dd90d642885ce09c82fa5fa8fad0bec63626896e9083c00e1ce83220d189fa26b93ca3038a920f78a7e05686fa03697de00780f604b87821638ae22bf8aa62ae820e0be8f363c58f56376886e51782d60bb8a5a3d684362e580163c842fb007812e00397de30389fa26b93ca2a4815a29f873a0c883461e0858e2b88afe2a98aba083870a03d86fa09f96f2065819a0b3886e24a95923eb42cf09f83460f7800e1be89fa03693ca04b873a257945e22f82d60bb8a5a10d83c20ef823e07982ce3e48f6a3e58f6605e8b96333920e4f942cf09f81760428caa46d91e234891f602a903e4108b9658b420f0d183de00386fa27e80da1ce90d63cc90f641d8f7237685ea05e886e51782d60bb8a5a0e984520b993960d2410b08085d6177903d010c02e007800e1d087021f48042042820e45595ee4568ff628889be1c68d4208790e210986d6352421f26f9156562941a42b8aca0f8420f042800e1ce87161c4801e1f4870203d86fa0b3820e08780d23ff90ea0c089be022858a10992be0ad92ee3e1908e46182722129719034c7d2003873a1c080f628880d20c089be022858a5d083720f7830e0708b865a48aca21c8c460bcd45e31a82fd034c00e1ce87161c487d21c08fe610981c22e18bba2e9900a40388e62ae8ade249926e0348965087c00e00780f61be900243b830226f808a16292be5d083724bb8f8a0f7830e46482720508c6a4788c4234a819658b926e2e59195083c21e0b3810a00787d21c081ce26f820e288889a3cc83f20be42df0cc819e5bc42cf042801e057821e0aec15e56281ce0c089be160941a2b282a20c3832e0cc836a10e90490a8c7d21c0820e28897ee36241cf2268e65042c00e1ce810a4558ffe07382a1042c15a00389fa26b93ca3038a920f7801e1f4870203d82ba0a897324388ff609f949a110814242b905e31a819e04242bb05689ae303800e4f289fa29f8a1a2a483de297801e03d93f60aa821a3f98fde09c814247f8c7224189a25c18f990aac00e1ce81cd0a8c15a00389fa26b93ca3038a920f786fa03697de00787d203d82962268e663ca8f1655b949a11085ce09c8f223cb8f260f981410a5c89a3cc415b00394e60134043003873a1c5871200b801e) (ReplayFast.packedGroup 6 0x13910620889ba4f080025198ebe269803a438883e398827e1068eaa03d804221b887a0d18a962a880a23a380ae3ad87de5c68c760e140af174800e1be873a27e8c0e03696b25178e720b581720bb84b23b08cfe2e591cd028c00e153871d013c00e1ce884e269803a4388eaa2a689722a88702013973a067831a1378d0e37f8c4e1e587a203d8e6203397ba0268ebe3ad8bba085404f003873a3aa87021c5884e269803a438834625c804e3a380ae39880a203d841a09f87d20508c6e31c8c7e478920a46e8e0a34a80d23ad971a05991c25af8afa3af8d3e3b08e862fe8a6a2498a1a56a40d33a389a62a58972213800e1be89fa036942e39c8e6e05c8ccd02bc00e1ce884e00e90e23aa89721be80ce20c97ba0268ebe3ad8bba174841e1f380ae39c88ea0af878625889d624a92860968e7502bc41e2ee826e092932a05c8d2e0118ca25e9404f2b8800e1ce8eaa2a78a9a25c884e5f78abe1538eb62c1841e1f38b862f88ec20598a2a37c929e396830e2d9862219184ee06c8e7500ec346003873a3aa8a9a2a8884e562804e5ce8eb6067831a1378d0e3448cd200e910620f804239886fe03d8c3900ec73a3aa8972213870230e96be03a80f63a18e6220c9431001c02e003873a00184f6040803a015812a1c480d2057814e03c80ae05580624288fea13e89be0ad81b902bc2ce01880ad03cc05601b829a43540d3040803a034806a01b806203c4103003873a13d81023cf815e437817626490aa1c4814d05dc00e1ce84fa14290820568ff1040c00e1ce81023fc81764378522143908252790a905dc00e1ce81023fc89be5628c1642a930e1409081040c00e1ce853614590de56290a900ec4f6003873a00e80d205789921c490d605390a213e850a06e815a3fa40d300380d204082ce05d81ba1488f365f58e6505dc4f6003871e05d8f362b8850e42841bb003907a5f58fd905dc00e1c792063fa410303484f65628c16560887a0108f364288fea14089be4c39079034c4f600380d2040851e14d813b3cd871e3ca410313d800e4358f321c7852a41d40d313d958a305958221e80423cd8516428404300389ba208872d00ec4f6003873a1c5871200e815e053804242d90ea13e850a423815a3ff404313d800e1ce87161c4803a053815e010810204e815605d84fa42b80d242e417705781760348ff6056908505dd002424815b26f808a0ad415705584fa05689be035808a0ad8edd056c00e3b482923f641573f780d63b8413b00397de0aa8fda13e8fdd040c15e4388fe602b82aa03490ed010c4f6003873a1c5871200e814e010850a147810242b90ba2888139053cae206b8225040c00e5f78c0e4fd9071010c1021f4800e1ce80f60c8803a057870213d90e201090ee288842207b8b86560887212482f1010c15e00397de30390764fd8041040c03a057800e040851e0538156288813a42182923be413b10787ce1c094922e18139055c00e3c18292424414f00397de0268edd040c4f60038eea01f82920b29076346804313f909d00ec04200e8f4a3ff89be04090ea148850e423949e42d41035628c1642d930e140908d00ec04200e87d213d801e00387021d0810257b915a5cc8ff6288871a35091b20878c72438827e6224103010803a1f484f600787020ae81ce26f889a3d38f320fc842607040430108f4a14d851643a958a42d404300e87d200380f613d801e1c087420c8804257b915a5cc871a1088d4247081ba31040430c8803a1f484f60078702010889a3d38f320408a221088bfa07b813b2e98ead010c01e30595822b282a100ec04204e803a3c08f4a43a80d614d8ffd04ec0424388efa5cc80d614d8ff500ec03a22680f304e8ec502bceea0358fe5010c4f6003873a305958221c945e0b486123b1403b13d801e003803a01085363b18f4e03397ba04040430a5803b13d800e1ce8c16560887251782d21818ec5007c00e1ce97c61e0400700b800e1ce801e001805600a806200d805e016812a440800e1ce812a1c4801e1be8fea3cd80f2443830226f82aa162974205792be0ad91124bb83720f782ce3dd907a28887de44685f21778272237962e2ad8d2a4e68d66277890640794360d081ae563400700b8006003873a007913e00e910226489ba5f588224f0872e3cf80e600086fe21b8322519914a0109142108838a3318cd26578d2a3ec944e3de824a43782ae5364043003873a384882226e93c20009466452872e21b887a00297d60398992007812e1be89fa5f78c0e0368a92056943a60c96b2420945e3de83de437858e2a9817e0b582ee296914e10d8b9640981ca58b403b003873a384913e00786fa1c1804245088020538f3e05790de05584263fc830226f808a16292be5d092ee3de914a09c85de2ee928600e89de416842a4094043003873a1c5871244f801e1be89fa5f789ae4f28c0e0368a920568a7e4208f7a0f790de28685ce09c814e3cf93f60aa90aa03980fa2198cd22b28d2a521869e)) (q (ReplayFast.packedGroup 6 0x4af83de0d083ae3e0844210a83b609c916e40b8a221f7801647f8b862e989065a7917902bc00e1ce8006454884e44e80b60368efe01090e6002870a10680ae090825e09c8fba3e081aa061924244287d25fc80f903ac00e1ce8006454884e44e80da3bf80f601090e600b800a1be8ae206b856656096622e1824202b8ffa0c089be02280d254e93064af898a2ae80123e088fe45d878658b87c621240af003873a0019152213913a0368efe03d8042439800a02d870a10680ae09187d221691c1036c006003873a454884e44e8042439800a02d802e609807e442804a035916e1f381463fe830226f858a6269745035c00e033802e00180b31be873a27e89ae026c8365f397e623f8aba58a8bf659395ad012c00600391522138292422802e02d8ae206b856602695823a496623fe8b863e0986609083224ca841e45b404300b800a003873a0019152213913a02d870a06385863fe986e0c88fba041803a01090b20688c3a3358d12012921e02c404b0688006454884e00b8aca2b784e21949179010c00e1ce8006454884e44e80b600b818e3fe8322161976e2b8916e5608a22108811500ec00e1ce8006454884e44e802e161986e3ee810602d818e3fe83221c28aee3bf87be0b1916e5998a22065888206b805256090b22b58be645e400b003873a0019152213913a02d870a00b86fa3d1800a3fe89be01290e600e8efe0a180f60b790b21588ae2034889a442982a4f8871e61287c645b908a2ae81420109175034c02e15889be0c08006454884e0f783f6032c36a0cd906100ec0060039152213803a3d1409b003873a0019152213913a00b9826442808226f830202d870a1588ae24b29822607906245b83de28e87ce5248b862ee8b022ae9175012c02e003873a0019152213913a0028ffa26f8f4602d870a1be858250296563bf917603d804a45b87de02690b20cc819e0b78c3a09a8e063e080e240b8416277889a29d910a2e18092367984d026c00e1ce8006454884e44e800a3fe802e5028efe012916e1f7965645d858226f83023d180b61c286fa2b8809a44298520248b8639783724a383764b9855221b830e0f786be1b4902e04989de08e8a763ee995e37c404b0038006454884e0028ffa00b89be3d193e2007400b003873a0019152213913a3d180b61c2802e0c8804a439804e3bf828603d889a5bc910a065819a3ee80ae0b7916e42c97de002817a42240af0759525002c006003873a454884e44e802e028908a2b889ba3bf841a0d186fa1d08a5e27e882652a872e002800221b961260c878645d88fe2a988be17481fa02b91f6032902e0308c6637a89ee4e68b862e58a9245e84361a381260ce8b7a07f823d032c2e64df8ccd02bc00e27e802e2b8834600191522138c6e478920a34a8cce12c86b21a7902e1218b861888a9213c84360ce404b003873a0019152213913a02d83223d1870a02b90b2067804e3bf809a03d910a0b78c3a09a8cd63e0804a02cc38a45b404b001800e454884e00b804a42280b60c889fa209836e516902e0f7972100ec03a00b40af003873a0019152213913a02d83223d1802e2b8855a0138efe026910a6138b86304916e2888422044409b0019152213889a3d1404f00b800e0019152213803b609801f2269109001c02e001884e013801e02689a6057803a438973a13e850a3a3815a5e4409b013801e21380b24388536148850e0589791013c05604a8ea201b80625e480d6398401f003873a3aa897221386fa007815e438803a01397920c089be03582aa022858a5d18e623ad92be0dc83de03d833e39c8342005943639b404f007803a5ce800e1ce8eaa2648ea21c08712213815e43889720c6804e3a3809a39887d210680ae3ad94fe02e8cda0658e0a49b81663b040af00380f61be89fa26b93ca30380da29f8e72286827247f81422418c6a5c18c420688e75026c01e003873a213815e438803a0138e8e5ce831a2648ea21c48eaa25c80ce5ee809a4b18ebe3ad83de2ee87ce4a780ba28a819649b8ec1013c00e1ce8eaa25c884e0c282925f7857a2af818a3988eb613184be03d8422127849617f85fa3af8e7239b8bba005403b003873a2648712095401f003873a3aa897221389a600e97925f589be0328ea239880f61f4801e5ce819e01390e209f80ae3a380d23ad833e109988a4788d2a5c686b23af96ee56840d3003873a3aa80f65f58ea21c089be25c884e1be89fa4f28c0e0368a9255b821239c844239b8e8602a832647e40af26f800e1ce8eaa25c884e1be97de481951e3ad9782275833e109988a28a95cd013c00e1ce8eaa5f58ea21c089be2a689722a8884e30594e65068eb621c97825178a2a0ab8e7624586525b18d59007c00e00e97925f58ea21ce8eaa0328e621f489be269884e56285622b890e20078b0a481827e3ad96ee3a38426622804331d971900ec9a6003873a3aa8a9a2a8884e013910620f804239886fe03d803a5ce819e5c7403b2138972003873a) (ReplayFast.packedGroup 6 0x58c00e4c6974e3bb414b001800e1ce814a056c88a384414b001814a2229155052c04a1618aee003870200187ca1d0814e57b881e0f5915a24381061c68a22355404b001894a05380433b9915d00bc2c61558e39002c006012800a1348f31002c00600b830200280d602480420588f35010c302035809201040d716089be035400b052802e160940a0c08006003873a1be8ae260f800a0748f3e3d3816a3cd815a02498520908262372952e4a385523c6886e1af981505acf42053c88a001400b00b814a001800e1ce800a053800619580060a0983e18f815b1c2811e03d80061f68a2205691fd047d83e2b885825028006003873a241890e242826605a843a0498a56047911e3f3985206c86d208e416b60f858226f8302003873a4a3836a02483364478a56047415b16089be0c083de0ff928e0da80920cd9051052c02e50280063be81172248ec5035d50a4a3402f001800e1ce802e045814a05980d60748f3e3998f2e3cd8f4e1c287da03d83220578a221088f2a53f84fe055ccd64a792aa1e9894e05040d70018656001828203580e63fd8fea3f7870a03d815e05640d7001800e1ce814e0c880060a0870a03d80d60578156005915a08690ad057c00e15b871d035d0a214580d5052c11600b812e001800e1ce89fa5f789ae304816605281d23cf8e663cb8f2a3cd870a1f6832213f88261cb945a29f887a21f84621128a1a296984e3c88f2604986ca5c99452331812a3c6414b0018656001800e1ce814e001828200397de1c280f6057800e1ce80f600187da1c2828230489ae27e812e0c8814a209872e5168a7e21e887e0f7844a2868a5a613812647f84f61b2890e514832a3ed414b05280d5059c00600281632228f41057cff63f7815b3f685020b74157145852a41c411700b8006003873a2b8855a03e81163d381d23d08f3e3998a221f784221c280f62228f366138b862f98a7260d8f59045c006195800600b80fa003873a053800604588923fd411703d80061f6870a0c88116108807231a8c7231091ba06f8359045c63e001402f001800e00b8f423b198262228f3500bc006045800a003982600b414f2248e1104ac90e0418c55045c8923be4103209945903ecc1226b8ae21568b0d03cc00e1be82a503ac00622390e1036cc7a5fd408302096e5035d1060b790a1034cf42032c88e00140b706080af2239155021c8aa001404b001804a3d4888e3d0404f033882a0218169012c00622488aa4574043002802f0059105007c9ce00340172248005002c8a6001c00e1ce86fa00b8006454884e00284f600780560108f460058ffa0c089be5d1818e0dc92be0ad90e642284fa42c8ae206b952a52c949a0cd953a004898a2ae88fe1e18a7a0548a5630882da049893e1a3803b1398b825be823d005c01e0038006454884e00b806e0178015007c00a0019152213802e0078f4600e90e601290b213e850a422815a3fe404b003873a0019152213913a0128efe03d803a439802e0078f4600284f602d870a1be84ca2b881ae56096622e182420138ffa0c089be02297460dc80d254e93064af83960cd898a2ae80123e088fe0b6906245d85ce237878628e87c629e91fe0508a56308890631b868e4d28b822c58b39013c006003873a454884e44e804a3bf803a439800a13d80b61c2802e106851e422871e5f7910a45b87d2070404b001800e454884e00e90e60078f460028292012908a13e90b100ec006454884e0078f4600284f600b818e3fe803a42c92a613f908900ec00e1ce8006454884e44e801e3d1802e00284f661b8fba00e80f60638ffa02d870a5db8ae206b916e560966628887de1088be609091fe2459179007c00a13d800e1ce8006454884e44e80b61c2802e0138efe00790e614d85221438ffa42290b226f871e5f78abe2b880d2442916e2c087d22e181c1007c00e0019152213800a13d802e02b90b2140801d02bc00e1ce8006454884e44e802e02b8ffa595917626f83020138efe03d800a13d80b61c28ae2035916e1f780ca036910a02498520dc83762e1830e40b837e27798ed036c0062269151032c02e26f830200284f6001915221383de0ff80c9035d83e00b40af0038006454884e00284f600b852a007d08a1c7801d002c00e1ce8006454884e44e80b61c2802e1be800a015802a0108f4602b8efe018805e44282463fe89ba541882e36792e628887de0c0858a5d1818e0ad876a560953a59892be0f790e6422816e2e18aa62ae82420b68f8245d8c2208885ce58b88de4e68b5a34a8d262778d6633f891a12d8d9232e82e902bc02e003873a0019152213913a00280423d1805602d8aee1be98260a480d6442908a45b806e28887ce3fe85e20c089be16297460dc90e64af987a0f7843e3e08fba0d085ce093949a2e19289010c00e0019152213802e01a805a005d10a6098efd002c00e1ce8006454884e44e80b61c2802e1be800a01090e60368efe03d80ea02b8ffa0c089be022858a5d18372)))) (q (q (q (ReplayFast.packedGroup 6 0x12889202d401f3c2801e44540b73be801e441404b3b1801e3cd400b001894a003873a1be800a01290de43890ea1c280b643c81c23ba87da03d816a3f9830202289be16297464af82b60dc83de3dc90760c388ca09d814231a8c6e31f9696310934a38290fa0658ade27292d654e969243b82da2a98aba2e18a2229b893e43d89de17a901a2cd842a2c5834229593ed05ac00e1ce800a01290de0708eea03d80061f680b643c90ea43886fa05a90ee288842222290d6658808e26e81423678c7231f91ba382838a5708a7105ac00e002804a00190e25d38169070c00a003804a02d90f24388006609816b22290d503ac00e033800625286fa1ce89fa5f388365f9986623f84f60d5961102dc00a03a804b001800e1ce804a06380b6055ce12048c88e45140b701280b60528006063812201280b60528006066803d052c57e0228302270950a0084123457888a44540ef063846a03b40df223915902dc04a063800602d800e1ce804a063846e1be808a0c092be154805203b80f600187da049857e1c281224638f8e28880de09d91fe243890a3f1948a4674123003873a1c2804a06386fa02283024af855201480ee03d80061f6812606b857e0488a222f080de5fd8e0637c92aa1e9969604a81422418266090827608e8f5d037c30200383de10583fe0de901225e80de0bd4123003870a012818e11b86fa02283024af855201480ee03d80061f6857e3e2906a09d8a3a04891124b089c20a780223f083de24391fd048c04a11b8006044c88a45640ef001996a3be405302281ae49c404b06d8006003873a1be814a0128112384913e01d8ff2440832204890aa2239146161986e06e89ba3ec914e1ca80ee0688a1e2b586fe0144123012800e1ce8112440808e44f8ff206d8076052842200188060c88e1205a812e15581ae4ff9662152816e06182420a790823de81223ec88ca03b814231b8c7246d91ba0d4835a22384a60b99146080902606e84ea07a8a520ce83d2433411305a814a00187da03d81120558ffe4008fde1c28a220cc81be401858661b8f9a24381a231241bf0328ff5055c112001814a1f6804a055915604c90b6108888e060858661b81ba3ef81d64624157044814a03d80061f6816a1c2832206f81ca288842207084f60558389070c04a06f816a001814a1f6800e03d81120c881ca1088a221be81c261b81ba07b808e26e952e3678b0e073966107bc0061f6911e3eb90a2075c90a08a41c301281be05a800605287da03d81120c881ca1088a221c2911642f808e070926259890960659905072c70a001918e42e858661b81ba3f0919624381a228c8c4906fc3221c2811205a814a00180ca45690ae1088bc22b4936d044c14a03d80061f6804a05a855606b81123fd8ffe4008fea1c28a224ff966206182420a78f623e688ca243812a47f8da20f784162548bb63e8411306b855605280f600187da0128112455813244384224ff966206182420a78f860508fbe2328c7e2438dba254888e2e19586060411305280f600187da012816a04481ca06f9159072c1121c281ae155814a03d80061f68a2210881ca2b8966656081cf0908b864e741cb06b855605280f600187da59881c3090829e47f890e3f141bf1c281ae1558006463911226e8ae261b966656081ba4bc8fc20908b8646591922439696056c8c661c41130c881ae012816a05280060329106456808e28884222f0854a044852e421404b012800e1ce811b0568005012c00605e804a1c0814a00187fe05a81be45590b645f831a04684f614684fe06092a642341bf003814a03d8702001816a1d0888a57b823645641bb2b78be6560404b003873a1c5871201281b306b8556001894a003873a2b8986e22195822f98945066c00605dc94a3b9416b05281b6001800e297974e05d813201d8fea1c283221f680f606690a206c81e2161921e61b8aca2b78fae05a911d06cc00e5d3803e001419b003873a5d38fea29781320c881b601d870a27e80065db855606b81e2066911e2fb86722b9927e139833a1128a461b68a8e2dd940616a8b222b08499066c90a28c8ace5d84177001800e1ce804a2bb8586487976e2b28ade056814a00180f605d817b2228ff505dc70205391560f590ae459832205ac1a20e7414b001800e1ce814a058816a4508e1244f8ff23bd91020a482c66099082013914600b8ab20f78bc247c90a905ac14a001800e05a91563c081734439826223818105ac14a0588006003816a4568efa4418ff628887d60a482c605c8322421804e457852e0f78bc24a7416b1c2814a058800605a858661b81723c18eee3b38a221f589ba023952e243812a10292f25998da23c382425894173161986e003870a0528162001982601f92f63fa91123eb927a1f18322288890e0418196312416b001996a003873a1c2814a05880060a482c600b888e0789006445909642f8a220c8986220a804e13f86ce1ad92f61bc93c60f7887a21b8a564cb8b7e2b5919d) (ReplayFast.packedGroup 6 0xa2974e44188a2457974627283de0839165008c00e1ce809603d80061f6870a00586fa011830202292be06d800a0a2812e1a5894a0538212082802226f858a5d182b60dc83de0c3814631a8c6e31f91e231091b64d28e0a34a81964c192d605b80120b682220698a2229d91fe27589062658aa62ae88fe1e1884636796923088856085821a08a8f923da85d2087422b0c0800e1ce86fa089909a17384fa08186aa43081e61888336049823d089c5de087cb361aa8b161888b81086c3b62954217001828a1ac82163e485d23da4217001828a1ac962e1739099069c0060a2800e1d08f8a42481722328ab6173957a58b8b3e02a84fa27b81a63218de1008c01605380ca00280460c08212082800e1ce809603d80061f6870a1be808a4af828a04b91160788f8e270982a4b9872a1098a2262288ca1da886e1e791fe31b818a34b890e46d90963f185ce08186aa1ac81e618884f608f80220dc83b20494213053800e02580f600187da1c28016011808a002828a5d3888e445974627283de447820f051969631a416b0c086960018bce2ef8b5226f8171005c006003873a05a800600280960a280460c0800e1f68166005910627093e2456820a07b42031489719005c166003873a02580f600187da1c2800a0a280460c0869625286fa080820a032820e26f821213d80163d38f361098a226228092367871e61291fe31b83726148f2a2a98aba241890e4d28c2213e8f563c68f2e23185d261a421301180960598202032820e26f80061f6800a0a2830200386fa0058f4e3cd8426622809260a8d9e47887724818d2a2658f2a5c68aba3d5420f00188923d4420b1a580062f38bbe2d4911226e8171080c166001804600389b64f881f32248f3505ec00e26d93e20018bca2ef97e2445417300386fa6218e4646440970118006003873a0258e123bd80f203ac88a440409703a800e1be80460c0808a4af83460028696001894a1ce874202580da0468eee3b29506270982a65988ca3c18d9e4b98e5e1dc876a2f3886e265816e0628aa63b7888e3c2858a5d196924b58aba0dc83de30882da3c380be13e8ee20cd868e2958126050cb8213981f208f40bf17386b24e68d2e34989de32b8cfe08284b602f813b12a82e9046c00e1c286fa0c0808a4af800603180f24448f762f38a221f588ca09e888e445858a61e8fae243812a61c4097003870a03a804600280061d087ca05395ee3be80ce031915a2f38a22352871a0fe8d42417812a02540eb011800605980da045804603c80163cd40db3be80f244140470028006003873a1be80da44f91563ff811a3c0828a1f680f610681424788d2a01181d203a81324438bce023888e060882e26e87720ad908e147971a1ac91861728aba6009031011c28a10687da03d814231c91ba30c85365a280460d6411b036800e455800605c80eb036814e45540db002800604e80ea0a2811a03987da05e8fea54190021098bce03641ff1ac86ae17385be1888f6258c8fe105ec13a03a811a05e800507bc426036c0da622411b001800a0a281b6003873a1be841a0c881ee07f914604680764408bce201808e26e92e60ad9082147932a5498f7a33581864aa924235c828e3ec411b003873a04681ff00281ee10680060a2800e1be87421c280f60518c7231f91e246e8e0a34a81fe08097020789112023882e26e82b61dc9092147835e0b889964af8aba3e291922ef962d080c00a07b800e1d080061c280f60a2841a0518c7207f91ba1be8a5e27e974e078960641e851e0e441ff1f6828a0ee888a57b41ef10680060a2800e1ce853a0e48cd64aa81462238e11051c7da4ec40eb001800e03a8ff63b48146072d006609888a3fa40b300380ce001894a02c414706f80eb04e800a001800e1ce83220728e123bd8292420851e07b9146609910203a91421fe814503ac00a003873a0a4908214780ce001894a1be89fa5f3883603a89ae5f98cd261988fe3de8d2a1598aba58a964e173827a42a83de4f4914d07bc00e1ce80ca38441cb003832204e800a00187421c281ca07b87ca05395ee3be915e1c691b23548dfa335970203a915907bc00e0c8800a001809a2f38a221f5841e4a784f614781ea07b8eee1c78edd07bc00e01f98260a641eb0038f0a0a49095026c01e00381e23c19826444401f001894a003873a1be89fa5d3801e3bb89ae0338099073c1aa22141cb0c8800a001853a2f280ca06680b64568a221f5988d04ec006003873a05a813a39980163fd413b05981ca03d80061f6800a0a2841a0508c7246e81ce04e41d72ef85d21ac413b03d800a10680061f6828a0508c7246e83220d6800e13d8536147813a3d441cf0c8800a072841a1a598820d641cb003873a0728e123cf8ef6226889e440982645141cb001800e05981ca3998ed23fa982622a9005072c04a05980061f58a220028bce1a5800e0c8841e4a7988214d8ec6070cf526098f35012c006012863e3d3416b38488923cf404b0018166)) (q (ReplayFast.packedGroup 6 0x3b8804f0cd812600f4043005801e00180422228119010c0160068a2200c801e00187d6002803601590f2162974661e83de3ea8a7204a8df100cc01a29780160018bce2e88bb62d490fa11590f5008c01e0058006252818e00880420364023007801603b800a015857e0d9818e0c0800e1be92be001801a1f5803603281823c28f8e28880ce01482c623283420208cde0f28fc61b8890e094812a2e19871007c00600687d629780160c08346003873a002803600a805625286fa1d0801e04b80620168f420748f3628889c260a8d9e4b987721da899605b8aa60088f52372951e2ae886e3ca81923d581fa2318bb600c8f3200e84f613e98520de83723cb8c220868336049803e3c6890e04a804b368978d00fc68e050403b174828a1098bb64e686b22778d2a34991e233f813e12d813a03040330068006003800a007805a00580623cd89c21be830260a877226580223d48aba3d58bb6015876a54781920748a221f5803600a928e03580e20f7811e3c88c562779839008c00a007805a034401f0018016002802200780f2045402716081b9008d73201a80d9007c00605981f1006c0160c08346003873a002802a015800625286fa1d0801a4af801e008812e01881e216297460f7802606389be20b8dca0ad809e54b950665890ee36781721da886e42492d64568f8a086816a5a48b262318ab605b82da308803213e90ba0cd868e049803900cc5ce4e6962e34a8d264788cfe50084b602a89ee0b082e9009c01a007800a003802201881e204c80061f680160c086fa01592be00d802a44191123dd846e232827627290d6447817a2429875008c01e00680060268112001801a007809a00580c62228ef9007c01a001801e54180dd007c00a001801e018803d007c006007888e3be401f005801a001894a0318ee6444401b005800a003804a018805a3d38f3626d93e1005c00e1ce801600280e60178ef601b8e1200191026098121005c00e1be8016002801e01780623fa802240189ba1ca886e01582b63f692e6367800654190020098fe62f384266588ffe2888ff61f6803600c802a4db8a723818df637c8dfe32b934a5a5812a34a900e3e681fe13d84fa076958261281c62b6801a2f48aa63d88e0e40288ca1738db62cd82061aa85962c64027002801e0178ffe00580623fa95064008a223fd80061f680360158022401858626e986e54b96620c592f23e68242402890e04a8159008c00a007805e06f401f005800e002803201580061be80220078eea3b48f023be806e3bb95066598f061f58a222f3841e5c08dfa46e888e3c289ba0ad8ede147928a0d385ce0b892be3b2401f0088016001800e009801e0728ff5007c00a003806e007804e060401f001800e002806e02687d600780562888066609882a43c81ea2d494b6147841e3a48f8e09e985d019ca2200187d6003873a002806e00d803200a87124358bce5c0841e3818df24db87a604a8aca24181ce3eb40270088016001806600180ae003800a01b8292015800600980ca43891064569086107970220a8dfe52d8d2a3a48f7e011c5ce4744027002806e03280b5008c0160028036015800600880263b48f023be8f0601b87d62888eee0118f0a16189ba61b952e10292f23b381de3c3890e04a8242056404700980ca3be4027002800e01180263ff818201b804f609910d009c0460088016002803600c802a0158006009900240187d6288858649e986e06e81ae3e6900e3f7890e2b59761009c2c6003873a002803600c802a001806e02687d628880262428ba25a58d5a37c8d8629c8ad60f7804e1c4911606c90a1009c2c6003873a025982620a9862013919e4bd86f2111893e21e8025025d11e445858606e404700180ae005802200b800601180672238ff5011c2c6003800a00d8032001806e032910645690ae01387d62888bc22b498bd009ca5653b4023005800a00381624c6806e3b440170028016017805a39940170088006005888e003800a07d80260198fea6099005009c1c2003402300297320198ff5005c00a3b480663b1400b001800e1ce86fa00280460c0801644f9156008808a4af8f86232827a0258026029917e05a84261e640a70019156297888a04c4027003873a005913e02580f600187da00280221be80460c0808a4af8f8609e8976330834636b8daa4788cfe051988a04d83de103917e02990320ba89b6009970e5b8942605b818a2a985ba13d84b64234097001801601191563c080f2222910d008c01645583aa001401701183020028696001894a003873a1be8742025812e0a2801602292be0088e121cd8f7a36488ca053914205a8426201815626f858a5d18372086888a4408d9e4b9872a61281de5a4886e2a98aba0b68c2245282222d6891e2548da636e934a34c8225055c006003873a055414f001800e1ce8e1206d8a5e2228075008c046001800a025828a1f68022053915a05a81ed053c00e008809603d80061f6870a0118016022800a) (ReplayFast.packedGroup 6 0x478920a34a802a1ac85d25bb402f003873a002884e0088eba5f78e8e3aa801a5d38ea21c0801601880f62a689722a8846e161976e5e4986e5ce977239d831a0689715008c00e002801a5d3819a3a8401b003800600289a600680225e4401b003873a002884e00690e2001801626982820168eaa10685360518c6e478920a34a88aa3ae97de3a3802a07596ed00ac00e00297de3a389ae27e8a962a886fa628899639b82e210b401b001800e00289a6006802326d93e2007401b0018016003873a00289a60a0805a27e8eaa03d8a9a2a8884e5e480863ae97de03e8e8e5ce852a067831a1378d0e4788c4e05187020f781023a84017003800a25c884e00186fa39880163ad801a0a4807e3a380224388bce00a97920c097d24af816e39c85ce00b8eba162974626f843e0dc834252c8152004402f2a68a962a88526499402b003873a002884e00890e2398801a0a48e8e01f80163ad8eaa2a68a9625c80061be841e00a8eba6098ea201b802e39c81863a4952a06580ba5ce402f147841e2f38972213827a173932a5fe830e0c6831228a973a3a197823b081ae159868a13b402b147841e2f38af238a8e223348d2647182e24af804639c40230028e62213800600880da50282b1008c00e1ce800a398801a0a48e8e01f8eaa00180163ad87d62a689722a8884e5e4802249e9826161819606b81aa3a881ba5ce8e761c08ec20c684fe137890e0418a2a5d74023003873a0029792008801a39882c60a48e8e01f8eaa00180163ad87d62a68a9625c8aa22138eba00b852e5ce8af20c68e2a3868dfe34091aa1378e8606884464b68e75008c01a00280163ad897221380062e18bc22e88bb63ae97825bb934d006c00e0028006398884e269801a3ae9826007c8a63a8401b002808626940170028e62213800625280b600580b23b98eb9005c00a00188a6269400b003873a006801e3bd8006002806201680762018a5e00583021be80563cf92be384894a1d087364408f7a36489c260a8e5e36792e623282761dc876a21b899606290822239146063858a5d195824b58aba43783720f7821a2e182da30885ce0888b5a013891e42a803a5e3401f00580f2003873a0068e1203a8005006c0160c0800a015800600386fa00687d600781b64af8022018802a4558d6a4418f7e2888d8e270982a09d876a062908600c90e210985ce00d88b900ecdba13e878d00dc5265ff403300386fa00280560058022018802a44189c24b9801e006830200d8006063814a488915e154829e2f0905e03f8fb500ac00a003873a008806204b80160c086fa015801e4af800600687d6297894a0108032032802a09d804a06090ea44389be16297460ad8dca1098d9e4b98372612984e077821a423886e2ae82da1739186308804e42d834213e94364a189de40c402b007800a003873a0088062032804204b80160c086fa01592be0068a5e0d1802a001894a1d08f723e38f7626f858a5d182b6372982a36792e60dc984a61381de0868f6a21b876a2a98aba0b6816e3e48c22231803a01384fa3db404b007800a003873a008804200c812e00583021be80564af800600687d6297802a25288ca09d80521098066270982a3978d9e4b987721da886e265816e2a9804a162974656092d62ae837208682da308804e0d083ae50d83b208f81e60428caa32c91b64788e56348966e089903d012c006003873a002802a00d801a1f5802201080322328052012801e01580160c0806627086fa60a876a06280ca397886e4b98d9e1098276288812e4af8a5e2529096173919e01a90be13e928901ac55e4b0837a0dc82da0868069012c90a5a5804901ac68e1398b1e12640670068022109800609d801e002800e01880ca010803204b80160c086fa01592be1f58a5e00a894a211911626f858a5d182b60dc907a17380120d090a210a84fa40786b231d966d004c006252800e1be8ae254a8b0a004898a2ae9669014c006232801e002800e1ce802201880ca010803204b80160c086fa01592be00687d6297894a43590f22708dca36792e616297460ad8b0a560886e4b583720f7821a41d8aba30882da43d85ea0148a76277901a10a812600f8341014c00e1ce801a297821a1be800a0158016008806243589c2367800609d80321f5830200a8e0637d92aa4d2966e2ce901a2c5842a2e0868e0d04043002800e008806200583021be805600792be001801a1f5803600a818e03281823e391162888276557814a40e92c259b829e31a812a3f14023005830200386fa002805600792be0068006008804235b8efa3df90e20a490861738052457858a5d1987a10f8fb6043905d014c042005800605d80d9010c01e06d8006005834600280423608c5a2228079010c0ca0088032005830200386fa002805600792be0068a5e0d18006252873a1d080423b28f0a3ba88ca09e89be16297460ad83720f7821a3b7817e2228eee54b81de3728d9e0b6886e2c296922a98aba3088f0e02f84fa))) (q (q (ReplayFast.packedGroup 5 0x2698eaa1f6812e25286fa017988a31f8dba00a84f6142851e50a973a3a380020238ae22af88462c2897a196879900ac00e1ce800a2138026438801a3ad80160018eaa1f6828a017988a4788d2a31f8dba3828c7246e91b22f3842600789a60088eba25c86fa1ac802a3a8808e26e82b63a385ce1728e7239b83064af402b01787da1c0871a4718a761e6838e2ca8d3d009c00e1ce800a21380223ae801e269801a3ad80163aa8a9e2a68972001818e161979261b81ba017842239d8ec224382622e88a2a05193622d8401f003873a002801a3ad80063aa80161f68a9e2a58972213805a0a0801e4388bce6228c6e4d280262758a0a2848ebe39b85da2cc4027003873a005805a002801a3ad80063aa87da0a0884e00790e262291e234a84260088eba00a979226f83021be899650f96ee0808e8d007c00a001801e003873a002802a5e4830200180160a0805a21380223ae801a3ad8eaa03d87da25c86fa0248dca4a380261bf83de3b0890a28a91fd00ac0060058282003873a002884e0088eba0068eb63aa80f61f68a9a25c8aa2108807231a91e23408d2a2298ea200a803243885361ac802e16e973a0288ae23a385ce172971a39c8e6e5bb8ebe23c8a16612403300280062298ea221380223ae8032057852a3a34033003873a0028eaa00580f600187da0068eb6108807231a8e5a340884e0088eba2a78a9a25c8aa22298ea200a802e5ce855a06e8ec22428a2a2d8402f067822d00ac00a21380223ae89ba0068eb625c80062e18ba22ed97825bb8afd008c00e002801a3ad80162a589722a8884e00186fa2f0808626980225e4830202292be39c82760668ea2270982a00a876a438816e06284263a58e8e17396f500ac016001800e1ce800a213897202189a61be80225e4808a0c092be39c82760068eb63aa80f61f689c2557814a1ca8e6e52c85521bf966e0a78e8631a8e7628b8129008c00e1ce800a02189a6001801a3ad8bc23aa80161f68a9a2a5884e017819a3a8808e00a8af20088e2a43891e20a2988900ac52e1468e51008c4220178bc21f68a9a2a589722138af238a91e23348dfe05194fa0d696aa098973a0c38ec239d85564f7401b003873a0028eaa00580f600187da25c884e006974e3a880621c080223ae802e438828a00a979202289ca5d18ec20f784422428e8628f91fd00ac00e1ce800a21380223ae89ae001801a25c802e438977e005828a5f78e8e5d38ea20188eaa106851e0518c6e) (ReplayFast.packedGroup 2 0x269802643880025e48302022858a26f92be5d182b60dc8e723a3821a173802a13e973a06b8ae252694b2004833654e82da21181262ae8dca308886e00f402b2f3828a10986b234a8d264788cfe04f948e12c4003001800e1ce800a0068eb621380264388bce005828a10980223ae801e)) (q (ReplayFast.packedGroup 1 0xe1ce86fa001894a002884e2a889722a58eaa005812e03d801a3ad80223ae801e) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut.1 cut.2.2.1 cut.2.2.2
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z517:=zu 10 0 [11,14,2] (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z529:=zu 10 0 [14,2,26] (by decide)
  intro h3 h5 h9 h44 h45 h52 h53 h69 h73 h81 h107 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u2 := (R u3 (R u1 (zu 0 0 [1,2] (by decide)) 1) 3)
  have u17 := (R u3 (R u1 (zu 0 0 [2,16] (by decide)) 1) 3)
  have u67 := (R u3 (m.sepC 2 (by decide)) 3)
  have u37 := (m.pinC 36 0 (by decide))
  have u101 := (m.pinC 36 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u106 := (R u107 (R u105 (zu 40 1 [41,42] (by decide)) 105) 107)
  have u43 := (R u107 (m.sepC 42 (by decide)) 107)
  have u108 := (R u44 (m.sepC 43 (by decide)) 44)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u33 := (m.missC 0 (by decide))
  have u97 := (m.missC 1 (by decide))
  have u66 := (R (R (R (R (R (R u65 (zl 0 1 [1,2,4,8,16,32] (by decide)) 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u114 := (R (R (R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 (m.sepC 49 (by decide)) 114)
  have bk1 := C4Bank424224421x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk37 := C4Bank424224421x37 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u37 (@R f) m.upC
  have bk41 := C4Bank424224421x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have bk49 := C4Bank424224421x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224421x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk101 := C4Bank424224421x101 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u101 (@R f) m.upC
  have bk105 := C4Bank424224421x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have bk113 := C4Bank424224421x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27929 := ⟨⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.2.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.2.2 66),(R u66 bk65.1.1.2.2.2 66)⟩,(zu 23 0 [21,19,31] (by decide)),(zu 39 0 [35,55,7] (by decide)),(zu 63 1 [61,55,47] (by decide))⟩,⟨⟨(R u3 Z317 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z317 3),(R u3 Z317 3)⟩,(zu 27 0 [26,25,11] (by decide)),(R (R (zl 45 1 [44,41,37,61,13] (by decide)) u106 106) u109 109),(zb 26 0 (by decide))⟩,⟨(zl 13 0 [12,15,9,29,45] (by decide)),(zu 29 1 [28,25,61] (by decide)),(zu 53 1 [55,61,37] (by decide)),(m.conC 9 (by decide))⟩,⟨(R u114 (R u66 (zu 17 1 [19,1,49] (by decide)) 66) 114),(R u3 (zu 34 0 [35,38,2] (by decide)) 3),(zl 59 1 [58,57,63,51,27] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 bk1.2.2.1.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.1.2.2 3),(R u3 bk1.2.2.1.2.2 3)⟩,(zu 23 1 [22,19,55] (by decide)),(zu 39 1 [47,55,7] (by decide)),(zb 2 0 (by decide))⟩,⟨⟨Z378,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z378,Z378⟩,(zu 27 0 [19,11,59] (by decide)),(zu 46 1 [38,62,14] (by decide)),(zb 35 0 (by decide))⟩,⟨(m.sepC 15 (by decide)),(zu 30 0 [31,22,62] (by decide)),(zu 54 1 [55,62,38] (by decide)),(zb 61 1 (by decide))⟩,⟨(R (R (R (zl 18 1 [16,22,26,2,50] (by decide)) u67 67) u81 81) u115 115),(m.sepC 37 (by decide)),(zu 61 1 [63,57,45] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z179 66),(R u66 Z179 66)⟩,(zl 23 1 [22,19,31,7,55] (by decide)),(R u107 bk105.2.2.1.2.1 107),(zb 9 5 (by decide))⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(zu 27 1 [31,19,59] (by decide)),(R u114 bk113.1.1.2.2.1 114),(zb 40 3 (by decide))⟩,⟨(zu 15 0 [11,7,47] (by decide)),(zu 30 1 [28,22,14] (by decide)),(zl 55 1 [54,53,51,63,23] (by decide)),(R (R (m.outerC [21,41,50] (by decide)) u106 106) u115 115)⟩,⟨(R (R (R (zl 20 1 [21,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),bk101.1.2.2.2.2,(zl 62 1 [60,58,54,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(zl 25 1 [24,29,17,9,57] (by decide)),(zu 45 0 [47,41,37] (by decide)),(zb 17 5 (by decide))⟩,⟨(zl 11 0 [10,9,15,3,27] (by decide)),(zu 29 0 [28,31,13] (by decide)),(R u114 (zu 51 1 [49,35,19] (by decide)) 114),(zb 48 3 (by decide))⟩,⟨(zu 15 1 [13,31,47] (by decide)),(zu 31 1 [29,27,63] (by decide)),(R u114 (zu 57 1 [61,49,25] (by decide)) 114),(R (R (m.outerC [41,50,62] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,6,54] (by decide)),(zl 38 1 [39,34,46,54,6] (by decide)),(zu 63 0 [59,55,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.2.1 66),(R u66 bk65.1.2.2.2.1 66)⟩,(zu 23 0 [21,31,55] (by decide)),(zu 39 1 [38,35,7] (by decide)),(zu 63 1 [59,55,31] (by decide))⟩,⟨⟨Z334,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z334,Z334⟩,(zu 27 0 [26,31,59] (by decide)),(zu 46 0 [47,62,14] (by decide)),(zb 26 4 (by decide))⟩,⟨(zu 13 1 [15,9,29] (by decide)),(zu 29 1 [31,21,61] (by decide)),(R u114 (zu 53 1 [49,37,21] (by decide)) 114),(m.conC 2 (by decide))⟩,⟨(R u3 (zu 18 0 [19,22,2] (by decide)) 3),(R (R (R (zl 34 1 [35,32,38,50,2] (by decide)) u67 67) u97 97) u115 115),(R (zl 59 1 [57,63,51,43,27] (by decide)) u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z113 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z113 3),(R u3 Z113 3)⟩,(zu 23 1 [21,19,31] (by decide)),(R (R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u43 43) u45 45),(zb 2 4 (by decide))⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z399,Z399⟩,(zu 27 1 [26,31,19] (by decide)),(zl 47 0 [46,45,39,63,15] (by decide)),(zb 35 4 (by decide))⟩,⟨(zu 15 0 [14,13,47] (by decide)),(zu 30 0 [26,14,62] (by decide)),(R (R (zl 54 1 [55,52,50,62,38] (by decide)) u115 115) u117 117),(zb 61 4 (by decide))⟩,⟨(R (zl 19 0 [18,17,23,3,51] (by decide)) u52 52),bk37.1.1.1.2,(zl 61 1 [60,57,53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z183 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z183 66),(R u66 Z183 66)⟩,(zu 24 1 [25,26,28] (by decide)),(R u44 (zu 43 0 [41,47,11] (by decide)) 44),(zb 11 0 (by decide))⟩,⟨⟨(R (R Z508 u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,(zl 27 1 [26,25,31,19,59] (by decide)),(R u114 bk113.1.2.2.2.2 114),(zb 46 1 (by decide))⟩,⟨(zu 15 1 [14,13,31] (by decide)),(zu 30 1 [22,14,62] (by decide)),(zl 55 1 [53,51,63,39,23] (by decide)),(R (m.outerC [26,38,50] (by decide)) u115 115)⟩,⟨(zl 21 0 [23,17,29,5,53] (by decide)),bk37.2.2.2.2.1,(zu 63 0 [62,61,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z287,Z287⟩,(zl 26 0 [27,24,30,18,10] (by decide)),(zu 45 0 [47,37,13] (by decide)),(zb 19 3 (by decide))⟩,⟨(R (zl 11 1 [10,9,15,3,43] (by decide)) u108 108),(zu 29 0 [31,25,61] (by decide)),(R (zl 51 1 [50,55,59,35,19] (by decide)) u115 115),(zb 50 2 (by decide))⟩,⟨(zu 15 1 [7,31,47] (by decide)),(zu 31 1 [23,15,63] (by decide)),(zu 58 0 [59,50,26] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zl 22 1 [23,20,30,6,54] (by decide)),(zu 39 0 [38,35,7] (by decide)),(zu 63 1 [62,61,59] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.1.1.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.1.2 66),(R u66 bk65.1.1.1.2 66)⟩,(zu 23 0 [19,7,55] (by decide)),(zu 39 1 [37,35,47] (by decide)),(zl 63 1 [62,61,55,47,31] (by decide))⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(zu 27 0 [25,31,11] (by decide)),(R u107 (zu 46 1 [47,42,38] (by decide)) 107),(zb 31 1 (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.sepC 30 (by decide)),(zu 54 0 [55,50,38] (by decide)),(zb 59 2 (by decide))⟩,⟨(R u3 (zu 18 0 [19,2,50] (by decide)) 3),(R (zl 35 1 [34,33,39,43,3] (by decide)) u108 108),(R (R (R (zl 60 1 [61,56,52,44,28] (by decide)) u109 109) u117 117) u121 121),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z148 3),(R u3 Z148 3)⟩,(zu 23 1 [21,31,55] (by decide)),(R u44 bk41.1.2.1.2.1 44),(zb 5 4 (by decide))⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z403,Z403⟩,(zu 27 1 [26,19,59] (by decide)),(R (zl 47 1 [46,45,43,39,15] (by decide)) u108 108),(zb 37 1 (by decide))⟩,⟨(zu 15 0 [14,7,47] (by decide)),(zu 30 1 [31,28,14] (by decide)),(R (zl 55 0 [54,53,51,63,39] (by decide)) u52 52),(R (R (m.outerC [7,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zu 19 1 [23,27,51] (by decide)),bk37.2.1.1.1,(zl 62 0 [63,60,58,54,46] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z192 u67 67),(R Z192 u67 67)⟩,(m.sepC 25 (by decide)),(R u44 (zu 43 0 [47,35,59] (by decide)) 44),(zb 11 4 (by decide))⟩,⟨⟨(R u3 Z529 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [61,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z529 3),(R u3 Z529 3)⟩,(zu 28 1 [29,30,20] (by decide)),bk49.2.2.1.2.1,(zb 47 0 (by decide))⟩,⟨(zu 15 1 [14,11,47] (by decide)),(zl 31 0 [30,29,27,23,63] (by decide)),(R u49 bk41.2.2.2.1.1 49),(R (R (m.outerC [35,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [23,17,29,5,53] (by decide)),bk37.2.2.1.2.1,(zu 63 0 [62,55,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z293,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z293,Z293⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(zu 45 0 [37,61,13] (by decide)),(zb 21 2 (by decide))⟩,⟨(R (zl 11 1 [9,15,3,27,43] (by decide)) u108 108),(zu 29 0 [25,21,13] (by decide)),(zu 53 0 [55,37,21] (by decide)),(zb 53 0 (by decide))⟩,⟨(m.sepC 17 (by decide)),(zl 31 1 [30,27,23,15,63] (by decide)),(R u107 (zu 58 1 [59,42,26] (by decide)) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,21,19] (by decide)),(zu 39 0 [37,35,47] (by decide)),(zu 63 1 [62,59,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,28] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.2 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 bk1.2.2.2.1.2 3),(R u3 bk1.2.2.2.1.2 3)⟩,(zu 23 1 [22,21,7] (by decide)),(zu 39 1 [37,47,7] (by decide)),(m.conC 8 (by decide))⟩,⟨⟨Z374,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z374,Z374⟩,(zu 27 0 [25,11,59] (by decide)),(zu 46 1 [47,62,14] (by decide)),(zb 31 5 (by decide))⟩,⟨(zl 14 1 [15,12,10,30,46] (by decide)),(zu 30 0 [31,26,22] (by decide)),(zu 54 0 [50,62,38] (by decide)),(zb 59 5 (by decide))⟩,⟨(R u3 (zu 18 0 [26,2,50] (by decide)) 3),(R (zl 35 1 [33,39,43,51,3] (by decide)) u108 108),(zl 61 0 [60,63,57,53,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z158,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z158,Z158⟩,(zu 23 1 [19,7,55] (by decide)),(R u107 bk105.2.2.1.1 107),(zb 7 2 (by decide))⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z471,Z471⟩,(zu 27 1 [25,19,11] (by decide)),bk49.1.1.2.1,(zb 38 3 (by decide))⟩,⟨(zu 15 0 [13,7,31] (by decide)),(zu 30 1 [31,26,62] (by decide)),(R (zl 55 0 [54,51,63,39,23] (by decide)) u52 52),(R (R (m.outerC [13,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 19 1 [18,17,27,3,51] (by decide)),bk101.1.2.1.2,(zl 62 1 [63,60,58,54,46] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z263,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z263,Z263⟩,(zl 25 0 [24,27,29,9,57] (by decide)),(R u44 (R (zl 43 0 [42,41,47,35,59] (by decide)) u43 43) 44),(zb 13 5 (by decide))⟩,⟨(R u107 (zu 10 1 [14,26,42] (by decide)) 107),(zu 28 1 [24,20,60] (by decide)),(R u114 (zu 51 1 [49,55,35] (by decide)) 114),(zb 47 4 (by decide))⟩,⟨(zu 15 1 [13,11,7] (by decide)),(zl 31 0 [29,27,23,15,63] (by decide)),(zu 57 0 [59,41,25] (by decide)),(R (R (m.outerC [41,47,50] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,18,6] (by decide)),bk101.2.2.2.2.1,(zu 63 0 [61,59,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z306 3),(R u3 Z306 3)⟩,(zl 26 1 [24,30,18,10,58] (by decide)),(zu 45 1 [37,61,13] (by decide)),(zb 22 4 (by decide))⟩,⟨(R (R (R (zl 12 1 [13,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 29 1 [28,31,25] (by decide)),(R (R (zl 53 0 [52,49,61,37,21] (by decide)) u50 50) u53 53),(zb 55 0 (by decide))⟩,⟨(zu 17 1 [19,21,25] (by decide)),(R u66 (zu 33 1 [35,37,1] (by decide)) 66),(R (zl 59 0 [58,57,63,51,27] (by decide)) u52 52),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,19,55] (by decide)),(zu 39 0 [37,47,7] (by decide)),(zu 63 1 [62,47,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.2.1.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.1.1 66),(R u66 bk65.1.2.1.1 66)⟩,(zu 23 0 [21,19,7] (by decide)),(zu 39 0 [47,55,7] (by decide)),(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨(R u3 Z318 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 Z318 3),(R u3 Z318 3)⟩,(zu 27 0 [26,25,59] (by decide)),(m.sepC 46 (by decide)),(zb 26 1 (by decide))⟩,⟨(zl 13 0 [12,15,5,29,45] (by decide)),(zu 29 1 [31,25,13] (by decide)),(zu 53 1 [55,37,21] (by decide)),(zb 55 4 (by decide))⟩,⟨(R u114 (R u66 (zu 17 1 [21,1,49] (by decide)) 66) 114),(R u3 (zu 34 0 [35,50,2] (by decide)) 3),(R (zl 59 1 [58,57,63,43,27] (by decide)) u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.1 3),(R u3 bk1.2.1.2.1 3)⟩,(zu 23 1 [22,31,7] (by decide)),(zl 39 1 [38,35,47,55,7] (by decide)),(m.conC 6 (by decide))⟩,⟨⟨Z379,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z379,Z379⟩,(zu 27 1 [26,25,31] (by decide)),(R (zl 46 1 [47,44,38,62,14] (by decide)) u109 109),(zb 35 1 (by decide))⟩,⟨(zu 15 0 [14,13,11] (by decide)),(zu 30 0 [31,14,62] (by decide)),(zu 54 1 [55,62,22] (by decide)),(m.conC 7 (by decide))⟩,⟨(m.sepC 19 (by decide)),bk37.1.2.1.1,(zu 61 1 [63,53,45] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u66 Z180 66),(R u66 Z180 66)⟩,(m.sepC 24 (by decide)),(R (R u107 (zl 42 1 [43,46,34,58,10] (by decide)) 107) u108 108),(zb 10 0 (by decide))⟩,⟨⟨(R u66 Z496 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z496 66),(R u66 Z496 66)⟩,(zu 27 1 [31,11,59] (by decide)),(R u114 bk113.1.1.2.1 114),(zb 40 4 (by decide))⟩,⟨(zu 15 0 [11,31,47] (by decide)),(zu 30 1 [26,22,14] (by decide)),(zl 55 1 [54,53,51,39,23] (by decide)),(R (R (m.outerC [22,41,50] (by decide)) u106 106) u115 115)⟩,⟨(R (R (R (zl 20 1 [22,16,28,4,52] (by decide)) u69 69) u81 81) u117 117),(zl 37 1 [39,33,45,53,5] (by decide)),(m.sepC 63 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z284 66),(R u66 Z284 66)⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(zu 45 0 [47,41,61] (by decide)),(zb 19 0 (by decide))⟩,⟨(zu 11 1 [10,9,27] (by decide)),(zu 29 0 [28,31,61] (by decide)),(zu 51 1 [55,59,35] (by decide)),(zb 48 4 (by decide))⟩,⟨(zu 15 1 [11,7,31] (by decide)),(zu 31 1 [29,15,63] (by decide)),(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u106 106) u121 121),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,11] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [20,18,54] (by decide)),(m.sepC 39 (by decide)),(zu 63 0 [59,55,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.1.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.1.2 66),(R u66 bk65.1.2.1.2 66)⟩,(zu 23 0 [21,7,55] (by decide)),(zu 39 1 [38,47,55] (by decide)),(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z335,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z335,Z335⟩,(zu 27 0 [26,19,11] (by decide)),(zu 46 0 [38,62,14] (by decide)),(zb 28 1 (by decide))⟩,⟨(zu 13 1 [15,5,29] (by decide)),(zu 29 1 [25,21,13] (by decide)),(zu 53 1 [61,37,21] (by decide)),(zb 58 4 (by decide))⟩,⟨(zu 18 0 [19,22,50] (by decide)),(m.sepC 35 (by decide)),(m.sepC 60 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,13] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z141,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z141,Z141⟩,(zu 23 1 [21,19,7] (by decide)),(R u44 bk41.1.1.2.2.2 44),(zb 2 5 (by decide))⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z400,Z400⟩,(zu 27 1 [26,31,11] (by decide)),(zu 47 1 [46,63,15] (by decide)),(zb 35 5 (by decide))⟩,⟨(zu 15 0 [14,11,7] (by decide)),(zu 30 0 [22,14,62] (by decide)),(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u115 115) u117 117),(zb 61 5 (by decide))⟩,⟨(R (zl 19 0 [18,17,27,3,51] (by decide)) u52 52),bk37.1.1.2.1,(zl 61 1 [63,57,53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,(R (R (R (zl 24 1 [25,26,16,8,56] (by decide)) u73 73) u81 81) u121 121),(R u44 (zu 43 0 [41,35,59] (by decide)) 44),(zb 11 1 (by decide))⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z512,Z512⟩,(zu 28 0 [30,12,60] (by decide)),(R u114 (zl 49 1 [51,53,57,33,17] (by decide)) 114),(zb 46 2 (by decide))⟩,⟨(zu 15 1 [14,13,47] (by decide)),(m.sepC 31 (by decide)),(R u49 bk41.2.2.2.1.2 49),(R (R (m.outerC [26,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [20,23,17,29,5] (by decide)),bk37.2.2.2.2.2,(zu 63 0 [62,61,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z290 66),(R u66 Z290 66)⟩,(zl 26 0 [27,24,30,18,58] (by decide)),(zu 45 0 [41,37,61] (by decide)),(zb 19 4 (by decide))⟩,⟨(R (zl 11 1 [10,9,15,27,43] (by decide)) u108 108),(zu 29 0 [31,21,13] (by decide)),(m.sepC 53 (by decide)),(zb 50 3 (by decide))⟩,⟨(zl 15 1 [14,13,11,7,31] (by decide)),(zl 31 1 [30,29,27,23,15] (by decide)),(zu 58 0 [62,50,26] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zl 22 1 [23,18,30,6,54] (by decide)),(zu 39 0 [38,47,55] (by decide)),(zu 63 1 [62,61,55] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z87 66),(R u66 Z87 66)⟩,(zu 23 0 [31,7,55] (by decide)),(zu 39 1 [37,35,55] (by decide)),(zl 63 1 [62,59,55,47,31] (by decide))⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(zu 27 0 [25,31,59] (by decide)),(R u107 (zu 46 1 [47,42,62] (by decide)) 107),(zb 31 2 (by decide))⟩,⟨(zu 14 0 [12,30,46] (by decide)),(zu 30 0 [31,28,26] (by decide)),(zu 54 0 [55,50,22] (by decide)),(m.conC 8 (by decide))⟩,⟨(R u3 (zu 18 0 [22,26,2] (by decide)) 3),(zl 35 1 [34,33,39,51,3] (by decide)),(m.sepC 61 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z149 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u3 Z149 3),(R u3 Z149 3)⟩,(zu 23 1 [21,7,55] (by decide)),bk41.1.1.2.1,(zb 5 5 (by decide))⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z404,Z404⟩,(zu 27 1 [26,11,59] (by decide)),(R (zl 47 1 [46,45,43,63,15] (by decide)) u108 108),(zb 37 5 (by decide))⟩,⟨(zu 15 0 [14,31,47] (by decide)),(zu 30 1 [31,28,62] (by decide)),(R (zl 55 0 [54,53,51,63,23] (by decide)) u52 52),(R (m.outerC [11,19,50] (by decide)) u115 115)⟩,⟨(zl 19 1 [18,17,23,27,3] (by decide)),(zl 37 0 [39,33,45,53,5] (by decide)),(zl 62 0 [63,60,58,54,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z247,Z247⟩,(zu 25 0 [27,29,17] (by decide)),(R u44 (zu 43 0 [47,35,11] (by decide)) 44),(zb 13 1 (by decide))⟩,⟨(R (R (zl 10 0 [11,8,14,26,42] (by decide)) u9 9) u43 43),(zu 28 1 [29,24,12] (by decide)),bk49.2.1.1.2.2,(zb 47 1 (by decide))⟩,⟨(zu 15 1 [14,7,31] (by decide)),(zl 31 0 [30,29,27,15,63] (by decide)),(m.sepC 57 (by decide)),(R (R (m.outerC [37,41,50] (by decide)) u106 106) u115 115)⟩,⟨(m.sepC 22 (by decide)),(zl 38 0 [39,34,46,54,6] (by decide)),(zu 63 0 [62,55,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z297 u69 69),(R Z297 u69 69)⟩,(zl 26 1 [27,24,30,10,58] (by decide)),(zu 45 1 [47,37,61] (by decide)),(zb 22 0 (by decide))⟩,⟨(m.sepC 12 (by decide)),(zu 29 0 [25,21,61] (by decide)),(zu 53 0 [61,37,21] (by decide)),(zb 53 4 (by decide))⟩,⟨(zu 17 0 [19,21,25] (by decide)),(m.sepC 33 (by decide)),(R u107 (zu 58 1 [62,42,26] (by decide)) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,28] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,21,31] (by decide)),(zu 39 0 [37,35,55] (by decide)),(zu 63 1 [62,59,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.2.1 3),(R u3 bk1.2.2.2.2.1 3)⟩,(zu 23 1 [22,21,55] (by decide)),(zu 39 1 [37,55,7] (by decide)),(m.conC 9 (by decide))⟩,⟨⟨Z375,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z375,Z375⟩,(zu 27 0 [31,19,11] (by decide)),(R u107 (zu 46 1 [42,38,62] (by decide)) 107),(m.conC 11 (by decide))⟩,⟨(zl 14 1 [15,12,6,30,46] (by decide)),(zu 30 0 [31,26,14] (by decide)),(zu 54 0 [50,62,22] (by decide)),(m.conC 0 (by decide))⟩,⟨(zu 18 1 [19,22,26] (by decide)),(R (R (R u37 (R (R (zl 36 0 [37,38,32,44,52,4] (by decide)) u5 5) u33 33) 37) u45 45) u53 53),(zl 61 0 [60,63,57,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z160,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z160,Z160⟩,(zu 23 1 [31,7,55] (by decide)),(R u107 bk105.2.1.2.2.1 107),(zb 7 3 (by decide))⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,(zu 27 1 [25,19,59] (by decide)),(R (R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u50 50) u53 53),(zb 38 4 (by decide))⟩,⟨(zu 15 0 [13,7,47] (by decide)),(zu 30 1 [31,22,14] (by decide)),(R (zl 55 0 [53,51,63,39,23] (by decide)) u52 52),(R (R (m.outerC [14,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 19 1 [18,23,27,3,51] (by decide)),bk101.1.2.2.1,(zl 62 1 [63,60,58,54,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z267,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z267,Z267⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(R u44 (R (zl 43 0 [42,41,47,59,11] (by decide)) u43 43) 44),(zb 14 0 (by decide))⟩,⟨(m.sepC 11 (by decide)),(zu 28 1 [24,12,60] (by decide)),(R u114 (zu 51 1 [49,55,19] (by decide)) 114),(m.conC 10 (by decide))⟩,⟨(zu 15 1 [13,11,31] (by decide)),(zu 31 1 [30,27,23] (by decide)),(zu 57 0 [61,41,25] (by decide)),(R (R (m.outerC [41,50,55] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,18,54] (by decide)),bk101.2.2.2.2.2,(zu 63 0 [61,55,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z307 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z307 3),(R u3 Z307 3)⟩,(m.sepC 27 (by decide)),(R (R (zl 45 1 [44,47,41,37,61] (by decide)) u106 106) u109 109),(zb 24 0 (by decide))⟩,⟨(R (R (R (zl 12 1 [14,8,4,28,44] (by decide)) u69 69) u73 73) u109 109),(zu 29 1 [28,31,21] (by decide)),(R u114 (zu 53 1 [55,49,61] (by decide)) 114),(zb 55 1 (by decide))⟩,⟨(R u66 (zu 17 1 [19,21,1] (by decide)) 66),(R u114 (R u66 (zu 33 1 [35,49,1] (by decide)) 66) 114),(zu 59 1 [58,63,27] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,31,7] (by decide)),(zu 39 0 [37,55,7] (by decide)),(zu 63 1 [61,59,55] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.1 66),(R u66 bk65.1.1.2.1 66)⟩,(zu 23 0 [21,19,55] (by decide)),(zu 39 1 [38,35,47] (by decide)),(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨(R u3 Z319 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z319 3),(R u3 Z319 3)⟩,(zu 27 0 [26,31,19] (by decide)),(zu 46 0 [47,38,62] (by decide)),(zb 26 2 (by decide))⟩,⟨(zl 13 0 [15,9,5,29,45] (by decide)),(zu 29 1 [31,25,61] (by decide)),(R u114 (zu 53 1 [49,61,37] (by decide)) 114),(zb 55 5 (by decide))⟩,⟨(R u114 (R u66 (zu 17 1 [25,1,49] (by decide)) 66) 114),(R u3 (zu 34 0 [38,50,2] (by decide)) 3),(R (zl 59 1 [58,57,51,43,27] (by decide)) u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.2.1 3),(R u3 bk1.2.1.2.2.1 3)⟩,(zu 23 1 [22,31,55] (by decide)),(zl 39 1 [37,35,47,55,7] (by decide)),(zb 2 2 (by decide))⟩,⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,(zu 27 1 [26,25,11] (by decide)),(m.sepC 47 (by decide)),(zb 35 2 (by decide))⟩,⟨(zu 15 0 [14,13,7] (by decide)),(zu 30 0 [28,26,14] (by decide)),(zu 54 1 [55,38,22] (by decide)),(zb 61 2 (by decide))⟩,⟨(zl 19 0 [18,17,23,27,3] (by decide)),bk37.1.2.1.2,(zu 61 1 [63,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z181 66),(R u66 Z181 66)⟩,(zu 24 0 [25,26,28] (by decide)),(R u44 (zu 43 0 [41,47,35] (by decide)) 44),(zb 10 1 (by decide))⟩,⟨⟨(R u66 Z499 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z499 66),(R u66 Z499 66)⟩,(zu 27 1 [19,11,59] (by decide)),(R u114 bk113.1.2.2.2.1 114),(zb 40 5 (by decide))⟩,⟨(zu 15 0 [7,31,47] (by decide)),(zu 30 1 [26,22,62] (by decide)),(zl 55 1 [54,53,63,39,23] (by decide)),(R (m.outerC [25,38,41] (by decide)) u106 106)⟩,⟨(m.sepC 21 (by decide)),(m.sepC 38 (by decide)),(zu 63 0 [62,61,59] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z285 66),(R u66 Z285 66)⟩,(m.sepC 26 (by decide)),(zu 45 0 [47,41,13] (by decide)),(zb 19 1 (by decide))⟩,⟨(zu 11 1 [10,15,27] (by decide)),(zu 29 0 [31,25,21] (by decide)),(zu 51 1 [55,59,19] (by decide)),(zb 48 5 (by decide))⟩,⟨(zu 15 1 [11,7,47] (by decide)),(zu 31 1 [27,23,15] (by decide)),(m.sepC 58 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,13] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [18,30,6] (by decide)),(zu 39 0 [38,35,47] (by decide)),(zu 63 0 [59,47,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.1.2.2.2.2 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.2.2.2.2 66),(R u66 bk65.1.2.2.2.2 66)⟩,(zu 23 0 [19,31,7] (by decide)),(zu 39 1 [38,47,7] (by decide)),(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z336,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z336,Z336⟩,(zu 27 0 [26,19,59] (by decide)),(R (R (zl 46 0 [47,44,42,62,14] (by decide)) u43 43) u45 45),(m.conC 5 (by decide))⟩,⟨(zl 13 1 [12,9,5,29,45] (by decide)),(zu 29 1 [21,13,61] (by decide)),(m.sepC 54 (by decide)),(zb 59 0 (by decide))⟩,⟨(R u3 (zu 18 0 [19,26,2] (by decide)) 3),(R (zl 35 0 [34,33,39,51,3] (by decide)) u52 52),(R (R (zl 60 0 [62,56,52,44,28] (by decide)) u45 45) u53 53),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,14] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z146 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z146 3),(R u3 Z146 3)⟩,(zu 23 1 [21,19,55] (by decide)),(R u44 bk41.1.1.2.2.1 44),(zb 3 4 (by decide))⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z401,Z401⟩,(zu 27 1 [26,31,59] (by decide)),(zu 47 1 [45,63,15] (by decide)),(zb 36 1 (by decide))⟩,⟨(zu 15 0 [14,11,31] (by decide)),(zu 30 1 [31,28,26] (by decide)),(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u115 115) u117 117),(zb 62 0 (by decide))⟩,⟨(R (zl 19 0 [18,23,27,3,51] (by decide)) u52 52),bk37.1.1.2.2.1,(m.sepC 62 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z185,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z185,Z185⟩,(R (R (R (zl 24 1 [25,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(R u44 (zu 43 0 [41,35,11] (by decide)) 44),(zb 11 2 (by decide))⟩,⟨⟨(R u3 Z517 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z517 3),(R u3 Z517 3)⟩,(zu 28 0 [24,12,60] (by decide)),bk49.2.1.2.2.2,(zb 46 4 (by decide))⟩,⟨(zu 15 1 [14,11,7] (by decide)),(zu 31 0 [27,15,63] (by decide)),(R u49 bk41.2.2.2.2.1 49),(R (R (m.outerC [28,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [20,23,17,5,53] (by decide)),bk37.2.1.2.2.2,(zu 63 0 [62,59,55] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z291 66),(R u66 Z291 66)⟩,(zl 26 0 [27,24,30,10,58] (by decide)),(zu 45 0 [41,37,13] (by decide)),(zb 19 5 (by decide))⟩,⟨(R (zl 11 1 [10,9,3,27,43] (by decide)) u108 108),(zu 29 0 [31,21,61] (by decide)),(zu 53 0 [55,61,37] (by decide)),(zb 50 4 (by decide))⟩,⟨(zl 15 1 [14,13,7,31,47] (by decide)),(zl 31 1 [30,29,27,23,63] (by decide)),(R (zl 58 0 [59,56,62,42,26] (by decide)) u43 43),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,22] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zl 22 1 [20,18,30,6,54] (by decide)),(zu 39 0 [38,47,7] (by decide)),(zu 63 1 [62,61,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.2.2 3),(R u3 bk1.2.2.2.2.2 3)⟩,(zu 23 1 [22,21,19] (by decide)),(zu 39 1 [37,35,7] (by decide)),(zl 63 1 [61,59,55,47,31] (by decide))⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(zu 27 0 [25,19,11] (by decide)),(R u107 (zu 46 1 [47,42,14] (by decide)) 107),(zb 31 3 (by decide))⟩,⟨(zl 14 0 [15,10,6,30,46] (by decide)),(zu 30 0 [31,28,14] (by decide)),(zu 54 0 [55,62,38] (by decide)),(zb 59 3 (by decide))⟩,⟨(zu 18 0 [22,26,50] (by decide)),(R (zl 35 1 [34,33,43,51,3] (by decide)) u108 108),(zu 61 0 [53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z150 3),(R u3 Z150 3)⟩,(zu 23 1 [19,31,7] (by decide)),bk41.1.2.2.2.1,(zb 7 0 (by decide))⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z405,Z405⟩,(zu 27 1 [25,31,11] (by decide)),(R (zl 47 1 [46,43,39,63,15] (by decide)) u108 108),(zb 38 0 (by decide))⟩,⟨(zu 15 0 [13,11,7] (by decide)),(zu 30 1 [31,26,22] (by decide)),(R (zl 55 0 [54,53,51,39,23] (by decide)) u52 52),(R (m.outerC [11,38,50] (by decide)) u115 115)⟩,⟨(zl 19 1 [18,17,23,27,51] (by decide)),bk101.1.1.2.2.2,(zl 62 0 [63,60,58,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,(zu 25 0 [27,17,57] (by decide)),(R u44 (zu 43 0 [47,59,11] (by decide)) 44),(zb 13 3 (by decide))⟩,⟨(R u107 (zu 10 1 [11,14,42] (by decide)) 107),(zu 28 1 [29,24,60] (by decide)),(R (zl 50 0 [51,54,58,34,18] (by decide)) u52 52),(zb 47 2 (by decide))⟩,⟨(zu 15 1 [14,7,47] (by decide)),(zl 31 0 [30,29,23,15,63] (by decide)),(zu 57 0 [59,61,41] (by decide)),(R (R (m.outerC [38,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 22 0 [23,18,30,6,54] (by decide)),bk101.2.2.1.2.2,(zu 63 0 [62,47,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z300,Z300⟩,(zl 26 1 [27,24,18,10,58] (by decide)),(zu 45 1 [47,37,13] (by decide)),(zb 22 2 (by decide))⟩,⟨(zu 12 0 [13,14,28] (by decide)),(zu 29 0 [25,13,61] (by decide)),(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u50 50) u53 53),(zb 53 5 (by decide))⟩,⟨(R (R (R (zl 17 0 [16,19,21,1,49] (by decide)) u2 2) u17 17) u50 50),(zu 33 0 [35,37,41] (by decide)),(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u115 115) u121 121),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,19,31] (by decide)),(zu 39 0 [37,35,7] (by decide)),(zu 63 1 [62,55,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.1.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.1.1 3),(R u3 bk1.2.2.1.1 3)⟩,(zu 23 1 [22,19,31] (by decide)),(zu 39 1 [35,47,55] (by decide)),(m.conC 10 (by decide))⟩,⟨⟨Z376,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z376,Z376⟩,(zu 27 0 [31,19,59] (by decide)),(R u107 (zu 46 1 [42,38,14] (by decide)) 107),(zb 33 3 (by decide))⟩,⟨(zl 14 1 [15,10,6,30,46] (by decide)),(zu 30 0 [31,26,62] (by decide)),(zu 54 0 [50,38,22] (by decide)),(zb 60 1 (by decide))⟩,⟨(R (R (R (zl 18 1 [19,16,22,2,50] (by decide)) u67 67) u81 81) u115 115),bk101.1.1.1.1,(zl 61 0 [60,63,53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z167 u2 2),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z167 u2 2),(R Z167 u2 2)⟩,(zl 23 1 [22,21,19,31,7] (by decide)),(R u107 bk105.2.1.2.1 107),(zb 7 4 (by decide))⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,(zu 27 1 [25,11,59] (by decide)),(R u114 bk113.1.1.2.2.2 114),(zb 40 0 (by decide))⟩,⟨(zu 15 0 [13,31,47] (by decide)),(zu 30 1 [31,22,62] (by decide)),(zu 55 1 [63,39,23] (by decide)),(R (m.outerC [19,38,50] (by decide)) u115 115)⟩,⟨(zl 19 1 [17,23,27,3,51] (by decide)),bk101.1.1.1.2,(zl 62 1 [63,60,58,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(zl 25 1 [24,27,29,17,57] (by decide)),(R u44 (R (zl 43 0 [42,41,35,59,11] (by decide)) u43 43) 44),(zb 17 1 (by decide))⟩,⟨(zu 11 0 [10,15,27] (by decide)),(m.sepC 29 (by decide)),(R u114 (zu 51 1 [49,59,35] (by decide)) 114),(zb 47 5 (by decide))⟩,⟨(zu 15 1 [13,11,47] (by decide)),(zu 31 1 [30,23,15] (by decide)),(R u114 (zu 57 1 [59,61,49] (by decide)) 114),(R (R (m.outerC [41,50,59] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,30,6] (by decide)),bk101.2.1.2.2.1,(zu 63 0 [61,55,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,(zu 27 0 [26,25,31] (by decide)),(R (R (zl 45 1 [44,47,41,37,13] (by decide)) u106 106) u109 109),(zb 25 1 (by decide))⟩,⟨(m.sepC 13 (by decide)),(zu 29 1 [28,25,21] (by decide)),(R u114 (zu 53 1 [55,49,37] (by decide)) 114),(zb 55 2 (by decide))⟩,⟨(R u114 (zu 17 1 [19,21,49] (by decide)) 114),(R u114 (R u66 (zu 33 1 [37,49,1] (by decide)) 66) 114),(zu 59 1 [63,51,27] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,31,55] (by decide)),(zu 39 0 [35,47,55] (by decide)),(zu 63 1 [61,59,47] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 bk65.1.1.2.2.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.1.1.2.2.1 66),(R u66 bk65.1.1.2.2.1 66)⟩,(zu 23 0 [21,31,7] (by decide)),(zu 39 1 [38,35,55] (by decide)),(zu 63 1 [59,55,47] (by decide))⟩,⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z320,Z320⟩,(zu 27 0 [26,31,11] (by decide)),(zu 46 0 [47,38,14] (by decide)),(zb 26 3 (by decide))⟩,⟨(zu 13 1 [12,29,45] (by decide)),(zu 29 1 [31,21,13] (by decide)),(R u114 (zu 53 1 [49,61,21] (by decide)) 114),(zb 58 1 (by decide))⟩,⟨(m.sepC 18 (by decide)),(R u107 (zu 34 1 [35,38,42] (by decide)) 107),(R (zl 59 1 [58,63,51,43,27] (by decide)) u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 bk1.2.1.2.2.2 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.1.2.2.2 3),(R u3 bk1.2.1.2.2.2 3)⟩,(zu 23 1 [22,7,55] (by decide)),bk41.1.1.1.2.1,(zb 2 3 (by decide))⟩,⟨⟨Z396,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z396,Z396⟩,(zu 27 1 [26,25,59] (by decide)),(zu 47 0 [46,63,15] (by decide)),(zb 35 3 (by decide))⟩,⟨(zu 15 0 [14,13,31] (by decide)),(zu 30 0 [28,26,62] (by decide)),(zu 54 1 [62,38,22] (by decide)),(zb 61 3 (by decide))⟩,⟨(R (zl 19 0 [18,17,23,27,51] (by decide)) u52 52),bk37.1.2.2.1,(zl 61 1 [60,63,57,53,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u66 Z182 66),(R u66 Z182 66)⟩,(R (R (zl 24 0 [26,28,16,8,56] (by decide)) u9 9) u17 17),(R u44 (zu 43 0 [41,47,59] (by decide)) 44),(zb 10 5 (by decide))⟩,⟨⟨(R u66 Z502 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [55,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z502 66),(R u66 Z502 66)⟩,(zl 27 1 [26,25,31,19,11] (by decide)),(R u114 bk113.2.1.1.1 114),(zb 43 0 (by decide))⟩,⟨(zu 15 1 [14,13,11] (by decide)),(zu 30 1 [26,14,62] (by decide)),(zl 55 1 [54,51,63,39,23] (by decide)),(R (R (m.outerC [25,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zu 21 0 [17,29,53] (by decide)),bk37.2.2.1.2.2,(zu 63 0 [62,61,55] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [28,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z286 66),(R u66 Z286 66)⟩,(zu 26 0 [24,30,10] (by decide)),(zu 45 0 [47,37,61] (by decide)),(zb 19 2 (by decide))⟩,⟨(zu 11 1 [9,15,27] (by decide)),(zu 29 0 [31,25,13] (by decide)),(zu 51 1 [59,35,19] (by decide)),(zb 50 0 (by decide))⟩,⟨(zu 15 1 [11,31,47] (by decide)),(zu 31 1 [27,23,63] (by decide)),(zu 58 0 [59,62,50] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,14] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 22 1 [18,6,54] (by decide)),(zu 39 0 [38,35,55] (by decide)),(zu 63 0 [55,47,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u66 bk65.2.1.1.1 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 bk65.2.1.1.1 66),(R u66 bk65.2.1.1.1 66)⟩,(zu 23 0 [19,31,55] (by decide)),(zu 39 1 [38,55,7] (by decide)),(zl 63 1 [62,61,59,55,31] (by decide))⟩,⟨⟨Z346,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z346,Z346⟩,(zu 27 0 [25,31,19] (by decide)),(R (R (zl 46 0 [44,42,38,62,14] (by decide)) u43 43) u45 45),(zb 31 0 (by decide))⟩,⟨(zl 13 1 [15,9,5,29,45] (by decide)),(zl 29 1 [28,31,25,13,61] (by decide)),(zu 54 0 [55,50,62] (by decide)),(zb 59 1 (by decide))⟩,⟨(zu 18 0 [19,26,50] (by decide)),(R (zl 35 1 [34,33,39,43,51] (by decide)) u108 108),(zu 60 1 [61,62,28] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,19] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z147 3),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u3 Z147 3),(R u3 Z147 3)⟩,(zu 23 1 [21,31,7] (by decide)),(R u44 bk41.1.2.1.1 44),(zb 5 0 (by decide))⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [41,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z402,Z402⟩,(zu 27 1 [26,19,11] (by decide)),(R (zl 47 1 [46,45,43,39,63] (by decide)) u108 108),(zb 36 2 (by decide))⟩,⟨(zu 15 0 [14,7,31] (by decide)),(zu 30 1 [31,28,22] (by decide)),(m.sepC 55 (by decide)),(m.conC 6 (by decide))⟩,⟨(R (zl 19 0 [17,23,27,3,51] (by decide)) u52 52),bk37.1.2.2.2.2,(zu 62 0 [63,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,14] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,31] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z187,Z187⟩,(R (R (R (zl 24 1 [26,28,16,8,56] (by decide)) u73 73) u81 81) u121 121),(R u44 (zu 43 0 [41,59,11] (by decide)) 44),(zb 11 3 (by decide))⟩,⟨⟨(R u3 Z520 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [59,62] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z520 3),(R u3 Z520 3)⟩,(zl 28 0 [29,30,24,12,60] (by decide)),bk49.2.1.2.2.1,(m.conC 4 (by decide))⟩,⟨(zu 15 1 [14,11,31] (by decide)),(zl 31 0 [30,29,27,23,15] (by decide)),(R u49 bk41.2.2.2.2.2 49),(R (R (m.outerC [31,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 21 1 [20,17,29,5,53] (by decide)),bk37.2.2.1.1,(zu 63 0 [62,59,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,21] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z292 66),(R u66 Z292 66)⟩,(zl 26 0 [27,24,18,10,58] (by decide)),(zu 45 0 [41,61,13] (by decide)),(zb 21 1 (by decide))⟩,⟨(R (zl 11 1 [10,15,3,27,43] (by decide)) u108 108),(zu 29 0 [31,13,61] (by decide)),(zu 53 0 [55,61,21] (by decide)),(zb 50 5 (by decide))⟩,⟨(zl 15 1 [14,11,7,31,47] (by decide)),(zl 31 1 [30,29,27,15,63] (by decide)),(R u107 (zu 58 1 [59,62,42] (by decide)) 107),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,25] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(m.sepC 23 (by decide)),(zu 39 0 [38,55,7] (by decide)),(zu 63 1 [62,59,55] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.2.1.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.2.1.1 3),(R u3 bk1.2.2.2.1.1 3)⟩,(zu 23 1 [22,21,31] (by decide)),(zu 39 1 [37,47,55] (by decide)),(m.conC 7 (by decide))⟩,⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [37,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,(zu 27 0 [25,19,59] (by decide)),(zu 46 1 [47,38,62] (by decide)),(zb 31 4 (by decide))⟩,⟨(zl 14 1 [15,12,10,6,46] (by decide)),(zu 30 0 [31,28,62] (by decide)),(zu 54 0 [55,38,22] (by decide)),(zb 59 4 (by decide))⟩,⟨(R u3 (zu 18 0 [22,2,50] (by decide)) 3),(R (zl 35 1 [34,39,43,51,3] (by decide)) u108 108),(zl 61 0 [60,63,57,53,45] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [22,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z151 3),(R u3 Z151 3)⟩,(zu 23 1 [19,31,55] (by decide)),(R u107 bk105.2.1.2.2.2 107),(zb 7 1 (by decide))⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [47,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,(zu 27 1 [25,31,59] (by decide)),(R (zl 47 1 [45,43,39,63,15] (by decide)) u108 108),(zb 38 2 (by decide))⟩,⟨(zu 15 0 [13,11,31] (by decide)),(zu 30 1 [31,26,14] (by decide)),(zl 55 0 [54,53,63,39,23] (by decide)),(R (R (m.outerC [11,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zl 19 1 [18,17,23,3,51] (by decide)),bk101.1.2.1.1,(zl 62 0 [63,58,54,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,26] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z262,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z262,Z262⟩,(zl 25 0 [24,27,29,17,57] (by decide)),(R u44 (zu 43 0 [35,59,11] (by decide)) 44),(zb 13 4 (by decide))⟩,⟨(R u107 (zu 10 1 [11,26,42] (by decide)) 107),(zu 28 1 [29,20,12] (by decide)),(R u114 (zu 51 1 [49,55,59] (by decide)) 114),(zb 47 3 (by decide))⟩,⟨(zu 15 1 [14,31,47] (by decide)),(zl 31 0 [30,27,23,15,63] (by decide)),(zu 57 0 [59,61,25] (by decide)),(R (m.outerC [38,41,59] (by decide)) u106 106)⟩,⟨(zu 22 1 [23,18,30] (by decide)),bk101.2.2.2.1,(zu 63 0 [61,59,55] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [31,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z305 3),(R u3 Z305 3)⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(zu 45 1 [47,61,13] (by decide)),(zb 22 3 (by decide))⟩,⟨(zu 12 1 [13,14,28] (by decide)),(zu 29 0 [21,13,61] (by decide)),(R (R (zl 53 0 [52,55,49,37,21] (by decide)) u50 50) u53 53),(m.conC 3 (by decide))⟩,⟨(R (R (R (zl 17 0 [16,21,25,1,49] (by decide)) u2 2) u17 17) u50 50),(R (R (R (zl 33 0 [32,37,41,49,1] (by decide)) u2 2) u33 33) u50 50),(m.sepC 59 (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,35] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,19,7] (by decide)),(zu 39 0 [37,47,55] (by decide)),(zu 63 1 [62,55,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u3 bk1.2.2.1.2.1 3),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [21,61] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 bk1.2.2.1.2.1 3),(R u3 bk1.2.2.1.2.1 3)⟩,(zu 23 1 [22,19,7] (by decide)),(zu 39 1 [35,47,7] (by decide)),(m.conC 11 (by decide))⟩,⟨⟨Z377,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [38,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z377,Z377⟩,(zu 27 0 [31,11,59] (by decide)),(R u107 (zu 46 1 [42,62,14] (by decide)) 107),(zb 33 4 (by decide))⟩,⟨(zl 14 1 [12,10,6,30,46] (by decide)),(zu 30 0 [31,22,14] (by decide)),(zu 54 0 [62,38,22] (by decide)),(m.conC 1 (by decide))⟩,⟨(R (R (R (zl 18 1 [19,16,26,2,50] (by decide)) u67 67) u81 81) u115 115),(R (R (R u101 (R (R (zl 36 1 [37,38,32,44,52,4] (by decide)) u69 69) u97 97) 101) u109 109) u117 117),(zl 61 0 [63,57,53,45,29] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [11,38] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [25,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z178 66),(R u66 Z178 66)⟩,(zl 23 1 [22,21,19,31,55] (by decide)),(R u107 bk105.2.1.1.2 107),(zb 7 5 (by decide))⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [50,55] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z478,Z478⟩,(zu 27 1 [31,19,11] (by decide)),(R u114 bk113.1.2.1.1 114),(zb 40 2 (by decide))⟩,⟨(zu 15 0 [11,7,31] (by decide)),(zu 30 1 [31,14,62] (by decide)),(zl 55 1 [54,53,51,63,39] (by decide)),(R (R (m.outerC [19,41,50] (by decide)) u106 106) u115 115)⟩,⟨(zu 20 1 [21,22,28] (by decide)),bk101.1.2.2.2.1,(zl 62 1 [63,58,54,46,30] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [13,41] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [26,59] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(zl 25 1 [24,27,17,9,57] (by decide)),(m.sepC 45 (by decide)),(zb 17 4 (by decide))⟩,⟨(R u44 (zu 11 0 [10,27,43] (by decide)) 44),(zu 29 0 [28,31,25] (by decide)),(R u114 (zu 51 1 [49,59,19] (by decide)) 114),(zb 48 0 (by decide))⟩,⟨(zu 15 1 [13,7,47] (by decide)),(zu 31 1 [30,23,63] (by decide)),(R u114 (zu 57 1 [59,49,25] (by decide)) 114),(R (R (m.outerC [41,50,61] (by decide)) u106 106) u115 115)⟩,⟨(zu 22 1 [23,30,54] (by decide)),bk101.2.2.1.2.1,(zu 63 0 [61,47,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [14,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R (m.outerC [35,37] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,(zu 27 0 [26,25,19] (by decide)),(R (R (zl 45 1 [44,47,41,61,13] (by decide)) u106 106) u109 109),(zb 25 2 (by decide))⟩,⟨(zl 13 0 [12,15,9,5,45] (by decide)),(zu 29 1 [28,25,13] (by decide)),(R u114 (zu 53 1 [55,49,21] (by decide)) 114),(zb 55 3 (by decide))⟩,⟨(R u114 (zu 17 1 [19,25,49] (by decide)) 114),(m.sepC 34 (by decide)),(R (zl 59 1 [58,57,63,51,43] (by decide)) u108 108),(R (R (R (R (R (R (R (R (R (R (R (m.outerC [7,47] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩,⟨(zu 23 0 [22,7,55] (by decide)),(zu 39 0 [35,47,7] (by decide)),(zu 63 1 [61,59,31] (by decide)),(R (R (R (R (R (R (R (R (R (R (R (R (m.outerC [19,50] (by decide)) u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
