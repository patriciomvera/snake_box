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
private def s71092 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3162391) (lf 1155209) (lf 1155209)) (node (lf 100617059377319) (lf 774706004977090590) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 141302345474257)) (node (node (lf 5301739535) (lf 3375433) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715651750) (lf 1008905280228687924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9445602263833815416992) (lf 61029808201775)) (node (node (lf 31338296188937) (lf 3260783) (lf 31338296188937) (lf 31338296188937)) (node (lf 93091568025198314593337380) (lf 1144037459111067744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16040730831) (lf 13872528070710259515448)) (node (node (lf 35736342749201) (lf 1117005965339295822) (lf 35736342749201) (lf 35736342749201)) (lf 136902151184565) (lf 1108007568620961942) (lf 70927023611969))) (node (node (node (lf 581647) (lf 3440927) (lf 581647) (lf 581647)) (node (lf 8560118009301034123400) (lf 783718701789986856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96114251527134608588390430) (lf 2007277)) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 1144014369366884406) (lf 35737416605737) (lf 35737416605737)) (lf 1477224663142154308) (lf 13577380161132323242032)) (node (node (lf 7969822186296669536392) (lf 3277175) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93694038668630720082395158) (lf 44535388905489) (lf 2056315)) (node (node (lf 106113677910173) (lf 900799097962299408) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 53332555702301) (lf 141304358969569))) (node (node (node (lf 10268844169) (lf 3391789) (lf 10268844169) (lf 10268844169)) (node (lf 59927477723173) (lf 810742498577514540) (lf 59927477723173) (lf 59927477723173)) (lf 105015642808479) (lf 16712016041)) (node (node (lf 7674638247921714299016) (lf 3162463) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030849705) (lf 1144019866925023296) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 942131)) (node (node (lf 85837127663780156267462668) (lf 3506557) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 31339772813353) (lf 132505178595473) (lf 139105067049149)) (node (node (lf 123708011454617) (lf 819738702715994136) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 53332689936415) (lf 9482770506746634698944))) (node (node (node (lf 1206988891270283277) (lf 3277113) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 105015240155303) (lf 900815590636716078) (lf 105015240155303) (lf 105015240155303)) (lf 96718788228421268019740704) (lf 16175177901)) (node (node (lf 1237015) (lf 3260771) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 1008919573879849038) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738501) (lf 69826975162423)) (node (node (lf 86441664234464075638292494) (lf 92365822525480) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 66524816023593) (lf 7852499029) (lf 9445881521099734106334)) (node (node (lf 12148088997) (lf 783712104720220188) (lf 12148088997) (lf 12148088997)) (lf 139100906021045) (lf 1843297) (lf 3293453)))) (node (node (node (node (lf 1220749) (lf 3375385) (lf 1220749) (lf 1220749)) (node (lf 1384489) (lf 864777997524664350) (lf 1384489) (lf 1384489)) (lf 35738356211759) (lf 9445746397716005191888)) (node (node (lf 3154370575) (lf 3490121) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 1135006070466297908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 178126521466949) (lf 13503584176538181550126)) (node (node (lf 10330428896601853558792) (lf 3441009) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702322573461) (lf 139646433378406) (lf 134702322573461) (lf 134702322573461)) (lf 14966972559) (lf 141303956300021)) (node (node (lf 35736342732825) (lf 138546787434580) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 16711885001) (lf 70926889525345))) (node (node (node (lf 9666409167489918418952) (lf 3227941) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 163830319906859) (lf 864783495082803240) (lf 163830319906859) (lf 163830319906859)) (lf 140200686117051) (lf 1099008067021340836)) (node (node (lf 26940249612301) (lf 3244369) (lf 26940249612301) (lf 26940249612301)) (node (lf 62126769446957) (lf 102262232629306) (lf 62126769446957) (lf 62126769446957)) (lf 1477224663142154248) (lf 13577380161132188794928)) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730989123407757334) (lf 62128917192777) (lf 140204713140411)) (node (node (lf 123705863954585) (lf 1008885489019387920) (lf 123705863954585) (lf 123705863954585)) (lf 138001394393259) (lf 68725718556701) (lf 141304358772929))) (node (node (node (lf 13490135177) (lf 3457327) (lf 13490135177) (lf 13490135177)) (node (lf 90673421238059478307602444) (lf 918828889634603052) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1581121) (lf 136904835670185)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 1008916275344965704) (lf 106114751766697) (lf 106114751766697)) (lf 5436448781) (lf 66528305913909)) (node (node (lf 121506840682645) (lf 3473791) (lf 121506840682645) (lf 121506840682645)) (lf 35737953558553) (lf 132506252353741) (lf 9445872513900345131196)) (node (node (lf 8265006124671624773784) (lf 918817894518325272) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 68723839311917) (lf 1576329145255452702) (lf 3482023))) (node (node (node (lf 11611021453) (lf 3375425) (lf 11611021453) (lf 11611021453)) (node (lf 131404458762415) (lf 1008901981693804590) (lf 131404458762415) (lf 131404458762415)) (lf 141300197744817) (lf 16980484269)) (node (node (lf 3691241495) (lf 3424615) (lf 3691241495) (lf 3691241495)) (node (lf 102816619602099) (lf 1135020364117459022) (lf 102816619602099) (lf 102816619602099)) (lf 1695823) (lf 17114800375)) (node (node (lf 8191210140627843104918) (lf 95664357408814) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719541) (lf 7852433429) (lf 9445881518900173848766)) (node (node (lf 1417381) (lf 864776898013036572) (lf 1417381) (lf 1417381)) (lf 106115557138589) (lf 70925010214945) (lf 3244303)))) (node (node (node (node (lf 1613989) (lf 3490073) (lf 1613989) (lf 1613989)) (node (lf 10920724715757726105608) (lf 86869069692958) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956079) (lf 9445746397715736690848)) (node (node (lf 9961593105864873607183) (lf 3244363) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 26941189365777) (lf 918834387192741942) (lf 26941189365777) (lf 26941189365777)) (lf 1630279) (lf 140203773255855)) (node (node (lf 101715631349911) (lf 3539313) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424759972) (lf 1135043453861691506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53331750412361) (lf 141303956185305)) (node (node (lf 53330676293661) (lf 711647913612394512) (lf 53330676293661) (lf 53330676293661)) (lf 7084382990303170461848) (lf 123709622395033) (lf 70926621089857))) (node (node (node (lf 4899086345) (lf 3375401) (lf 4899086345) (lf 4899086345)) (node (lf 12483674283) (lf 92366627831848) (lf 12483674283) (lf 12483674283)) (lf 106115691307167) (lf 7986798663)) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695639569) (lf 918839884750880832) (lf 62125695639569) (lf 62125695639569)) (lf 8560226109437932765320) (lf 9445818464107210014896)) (node (node (lf 12483543195) (lf 3539321) (lf 12483543195) (lf 12483543195)) (lf 7010591510958326464662) (lf 101553901350691461298487368) (lf 68726792364093)) (node (node (lf 88521223381137) (lf 1134986279256997904) (lf 88521223381137) (lf 88521223381137)) (lf 1548349) (lf 139103322218653) (lf 141304224686305))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709974640019669132) (lf 94565651234860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 35738221944865) (lf 68727060930605)) (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 1135017065582575688) (lf 132504104607917) (lf 132504104607917)) (lf 7315628109) (lf 139104933028021)) (node (node (lf 8117288054694580748428) (lf 927825092967776280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524279136281) (lf 123709085524113) (lf 9445872510601273245884)) (node (node (lf 29140078370853) (lf 83570534957080) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 15101321375) (lf 3383707))) (node (node (node (lf 11611119757) (lf 3506497) (lf 11611119757) (lf 11611119757)) (node (lf 131403384971431) (lf 1135002771931414574) (lf 131403384971431) (lf 131403384971431)) (lf 141300197695665) (lf 69826572574823)) (node (node (lf 12282175639) (lf 3178861) (lf 12282175639) (lf 12282175639)) (node (lf 1482805) (lf 131949046661204) (lf 1482805) (lf 1482805)) (lf 5436465167) (lf 139654621749430)) (node (node (lf 1318945) (lf 100062403919926) (lf 1318945) (lf 1318945)) (lf 106115288719529) (lf 2023641) (lf 70927023841393)) (node (node (lf 56628003282983) (lf 85769558065180) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 106390194929471084095471648) (lf 3440913)))) (node (node (node (node (lf 319497) (lf 3473693) (lf 319497) (lf 319497)) (node (lf 6789194545579406164104) (lf 1116979577060474910) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705583) (lf 1941737)) (node (node (lf 113811198828687) (lf 3457357) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688745) (lf 100063209373750) (lf 62125695688745) (lf 62125695688745)) (lf 6912860231) (lf 1974385)) (node (node (lf 119309428007049) (lf 3162487) (lf 119309428007049) (lf 119309428007049)) (lf 1499191) (lf 53331750412305) (lf 9445854497302812229816)) (node (node (lf 53330676293649) (lf 810727105414725648) (lf 53330676293649) (lf 53330676293649)) (lf 67624193450011) (lf 53332555767885) (lf 141304359002353))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055082509) (lf 1116985074618613800) (lf 26941055082509) (lf 26941055082509)) (lf 140200551866551) (lf 16712081641)) (node (node (lf 97317584773257) (lf 3424597) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318524526737) (lf 105560767512640) (lf 97318524526737) (lf 97318524526737)) (lf 647245) (lf 9445818463007429755056)) (node (node (lf 85835946946058649289785356) (lf 3391869) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9076653869361651826838) (lf 132505178595529) (lf 114852675792889672121417788)) (node (node (lf 123705863938193) (lf 756688307932692504) (lf 123705863938193) (lf 123705863938193)) (lf 68723839311931) (lf 138553499295900) (lf 141303956250817))) (node (node (node (lf 24740957921293) (lf 3408183) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 1144008871808745516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 96716463925156082222497824) (lf 1639371844329504812)) (node (node (lf 99516339658901) (lf 3539297) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030800529) (lf 1080976068406280268) (lf 132503030800529) (lf 132503030800529)) (lf 14027432133) (lf 2023543)) (node (node (lf 1302559) (lf 85768752758812) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 8855446076609772716176) (lf 115457138711704186634747998)) (node (node (lf 99517413531813) (lf 1143997876692467736) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 14966972575) (lf 3522823))) (node (node (node (lf 918828892453732493) (lf 3195205) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 131404458746023) (lf 900818889171599412) (lf 131404458746023) (lf 131404458746023)) (lf 9445602264933595545776) (lf 69826572574767)) (node (node (lf 18143619768341) (lf 3342701) (lf 18143619768341) (lf 18143619768341)) (node (lf 64325524332597) (lf 123152953557088) (lf 64325524332597) (lf 64325524332597)) (lf 7449731087) (lf 70926621139001)) (node (node (lf 53328528793629) (lf 109958008569928) (lf 53328528793629) (lf 53328528793629)) (lf 136901614297257) (lf 1826967) (lf 70927023808609)) (node (node (lf 3691372583) (lf 1116978477548847132) (lf 3691372583) (lf 3691372583)) (lf 139100905906333) (lf 141302345490641) (lf 3178773))))) (node (node (node (node (node (lf 1220745) (lf 3211543) (lf 1220745) (lf 1220745)) (node (lf 11678318759) (lf 783713204231847966) (lf 11678318759) (lf 11678318759)) (lf 35738356244527) (lf 141302345474209)) (node (node (lf 25840603766799) (lf 3408201) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 98963697745972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1613893) (lf 69826438094895)) (node (node (lf 84626873552489231146975240) (lf 3285391) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93091568025198314593337364) (lf 131949046661222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14027448463) (lf 1693419988264583224)) (node (node (lf 53328528793617) (lf 123152148201556) (lf 53328528793617) (lf 53328528793617)) (lf 101716973658265) (lf 15101272265) (lf 70926889590897))) (node (node (node (lf 319511) (lf 3326241) (lf 319511) (lf 319511)) (node (lf 8560118009301034107016) (lf 810740299554258984) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405495) (lf 1941701)) (node (node (lf 18143082831885) (lf 3490127) (lf 18143082831885) (lf 18143082831885)) (node (lf 26941055115281) (lf 900822187706482746) (lf 26941055115281) (lf 26941055115281)) (lf 12101424440460528091144) (lf 13577312605488510795824)) (node (node (lf 7969822190145161576584) (lf 3309943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93696104730989123407855654) (lf 62128917192781) (lf 69827377979451)) (node (node (lf 123705863954589) (lf 918813496471814160) (lf 123705863954589) (lf 123705863954589)) (lf 103916399648923) (lf 68725987057693) (lf 141304358969537))) (node (node (node (lf 11342585993) (lf 3440941) (lf 11342585993) (lf 11342585993)) (node (lf 59926403915789) (lf 819749697832271916) (lf 59926403915789) (lf 59926403915789)) (lf 140200551833775) (lf 15638012073)) (node (node (lf 7674638256168252850316) (lf 3211615) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106114751783057) (lf 918844282797391944) (lf 106114751783057) (lf 106114751783057)) (lf 5436448837) (lf 2007157)) (node (node (lf 85837127663781805736230924) (lf 3539325) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 31339772813337) (lf 123709085556937) (lf 141304224719069)) (node (node (lf 123708011454609) (lf 837753101225508888) (lf 123708011454609) (lf 123708011454609)) (lf 35738221977629) (lf 69825498701855) (lf 9482761497348356702400))) (node (node (node (lf 1207006484530069517) (lf 3391803) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318524477583) (lf 918829989146230830) (lf 97318524477583) (lf 97318524477583)) (lf 96718788228420168508112928) (lf 139104396091597)) (node (node (lf 2080579607) (lf 3309923) (lf 2080579607) (lf 2080579607)) (node (lf 1466419) (lf 113257348907086) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 13798732086666477846630)) (node (node (lf 86441664369572614550765582) (lf 927836088084054060) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 66524816023577) (lf 6241820693) (lf 9445881521099734106302)) (node (node (lf 1384613) (lf 810733702484492316) (lf 1384613) (lf 1384613)) (lf 103916399599773) (lf 70925010329693) (lf 3326221)))) (node (node (node (node (lf 1613965) (lf 3408153) (lf 1613965) (lf 1613965)) (node (lf 89462576903014139050622984) (lf 900806794543693854) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356211743) (lf 8302034753247350751392)) (node (node (lf 5301854223) (lf 3539273) (lf 5301854223) (lf 5301854223)) (node (lf 1450033) (lf 1144013269855256628) (lf 1450033) (lf 1450033)) (lf 13758963909) (lf 140203907735759)) (node (node (lf 10330428900450345598984) (lf 3457393) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916265447573) (lf 1117024657037213808) (lf 103916265447573) (lf 103916265447573)) (lf 16040714383) (lf 141303956299961)) (node (node (lf 53328528777241) (lf 139646433280084) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184553) (lf 14564270233) (lf 70926889525313))) (node (node (node (lf 1122313) (lf 3260709) (lf 1122313) (lf 1122313)) (node (lf 163831125213227) (lf 900812292101832744) (lf 163831125213227) (lf 163831125213227)) (lf 106115691372719) (lf 7986864231)) (node (node (lf 82208726765350394861289480) (lf 3162451) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62125695672337) (lf 1080966172801630266) (lf 62125695672337) (lf 62125695672337)) (lf 1477224663142137864) (lf 141303419363505)) (node (node (lf 155035032076315) (lf 3449251) (lf 155035032076315) (lf 155035032076315)) (lf 101717107859607) (lf 53331750363153) (lf 16913490106)) (node (node (lf 106113677910161) (lf 79172488445968) (lf 106113677910161) (lf 106113677910161)) (lf 138001394393243) (lf 68725718491165) (lf 141304224751857))) (node (node (node (lf 13490266249) (lf 3506479) (lf 13490266249) (lf 13490266249)) (node (lf 6936768500368374268044) (lf 927836088889360428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 70922862583857) (lf 1117024664621220008)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390276241) (lf 109958814023752) (lf 97318390276241) (lf 97318390276241)) (lf 6241755205) (lf 68727329169461)) (node (node (lf 103914654638221) (lf 927820694921265168) (lf 103914654638221) (lf 103914654638221)) (lf 66524816023607) (lf 123709085556881) (lf 9445872513900345000124)) (node (node (lf 8265006124671624773776) (lf 927825093773082648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311901) (lf 1576329145188204574) (lf 3514795))) (node (node (node (lf 13758505101) (lf 3408193) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221903) (lf 95665162862638) (lf 131403519221903) (lf 131403519221903)) (lf 141300197728441) (lf 15906480301)) (node (node (lf 1252030385236410391) (lf 3457383) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12215287987) (lf 1144027563506417742) (lf 12215287987) (lf 12215287987)) (lf 5436465223) (lf 140204444672183)) (node (node (lf 8191210140627843104910) (lf 927840484922605620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 101717107974313) (lf 12544308438262509764628) (lf 9408965512754617893054)) (node (node (lf 1482917) (lf 900805695032066076) (lf 1482917) (lf 1482917)) (lf 139101174472885) (lf 12987084341976450695248) (lf 3326223)))) (node (node (node (node (lf 882795696851353736) (lf 3522841) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 10920724719606218145800) (lf 1008893185600782366) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823350956063) (lf 9445746396616225063072)) (node (node (lf 96217938927759) (lf 3260747) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688749) (lf 927841586447499318) (lf 62125695688749) (lf 62125695688749)) (lf 56630151028807) (lf 139654084813006)) (node (node (lf 101715631349909) (lf 3178869) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002839869819446395028) (lf 1144050653250650226) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62127843434569) (lf 141303956185273)) (node (node (lf 35736342700049) (lf 756683909886181392) (lf 35736342700049) (lf 35736342700049)) (lf 9150449853405433594024) (lf 136904298930329) (lf 70926620958785))) (node (node (node (lf 2751668233) (lf 3408169) (lf 2751668233) (lf 2751668233)) (node (lf 1417261) (lf 1008898683158921256) (lf 1417261) (lf 1417261)) (lf 140200686117039) (lf 7986798631)) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 62126769446929) (lf 927847084005638208) (lf 62126769446929) (lf 62126769446929)) (lf 8560262138234951729288) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 9076653869361651925158) (lf 101553901350691461298487312) (lf 114852675792889672658419804)) (node (node (lf 106113677893785) (lf 1143993478645956624) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 139103053652125) (lf 141304224686273))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 1080958476220235820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 35737953509409) (lf 62129722466349)) (node (node (lf 1243022086335823893) (lf 3473761) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 132503030833297) (lf 1144024264971534408) (lf 132503030833297) (lf 132503030833297)) (lf 6241755149) (lf 16712114357)) (node (node (lf 8117414157133615939724) (lf 83569729503256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35737953542185) (lf 132505178546321) (lf 2089087)) (node (node (lf 160531650773029) (lf 1080947481103958040) (lf 160531650773029) (lf 160531650773029)) (lf 68723570745373) (lf 140202833862863) (lf 3424519))) (node (node (node (lf 13758603405) (lf 3522881) (lf 13758603405) (lf 13758603405)) (node (lf 105015105904783) (lf 1144009971320373294) (lf 105015105904783) (lf 105015105904783)) (lf 141300197695649) (lf 62129856897103)) (node (node (lf 12282224791) (lf 3195245) (lf 12282224791) (lf 12282224791)) (node (lf 64325255864371) (lf 136347495841876) (lf 64325255864371) (lf 64325255864371)) (lf 6375989319) (lf 2039929)) (node (node (lf 18144022470681) (lf 102261427175482) (lf 18144022470681) (lf 18144022470681)) (lf 106115288719513) (lf 1777815) (lf 70927023841377)) (node (node (lf 3691323431) (lf 1008892086089154588) (lf 3691323431) (lf 3691323431)) (lf 103915996946589) (lf 12987084341976450596896) (lf 3457297)))) (node (node (node (node (lf 581641) (lf 3490077) (lf 581641) (lf 581641)) (node (lf 8560118009301034123428) (lf 1134993975838392350) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 34638307647519) (lf 2007273)) (node (node (lf 113260302041231) (lf 3539277) (lf 113260302041231) (lf 113260302041231)) (node (lf 35737416622097) (lf 1080963973778374710) (lf 35737416622097) (lf 35737416622097)) (lf 13893181639) (lf 70926084202545)) (node (node (lf 6789122479188201341064) (lf 3211639) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 65425170178103) (lf 62127843434513) (lf 9187586568371679461560)) (node (node (lf 87046201075363972919820304) (lf 819734304669483024) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 67623924949019) (lf 68725987057749) (lf 141304359002337))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416805) (lf 1134999473396531240) (lf 59926672416805) (lf 59926672416805)) (lf 105015911243935) (lf 16175145161)) (node (node (lf 114910844690577) (lf 3473749) (lf 114910844690577) (lf 114910844690577)) (node (lf 132503030849709) (lf 1080969471336513600) (lf 132503030849709) (lf 132503030849709)) (lf 22146564172) (lf 958579)) (node (node (lf 85837127537679366701088780) (lf 3416479) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9076653868811560468630) (lf 114912858284177) (lf 114852565098911132447113276)) (node (node (lf 123708011454621) (lf 774702706442207256) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860085) (lf 138553297830044) (lf 141303956119745))) (node (node (node (lf 42333143965709) (lf 3424567) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 810743598089142318) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 96718788228421268288241712) (lf 1639378441399271468)) (node (node (lf 12147957909) (lf 3162467) (lf 12147957909) (lf 12147957909)) (node (lf 132504104607889) (lf 1117004865827913804) (lf 132504104607889) (lf 132504104607889)) (lf 14832771277) (lf 69827109511271)) (node (node (lf 52229017165847) (lf 86868264386590) (lf 52229017165847) (lf 52229017165847)) (lf 66524279119913) (lf 942165) (lf 115457138711704186634747966)) (node (node (lf 11611218085) (lf 711654510682161180) (lf 11611218085) (lf 11611218085)) (lf 139101174472891) (lf 17114587295) (lf 3178765))) (node (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 918833287681114164) (lf 131403384938639) (lf 131403384938639)) (lf 9445602264933595545760) (lf 62129856700463)) (node (node (lf 31337759301653) (lf 3162479) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638464533) (lf 1080987063522558048) (lf 31339638464533) (lf 31339638464533)) (lf 100949364644900102929432590) (lf 70926621122617)) (node (node (lf 18144022437905) (lf 112157031825484) (lf 18144022437905) (lf 18144022437905)) (lf 136901614297241) (lf 2023623) (lf 70927023808577)) (node (node (lf 56628540203047) (lf 1134992876326764572) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401697948) (lf 141302345490593) (lf 3195157))))) (node (node (node (node (node (lf 1351817) (lf 3293463) (lf 1351817) (lf 1351817)) (node (lf 12215189671) (lf 810734801996120094) (lf 12215189671) (lf 12215189671)) (lf 35738356244511) (lf 141302345441489)) (node (node (lf 43432789811215) (lf 3424585) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 1080962874266746932) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 46734412161093) (lf 13503584177088541540398)) (node (node (lf 10330320810210796666888) (lf 3375473) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 93091568007182266614972436) (lf 136347495841894) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14966972615) (lf 1693423836756623416)) (node (node (lf 53330676293663) (lf 131948912361556) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280873) (lf 16711950553) (lf 70926889590881))) (node (node (node (lf 581655) (lf 3178789) (lf 581655) (lf 581655)) (node (lf 1400875) (lf 819747498809016360) (lf 1400875) (lf 1400875)) (lf 106115691405487) (lf 2007237)) (node (node (lf 26939175854093) (lf 3539279) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695672361) (lf 927843785470754874) (lf 62125695672361) (lf 62125695672361)) (lf 12101424440460528091144) (lf 111225898279995991998988336)) (node (node (lf 7969822190145161560200) (lf 3375481) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 93696104730989123407855638) (lf 53331750395921) (lf 1702429936701104242)) (node (node (lf 88521357598865) (lf 927820695726571536) (lf 88521357598865) (lf 88521357598865)) (lf 138001394393267) (lf 68725718556749) (lf 141304358904033))) (node (node (node (lf 13490069641) (lf 3359023) (lf 13490069641) (lf 13490069641)) (node (lf 59927477723149) (lf 864785694106058796) (lf 59927477723149) (lf 59927477723149)) (lf 140200551833759) (lf 136905372803273)) (node (node (lf 7674638256168252850312) (lf 3244383) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 132504104607919) (lf 927851482052149320) (lf 132504104607919) (lf 132504104607919)) (lf 6241787981) (lf 68727597867093)) (node (node (lf 121506572230805) (lf 3359103) (lf 121506572230805) (lf 121506572230805)) (lf 66524279136309) (lf 132505178579145) (lf 141304224653533)) (node (node (lf 7084274890716363292816) (lf 864774698989781016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311925) (lf 69825364353055) (lf 3416479))) (node (node (node (lf 1207006484530167821) (lf 3326271) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 131403519221927) (lf 927837188400988206) (lf 131403519221927) (lf 131403519221927)) (lf 106115691389105) (lf 132507057627309)) (node (node (lf 30238650343447) (lf 3342691) (lf 30238650343447) (lf 30238650343447)) (node (lf 32439284441139) (lf 1080977167917908046) (lf 32439284441139) (lf 32439284441139)) (lf 14832738445) (lf 13798732086666477846582)) (node (node (lf 7010483411371519295630) (lf 8855364991469339918380) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 66524279021593) (lf 7852433477) (lf 9445881521099733975230)) (node (node (lf 12148121765) (lf 819740901739249692) (lf 12148121765) (lf 12148121765)) (lf 139100906021037) (lf 53332690051105) (lf 3162383)))) (node (node (node (node (lf 1351829) (lf 3424537) (lf 1351829) (lf 1351829)) (node (lf 10920724719606218145828) (lf 918821193053208606) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 69823350956087) (lf 9445746397716005191840)) (node (node (lf 5301985295) (lf 3162443) (lf 5301985295) (lf 5301985295)) (node (lf 26941189365801) (lf 864791191664197686) (lf 26941189365801) (lf 26941189365801)) (lf 1646789) (lf 140203907735727)) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 134702591025301) (lf 1135039055815131248) (lf 134702591025301) (lf 134702591025301)) (lf 8781650092566125265038) (lf 141303956283609)) (node (node (lf 35736342732817) (lf 684626315848122384) (lf 35736342732817) (lf 35736342732817)) (lf 136902151184537) (lf 16711884953) (lf 70926889394241))) (node (node (node (lf 1677860873) (lf 3309861) (lf 1677860873) (lf 1677860873)) (node (lf 102816082665643) (lf 918826690611347496) (lf 102816082665643) (lf 102816082665643)) (lf 106115691372703) (lf 7449927751)) (node (node (lf 82209907356971112272592904) (lf 3195219) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737416572945) (lf 1116994970223263802) (lf 35737416572945) (lf 35737416572945)) (lf 8560262142083443769540) (lf 141303419117745)) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (lf 135802102669479) (lf 62127843385361) (lf 17047707834)) (node (node (lf 123705863954577) (lf 1080943083057446928) (lf 123705863954577) (lf 123705863954577)) (lf 138001260109995) (lf 139103322218701) (lf 141304224751841))) (node (node (node (lf 92919001391241) (lf 3162419) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488486564) (lf 94565651087404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 35738222010417) (lf 1941613)) (node (node (lf 46731190542357) (lf 3375457) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 1080973869383024712) (lf 132503030833321) (lf 132503030833321)) (lf 7315497029) (lf 13724936103172250681396)) (node (node (lf 121508719763613) (lf 79171682992144) (lf 121508719763613) (lf 121508719763613)) (lf 31339772715033) (lf 132505178579089) (lf 9445872513899808129212)) (node (node (lf 8265006124671624741008) (lf 83570534809624) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33538661785629) (lf 15101321423) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105904807) (lf 1080959575731863598) (lf 105015105904807) (lf 105015105904807)) (lf 141300197728417) (lf 139104127393965)) (node (node (lf 100615985504407) (lf 3506535) (lf 100615985504407) (lf 100615985504407)) (node (lf 12483723443) (lf 123152953507924) (lf 12483723443) (lf 12483723443)) (lf 6376005711) (lf 16712130743)) (node (node (lf 8191210140627843072142) (lf 98962892292148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 101717107974297) (lf 1827033) (lf 2105473)) (node (node (lf 1368103) (lf 918820093541580828) (lf 1368103) (lf 1368103)) (lf 106115557073053) (lf 12986944728738600452128) (lf 3375377)))) (node (node (node (node (lf 122889) (lf 3195163) (lf 122889) (lf 122889)) (node (lf 10920724719606218129416) (lf 86869069840414) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 34638576148511) (lf 942183)) (node (node (lf 113810124972175) (lf 3391821) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622121) (lf 100063209226294) (lf 35737416622121) (lf 35737416622121)) (lf 5302198343) (lf 131957436039342)) (node (node (lf 119309428007061) (lf 3195253) (lf 119309428007061) (lf 119309428007061)) (node (lf 9002857884217955877012) (lf 1144052852273938546) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 44535523123217) (lf 9445854497302812360920)) (node (node (lf 53328528744465) (lf 774698308395696144) (lf 53328528744465) (lf 53328528744465)) (lf 9150418326558640242840) (lf 1117015867454455960) (lf 70926084087873))) (node (node (node (lf 4899151881) (lf 3424553) (lf 4899151881) (lf 4899151881)) (node (lf 24741897609229) (lf 92366627979304) (lf 24741897609229) (lf 24741897609229)) (lf 140200686117023) (lf 6912794663)) (node (node (lf 82209907429036952849055752) (lf 3342675) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 97318524526761) (lf 105560767365184) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769480) (lf 9445818464107209818288)) (node (node (lf 51129237069845) (lf 3195259) (lf 51129237069845) (lf 51129237069845)) (lf 9076653869361651925142) (lf 101553901350691461164236816) (lf 114852675792889672658419772)) (node (node (lf 123705863938201) (lf 702645112404148248) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 138553499295948) (lf 141304224555201))) (node (node (node (lf 900812294652559497) (lf 3506485) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433647) (lf 1116987273641869356) (lf 1433647) (lf 1433647)) (lf 70922862534705) (lf 68726792233005)) (node (node (lf 1243039680132513813) (lf 3490145) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 106114751733905) (lf 1008918474368221260) (lf 106114751733905) (lf 106114751733905)) (lf 7315496973) (lf 16980549813)) (node (node (lf 8117414155484147122316) (lf 9371765730346996776988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35737953542169) (lf 132506252353681) (lf 70927023726687)) (node (node (lf 160532187643941) (lf 1116976278525591576) (lf 160532187643941) (lf 160532187643941)) (lf 106115557187765) (lf 140202833862815) (lf 3457287))) (node (node (node (lf 13758734477) (lf 3547567) (lf 13758734477) (lf 13758734477)) (node (lf 131403384971407) (lf 819754095878783028) (lf 131403384971407) (lf 131403384971407)) (lf 141300197630113) (lf 62129856897071)) (node (node (lf 100066162573463) (lf 3244397) (lf 100066162573463) (lf 100066162573463)) (node (lf 33538930286629) (lf 138546787532884) (lf 33538930286629) (lf 33538930286629)) (lf 7449862223) (lf 70926621139061)) (node (node (lf 18144022470673) (lf 105559962058816) (lf 18144022470673) (lf 18144022470673)) (lf 136902151184567) (lf 1827015) (lf 70927023841345)) (node (node (lf 56628540153895) (lf 85769558212636) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 12987084341976316379168) (lf 3490065)))) (node (node (node (node (lf 188431) (lf 3522845) (lf 188431) (lf 188431)) (node (lf 8560081976655523119240) (lf 1144001175227351070) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216672799) (lf 1908933)) (node (node (lf 113261375783055) (lf 3359055) (lf 113261375783055) (lf 113261375783055)) (node (lf 62126769446959) (lf 1116992771200008246) (lf 62126769446959) (lf 62126769446959)) (lf 13826064583) (lf 70926084186161)) (node (node (lf 7969714099905612644488) (lf 3228023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 65424767508503) (lf 53331750395977) (lf 9445854497302006923448)) (node (node (lf 88521357631641) (lf 837748703178997776) (lf 88521357631641) (lf 88521357631641)) (lf 94905178124558541550665770) (lf 53332555767837) (lf 141304359002305))) (node (node (node (lf 40134926016521) (lf 3195179) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350157) (lf 1144006672785489960) (lf 33538393350157) (lf 33538393350157)) (lf 140200551866543) (lf 16175145129)) (node (node (lf 6493974569610265067656) (lf 3490133) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751783081) (lf 1116998268758147136) (lf 106114751783081) (lf 106114751783081)) (lf 1695949) (lf 974963)) (node (node (lf 85837127663781805736280084) (lf 3441021) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 132506252353743) (lf 114852675792886373586534460)) (node (node (lf 106113677861009) (lf 783709905696964632) (lf 106113677861009) (lf 106113677861009)) (lf 33539064438813) (lf 1826911) (lf 141303419248833))) (node (node (node (lf 42334217707533) (lf 3473719) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 819750797343899694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 96718788228421268288241696) (lf 16980517101)) (node (node (lf 12147990677) (lf 3195235) (lf 12147990677) (lf 12147990677)) (node (lf 7084346957107568115856) (lf 1135019264605831244) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906513101) (lf 69827109511223)) (node (node (lf 52229017165839) (lf 7600869298665473605672) (lf 52229017165839) (lf 52229017165839)) (lf 66524279119897) (lf 22683730004) (lf 115457138711704186634616894)) (node (node (lf 11611218085) (lf 756690506955948060) (lf 11611218085) (lf 11611218085)) (lf 103916399665325) (lf 140202699514015) (lf 3195149))) (node (node (node (lf 2080514063) (lf 3260741) (lf 2080514063) (lf 2080514063)) (node (lf 131404458745999) (lf 927840486935871540) (lf 131404458745999) (lf 131404458745999)) (lf 9445602264933595480224) (lf 69826438291535)) (node (node (lf 31338296188951) (lf 3211631) (lf 31338296188951) (lf 31338296188951)) (node (lf 64325255864357) (lf 1117015860944191584) (lf 64325255864357) (lf 64325255864357)) (lf 14027448519) (lf 1693423836756623476)) (node (node (lf 35736342749209) (lf 1008919572671791182) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 1630359) (lf 70927023743073)) (node (node (lf 6912598055) (lf 1144000075715723292) (lf 6912598055) (lf 6912598055)) (lf 9298010295745849426076) (lf 141302345474265) (lf 3293461))))) (node (node (node (node (node (lf 1613961) (lf 3326231) (lf 1613961) (lf 1613961)) (node (lf 12215238823) (lf 819742001250877470) (lf 12215238823) (lf 12215238823)) (lf 69823350956091) (lf 123709622460577)) (node (node (lf 43433863553039) (lf 3457353) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 1116991671688380468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 178125984563269) (lf 13503584177088541343790)) (node (node (lf 10330428900450345598996) (lf 3408241) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568025198314593222676) (lf 138546787532902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 13893165199) (lf 1693423836756607032)) (node (node (lf 18143888220177) (lf 136347495743572) (lf 18143888220177) (lf 18143888220177)) (lf 136901614280857) (lf 15101272217) (lf 70926889590849))) (node (node (node (lf 581671) (lf 3195173) (lf 581671) (lf 581671)) (node (lf 32438747504683) (lf 837761897318531112) (lf 32438747504683) (lf 32438747504683)) (lf 106115691405471) (lf 2007205)) (node (node (lf 26940249612303) (lf 3211601) (lf 26940249612303) (lf 26940249612303)) (node (lf 35737416605713) (lf 1008908578763571258) (lf 35737416605713) (lf 35737416605713)) (lf 1477220814650114056) (lf 13577380161132323012656)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 93696104703966975552176150) (lf 62127843418129) (lf 1702429936633921594)) (node (node (lf 106113677910169) (lf 79172488298512) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 51132995575837) (lf 141304358904001))) (node (node (node (lf 11342651529) (lf 3440943) (lf 11342651529) (lf 11342651529)) (node (lf 90673421238059478307651620) (lf 900814491125088300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140200551768223) (lf 136905372803241)) (node (node (lf 7674638256168252833928) (lf 3293535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849681) (lf 109958813876296) (lf 132503030849681) (lf 132503030849681)) (lf 7315529805) (lf 68727597867061)) (node (node (lf 103914654638229) (lf 3383707) (lf 103914654638229) (lf 103914654638229)) (lf 35737953558569) (lf 114912724066449) (lf 141304224522429)) (node (node (lf 8264866511433774596240) (lf 900803496008810520) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221912093) (lf 1576329145255452750) (lf 3449251))) (node (node (node (lf 10537279629) (lf 3350935) (lf 10537279629) (lf 10537279629)) (node (lf 105015240155279) (lf 95665162715182) (lf 105015240155279) (lf 105015240155279)) (lf 106115691323553) (lf 16980484301)) (node (node (lf 3691192343) (lf 3359079) (lf 3691192343) (lf 3691192343)) (node (lf 1378164162030911539) (lf 1117005965339541582) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 8707854109071898083468) (lf 13798732086116386390070)) (node (node (lf 8191075032088930599054) (lf 94564845781036) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 94300641436780481776877592) (lf 5704818709) (lf 9445881521099197104318)) (node (node (lf 12148121765) (lf 837755300248764444) (lf 12148121765) (lf 12148121765)) (lf 106115557138605) (lf 70925010329633) (lf 3211535)))) (node (node (node (node (lf 1613973) (lf 3473689) (lf 1613973) (lf 1613973)) (node (lf 10920688686960707141640) (lf 927828392307965982) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356146207) (lf 9445746397716005126304)) (node (node (lf 43433863667727) (lf 3195211) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 900819988683227190) (lf 35737416622125) (lf 35737416622125)) (lf 1679557) (lf 132507191861423)) (node (node (lf 101715094462613) (lf 3506545) (lf 101715094462613) (lf 101715094462613)) (node (lf 6936804533563976614036) (lf 1144046255204089968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1712209) (lf 141303956283577)) (node (node (lf 53328528777233) (lf 702640714357637136) (lf 53328528777233) (lf 53328528777233)) (lf 136901614182553) (lf 136904298930377) (lf 70926621089889))) (node (node (node (lf 2751602697) (lf 3326245) (lf 2751602697) (lf 2751602697)) (node (lf 12483657899) (lf 927833889866104872) (lf 12483657899) (lf 12483657899)) (lf 140200686117047) (lf 7449927719)) (node (node (lf 82209907429028706310520840) (lf 3227987) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446953) (lf 900825486241366080) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 9445818464107210014928)) (node (node (lf 12483526811) (lf 3506553) (lf 12483526811) (lf 12483526811)) (lf 105015642841255) (lf 62128917192721) (lf 2072701)) (node (node (lf 123708011454623) (lf 1116971880479080464) (lf 123708011454623) (lf 123708011454623)) (lf 138001260109979) (lf 123709890863261) (lf 141304224751809))) (node (node (node (lf 110511187435657) (lf 3277107) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707655931444491223180) (lf 1008900882182176812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 70922862567481) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 3408225) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 1117002666804658248) (lf 106114751766673) (lf 106114751766673)) (lf 5167947789) (lf 16980582645)) (node (node (lf 6936696433977169445004) (lf 756688307127386136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524279136297) (lf 132506252353737) (lf 9335178535360133824700)) (node (node (lf 1351717) (lf 1008889887065899032) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 17114603743) (lf 3358983))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 1116988373153497134) (lf 96218744414351) (lf 96218744414351)) (lf 106115288670369) (lf 1957999)) (node (node (lf 10671562903) (lf 3539303) (lf 10671562903) (lf 10671562903)) (node (lf 12483739827) (lf 7651246164) (lf 12483739827) (lf 12483739827)) (lf 7449747535) (lf 17114783927)) (node (node (lf 8191210140077751713934) (lf 927841585642192950) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614297269) (lf 1777863) (lf 70927023841401)) (node (node (lf 3154452519) (lf 927827292796338204) (lf 3154452519) (lf 3154452519)) (lf 139101174472877) (lf 12987084341976450695200) (lf 3408145)))) (node (node (node (node (lf 188425) (lf 3391773) (lf 188425) (lf 188425)) (node (lf 128105521225897) (lf 1080950779638841374) (lf 128105521225897) (lf 128105521225897)) (lf 69823216705591) (lf 23757471846)) (node (node (lf 113811198713999) (lf 3440973) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189333009) (lf 1008906379740315702) (lf 26941189333009) (lf 26941189333009)) (lf 6912811079) (lf 139654017433774)) (node (node (lf 119307817394313) (lf 3228021) (lf 119307817394313) (lf 119307817394313)) (lf 9002857885867424645268) (lf 62128917192783) (lf 9445854497302812360888)) (node (node (lf 53330676293657) (lf 783705507650453520) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405299277976) (lf 1810525) (lf 141304359002361))) (node (node (node (lf 4899282953) (lf 3457321) (lf 4899282953) (lf 4899282953)) (node (lf 33538393350181) (lf 1080956277196980264) (lf 33538393350181) (lf 33538393350181)) (lf 105015911309471) (lf 13208400242012120989734)) (node (node (lf 97317584773263) (lf 3391829) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751783085) (lf 1008911877298454592) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443753096) (lf 9445818464106941382832)) (node (node (lf 51129237020685) (lf 3219847) (lf 51129237020685) (lf 51129237020685)) (lf 9076626847213796245654) (lf 123709085573321) (lf 114852675792889672658288700)) (node (node (lf 106113677893777) (lf 711652311658905624) (lf 106113677893777) (lf 106113677893777)) (lf 35738222026781) (lf 123160135041180) (lf 141303956250849))) (node (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 1135001672419786796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 70922862534689) (lf 1639378441600868396)) (node (node (lf 10537345173) (lf 3514795) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607913) (lf 112157837279308) (lf 132504104607913) (lf 132504104607913)) (lf 100344827939109294114897932) (lf 138555110105268)) (node (node (lf 8117414157133615890572) (lf 927827291991031836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 66524816023605) (lf 8855446076609906933904) (lf 70927023595583)) (node (node (lf 160532187676709) (lf 1134990677303509016) (lf 160532187676709) (lf 160532187676709)) (lf 106115557187757) (lf 17114587343) (lf 3490055))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105872015) (lf 864790092152569908) (lf 105015105872015) (lf 105015105872015)) (lf 7121298999747529801888) (lf 69826572574799)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 139646433378388) (lf 33538930286613) (lf 33538930286613)) (lf 6375989263) (lf 66528440393785)) (node (node (lf 35736342749213) (lf 927851481246842952) (lf 35736342749213) (lf 35736342749213)) (lf 101717107875993) (lf 2023647) (lf 70927023808625)) (node (node (lf 6912548903) (lf 1080949680127213596) (lf 6912548903) (lf 6912548903)) (lf 139100905971869) (lf 141302345490653) (lf 3522833)))) (node (node (node (node (lf 319503) (lf 3359007) (lf 319503) (lf 319503)) (node (lf 8560118005452542083208) (lf 774711502535229480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216607263) (lf 1908901)) (node (node (lf 113261375897743) (lf 3440975) (lf 113261375897743) (lf 113261375897743)) (node (lf 62125695688721) (lf 1135007169977925686) (lf 62125695688721) (lf 62125695688721)) (lf 1646665) (lf 13577380161132323242064)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680279) (lf 62127843418185) (lf 9445854496202495295672)) (node (node (lf 88521357631633) (lf 864770300943269904) (lf 88521357631633) (lf 88521357631633)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 141304358969585))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 783720900813242412) (lf 59926672416781) (lf 59926672416781)) (lf 140200551866527) (lf 16712016073)) (node (node (lf 7674566190327676371080) (lf 3539285) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 97318524493969) (lf 1135012667536064576) (lf 97318524493969) (lf 97318524493969)) (lf 1687756) (lf 1007731)) (node (node (lf 85837127663781805736280076) (lf 3473789) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35737953558581) (lf 123709085573265) (lf 139105067245789)) (node (node (lf 123705863905425) (lf 810731503461236760) (lf 123705863905425) (lf 123705863905425)) (lf 68723570860077) (lf 69825498701903) (lf 9482770506747171700928))) (node (node (node (lf 42334217805837) (lf 3506487) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 864786793617686574) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 96718788228421268288176160) (lf 16175177933)) (node (node (lf 98966516727957) (lf 3228003) (lf 98966516727957) (lf 98966516727957)) (node (lf 8855301943827497320616) (lf 1144026463994789964) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14027432077) (lf 66528440279095)) (node (node (lf 52231030431771) (lf 927833889060798504) (lf 52231030431771) (lf 52231030431771)) (lf 35737953443865) (lf 6241820741) (lf 115457138711701987074490430)) (node (node (lf 12148088997) (lf 774704905465462812) (lf 12148088997) (lf 12148088997)) (lf 103916399665309) (lf 1144037465621381278) (lf 3244301))) (node (node (node (lf 3154255887) (lf 3293509) (lf 3154255887) (lf 3154255887)) (node (lf 7010555477762724118670) (lf 98963697598516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9445602264933327044768) (lf 69826438291503)) (node (node (lf 31338296188949) (lf 3244399) (lf 31338296188949) (lf 31338296188949)) (node (lf 64324987297813) (lf 1135030259722109024) (lf 64324987297813) (lf 64324987297813)) (lf 14966989007) (lf 13872528070710259515448)) (node (node (lf 53328528793625) (lf 113256543453262) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703129) (lf 2023575) (lf 70927023743041)) (node (node (lf 6912663591) (lf 756691606467575838) (lf 6912663591) (lf 6912663591)) (lf 1564735) (lf 123709890961569) (lf 3326229))))))
set_option maxRecDepth 524288 in
private def p71092 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x348626b8d1f8fde24ec44a4d1d99e61cf268dcd1704292ec60e883c1060d20d65d8883497db2e5c12e493192622fb42314d19894a2ece5d986a69a2f214449d8832977f102c0a18bbf08b93456424825c9a271b7c1a586fe9a2331f437f4d0f8dbe07d437f8d0d96f2084a685c90d106d34260a18b35120d33fe3e38cfe9a0f308c35347d18fa2239c31b4d058f52174c3084ce58c6e339434f4d038a2e19cc6734d01898e1a9a67fc835042533f63388ce699f725143f64cf9881633aa67bc40b069611825dacbb5094933d63548cf3992624e2678c38d0e3133be49d8938976f2edc44e4ced925a1bfa3e7c7cf00512e2603e8163171202ca675cbc7065131460ff840b065231440b14ce98a8614dc25f4ce78c6e1a9c672cbb711cd1f5e3eb821299c7251c3e74ce1842618dc418894711cd1f5e41c87cb80521f2c3eb4cdf88c62d6c1094cdd967a02d266dc5430b5e184a3afc75f10d325144344cd98a76151c25f4cd790ae20c266ac53f0a9612fa421c83510860922669c6610d6517762ee86910a1933461c281d90445333e496890b0d4d33362c286109997108c1764cc985b615340634cc78ae21da2662cc7d0e0d2ef61c78bbc998713642594cc18da61c7a65fc5af09cd32f60838cbb8f8e203265cc7b30d7132de5b485f2996b0b6c2a080c499671b0c37e4ca180d606f46504cb1871e0482657c00d044532b605f80c7058e027a655c0f1024132a606d8316994f2dcc3834ca586d2328e2158338994302fc0638c9f8586027a64ec7af19371b3c38f4c99973a118264bc1db0439207e40f8947119932563b68610992724ec4834c9181ae16ea647c0f10b0132363de861090af251c42b4c8b88460ba41994c89908a20c2643c3ff08f5210e4958842916f16b430447c58f8a22dc2b54c858dbe0ca2641c0c509be02f2413c937104d320633a86a698ff1c1463ec7cd126131ee0e1853f018931e61c7812298ef173c3044c7580ea093a639c46116e61bfa638c4b10ade12da40dc7cb103531be16c86b898db0afc100821c98d708041434c6980d606fc2a580c698cf1b242af8c658e0e318e5fb85f498c31c1c61e86a898bf080410c4c5d81ae004a072c0e50dbe041c62dc70518b3204446b892e98af01ac2a58c558386314e16a80c68feb1fd446b890e989714fc0df8c4a98a32084627c92b10b5313629f81c31897025c0624c4980d230a25ecc7f517b2117a623c7cb0fe9311606d8c43862e0c4c1ea82ee988301a45e44c3f92221a9a61ecbcb121130ee42287ec987312cc27e84b6986f1fc43f987c70f9224a44698c1e986b1e4c3834c338c82088a618c6a7185f242c4374c2d8c8612c2615c3e701bd30a604b80c0984f17d4612c6a91847234c485c90d1215308616a83710431307e3c785f5183b15843834c1b87da094a424c7c9109121164a38844983310bc19c4c11837a304260bc1bd173d30563c9840f08c1304e0e08c1186e6048a607c783181b1b143834c0b87d61e7423c4bf98a521e3c5fc85f29813030428586b2980f14a43c78c070e0a18ac31886a717661282603c929125a1f1c3e48909110e1a9c31684a0980b10bc3b44c038b3a3006383856b17ff249c49d88b697fb01a40094bfb8b8617ca5fcc70517ef2f2c4684bf592722fce49d892697e30f5c1184bef845a0a125f6c7cd10e51b46368831697d71e3c3544be986fe04925f3c6a912231f344884be5928e24925f0cbe1095d2f8e1f3831697c3187425a4bdf86521f2c42f4bdd97961fc25edc78f0d921c1a5ecc7cb10e12f5e59a880a97ab1b7c3824bd38ad21c1a5e8c6d90e292e5e5cb8844979f17d45e6c87111ab235c46a4bcb925624a25e4c0bd0a06031a5e3c461178b2e5c42b4bc386fe2f06092857302352efe5af8816977b06fc0914bbb891e004a5dcc845176f251c4824b1f963e20da5dac6a9176722145d8c92b12112ebe0dc854b0c252eb60d185d50c192eae16b8220975310b419c4ba78712048a5d2c425056e08b41404ba38f52173c3064ba18806089c12b4b9f8b1a0e3409145058a0a13f43054b9d8fe624344374b9b928e207a5c3c02901562e1c3e74b99893616242564b97928e21a20a8c15102ae0f640984b9590d62e4e49d8850972319045c7c6d30e352e3638d8627043d2e2e05984fb0fda251c44e4b89903e2e1e4a387ec970b02b459e84a8970702ac27880b4970306ec0ab4b7f8be62d4c0594b7d83be010c0094b7b8e0a2de641b8b77921a24b25bac2af16392c9e3368b2696e72d644944b7187d61ecc3a44b6f8046005c1084b6d90722dae46b888896d31f3446c4b67967202ca5b2c7990d5d2d8e48687f296c30b043594247851e091c22f884190822d7e49d886a96bb0fac3d9875096b720d45acc92b10d92d5e0598b558bea2d4e3f9890d11a52d463e588d509db17bc27685f4969f06441b08462969b21b42314b4b8cc60b4c5934b498f62184a5a3c20d003208525a2c6ad09cd2d0e0598b41967a129259fc0b3167b221459dc92b0fe12ce63f88b37925620d259ac93b102d2cce59885f4928b251c4a24b31901a24ac4684b2f834a027a596c4ab16572344594c92b11092c9e03a81e5164b0fd41294b238cda094a590c887163f24344074b1d8d5213bc3504247876a089c1234b1b853a2c6633d86a6962f0b2c0ed806904a5) (ReplayFast.packedGroup 6 0x3a6e2ed8e99812605b274bc5db0ec93a56078837702453a4e2c18e918a8612da747c63b1d0d3a3610083389d1709d40f4824e9d131e646ec4e878a8a12da64cc41319313a161b680db024124a63768b9091b32364494810c9b930de46e44e8390de21c448688d70fe620440598e81803a353a63bc5ad18ed39fe1e084589cfb037c0094e7b8192004a25bc48b096d39e61d881569cef1e242f54e7587e216cc0ab4e738aaa030a738c66517e139be3b2816908fa39b61d5872a9cd7038c085493b8d9e18a2431c93b10c52ebe2d78baf1cd315b43074e6787e211ea732c213004e12a2731c2131a16234a730c0ef034e388a72fc5930c1139760778e149cb701f40594bf1849e2fc41294e479c8e02b2621c6d31885396636983169caf17440d78e5581e63832729c2c11ca3080410d4e4f88661d9a726c213003e392e05984c90155392600f82129c8f133c251483791a623644868875106e204c1098023021539160598e43803a042a720c63d0d7138fe1b88201066138f62e881af0c2138ee2158478928721d44a146638b5a198c2734e398db61c0a71bc0e11c6b1b642c04b3f804a007459f84a89c6716b433384e69c33068c70c4e318b5e068c3054e2f8ba2068c3064e2d8c2225dc3064e2b8f721ae2714c6ef1bf537561648dd49c4f0e343dc86390e39381e2c381c10f52173c7038ba29c4b06cc06c811e9c47176c70e4e218f52160c66dc1bb19b5387e2ed81ab1c3b10d40b64e1b87d211ea70cc5830a8616bc2e8860a9c2f06b40b64e158b0a17442c04e138b9e16142c04e118c7a383e16b821a9c1b10b40b64e0b87ce0bb2704c6d30c51381e26d86109c0b161438e4e038c7238062c4871c927324ec49c87369bf7161c6fd4dff8f52173c23e83a50ec937f629585ec9bf7173c2c04df986d20ce26fbc44502d9214e49588529beb07a40094df3903625026f8c42d01da05a26f7c329178a116a4aec1db12b937b6206833f08b937ae69080b496bf2d7c39b4de98f6e18e435c488b8cd2222a6f3c7950332379635484d501692cbe0608b2f018d378e3cf868d0d6126061c2897f8086088a4bec3eb062d25de26d84be92df12fc260896b112312ec44888af923e22bc2ae496b8c2a25fa4b2c44702d9258e02080d70239257e35d86bd0df9257631e82cd0445255e0fb82a3042525463d08768902f0cf44c0836306960d5c1b0881712a1252e255801b0941205e25e8957091e257406d895f008e004c03a8bc102e201ac4a5896b01e204846e9858712c625bc40b84bd05160acc15382230c7a25924b7c4bd12ee1854562481780ae14ac40b496b897a25bc30a8a9292c712f44be855b15c1252e25e894b0c2a26924afc4bd12be1854517495d897a25ac2ad8a7c92af07ac0f1895c902f00c405a87f1125622143f7893b102e12f4039807519ba12ac24b897f12ae258c2af85671bc30f1c0a14951897a272c30a8950930312f46f0898099bb33742544de1897a156c5734ddf920a220449286a70c5a18ac6eec4a10aca1bf2415c9031055136626f84d9002531be2a68c6e9bb714640cc80b09bb31ac426e86b69baf2db41074dd583b2086a6e9c58b0092048268fc5210062135c68f80ae9ba30a6c03f819900622d5a6e7c5991b9b24ec44a84d69b972d7c22f4dc98dda1c726c2c4951b09371e3768dc58b1a1c726e1c7690ec210e43954dc1851608726dfc0951a75216e194825d10b624ac4234dbd833a36626ddcb530169368e19486371b4621726dcc185103e17ca6dbc0971a752ede043829f09f62edc3534be583f60d44473c6370e0a2f944734db59642042a6d9c43108f936c63b685f49b5f24ac46885f49b5b2cac2f64dab84262db42544da98f261c126d3c4450ed52226109883911ae22246d2c4a7098612a26d1c90d11d53686327859f184d360e6c184fa97672ecc2544cdf86a60f0c66f4d9f8792117a6cec0ed0235366e15083c908c533461658cd09b33036408d4841857e21026cbc5450a7212fa123c3b5048d365603480c09b270f1439e4841812602f2124c8410491364668582129847308c3524d8f8b4217d26c6c5410a9a12fa5e6cbcd08c5362e61e869e9b130a2c3524d8799de233a6c2c081006213ec2548d83913a251c440488b87de094a3e6c7cd111536060868b3b816a203659d880c9ae735cc086489991a61f2626b87c9113135fe42b8808903f207c0b14d7d919e17d20efc1df044535ee20684589af3102422c4d778a7a152425f4d7583860b5403380c69ae72c842554d71813205b26b7c06d018d35b65ac84629ad7070c6b4c2d50189359e16180931a7535961f684809ac7122c6384d61860e357e5c9880a9abb05dc6adc3c308c535660208c4a98d301046344d5796ee12a26aac90d110d24a63e688128f8f1f1c49486fc9aa702040594d5182e232526a7c1930215353602e8d4b80fe02ba6a4c40d0651351e1b6811e9a8b1c0c62c81089a87235c4084d418c2613fc3064d3f8efe19dc3534d3d853e020c0594d3b818600040624d398dfa2dde5bb88869a6f1f2469ac80f0215338e0148ce3110134ce03380be9a631034675475f8efe104c3af84609a5f1a9c696c7f501652d665ac880c9a571cf45af84629a53345c1834d2783822e9a5f9c6ff10a32fcc4284d2590a624ac49e4b5f96be24e2691c0e10651)) (q (ReplayFast.packedGroup 6 0x1c6a7bbc4d50d513dd62fa88d119762f2c5e94f7383ba222a7b8c6d30dda1c5a5e9cbd302193dbe08685690e013db624284aa9ed70abc1094915869a24527b1c3f11ec53da67b48c658abe15946324f699ec23cbc2b085f49ecf1ba438a4f6585b638aa7b1c5b30ea13d8646988d11aaa2f2c25086310e093d7e3c985630ad217d47aecbf718693d6e0f08e089eb32ce41094f578ae21c7a7aacb3d09553d4e3b6873c9ea315ac49787029e9f03347a58f3c9be737cc0a14f4d987a1bfa458c8b1103a050a6ccc1b11b313d2e3e2880a9e931b643814f47925e165c064856a9e8b161479a4f4392161a7a7a0c7f101653cfe217847a9e7b03340864f3b8f1e1a7a79cc547017d3cde0b8810c9e6b0e2c3dd871c975f152c5d74f338bea2d4c0564f318b1a0e1c08f4f2f89562ddc61a4d7d8f8a35f2796c36118692f0e0d98bc29987330c25b4f2b87062f02794c7870e0d3c9e07181049e4b0e1c2c687189e471b6c38246018e9218043a74f2199de1cf278fc02109493c762a88f09808a12ba751c17b016539a62a7863b0959379e03683f304a5251e3c887068c2739a430945538c76154c2584937867a043249ac199055a02d2499ccbb021924ae145833d0445247e2c48649096524763d5871e92330ec40a149178566379a48ac1f50425243607781669207032419e8bc0920315c42bd84b291f7161c078812291e710bc2e788ef8dde1da2476cd4316d60424464c5670955219e24b86df1d4521964338864905f219c417482390ce208a3ffc8670ffd1fae43387ea8fc7219c3f1480790ce201a41fc867107d229646488a490ff232443f47fd91921ff23f0c8c90fc1231e46488c6900b232440248bb920622ea446c903111923ae481890090fb240c43e48b9923e22e2474c91f123921ee48f887a9053247c41448e5923e245a45ac9371169228649b88a0897724dc25d48e3926e24d243cc93710f11fee49b87fa8fbb24dc3ee48e1926e23ca46fc9371229205649b8814907b24dc41e48b3926622ca44fc933113d1f6649987d891bb24cc48c48d7926623ea460c93311811f9649987e4900324cc400484d9266213243ac87511b922c643a88b0912f21d444b488f90ea223a2b5c8d70ad513ee46b84fa8c6f243431b489d921a227245fc92b117d22ae49588aa8fa724ac3e94893928e224a3e7c9470f9d18de475863691bb23bc31b48db91da18da45fc8e90c6d185e4728616917b238c30b48bb91c2185a45cc8df0c2d22d646e86169167236c30b456b917a15aa458c8bf0ad522b645d856a915722e42b5455d916a1572452c8b30ab9228e458855c914322b42ae489f9156157227dc8a309f5227645084fa9137227c27d4897914a13ea449c89d09f5135e44b84d6911f226c26b44bb911e12ea446c89309751f6644684ba80531f6401447d38fa600a275dc4331d7531d61608c7492530dbc4944e8b85763a2a5f2c6df17c931460748c509d83038c7604ead856a3ab241bc033106d37fe2148dfe967f005c59f4dd18a5637426d0c5231b412ede28d8bb6994312f46504957805e255a709c6e91c2530560c28c14981315046044b4f8f262d3a5d7c1b9175d2ec61a98bb0977b01345de4ba1851e2e82783c0531e11076616481d898bf0dc462f4ebd856e3af22c8c1bf0b21198e2a486629bab0df46ea49638362258a712c37f1c4938a60788e289be3069c6f84d678356359a626c2c31899322e1b48c8a98af010c62b4b91870a2e42393c6bf0e4d1c9635f87248dc71af437146e78d7a1b9a372c6bd0dc91b3635d86cc92d7156c4b54bff8d920d747838bff0e0d3c6e4978c1e9e332f042c58f13001e15f42574f17844e096a78ac43102c93c4e2c581229b7736ec2fa4f1185aa02f2787c5730afa12ca786c10d101b20340594f0b98b20432784c58b1d292fd65fa87349e0f1b24067856a9e0b0a440594caf871232bc5e04f03910a12aa780c2c91d593be677c869e9dff1b3c38b42218432187c1104efd819e041277dc6cf15d1221e469890d110e252a649c293176503961a880e4912b135c3548c9311293be64878b6b095501de1f6807704a507660ec83e704a536be03f8d1e9997165c27343378672332c19b48859b5e22125eac34517a93bde1c48bc1001a16343208e9504463bd610f82bd040d3bce76f84be9de3009c1094eef83e60d041094c878eda0ec46434eed83e60d3c1094eeb897e3b6c2a58587194203bc71e847102453ba606b8ee781de0472772c0f118253b8e23884650ed13b8604180b09dbf162c7474edd80d6332276dc54b00d6031a76cc7bd1c813b5e32786a89dab0fa4769c0dd02ad3b463dc86b69d9f0ffc23f4ecd9a86243a765cc5b02153b2621a847c9d8f0bb419a41df86fa077a762cb31020d317e15e8c5e9d8710b40b4458f8f76163c7164ec182f601f40858ebf901a02b259dcb3b02153af61eb822d04953aee3b4876504d61cac1f8847c9d731b6c6704eb7886205aa75ac3ff0ed13ace5b684aa9d630b2c03480bc9d5f2ee412e4bdf987a1a822c8c5510b22182a3eac90d0faa00a2408cbdf10213ab60ed82229d571294754c4cd0d513a9e00a80b09d4b12346384ea3895234de5bb87048fe734dc3f94ea1973a118a718c5d11c6131d631e86650d66077410e827118e93a7e24b852909513a762be848b095d) (ReplayFast.packedGroup 6 0x44b26afcd5f060944be2cd85f4a25b16fc2f94425856e1092895c857064d44a6211842f0e591d3e3a8874f0f3a1cb2818c6d52061449e1fb8316a24b190431451238c8630e2890c38f1f06447e2bf8120a15b0704856511d8d8618a288dc7290ecd44663b68768a22f04b40b45115831a4202889c12d02d5444601e80b49ab70d5c6ad510f8c7224ea886c5a7090a135a7a9c6c31ea5442e3c186a8a213167c2fa51078ba610cc34887a90ecd441646887f1032a426405a51038b7e1dcc2f551018b3617c287fc0ef20d143f62a48cbea1f70fb40ab50f98cba1ecc87bc6b90a021ac287ac66104a543ce30e801299af335c19350ad8b0e0e343dd90ad173d43c62ce818f20cd22ae06888aaa1df07a444550ed8f061b1c38350eb83d201a444550e98cd2094a5f7c561186910962128beea13b1a44221909ca1cf069442050e5835621025fcc17917f1438e16181c31a754386215847ea1bb1cac3b14c678d92319c6004283a1ba0a0a86fc441050d43761438425045d436e35a86190d6d436662788d0a1af0b3c0368bc8a1ab1b543a84ed185b63b42864c5232191434e17483dd062143462cc85f4a19f10d43b450cd837e161c09150cb8baa37da864c8391076235448890c78bea431626886a8a18703bc63c50c190de118a6dfc1ab1b7d17be2e1817f0bdd42fe38a8627177542f62e9860ea177161480f50b98c72382285bc1b9210542d628586b6a1670b6c0f480690cc22fc25ddc06b177540d67588b1702e240d2839c069059641ca858c5850f421c72857c1970be930fe61f883aa15b15fc7fa50ab83d642a636a8628a14f05c45e4508fa11e041a190c4150641429636a8316a14708741118379040d38260f58e08a14306f484fc041018d357e6af810c995716346554d9d81ae2f025fdc3771b392e5e3be8bfa84b32e5c12c509d857e0a1a84dc19f1081426626484d30be9425e0ee8252a12b13d43534f678b1a3d9a849c3e708ed42465b68210a11f32dc409508d90de117a719c48f1c6541ce58b9073049d422e3da85b10c1d422626484cf0955421e0b98f3ca10b122443e88a2a10716c47694e73838639ca840c3cb08c541fe2c28928a0fb116c22c876d02e2184a83dc4bd018241b404f507980ce055a769c3f71da541de0388012a0eb0f640968073029d0a261438289056e08ba5bec0db16f941ce1f28230a0e303c4742506f881a1b74191506d835a3b6a835c195020d41a604c843102d9419e3c785f4a0cb3c3c789501d85324072831cb6b11b5418633a81f119c1417e6aa84a8a0bb153416d865f1c5536b66d684a2a0b7203c08250599086082a724ce49015d2f8e677873483cf079c5f150578fea1a9282ac2d70c7a3762829c3eb08f541460d08476a09f10b423f4d219a4202b2826c705209730f46804e4d805e1fdc41d8e4ca093311c753504797ee1c02822c76d0e39410e2198286a0831db434f503f87d20c5a81ec2a3042940ee2158696a073402c41c5037862e0c541b482ee9ad3010c6b450358762118a80fc639203d40ce30c84e6a0630fdc3a8502f874604ba816cb2b0bd530c66188462a05710d42ea876708f640a61ec83f10e55409e33582c903ba01da812cb2d0bd930ce1c58c32a0471ef416886610a9f18ec2a786b8a04305c4716501f8f6e1c7a80ec1f10cea084c41a8d019a021a82739c2db1ce535b66b6810ca03716143db86391bd2405480cc6af058e1a5a80bc6ef08861da280ac5cf0f4a1842639c6db082631ca808c587071a1eec8088610a0270ec433385ad0f5a1d427f8c3cb1fe140462bb8ff4a01f15242d687b10c2540367aa80b4916316a4458500b988e02aa804cb770e0d401e1b2810ca00b1b0c3e25003821a40062cb86c31e953ffe1f787509db3152476c4ffd8b0a18fc2564ffb8dda16027fcc5850f760dd47fbc6ed1feb1c747f9c61b0e313b6616b8ed89fe316a40a14ed98cbe3b627f7c6711a31322664482569fdb1a9c31587049fd703240a14fe983fe03a420587d30c620ca27f3c65f059a39027f2c485092e129a7f1c51f1ed93f862e881669fbf084c00e8b669fbb311c0594c899912084a7edcb5b08b53f662b384a69faf1abc16085cf0d2d3f561d883ff08f93f4e16b8e409f4715447d14fd181c21f3a7e7c4d3015d3afe016817b00fa3afc0824fcd80fa1f3a660c38119813f2e03e805b01593f2603f87ce9f4b06ec7d24fc78db61bf27e2c7bd0a9216bc0dd86129f870e243218f009adf06c46b74fc18c9618a27dfc93f0e793ef61e581429f770e3c4ae4fb985161db47204fb79b92081a63cc58d18f13ed637486cf0e313ece2cd86c50f8922c636283cb11613ec658f82129f5f04bc0b74fad9092234a123c403048d020e041829701653eae6328fa98b361b146be4fa787f2094a715c6391c553e961f8848082bb1624374879f0e2a188435c415b82ba056c3e74fa3809e02fa7d0c66f0fa13e7e36f8f9d81d20ca27cdc6751f33194c3514f9780660d945e94f798c7e15fc7bc8f0e9f2b0d7c15788369f2715a47c8c017020d3e3e07380cf020d3e3644385f49f17078436a865d0c5137ae02e86531bd53e265b1890b122d3e1e2fa8f8591a62d8c7bbc90b1eee3a9a7c1c38f0e353e060e7820a923b1b3c48e4ea79d4e02d27bfcf0f02413df637487189ef70b441274f798c4a))) (q (q (ReplayFast.packedGroup 6 0x179c44940778cca01da950c68f25354a7e1a9821483bb19844ae81dd059a2d8494ec377040e087294dc66105761aca94cc65d0f561ae294bccd50f6e49ca94ac3ff04b94a4e339878f11cd4a461618202a51f32ec44d528d925a355425342498492118a945c68b21b54a26320838f04454a1e3478cd2a0b30d4c1e082a120b1334e1698cd2a50b215c19152838c2a25c24c2c615130922ee5ea88baa50304c40a7527f894a18b4353527d8f020614230527b96da129293cc673055e1e5435352779176228a93acc3d1631259e207845892a718544b346358c2a254a047c40f011e19ec0c285c10f2a145c22f886f1092227412e8635117529fe53f896d8c2a25b255acab50c2a25d2939c65f24e30b647204aed95da18544c1526f839e0842936c3a90e5549ae146926983a2082a933c1f324b7496c1934e3f885638fa8c0c42723011fce3f99140827304e4269813ca4cb16f471a5263878a1e2c23152618c6212a292fc55910dd49764698b631d4d49363db924ca4b71f2c42f525987120b2423b5257859e2f2292ac5871c5d494e3308628a4a30a5c9274b8f8dda2e3a927c03d042549366bb81a90b261842925c08903f21f3a924c1f3068e0ca2674c58319d22f82644c28d044e3222923c84504b94276100909ca48b2ddc3815045867a4112921c76d21ed2e363208379171949061d782ec97e72fcc181523f899a122432d887f11ed42d62318b950605031685a80c49c8f2d8c6aa8e46a47b1f3c404523b8cc237a2751c07d1d4548e60ca85eca46f1bbc2228338a46b0e2c3d1847ea4670d8c0c4810a82cf06940b3523180b62e12917c1e106253bc600d8ef0a45b46fc466522b83c21b4c189522990da1162913c1ab244b0b5464152238516436a43ac87500513c560d580931e290146321805109614886377844521960cec3b2816f0346487e1d7812e8ab32d8c05945578ab212f42ab4b7b86b60a940e88b7aa43b3d34354521b8f6a16c430651f38b9a47ca90cc38d0382164c08f51838556460a0fdc40903f6097262dcc5b021132366bb8c8ca42f3434382521583e2084a909c5db0b0148462d79132a41f094c127822d07f548365b1890b1bc92c6614c8b18a4170b6c8e75209989e0c92903c1bf19aa4742902c4cb0945480e24b84a8a2bf1b3c1c5915ea4031ddc791496192c2185451846058a1a18143b451ff83de0a641094b998c7e12345cc51fd8bae1a2c3cf91caa3f718cc10851f981ce042a8fbc16f034204ba8fac6e923961d8438c84290e7e1caa8f9c7bd0a7a18428f8c68f23d943fe2ec81a721fd47be28a803d095100ee01d84a89b2b0b2c6ca4f6b83ee3daa70bc4411c2d25ee30a897a9c8b350c6238e44896b14e424d8589096a46b28f6c2c50f7a436a8dcd1b902c147ae31c87b723d31c5431086aea2fb11148be4e69891a39a27fdc5851ff5479e1b9847ea3cb14b401884a8a3c71e441a58704a3c31c5c8efc62121ed47760ed82c917e1476e33b87770d4d47663b58169025a1caa8ebc781082636e26ecc79f0d1a37628eac6a70d5213d43268ccb0bd524c63c183cb06c606244988946a3a701a402080bca3a317342c386108967162c02484b2a39f363435a5029836e40a423e51cd8b9a16140dc853f0c21251e1b18946a28718448a18608a3971ba43b451c98fa6226a8e3c5190b3a37f48e2d05f11a5470e0078003095d26e63c785690ac61c1c5fb9066929f162431f8c3884bf26e430a894e80db06e403680c28457097412f828f0455470636086bf073946fe33e85bf112546f63628787180146ee323879f0dd237161c78dc4a3731f4c41048978a32170444b51b7882219fc12e51b58fa224943814fed89523554594892d12123fb28d9c49903fa02343e751b18f2a42bc7c488d2a35f1e547ca90aea35b19145cc51ab88661da28d4c5670219469e06c91a5833a047a6d0c7891b412dee5bd820ca2c30fa48b051a3895a12d600384b4a3431594383519f833a445a8cec3e705a212028cdc5a100b636ea83ac1a120e903b60768ba8a1f706cc87d51998b7a160260cc3731831465e46985f4a32b2d4c27640b58a42017405a519381b62f028c8c5af1da9325e1648c96a2131494884518f8ec21da4214872aa31b313c3f8518b82e211da8c4c2c903b6086a5d5cbab000a38428c3c7a720a938760d785d51c3946160c3918380b202c28c0c1a1222d444e0d09112a2ff2f0407881cb0b0e04825fdc19d17f530be6178462a2fb1e943b4517b8ef61c028bcc4cf0169437e16090dea2ef3b1485751758d8635f25c0c5af00e62e028b9c201194545c60b8847aa2df1b241ab8c34a2db16e4273516b81b60c4c18b812107aa03c4177516987ce43d28b3c1871e79458e8b18122a2cb2e7c8b1c003023d45860d081569f6f087c15e84751f6d457e32091530f5e15c438b515d819204328adc65d0d61456624680490025455e33390d587d643528aac7ad1935454e320838b19394546367914f8dd21e5c38a4bb78cf62eda8a6c2ab090a16646f54b7f810a17045bf514b8d920d143835149834211ea770c1831dc1451e3748b90a28b08c41285141832a45028a1c1bb0b75450601c80b29973197465c513f9b0e1cda5b0c68f16c144f61e08300a2770b3487b5139833244de3c990d0a26b1e3485751338ba2161c30551318f02) (ReplayFast.packedGroup 6 0x18a29b5c093190540f60e8903ca6d3355c381509797ee13b20fac6df03ea2de65bc870283eb07d410847138cce42aa336c66d091e07a436787510e2618a2037c06f059619ac84b536781de258a9b2c2cb26054d8e03a82d326114d8616580430c822f0c127821d04de428a9afc0db09b13f9e2a48fe6807300e46a74bef8f262da463e8bef09d94d760268a10a6b72d2c1f985b8a6b307a4335806f26023fa476d81b9241d4d1e3ca93469f57145c4dc8faaa6af2e4c483535583d218a2201c40305cd4d4e3c88c30a6a318a43b6934f8d861c1a9a6c87308c54d2e33985132693124c01f8bb289d719cc36f81f5041a20c441d87d1122213ac9a153478a2e30c29a2c90b268719cc3535341987a251a99fc5d124994cf602081b112c603bc656533b8aca2ec299cc48f03c6422a5e7c78d0b362f3c23153378cbe123c85c414980d61534982865f091e4c9c273814901bd4cd62c385af036a035c305857902394cce24984a696b3118c5ac8106a663012c749532f8b0e15540df9014994f329c22d532d854e060422c531180824c42995c92f265316740c88b50a64f078c0218bba9a2f345c94f53258a9a01ac273532390a62ec2990c2c10d2d4c7e3209154a63b0a2c6d04fef8efe3fba211c8d3215d0cc62118330a63716bc70c8150a633033c6c053178f1236ea7b2c6391ec94c56806855f1b754c4e2bc916297d3036c5f44eeb80823baa650c04119414c4606d81eb1775322e03590e486630da464582e90afe0cc2987c76d21b54c360ab8155034204c26b0cd6102192c8e06f8df484330fbc59141db8712076c8ee824f04de0862428c85106054c2e6328c00a613153484f4c5d80e631725a4c5ad16914c1e5e58706a60b0b64981c043018d4c062a58e32a5ff02fc97ec2bf013d37d603a848f1be94bee03a866b03d2094a97bc2bb01394bbe1c38316a5c71e1c88a4f09973a02aa245c48b1e111f0e3b4876b0e521f0a96cc4f7016535e61478d78a59b0e2416b8222a2230a8c8884f3980d6011479c51d58a2e4752563c979158d2bc64c28af0934f25344d352cb85a64b328e3c493238d40d60219034903f05fc40f41dd8c7a0772047c29d011d46c629791b0a35f065c8d74fbb808e3eea639c77b18e53a0e0168e82a443161c97b4011808e0042723c5211c8d371e1bd8dc697b306045ec48bb92be22ea906c527241918162e98604a3eb03cc910519b8f4647d2722c02d1c8945ae0c7919aa20b1494882514d8a46453283dc37f22d52dfe28c8b7e9fd3152c83d4c4f989e3fa27d4c7851f5137ae1558dea9dbf012476f4e9d8ae63a7248bc523122d07960f292eea4f318d44e6505983a241628ebc51724f103162a080c48c8b170c8eb44b58c8a12d28f0c63923c144862c69120a2cb16348b24ebf81c63afa815c1a320553e262978f889fcb00dc7f24ec1805a3b02657c047195d361628a8d849a1f0d3c68752c18a464bea94cc37125c549f631d92caa497156c960517d882649f2751c0e92495385e0168ea2912f024c70b45d58baa45f2042c085112d2fae2948beaa1bf080486f506f869641ba808c1c120213de62b98f789e33012478c52378c7a4b6290dc639253146b60799236a26706ec90d4d9580863652889c539235903b61b980ec884f109c88950d7836e435a887c1a92265422e32e910e9eb719047ad404d809a439a655c37b19553f0e0dd908a9ee70b247b94fa380a63f0a758c1bf1f452f0e0218eb091e71ea44794bbd81b22f0a2c9c593177925e62ad8978929b156c4a6496d8ab625b24c2c55b1309254e2ad8952a507156c941497b8ab625ea173c6c105cd4bee327859f1b994be636d8636a5ef12f407781a9023a474489980d70f6216ea97ac70725e72ddc4a552f18b16012408e4bc5806a480a191c461178a0c8a848c94b006e07cc84852ef87ce0934129822d001240da976c49303ea36aa6c5cd8b22953bce2c58d970c7601248d1849b1de54bae6c68d3aa5d30d7c0c48102a5cf010c10c52e583ee00cc3eb52e3885e1e741648478a27718f489d52e19e96043296fc1910f1a16a41e5887110d6206c6778ff10ad21cf288dc7992235207e2e185ef01c6207a96ec6410716011c78052db808e0e3c5e04d4781e2351a175c2eb07c20bba4bec37f12f94b6616b90f8a5af1e1488452d5805a234c4688b631976390c05652d380ce004a5b2c65d16c94b4622f886f10d62d8c6778ea7098a1cf2967c7790dba1c0231ac55b0c6944e63c98199179a3dfe29291388023088c008800d1efd4b366c680690026044c06352cb8a72126c24684b0a59328d4963c55b12c14b163c887950efe2bcc5768e1315ed49fe3fb89110fe22ca493f4d1b833217c2182cd1b06094b0e4c4898b229e4b0630a86cf13114afe374898a80ef0b4403b52bd8eda1e043c6898b2566262295dc3b1060d25e630a8978929b18544a651dfa3be1c7a956c37325594ae60b8860ea56f0cf41ad835906822bcc4e692ad15294ad61ac810ca5671b3c7b352b18dda0dd419b4dc78c72371a957c615067a0d6c1ac8341130e18d44b892ad8c721ee46e352ab8b8617c2434c41108c221a43ad52a98cc23f4a953c68b0f4e436a8f9c58723e5397e3db8e5e97b30a6c770840f17b148460b88193031a06044e689f124222842952c4fb11b54a8e627889a8ccb)) (q (ReplayFast.packedGroup 6 0x1aa2a51c1e325115286267905897fb07a45fe46ab812a1aac69d45d38f4a174c345928b0c1e02de05b850ca93f1ef40e182db293b34ec28590daa93702bc26a86a2a93319d44de54978cea0a64a4a528b8f4a4a2aa4ac7d1120a3402421c8430419524e03e8175170d524681c8212a0870af4821548f838636da936c7ed0159441e3278a3a87570eac09742858a0614043d48433220e183423e82850e8249b2918c07d246152360f1948b85aa4b9a85ec7a92179522633f87d0a90f1934314547b855a3dac3c58d0b28f552160838bd797ae050a355c6ab0a19520e0b88610a90335545b5892d10721c14109876d244551fe1548f98a8fb016c75350418c9a4102a3dc86f222951ce66a9472a8f3203c6a75477812e3652a3ac35f15792db65b6924ea8e7025c28654718516339a768cd8d1da111ce16b863d03c6010c9cf8473043a0dc43478206a5330fbc94c447385ae18f40f180431b1a4e7c10e90db06e211cc6db8206a8df0ac410945dd81321772830c29920c136de1618db69c9f1e8c727546d868629eaa35c2ab14a151a63c782b12419519e04a80bea8cb2f2c88254638d162d92a30ca1713ee517e04a8d32a8bb36346df545b80ce276aa2cc7892211515e0f18043186525fe1c581e30c820b544bf54558f1230948844dd783ee375c90154538e561d92a28c68f14e5513e34790daa89b0a944ca50c78a46480c6aa8b2911a62424863544b845e0a12a24c7a30e2d511e0cc851d0f2a3e2415988d3288b426466e54438c72494aa20c51d032e46c415984d319b9494e0f49252a87f1cac3b5543d857e081c10f543b8316363aa1cc691088e1da2a1bcd55240550d633a8bb28dd71e5c3758716a867016c4fb54318a5e0acc0584f099e12118aa17c28b239d50b632e8abea857017452a4fb1855a3ec46a75429855e30faa13c081056602caa12c1970fe21fdc65d8b69021a158c8574cb78216508440984f7196d508e5b484eca84348f4085541f8a22274401b8353095226fc59493371212475c4e9541d8cce197c586541b8ace0412a0cd3a5176544960f19124a82f4ce4568541583ee0842a09c9330ac6157c9c749338a2213b478188d10ace24caa08c8d1197600b496a810d281f015c73d4ea58c7e0114752540d832e1e4c28b8f5f17de33144098f90a8170a9c0325409a80e27141b28a28a80f0d8c1b0825ea80b1e4c3c78abaa80728cc3c98a2896a324bc2b18b50a8033d7c66253cd8b8a4f32043c51b010d4ffe0798ba8a7fb3d1c383459187ce4bea270c049095d013e0df854b009e3c4c2bc857d0b221384257501f8a8639f631f80491d49152624785850a924cdc31c87b7203e197c9cc86af0d72189c374857b0aee1a5c8d18609058e015427285af1cf94fee2c3848f00d64c442a59301008206fc36b90cd17824f4c2bc800d0c96182c2718628a1fb01cc87e53f998b23cf29fbc583008a3a3a324cb9d1af1014e3248052a64319042c285490f6e197c9cc86af1c821ba499052ffa7da4bfa7f4c66b03c6152c0218d95059608841378fe8a663190c998405380a6087a9fac6e111b5425628b93910be2243c84a40d9836203645e053f386b61c1a9f8c5611e5d4fbe15880b29b3f0a9c6cf51a781de469a9f6c0ef034a458a9f5d1bf27d323342f853e7a37e22029f2c1a701de45929f1c4450e6e080439086950ed54f86247865f0c724c9448e85b8a7bf035c0398e74a7bb146425c803d23de355459488d30fe217cc96c85f509ee0a8c2ce806501594b360f1804725994f6e7308435013a4f66162847ea7af4f540b6502f808206f416a8c8b044240bc10353d58126080a817c42d1be211dc8178334a7a7151c78c426f84de093a9cfc63d273d4f461e18c30a79f17045db53cd912624929e5c28b163904960de804102494f261588bb2a78f1e9c23f52cd8c7a4b3296cc51125b217ca707c5890c921c72323c6471c1d4f161458b269c0318fc7004cc5821a3dd4409856119894f0e6f18206895b1b4c247863f0b1212b29e0c66b03c94efe31f85890e354e8624793a0a77b0fa49ddc0dd062d12b6704871b09ba12b29dcc2d527354ede37686410f722eac16b90551b92080434b85730ada10bc19a876508f20e9417653b5920a1aa29d9d1bf12094e7632f863b0c5100fe01f939ca68b234c1499344a76331947b084a116ee307a9d7cb2b09d94eb606e9326a7571ee431c8716975718f45d553a987d60c429d3c61f0c360c4a9d2c4f50be54e8e0258c70a74318fc9b853498ce6145c9a4526191a623446aa8bcb24c236a26cbcd970096358a9cfc2d927354e7628884a89d9b3b34083539b83c625fa9cccff31c094e5e2de8892a72b070c16a8480a7271b243e2539191aa311c96c85f0810f0a7c04380b2a15303840824c3f987e084a5f6c40f17da117a0f0c1e121514e3e0cb85111ae512b62bd84aca71b0fac79f538b885a11ea9c4c42f18154e1e375879f0e2d4e163c787069e9b476c3bb8f4ca7071e3c9a19381987a1c1a249c03d0a2a124c9b44c038f1e300a76ec1bd00823b729bfc67311cd4df62d687b526e508561528214a6e7152c9b94b8187d22e029bdc1711e794de636291b4a6ef02740b653758b361e147ba53738386184a9b8c0450a8e31c29b7c5430cbe18ec73487bd0aea1ae42378e2c9db7011476d536d8dae) (q (ReplayFast.packedGroup 6 0x257c754892f05160aa446a89531b1e01a44ac81b11791427625f8cf912c2078c020879524ee42746c789f100ce06c406b8bc91782004c145833d0906301a6c7c1911b1d427646988d11aaa242c5e5894b099a1aa434f829d0c5619c453391e315ee025c84e8a9499f301043ca82af2aea261c2c695830c2a1af4ac2958712b2035c4b18cab01c203bc941895b03e6061467c55878d761e5415786bf2a1e492c01b819125de53f2ac2c353068e25b4ac09282a5df0ec41e1896d03d6036c9775583855e49dc7558353068e29fc54a958181b632aa4b8c587097e17347c38ab515e2269c56381bf0082481c66a860b12e2258474a957d2b0232463d68c9125b5560625f85cd19aa182c2cb876d130e560436086150d761af435f928306961bfc493892519de215ca7689890f361bc44c58581081a03841925581930e12fc2e68cd50c161db493b8a95092e07fc36f95810f3616ec57a80670c9e2f2467282bf0cea299aac0c987152a1b7c1a586f115ee1604338840d01c2368aabec0410afa141c08e8009017d25c60df84bf0b9a161c66a860b240e1db402082af2aea261c3d687a10b76035c4b18cab17820384077833d070e3aac53f8aef1312262c4b8895b078a1af420981f31bdd261e5798615130d55d601b82af06c23aac57786bb0d7a4874a7c84cd125a53ce6858d551de212927c3c4bf091a52bc24d804919d2162c61c864317c214eca7995750ab655e42cc95712afe55f451b8a2905663e1aabfd40516161e5455e557d897e1234a57849b009233a42c58c390c862f8429d94f32aea00bc2ad95792ae21664a348b0b157a55ee7c49196a8d300bc2cc855b0bea234c685946916062aec0fb82ad06c2084aab8c1710332063c0c189e92ae22822abcc55b15f62adc5198afd15f255de3c89548aaeb156c4d689ab1326267c4d489af0f2a1664ab990672a8f234c468890b1796551aab9c171032206144c789912ae3035c07792f0a9e712fc2c5849b00922f8429d848d1872190c67494af12c22ad45788aed134e0ab43ca819929e62bbc4c386bb0d7a0d84a8f54f3805e0664156861515e60d8472694f31ed555be0f482d107da43d2ab6c1eb0da63112ab5c04b04454ad606792b4aad31b2c06788acaacf19846f15565805a038c7e64fbd8b4a064c066805b1f79558e2b4810c9fbf064c01681f71f620ab47ef55618db61b1437e555f8f8e24f2aaec0cd1e4d556e35187f51c2d556607181730209555e266856518c1555601681f706ca0ac47525553819e039c084555186be3daaaa7c79b1c59553624b81f7055e0d846d5504997ce20e426a9048aa97243c4978cb2aa930acc0fb802f06c23a9661f862b242d15462a88ea499671aa4680864d0c5632cc3145547855e0d84680862b1b51551690b883b0c562444680554381c605fc765502da05a480aaa0c1f7092e14a46d5553f8e721cdc3619486aa7b04fca07813caa77015c009553983d254de1f6807121e954d6111833d282154ce00e80acaa6305fc735552f80e2222aa96c8d50be554ae34785390c764a6a765c3650db63b2aa94ce451071549e3808e45125d549602e8b84aa4701746dd5205804a481267fccff2209548632e90aaaa3f393463e94f8aa3b084c72688390f9a45e662391790949418e36d867f20c52f360cb943b078e2f32444c1f7092e2222a8dc04519b20302a8cc0711ee5545e01a8b631aaa00ec8448021015d540635f86bb0b3e5404a2c4ea98a3e1bf44968d5512163aa44a5430583a20c12a8ac69f02fe19c42e55513831620dca1d551199ae3bbaa87c59f1dae33cca76550d85fa1cf2a85c0370e0624b46858d551de23692a84ccd5291d33d6a76864f19e9541e75384cd0f9a1fc42528b371de14bce28f921d0dfe13349794eab806e147c24b81f7042620e441d8b6b12223aaaa82c04519b23122875c2cf21d5540e0b88ea6aa03361ca7650c9a20a32ec5948d4f003a009472384a311a6132c8574bb58f2a065c01a851f06be0abc8d790c909a2132c7788bb4985f30bc35454ff8f223fb2a7ec2af0a3e118c4378d0b1aaa242c7788eaaa9f71af435d82af06be00d428f8791243a257c90b84cd125a009c6aa84a4a9f30d8437f54f7833200dc157924f29eb3934a79c8391222311c48b4be78a4e2f9c7265465a8ca1c02a78c19700660abc8648f6aa9df0f2c6954de59c9a20e44888c471bc953b632787328aa7011424685528aab15543d290daa9d705c442054e983c6010c61054e7868a29eaa72c0972139538e337867528e6298a7e8c07b1fa153861f6812ea9bf29541468a6ea9bb14f48f854db82e2029c7e89162a9b3081414354ad8a4252b2a6bc04117f950b6a1690f6a9ab133425154a1899a528269bcd371b49534e3c687811476518c51e54d18082078c31e82d906ee08746258206a99f10346f754cd8d8e075aa65c7f724fe244475454c9881237baa3ec18d28f9531e15782b1133d53163c88783157d10f621e872aa98701ec286484383a2210aa60c65314ad36ae01b8daaa97f0d043eb54bd83063a9aa5dc8cd0bd50f361e68842a9730d6c54054b7885e081aa5ac6a9003a52ce26a80aea88f00c4a2354b18ce22b02a57c049129d52b60c7805b19b93b5e29187891dad52ae04b8a68a9531f0c09754a7808206c403380bf1792025c16f54a5921e) (ReplayFast.packedGroup 6 0x3aac45e8b070fc2193c03088949953156c25f89a1008232a4564958b05160abca518a2a9773103c04486530cea09745dc86a8ab1716642ad858d2b16243c46a85f51b1e06144f593671415563e1a9834714f241c4547558b80822b2c2c686a91a023b5c32986710cea2b445238ad314c21b3c3cb914f00d20ae4374861d17921c6408994d69b7b036c1c38bc099530104565858d097e17340df920719aa1eb43d0860b0b762b4c03380d70ce22f2465592db17820a2c5478a2b067a07fc3708c3f0036339a0b3c9710ab612fc0b38485195226bc58280411b7a28e4ac58afd0b32252c6aa8b2911a624242fa8d8f02e206144fc8a1900ce21045e48a6f051619d4680558b8082156cac5828b053a312c537558b8b9a161c0df8cd52afa429c2428d012b0f243c5b5894aa14f156c582866f0cea51cc5374f2b81b63caa6dec55b160a125c0208485055e00dc75584a5067a0d4c1a38d5516522a1c54e88d31212036c07886a91782433426881710bea2bf2654c4850ab612fc4a58d551652234c4968909062a32a44d592c9008236f457c8d8f22de27d4541838301b136f6020855b0b0e06fc9038e9515320d2c8f187070dba1b14584879b160d32a62ad8ca905160aa414e9587214e078c0238dbd067a0d5c22982230c3a5634ac589a8ab1b1664833558b8ab6293c54080db29ad36f6023855b0e0e480438285610d921b7ca6790671b1e05c40c29589133626644c7899101e20ddc6de55898ab62f24034806713bd429e2ad8993143e28cc02080690b32429c83355878ab635640238d8b067a0d2c1ab8221296a06fc4cb82011335362e2ad870724021c1436286c90dbe362c1c1837714e935662ad89931ab22882654c55b0d523404268864f0ca618ac33886750dfa1c148f186c30d920cf46c58ca9008e533c8338d8f02e22f0406d80d713c5533e2ad89a9160229a4a728a969953156c51d8a1f14460fd40f48ca89b17156c6c58047296a06fc0d4899b1332036c0da917ea96b156c47d8bc101b629d26c5c55b132628ec51e879b240d0c56242894b16d620e459489091aaa24b42ad82af2a9a0d843548617168e1c1c329882f0d92075a0b3c9710ab63e1c25f89a1159e52d456481671456362c4f58d8f062a234414582a91796291c8b7806914f22df41c1861d2735362e020855b1596019c0d880d717922f0416582bf07060ddc5238a6114f22a3c32986751b150c562ad81911b1e368446988d115a2242c5e586a922de19343298a79148e0b7e1fa8b1682cf156c567859900822b2c10482af06c24bbc56985d72a8e419c6c78171030a27ac505806701ae03bc04a816702da2f245e0812d088e11141c982ef05be07ac1f983150c4a535aa5ac0410ab62b3c56584bf0b9a161c0df920719aa182cabe94b514563a5454781ff299e560e145829d29ef312c53054cf8ab62b3c5658a8f0dbe0d2ca6789eb0b622b4432786c52439533e5678acb151e1b7c1a584bf0b9a04cc2dd879b0e8a1d1c56986f1162e160452380e1078e533aa5ac55b15960abc1b092ef15a61e6c7148ad1151e193c36286df24394bbe0fb86710db630fc00d9494a4ab1b4c852c3f3062d3e2606b81b525b535c62c6837b01e2047a67cc3f72149309e26684cb184d260e2208d7092e325c47c384bf156a2bc456382b3006233e44c3858d2b0618547c4876d0f2a1e2c3bf8983249626244c592bf229e4e64792864106f629fc4b092831dde20e4623947d19ca25644ad85b124a93e2630a858d158e00c457880a11f1225840f180470c820e3c944821f296a155c57692ef12b2035c6558cb1040e15e42be826504c61432977c1990c82011c35f86bb0566168402d947d0fde2cd467794ed249644849778feaa96b0e3c320804703c61afc35d86150b1a0acc8aa94b513121fbc3278cef29da1cd42d583b1078a25644b680d71cb152d6a3e8ce512b2256c0da90c29f131afc35d861500620acca5a8aed03323e24a87886f24962624a7b833d06a60d1cac2896d2506001400183170dda0ec41f08f2508be25cc3cb8407131553de0cc8031056653dc5f38027003e13345a154b58d7e1aec30a858d00620acca5a833d06a60d1cac2896d2506001400186d3062e1bb46a38719076205c43d6920d131224fc3278734a96b1af430a86c100620accac3895901ae06d4a5a80e101e203bc941895b03e60c9c0c0920d10b952d635e86c10b1a3cc408f8a7f06f64a0c0f98eef107220c441d8c4710ae2444a5a8326ab0f00c40c694fd0796492c977558399f2261c2c6803124ee560c3b687950f161dfc5768af515ee480c36786e9229e2dac9cc864110720cf47b58960ab0749dc67c89870b1a00c415994cb28fa33944f88a1101ae03bc0ce92db023e258419e8eaa99f30acc3c88cf90d761af4754509d86960d5c6f9d28320e225b267cc7912aea25840238031056649dc24b94cb28fa27c406b8ce5142203bc0ce811b067a3fb2672c1811cb525c64b88f87097e2ad45788aed134e2b1c3ca804119f225840f1909d130e1634320838f2512087c16582bf03da081c18c80f10dda3a546558dc912c63e0c0b880c90d861b3c3e087530bae16042488ce50c2a1afc4a9924b12b2194c1e3805f0b3e37cc3994ce5a4ee22945268a671246194c33a86e519c942760208795097e427430a86bb0d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x13543278ea71d1a05c4023959692cb1634379855b145619041c789650eda1e543c5877f195245545684965a2420acc4b286a91592243c0cc8c471e4944860f1838f008e190410f858d0ca6291c3278ead15a2081c36786ed1f0542365658d011dae19c47c2cad122a22b4a792c641008e078ca3e8ea713d6015c06b91210c4a004a4b2c38f0c821634159915515a2193c354890f188e51f47c489ea880b163437982b30ab600bc202848512ca1db43ca878b0efe32a467e8f31160e2c2436786e91e4a4e64541837b15323bbc41c8b6b188e129467284911cba2852798c49724f63daa67ec55b067a0d1c9cc86ed0dd22a824b2c485005e1634159855b12ca185c4178cfd28fa33944fa8a1501de3e1406b819d1e6235c45418eef15313e1641c883b16d6244425286a9004252ca67ec7f10fee2ca459b8911094a1aa40138ef10ca6083c1a981d699ef156ca3e8ce513ea3b9c50a4965890a00bc159855b092e49fc75584a519ca0cf41a38b2912121aa426a8ea702e2458c07880ef140d1016017858d0de60acc2ad8acb03ee10143b687950f161dfc6548ad115a61b3c3748719067a084c41c8c4728fa33944f58965141510162ad802f080a2b242cc81992af52eb60cc81f7005e0acca7a8212880b00bc2c682b30b9a2eb419e8353068e563c53c8a8f000a000c36983131a8e0c5c174817103520ec4551920d141610148464bad959607dc01782b30426407461f883914c219bc3388c4715a633943748a0b088e254218ac167056625c42ad8f87097e0c5467b848500623e1424b8fef19fa12943b687950f161e445948ca916262c443f8858717593e1601884850566156c58292c9008e252c6aa8b2911a61fc47bf947d19ca2be44fa8a150b0e3b9e06b81b51dcd33f601884850566156c24b8fef24fe3464252947d19ca18ac33a8d55165224b448489170d5213543278ea702e23a340238f2b19fa2bf45808a6914263e142eb91d381de260a67ec0471e56156c2c38e951f0a2c4c4fc8a1919fa2c427c2c55b1fda478c1ab8a749d1b156c5198a3d13ba27fc51d858719fb1e6c4b24cf78566156c5678a2b0f2233dc56481991f0a3dfa67bc55b15961e441598cfd02e206a40da8a0b13d651f43fb8b63122221bc6808cf70ce219d45478ad314c203c41bb86ef08863a3267ec0470ab63cac67e86c914f133f62c3804715961e441598f2b1d2a29e454783570dbe344c90e892d0c9e194c5b18ad1148e51f44f580d70b6201c41fc8156862b0acc2ad8209005e33f424283150eda1e543c587910efe55e45888b051626161c24b84a516521fc45d6d47d19ca27e450c89658b622eb218ac485005e0acc2ad8315160a125c93f8fef1a3251f46728b130cea27e450c85d714de03bc0ce809912c933f62ad8acb2aee2b3a0b3c9710ab63e1c25f8167135a2b34020848519fa1db49038afb2afe1e343c0858d161a2c3c36786e9229e1c64320861d146e3e341458295054229b4529809729ae044c8e94cfd890a01042ad8cfd16161634a1f8a37006e3e341458295054229b452980971896474c57d81712b0f1664781543f8b1a1214020855b03c619041c794a3043e0afc10380f10dda3a5465585931f0605c40648afb200b1b0c2cc8d7c9f1b156c5818497006e07dc2528b6b1072084c1a98347150a41c454d4cfd890a156c581894b1aaa2dac469892d107233f451b803706c207dc5dc92f510ce084415086c30d8a1b2454d81cf14a62c3454283f501b60db418b4cfd8082156c67e8afb0b3245bc2fa8a851ab305c47954cfd8082156c5818587037e3cac74a8a8517aa2a6a5dcc03706c222220b3c9710ab63e1c25f81670eda1e543c587910efe32a42c39207134226ac4d789b11366121424b86cf0dd2453c79293990c8226641bd89931772266a654c55b15922bf457c8aff160212142c684970d9e1ba48a78f250e321904540837b14662a5c5dcc2af006e49ec777416792e2156c7c384bf02ce32a45dc8cfd05160abc4c98047294533f62ad89ab092e16346ac899303c6011c320838f043e07b47c689b10d9e453c7c189b30db233f27c6c4850c9e561c3544d598ab626ac24b8485006e3aac7f78d19067a0d4c1a389b30cde19d44cc899b0dd2175c4cb81eb0da6036c1898f2508860ba43cb943e977325c47c38167195212142ad84bf00822ee414582af05520a74a518a1f1ab201a45198bc90b3205c47c64bb9808225c47c38167195212142c6855b2b2656545dc92c915f2078c320838f0b324a2410f93ed057e285410381850dda32ac2fa8f83019240144674bb9808212142c6855b177216644a58d5511a617d46c78171030a4d9cacbd2db2186035c4ed53678ab627749b389fe977301042c6855b1466078c320838f2512087c9f682cb057e07b45098a4f177229a2acac0410b1a156c25f85cd037e481c66a87ad0f42182c2dd80d719564b6c51292c9147a07fc370849719f9564e02089711f0e059c65484850b1a156cac5959315f216644a58d5511a617d46c7818513ea4d9c50a5593806e121425c849703ee3aac7f784a506a60d1c5948b6b121220e4354820f09a2194c0eb8825118256448168f03030a172aac8c55b150241c454b558b841201044b884850b1a156c25f85cd037e481c66a87ad0c16165c2dd813301ae529c5e08233067a) (ReplayFast.packedGroup 6 0x29e26c5c2b1005e162c24680491ade3e2461c861f0c3641ec6c58b0515f22a0c3c786c906b645ac38389f5125a06cc06b8d0b25e23bb40788a989b1701242c5848d1872187c30d907b093612bc28184ff1f1235bc158802f03ee362c8908afd150e1df45898e61143201f40c18e4b0fe22cdc7778a9d01e246963778580a2430ac4017878f0eee2a04580835b1cc2084c509883900fa311c057805700b6456406b89f29b1707dc024858b091a30e430f861b20f6126c25784ff1f1235bc158802f1b162bf4543859922420cf41a08a9d01e23c4c2c08171034e1bbc9068a191626234c955512183ee0ac40178213203a20e441d8a6f188e244487f86a914321354a5e4d8b85623444540859922d6278c0d980d722b24bc402b80ef1b76060c5024d118d920d6c1098c3f107618ac688414f829e362c4d08a2b209b0104802c1bd1f1b0b541c48bc100122f226c5c58b091a01247c38c390c86264a0a7cd8b03ee053c2c6838d1f12268402081bd1e4a049460b8a790012035c0788bc913d62a3c14582cf0682291c32981d100be0f327c4c48d295d362e5658f871355053e0fb8d8b029e3a347c38acf0f1e2b227c3c0410b16123424d8cd9095d3a364d7878f1351053e0a789a1159e2b2402081bd1e4a29e4746828b054a2f240348a469e4b06f40208ee786fe464a746c5990d920d6c9c29557125a300468580d1041a27ac0e890d7148d053e2c5848d0936012461c8be10c3e186c28085030a7641ec4d789a913321664364835b270a24b44978d0b11aa56340b88e8d054a0a644ca8997084a43fc098899102f2263c06b83ed00e2053a746c35b0d92555c1068c0103a20324068899522b201c44c74d8b8382161c6b789a1159e0104626920717d229843d48a7905322b4c1ad876d25dd35be2c3849b009214dc5f04cf7897e2b1c93b858b091a126c0248c39295e2f8467486430c3e186c4c385030a762bb44b0907b134e1e3c01782b103ee29fc1ad92ef04262bdc41c8e61188e284403e81831c9532a63ca8f0297f70abc242879106c225c60ad84a11aaa2ca4496890902cf1c143158d0082b718b4318904c823725c42ad8f8702ce2ae455d8aaf092e121408d8031094a22045948b6b121220e40ad858d193628a40f180470c820e3ca51821f051607b44b28bfb1f062adc3678ed7157d326e55c8497056207dc927833d12ca2fec55b8ed7157e1b3c38c876d0f2e52c46804bfb921a1db49cc496595721b6437494b10fa1243655c86a91a02193c3388abf15821b3c3d68f7c82b7156c5578ab9092e2aec2428031094a2ca43f88d55125a234c55e815b1452011c4868ab72afe56340b8818f03063cac4f48a0914ee035c5fd8bd5151924362ad8587062a240e0b881a9036a28247e589e8862b011c2ad8ab91e563a5453b8a8d0d921b7c1a2870282b7156c5578abd1572125c55d8485006212945b58839165224246aa892d04120ac40fb924f0c963bb46eb833d06b62a340e78a7701b6056cabc957f28d232cc0b880071781056e06d80311572125c2c38d4702e206a45a1807d1411046e4b8855b1f0e059c5578485097e267c020811b0b1a056c51481e30c820e3ca51821f057e081c07886ed1d2a32ac6e485931f0605c4064876d200a2ada0adc4bf12e2059c2ad8f87155e046c2c6899f0082121455c8497157600dc25288811aaa2ca44698909062a2adc2cc815b05160a9414c8a4514be01a404b8bc9018205c427e84ff0bea1db43be878915822afc37486cf0b02112e088871882b72ae40fb80370b1a222476b833d157e4fb43678a0902b61db43be871908771ba4560415b892e431c0ad85ea862b082425f897102ce156c7c38aaf023616344cf8041157617349038cd5037e1db43d6860b2b1616ec1458d6f294d046e2ad899f0082121455d8abd12963554469892d023628a418a8ab70b3255fcac681711e5629dc36492f5120622b218ac55b1452267c0208ab90b0e481c0df876d1e563a546c58a77068a2a3208dc4850ab6252c6aa88d30082046c14582a50532291452f806918962f2418a8ab6823700dc242855b1572252c5b588391aaa234c0208eed11122a3419e835b01e229dc86680db156e046c18ac1712b19059e4b8855b1f0e12fc0b38315159a1214018843b161616342258a370c820e3c4868afb0b320664781878d0eda326c586490d8ab616342258a37008e528c145803112ca1fc45948f6c889700c4242855b1606125c15681f71f1a12940018b2916d61fc441c947d19ca493c4fb8a17067a03bc8d2443b806212142ad8b03095622046aa8b2910ae234c49687f11efe2bec2e68587080a28dc0238965053629b421d89f701ae06d408e8f2b1d2a2f040708a8515360cf48a5844b03fe321221dc55b0266063402d80ad00f601f450b80ef035224340b6843b025d25962c3855b28fa33944fb8ee7142d10161568bb8862b059c4b88f87097e0acc18a86f3080a2594242803119ee1db43ca878b0efe32a479292c9092e129459487f128fa33947464f258b1a156c320838f1b8a45543748b1499ef00c4242855b1e4a4b2402394a319ee2be42cc81991ba2453453582b514a133de1c78641008e1634159855b22aa33dc58387f70b4a193c447805b1f1227d2792c031090a0acc2ad84971fde49fc252947d19ca2ca448489170d52)) (q (ReplayFast.packedGroup 6 0x284a613c485129635544968ee7184e2a0c54c86c906b60dcc9c288fb15f1309e242894b16d620e459489091aaa24b46138d8a9f1b053c158803124ee125c7c681c103662bb4826d4ad13e13e3693b814f056200c47738a7f06b62222455c76d0f061ddc5b58c4723a2350457a8af7094a140c2d88e61099e27c450881751d4d106e455841b1b3b011c02089928837046c4558d9d083605c40e081bd1352264c4d7858d22a6528c98e89b0883712fc67b841b13263bdc4d7441b829e121425f8f8d259228e41c693e5182e2f044ff80f1001228945e4894b03fe0a2c16188811442211433a8089083609726cec11b029e12fc4558cf7090a252c4418d551652234c4968d9d0382478a6cec4bf023633dc2428ee71b3a264c4cc83890d922f0406480d70f8a169c4c74d9d9212121408d84bf1f1a4b246ce828b1792015c0348067143e27747dac65322193676379849f023612fc6ce8f7d17820024007800d17920b54519864b0f1e32ca7bec33d0712301c5194d9d897e17342c3920719aa1db43da860b12e216ec19e8d9c99ef269c8268960972f00245e048ab8236053c25f80371156121467b80050006000402080071356125c25288811aaa2dac46988391efa26bc2c6838d27ca2644a578171038226a42cc8f03172e1db43c489b31f6a26c2a57c38d27ca264442b89ab03ee45946b880e113363a8c4cb8c4313320d0477782a5132a3af44ce832185ca0c827bec037090a26ac24b84a516d620e459489091aaa24b4104849f0de6192c84889b124fe32cc7be81c11d1949fe14582a511162652848c4850c9e1e0c3628ef90c561bf27bec6f3135607dc77682131966266c19e8e8d01e2161c8b14cf7890a33dc7be8b0513560e340de8f25182e2f0454180f100122a645e4834121220b3c0e88a509efb33dc2428037092e07dc2528883110235545b588d3107249fca1f828b054a0a64a5794b302e206f40d381b3135226bc4c789910b3217d42c6838d01a22e5c456876d13661b0c7be54b3893e51a41c693e5173e2f0407085790afa002406b87cf179201ec4d48557131e26444cb850d02f22e5c34889b2a8d326bc52a806928d152bea5781bd133226bc4ca83810da6036c0f354af9dce3102a1fc485006e084c107833d039e50fc77782fb03a20bf4a5781bd135252c62cc87c4a95f2f040049469173e03c44cd9257148551a64d7925714a950fe95581bd133226bc369858d20f54aae7738bc1150e26640048c1727ca2f240708a0505861f3c0448a5aa4ff42b44d78c4d240e29bc3b686750532346267bc485006e082424f86f30c9612ac6aa892d19ee26ac7928a830d920d6c97a93850eda481c57c4cf7890a00dc2558b291212355449688d30de633dc8f18d8b05160a947738c410d920d6c97a90ed270a3a3493dcaff24bb43ac5274c41933231045204d8b806e22246eb833d06b6073c6c58bc0a3c705c40de8ee5ab1a26a26c5c00f01b632cc3c78a8099ef121401b84ab16d620e46aa892d0382161c5f48c27053233dc364835b0e064bd436f876d240e3b944cd4cf79332313452d4c27806e2224776833d06b652d2455c037097e49dc4d3849703ee01040de8f2514fe309c45589870b1a0e3460b93e5024a03840788a1100122a545e4834105861f5c0448a66915700dc1ad88ab2a822bb2613c28b054a2f240348a4c915731349038a670eda40720a7c4bf19ee053c6c588ab1456078c1c48047184e2b3c2c68ff38c82528c7db8ef6984f011c1c4814f1fe62b242cc878f23c6497453c86c924f62f040b881b3184e27ac0688d7ca4f7166406480d713d6063c6138d7ca4bb3fcc5648047177a3cac4f5817100b64974ac651e38f1e2b2c023838903c60a2c155829f044608845238a610c32186c10081e521fe2a3c53c8a0b0dbe0d143648183137231947a84ff39596011c1c481c10b0e23ec7958bc122c62a3c53c80c901ae038407781ff0dbe0d1436489eb1416169c02d817500fa1c0c496892f124a2d8c40d88572306050c1948a4707620ffc92c48ab897e162c246849b009235bc2578f89187213fc321861f0c364b2451c8a3320f61e3c51186c911560a7c51090ff13fe060cac688d117961bf45ea86d9191e2892455c6c90f1e16647f981710366563461389dd115623427f9c6c900923fcc19e83451e2603c45124ff38f1e1664aab8c01019226e4978818301de27fa6c5c4bf19ee053c6c58ff30eda49ec00191e3159e16341c6927f24330e342c693990afe48628f1c76d056200bc3c787830eee2b245688ad3038217342c391d1226613f428189eb1c52398402d8a8f1416478c776527b8eda49ec567858d071a42b493fcac90efa1e245698fb515a149ee3b68acb03ee0ac4017878f0f061ddc5648ad115a607042e6858723a244cc5f4850313d629e4730805b06b6282c10991e380fa05d441c8c4701593fce25f8cf7029e362c56581f7056200bc8908ac90b323fcc5678d1123c629e48b58005000600041bf89eb036642361f48ed5062e1b542da4ff3871a4f94505807d0306483472588d30fee17c448885c315a61ba43d1858d1fe642328f1c2b122422b245658d1114f245ac5de89eaa24307042c391210006478c567838d0f7645942bf9398a3c72b2c6888a791a8e2a3c36f834f242d44862c381c1159642b45f48acf1a22) (q (ReplayFast.packedGroup 6 0x2cb6724916301e24a0c1a78b2c9c930cf41b98b2d2505309e1b988fa965b00bc35e86c103e63bb441c883116d6311c42b84a5064e133c00e80ae91570ac401780491ade3b9c5768a7f0f1e0d6c37f841ba43a24b426a8b631a16392218dc6bd0d76156c4a68cf700823c947c38a7f158e0d6ca85828b054a2f240348952829f046c0a7841b00620c6c4558b2d02e207046138aef160a4b2457c92dd229a2942613c1b3034e05c424b8c27008e32ca613c1b3034e05c48a98031184e12145b3828b1966528c4fc9231143132ce01889ff24622772613c961130e078c32094a30b1a3eda596c14f195e309c5828b2d2591309e24291530062125c25288811966000c0238a3927ca45946b889ff01c2309c5124cb38062121424b84a51aaa22048a98ee7178203240048cb305160aac7aa8f7d0b3222b47e68ef7150e29543658f7316213f3651186cb24b13df67be8afc9eab161c85688fb22c62a7407080ef03fe3f3450c4cb3a2a62f0406b8031090a125c2528b290fe222046598f54a2a70e341c48a389eab4c7477b8a33295a2772659c587215a3d5406b8cb29efb3bdc5194cb3947227e45d3805b01de3a9c0ba8a18995f25844c38b2d808e3bda455c11b029e106c01888ab02e207040d381b3195e125c5778af9090a2cb4ac64caf806232bc24284a51aaa234cac689f32462284a657c031142248c44f848ab8236053c18d841b006222ac14582ab053e32cc5778617259229445358485105e078c1c480471e5632bc62f84ab03a62f0454186191532220c06480090d920d141298b93257532ce0a78031097e125c6598485094a22046aa892d21223df40028001008e454a7bec92d11a63b9ca578bc10192002400680d71efa49641108caf03da18649368c5f2aee43fca7a957b80fa03a43e75577952e27940c7958ca4db2fc451f5259801a00248a9ca3b1116287a7becbc101ae03242c388fb22c6038407794f500fa1f3c0f681ff04422892659c4bf12c2299c0f18389008e088462f90ff178207b454a8a1101ae03a403e89f10f9e016c0ba926c9157046c0a7831b083600c425f88ab090a12ac6aa8cb325920e240238f2b17822a0c06480d70d9227d46f8c5a7115932ce3798031093e32cc6f88005008e001c3259153146537c62428f7d006212ac6aa892d2122125c59487f116d63b9c5e080c901ae55dc07785d921fe458c2b88df103fe1b7c46d866f0ce219d45398a71219f1e748674df1aaf637c454b94ad13c937c62168df102da0cd4097807b074602bc92c805d00b6277aabdd4c3144955de2428031095635545b394f5030605d44f94cb3806212142558d55125a424459489090de6127c2e685872aee001402380070c9628ec65987b522661ddc8e889dd147a140c02d8e61201a05d44ff55778b0e125c24280310956355449688811dce3d5406480d7295e23ec8b180e101de2d9ca7a807d02ea1f3c0ff89e4a9eb276c50285a7297b1b2445654af867a0dcc1c48a2514463e3636f86c90e053d565e0811d06e60e2407080ef144a27fc613c1ff1f9922ae018927712c2125c1c480471782035c4f8805b115652b457648ab808e0e242c388fb174e2a5407080ef03fe524c508431b8236053c20d8031097e0ac46138005000622ac7c68485063605c40d381b316ce00847aa80b296cf00c4a5784a486370ac4018831b160a0e349f28d712432310c50a8a9915f22a0c03e818316ce3bba18dc2b1041200c424b81f7094a22045b58839249e0cf4a5e831b27ca45946b88c4301c21f3c03e8a070682281218dc33d0062125c2528881108a2bf4a658a1901de43fc8b18a6f040615c433a807f27fe1f4412e831b1539532e018807d03062d0aa61d069040603b2a5ec58722c6038407787cf00fa286490cc7bb24313e360a782b1006212fc93b8987092e07dc1c693e5142201f4a5e8171038202cc5a18f8d15d952f61c691651ae2038454a8c430fae0d0453f48ab984e001c00180050236053c20d82b1041200c424f84bf0de6192c4558485129622045948b6b0fe220e477694c3296a05c40e081a7016652f403e8a14a98712144a58b2912121fc4104849f0de6192c15880310142161c2b7856d0aae52f457c878f17d6340426a866f298602baa5ec485129635544969153111242441ad8aff150225f636a897ca96b478c54c8373296703c48b151e38062125c0fb8889067a458c07080f101de1f3c03e8a0691570ac40a7803124ee454c57681c11155454e3c792031aaa2ca44968909196522ae2c388ab067a0d3c8b180f1152922ae2c3927703ee053c24b82b1006212fc9278eab115620e2613c11b029e106c1588031184e454c24291e3092e2e7c2528171034e06cca57cb2916861fc403e8ea700b6276a8f1c48500622c141c690ad27ca2be450a807d0306252c59e8e4a973f3b9c2428031092e07dc252888116d620e4927833d1782035c8f1931d27ca2e7c07087cf00fa276ca568a12a63b27e4a568afca3c742b447d8a871dde2a728a9c14f056200c425f9277130e125c0fb838d215a4f945768a1100fa060c7258b431f1b1fb43fb94cb099a1f3c488876d0efa1a8c0748af70cde2a542eb8d8b885e472a613c11b029e106c15882090062127c379864b1f1a12144a58d5516522dac46987f110723bb461381710382069cac68e4b00fa) (ReplayFast.packedGroup 6 0xbc7918ab915960d841568485129635545948b6b11a61fc441c8f7f19ca493c7768af9142a07bc54c85cd01de260c5354f23805e08240fb8c35092e121425084051102355442288d31e460cf41a7835b151a29dc07880db1a8e161c2b8856d156e16647be820314be0ce403f829707fe532c12e8a090cfe46b45604f7d8d1e260c50481830bea1db43bc901715813c8e01781f7186a121424b84a116d620e46aa88d31102215c20282091112255c928828b148a297c330868f1e462adc2cc8f7d0eda1de435a8ac109fe3ede2819017151a081436f828707fe111c1948f9d81d228227bec8670bea17ac54681830b7a03c44c18a089e4714f42c390151def520436d8ac0986b3bcc5578361055a084c41c883b11aa31f47bf8ac90a7a161c8e890150f621db45698ad10db61b1437f40d99872046c25f8ef701b226ac9648f331ea1036677980d9133e26844c98497090a011c79584a1133235541ab86c9125a30d497a89a90eda14f48e840d99de601047998f51145628a424b848509423554469892d01b20cf41ab8bc101b6288a06cca2900823c8ca018a330e0a363c8b786df13ba288c512836d01b13c8e903932f0eda3c8c51e4f518082078c16c863d253a4e7a77bcc3902363bcc25f8ef715722b2c4d58361090a00dc4a58b6b10723ccc53581ef052a084a799c2c7012e4baa77bcc3902363bcc25f81f71dee267c4d08361092e121401b8dab09420a544cb868f1e6626a42cc8793205a3c0c43385bd030a266c8e989909e6714f42c3901529021b6c4d94ef783ee30e408d84bf1b1a010477b8497090a00dc25088831aaa2dac49688391e660a2c9758bc90a16025c02b800900d2436c5e0876d067a1c1c10885611b9a08ec5228295147d3cce24b81f7177236ac19e835b1782036c53b4ef78082046c6c68ef3097e2abc1b08ef7159232bc145829529ed3bde02085990f263bdc4688bcb22de335c8c98a789def363c2fa89eb030a3aa603394671415335e8b78da914f21b7c1b68a8e995f01046c68ef3097e17342c392070c164cbc3b687b115a62b442dd86db0d8a019c37f8bc9017e24b4163807b109246dc5304c3982363bcc25f8ab524ee2b1c61c89a7006232bc4b081e30c7a011c7958a7f06ae335c14582a7044629341bb866122762a54724c76d10cd335e0238f2b14fe0d5c7798ac70062125c66b8aed03321e4c930944499af011c7958a7f06ae14f42c391d1202a488474a876d15ee284454a86db082606040ff80e919d532be08d8ef3158e30e44d3840524ed30e608d84bf008230e44b081e305b218f49cf92eb043a0ddc04b82069873046c25f8c3905160a54975809714cd30e608d8ef3158e2ee493b475d83d6036c4be431b8d920d6c3818633249d053e03492568237046c25f814f15e2261418d8b0b0b1a0e343ae8a371157078c0238ff28ebb2c0c18d8b0b1f122b3424b8485071a4f9450b803703ee1294441888116522dac3f888390eba01f43e780e122ca05c40d9943301591d7658181f716163e245668497071a16344d68041037a0494856943f00120a2c5e4431b96060c6c5668485092e252c6aa875d146e0e240239005135a00c461c80471e562f0454280c901ae1b246f889f68ebb0c6c5668b03090a252c5b58839092e00dc3ae89ad115630e60b881a70366285c91889f691570c6c566848512962dac41c875d135a355449688ab150a0dfc0f580db1dce000461c828b0546294c0f383e7190f18841294c399606252c5b588390eba26b401b82091102125c7768a9b296a03c42c385710ada2beca6194cb142d22ae58181f7006e1b241ad87070e062224928876d0dbe0a2c5368a9b0856479a3aec037160601040de8f25150a0d6c4449415051607445e4806914a50c6e2c5848d093601246b784af1f0e30e46318afb0a0213fc28189ad0c3e186c51b859920f62a14364835b06360dcc07891631ba616040b880c90db21bbc7a88b0f0ef2319218dcb03146e07dc0178a9b040a1b7c381892d124a342c42b821305160a5c53690ff050e285c1ff8f9c829f046c25f814f0ab6185435d86bf063605c40e081bd034e06cc57689a712b6256403e805b0b4222ac4c3858d071a3e245638031015a1fb43f7894519de1d74643878929d9321e30a855b249626243d787188ebb1afc35e86150ab61bb495f92830efa170c20e875c9157156c18d81c115da18540d989590b4206f44d3805b034e256c03e81710f1e22ac9638c63158e00c47994c63808e162c24691229157156c18d81c115da1e3c30a81b312b216840de89a700b605c401782b11b750c6e2ad831b130e32bc2c6838d1f12459456380e101e200dc94188ab134e0ac4596956d12d92cb60f986bd0d820d04a8848ab83e61af4360855b00823c940928a7f00120d045e48327051621746858eee86371af435d86150ab60c6c45592c70712011c7958bc114fe003c06b895900b62cb45638031190e2bb43c7818f0b42318c37e4c8787122f0406486bd0d761854360855b0b0e309c5d3928301c203bc1a2895b00fa05d405687ed0fde1fc442b8b9317960c941818c870dfd2cb62c5912291570c6c35e86bb0ab60ac44558ac7165a161c576878f1d512cb601786bd0d822cb401380251c92458c0789283069e335c7764e49804a009c35e86c1067a0dcc7788cd72505)))) (q (q (ReplayFast.packedGroup 6 0x548db488f8c721ba4345879f23d120fe3db920681b301e408d8ef3097e2ad493b8ac7134e261c0208639016e29341f08a7f01b22584267c2d92945036624b81f7006e03621f0c58d0da6036c1c3911f0e3503661508353042620e45b594a1094902de33082d300d2302203cc11b1de612fc06c8171016e0f842678079155e28a424280310c7a252c6aa8b2911a61fc44818ab70b324b5c7818abf0eda197489d90f7148a04fe14580b480f3133c1f080b701b2046c25f8079027e00c47b68d551652234c49687f11efe28cc0f1863d008e08ac14582a70446293c1c183770cc244ec5408cd7152d08aea3e8ce513e60674509413f806212140b8811b097e14f40d481b5111e185c9648a1513ea20fc31e804703ba01f42d3805b14a202b469083c70fda1fbc3f8864d0caa211459a8b2916c22c1c09f84a314d61ec40948027081e1abc337822a911f00c424284971eda2d9c59482a70fe232cc02381dd13be3f2c5004079899e0f8405b80d902e2046c7798a2b03c618f4023807915923dfc4698b63111e0cf44ae8223148e0a2c02e8ea6911f3dfc4688bcb0f26011c0f187070d861b2453c80db07060c5c11183b1051644e203cc0b702363bcc515804703c6133c1f080a101b205c425f853d035206d40ee89eb148e01e42d3805b054e0f1ca3e87ef0fee2cd40a180c90ace0344009888f14f2189432a8383245e0c5c568917f05d5133e1f080b701b205c408d8ef3156a49dc5638961092e00c40f1863d008e133c5768793240635548f388d3067a426489b51e78f26011c0f18031092e219c9308a9521320ddc89bccdd1fd70a2c11144cf808e078c08d8ef3158e00c493b8497014205c425f853d035206d40ee8a1113e2293403c807d00b60a9c1e380ad16861fbc24184cb166a3fac00943e1816e036408d84bf099e3bcc1f08aaf133e28a42428d8d05b24e7c7a8894b07060ddc3478d5514ee2a3486d892d19ad0f8677983e1134228ac5ea833d273d0f860b884851296220c6aa8b29166a234c49683e1226e3ede4d48a331b1a0b649cf8f5107060ddc3478a81152e436c66bc76d22950f860b8853d037e06a40da89931322263c0f1804703ba169c4ca83c700be44340a1813f0caa03240688129136226644ce86d507060f8418b4bd582e23bcc4d08a2b1b1a01040df81a503624e7c0ee8ac9141627ac1c18377148e16643c98a79151e0f0402f80d1177d133e0b8811b156a49dc4d38961037e06c49cf8aed13e20e0c1bb87930b4229fc54a85f517ee2f5205bc0d902e2046c77984bf016e335c2678ab915960d8415684851c9a1f344a544cf805e028410481711de6133c19e8361069e0d6c5578a8d14ee125c24281eb01b612946aa8b2911a61fc44818ab70b324b5c2fa85ed157e1db43bc85bd0daa2b0418b868b202e0fdc10191ad0395133e0fb802f041205c477984cf155e125c24284a5111222046aa828b052e215c4698a5f0d1e3bdc55b85990bea17b43b687790b7a436c7db8ac09def14f49458ef6899f07dc0178171055a393410987cd16d220e47bf8c4719ca392c7538021099e129456481a91415335e0178ab524ee2b1c1b082ad03ee125ca8e4c39899e3a9a05bc0d902e2046c77984bf187202dc55c8acb135612140df894b15f235542cc8793232d02de0b88ef319ae0d841a7835b155e267c5468a77090a00dc6c68041037e03c47428ab70ade15b42cc8f030eda1de4560868b016e436a66bc1f702e23bcc8f38cd7155e267c55b8497090a00dc6c685991b563c0c145876d0ef2436c3458ac099af05c466b8497006e12a45dc8d5505160a5415088d3226e48c64d48a69149e36340208c4899af05c477989a1159206c42cc87931ebe27ac7f985f518ca46f436186c911a22da45688a79179621cc32e81eb01b636a466b86db062e2b4c1d8868b0f3250bc5a751e783ee3bcc29e81bf133e2684242803709562ee47e6c28b052a4a2c4cb89b31efb1a3c791c6db290130e606c811b1de62ad493b8ac7134e0d8401b81bf03622bb44f8879324c2363a06cc11b1de612fc61c80d91e463f3455c8acb2592121401881e3008e3cac54183570d923df457c859903323dfc3c988d3119e35f46e88b631aaa33bc0688a6b094627d41608021016602b4153805709aa2944330825307620fe439e8b069efb011c7958a830a7a17342c3860b23a21ec491081dd0b2e1db45838a151efa29427e6c4bf023630e406c8f231eba125c24284a11aaa234c7e6833d2326479c5148ab7008e3cac2cc8bc114ee0324a5e51e79efe0d5c5198a8123a7011c7955193867a12fc29e85cd0b0e182c8e887b122c616ec07880d71782011c514834b14493f367918f5d090a125c2508d55125a220c7e6919314522adc0238f2b0b3229dc36487030f8a1b7c0648a8d06ee2f028c9c4851f9a125c2508b290fe2355449688d300623dfc519863d008e3cac54086c925ea1c0c3b687870ef61b6436f8aff16022a5c32e868b0bae1da422290f714260a2c6724fcd892e12846aa892d0a7a161c8e890150f621db497a87050d8a1b6c58a4f5d9de62abc51580471e5629e41ab86c91f9a2b247ae8f7ea2474c1c4684ff38f263d7c9854fcd9de6011c7958a790a7a17342c3860b23a21ec491081dd0b2e1db45688a0b148e3df61e28181054e19546954f239de6) (ReplayFast.packedGroup 6 0xa3433f841f0b861db40bc825d1f5a17c206cc11b097e112403c80d9021e08ac018813f05ba1214322893505160a9c6e5859903323c0c31c876d0f1a43dc32e8bd89b9728cc7dd8a4e926b046c06c810f089201e411584bf027e191416e858d006224d40cc8599090a18e42c68f03201a1db43c0878d00ba2f64367891d1ece0e3c51e4bd994763eec52b4935890a18e45198047071e3eeca5182c1123a293c5348aff0dc7017403f85a50caa347a322c6390b1a00c425f853d0b9a49343db8e5f0a82371c2d8921b22aa0a2c1c792c913fe28944ee849703fe03a402d949285bb046c25f844900f20364087813f0c721634115803101ee49dc2ae8961092e201c0f18047071e3eec8dd94a307c2087c48e8a4d15ee0a2c1608a7f03da081c57a854100ba1dd453383c106323a54576807f17b203ac0b88b86827f08ac01889871472121431e82dd15fa16640cc8f0309561db43c68b2916221fc432e913b21ee04fc52a42dd808e2c1424b8485006214f491081dd143229540c0807d054e2d0a115cef3158e2b3c515858d0c72078c023838f1f7646eca5183e1043e24745238ad305160b0453c820715a201741e486550eea298474a86cb082205c4968410f81b2112403c811b097e12e401782ad0c8a043c24289350b1a18e416e822b0b3206646ce885d11a637f42fa876d0f021e346e386e311120cf41a3891d153d1b8e45e88b5118e246c2e586e31532102c07492489b3b2d8c6aa8f1f1c9508ae156802f15f2125c0fb84a516522dac3f8883919ca08ac1098a13067a03bc8b142dd8c721634017820901421a6425f853d0b9a1edc72f88990a82165c0da872f0d9e197490d91550e2a1abc19e86d90cde1a3c16e8233171e22cc53589f511e201fc02d86571a3d2e3e24b81f719c124d6156802f160a125c0fb84a516522dac3f8883928fa339410989f914320cf41a380ef033a176454e91631306161c5378afd00fe06645a1410f8c8a0364017844900f2046c77984bf159e163431c810f000a001c8458ad10b4a15045648935067a0d4c1a38a79171e2a3a49ac78d03320ab449a8a470cc2510c85c86c31b9629e249ac78d0332017449a8d9a8a83150444c410f8b1a3bcc56582ad005e563c0878ac90a7a48843db8a0b1b8e01f46728a8f189e1fc2087c6391de6043c3b687810f1a2b4c9598ad0821f06642cc8ef30c720f8453c858d2b1e2b2c156802f1ae2291c3308d9d09fa13fc0878ad31876298415d90f70f562b443658dcb878a34ac23184d5126b21bc5b18934821f19840f48ef30c720f8453c858d0dd21e7c7b385810e3a43dc31286cf01de043c15d801315a2282c5308057078a2f626cec6391596223c5698c3b2542298261dc1f7055a00bc03f8e4b187646da6b8c199055a01741e08ea11269226629e87b723a1191606c844900f2046c7799277158e261c2c686390c8a0cf41a9834714fe2e3c54a4645855a00bc444424996d645e206cc44900f203641248d9d023609242678645132626bc0f1863d071e3eec8dd858d07c2528c10f891d132a26cc4cc828b0582081c4d883c10eea265c74a85a50d96195420881711b961cf2322c11b097e363432282c70d1e025c6258f3321b603040b881b10eda015c00488990b1a18e41f0888f2946486c65586b3144628f451989dd1476289432683c325be37b244cc48514722bf44fc863d16c216646c7864d1131191608d8d8d090a12fc7a88a21259228e42c68639107e223c05b8a33147a287c2cc8781051e19147818191030a4d9a322c78103fa005400b91b70c8a212c9b388d51b1d133e7798acf134228ac227c041099d092608d84bf16ce00dc22789ab160a3634020858d0c7220fc1f0888f016e2be45418b0914a20d4c3c082a103a20f04387824914d51c3e1e082a106a607bc93584111fb5113e25f811b16ce00dc242849703ee12944408d5516d6211446988390e1e05c422780050082001c4d7908b136216942a089a90f1a3c0a2a0c53d0b9a06d42dd8e5e889f12fc08d8b67006e07dc2428497094a22044228d5511a62dac41c870f02e2220c59a8d71089e0a2c14a82a124621664781876d0f0244dc86d8541135e265c4ca89b30c72559a89bc68b28a1113e109820f06a60d1c0e7844f135e266431c83e0889f05c42428d8d034a06c4227911f0b1a223c1f09591151616643c08f02a23f121457e85991e063ba63c0878d1626518c588444f867a121431c861d15fa2a1c54e8a1913f2166478180db089e4e9ca9e82e902522ab26b8c4bf0a7a17340df81b5135e18e43db8e5f07c2371c2dd89991336486c66bc28b1ddd1c3e242811b097e335c77480050006010400389af1352422c2c686391ae216644d8899b0f1a0d1c7818213030a0a2c1508991132a03bc330944322c61c3c87b4ee9890a3f2c109828b052a0a8488f8995246226bc33085990b1a18e487b876d1e06363c0c2898f1dd2264288fcf33179201a451f4fcb867a0d4c1a38bc101b62a1c53a858d2965335e25f853d0b9a161c30591d1202a1edc3d88b13135e16ec0208f3300ce29bc05f829500f646da5b3cef315962b3c4d0858d0c72363402080b707c2563c5238a7905420f040e8883f1592223c569878112062984124c2c70d1e025c79986b3018205c432680570491240e0fb841108b621bc6858849253e)) (q (ReplayFast.packedGroup 6 0x7a487f80e1142603a454b842b1e3e0d6c54083e721ea11dc02b817101593c7e7598a810d924bd4381876d0db211e419a83d705d93ace06d81e707ce1b0c23c876d25e92e9608784bf0236310409f8257006203dc5d28aef117a2be424287fd0956220c5b587cd10723acc1ad8a8303d6036c4be8b070f0a3ecc8b580d29d673934927818303de285487f8a6a974b043c25f811b1882095c018869901ee125c0fb88892406375c1a7835b1106220459481cf0fe22e942428eb30b3252b4a658f1f03ae2094416882910021ff447a80eb01a61f3c3e28fb30df6195c78180a31b993c7e08782570062310424b84bf023604fc6eb8889069e0d6c9018b290fe22e9424281cf1d66532ca5685991102220c104805d222237340b8865523c615cc2b8856d1e3e036c773800112fa16d47b3ced513f53c7e53a94c314093ace09f8a811c4a02bc02b805d149e0b448b44e2580fe01f453490ff14252e9625f811b027e08242ae8aed14fe2a5441794ad01e2075c4f8805d222206cc71281830ae215b4a618a108643043c25f811b188204fc104825700620cf41bf8373040a348c151829711762bbc5418a9914a229ac24281f30d1e43fc2558ba5142a220455480e910ae0c8245dc699097e12e424b81f7240622046aa8b6b125a20e4a0a88bb090a23ac75986c925ea1c0c3b687790db21b7c550913714ba175c8d54eb3892e075c53a88250dbe219c46b8dca8d0f1de434348eb95023e3454b48bb8972228c5768a7f152a23ac45d86df1b971de434387d09a4722245778a99090a3acc7764c41821e095c01880d9023612fc03c8ab9156a2af424b81f7090a163431c84a5110235545b5885711a620e4620891d157e150455b8d2305160a8c522866121ee1db4a6d91089a472ae424b8031299652b450489e919ef03bc0ce9162988318e42c68ab903ee082419e837b249e255c9288a8d040a0a2c5228a5f0cc21a3c6f1929b21ee2b0427e84ff0a061c2c37082870b020ffc6914257821e046c25f825718824b3467b92c91326125c6c682db037a3c9472f92a71b6e288c19e9153147a288436486db03fa19fc8da4c4184ae036408d8079133e28a42278abc84af046c25f82570516372c6208f1f135e3c862c686390f720e348ef4f1f9b1a01040de8e5f1b6e053c1c694de9d43269c65a89869bdb26a457e8cb5871a397a620cdcb04ae0a2c0878037023612fc6f68485129635545b5892d10723c8462089ab1b1a3c9472f92a715060cf41b98b090d924b3c54c4c419bda12fc08d810f006e372c242894b16d620e479085991aaa24b44418257041207dc65a8f67188208441a7835b133207ac06d8ea11e061e1478f4c418b321214145811b097e073c11c89951f5a310400090f511160fb41f389b1131e26640688fb29f5b046c3308599090a12fc09f817103663c0c2db876d0f0a43dc4d8861b1ffd31065e08ee7188203249c94239847208ec6e64f67867a0dfc1b989991f1a266a65ac1f712962dac41c8883051600dc6c68041037a32d48508e5f254e053c2858057067a3734a40941504763c8e36d8a589e4304fc4d48af9008206f47928e5f03ee3ccc0a78a81067a29a49358a4e9bdb043c25f811b1b96095c145803724ee269c24b81f71b1a01040de8cb51cbe4a9c285833d09523c8c57b4dcb84ae0a2c087803701b2046c25f807915722ad44cf8abd092e12146c680410b1a18e441f921b094a223c1f080b7156e2afc4418ac114ee29142cc86cb0ee619541e78f2084af043c08d82571b9637b42c686390f720e349568cc11cbe26ac4cd8999092e07dc1a08daa9bdb26bc5828e5f092e07dc19e8daa9b97043c6e5848504ae00dc08d84ab16d620e47768ded13562a641b98e5e9bdb372c0878257097e046c09f8ded0b3200dc24284ab16d620e477688830412375c44481cf067a0d6c7508f030f0a1bec3e280c91cbe266478fc97d1361397e0de8e5e9d4312fc09f81711cbe266c4cc80f101b63b9c6a380010ae215b4a61899102f242344c74e5f9b1a0b6c0208b97214137b601b89a915f23c94a5c88889b9712fc08d8257027e043c01b9277134e2bb46c682db008206f465a90a128ba4a9c285806714222bdc86d89f10b861db42d0902c84af043c01b80d9023612fc03c8ab9133e2af4020863907c202dc53b8a4503a2375a087c0d902363bcc25f8aaf158e2b2c9668a2b03ee043c4d0802f027e2b2412b8acf0b1a18e43dc838d1c4e4ab438f93e50dd22a3c3108a0b15a603a487b81830b8610741458b8884af046c77980d9155e12fc5638acb259a28ac0fb810f134223bc09f8ac90b3200bc12b828b05460a5c5238a610cc243fc505807d030602b43fb8b6925ae17d4568876d17b30fbc87790f900e2186c49ac5b70ea1095e77988ef027e2b249668a2b04ae1062477c05700ba016c523956f13d510660178dbb1d4e1db43bc87f115a62cdc34585d71dda2a3c16ec42f11dd095e779813f15924b345158183031e282c4f580ef0bb243fc8c0820314c22a8c12b8a4703d21984168807117e1095e03f8acb005e07dc02e8227015e1fb43f88845166e095c776895707fe1064547833d06721bbc569413f838247ca087cef3259a28ac5658d8d05b601040de8cb52142527c6db92a728ba053c03d850b00ce2b245308ad31416291c86d89eb0b32) (q (ReplayFast.packedGroup 6 0x30a203cc11b097e01e42ad86150d76029c963863d259a011c55a8257130e16341c78fbb23760f84a51939f123a254c4c5896d05160b044a689890a8201741e089690eea1954576841103324b4212bc55b259a2ad4023863d03c63bcc4bc86bd0d761b04087894d0062095c14582a7044608744a9833d06ee07b433081dd250643dc29e876d15da1c040cc892d125e24945b188d510ae4264a99832684af3bcc4bc810f129a00c42ad92cd156a078c35e86bb0c2a095c5768793033245ac4ac80d705fa234c49692d70e02262419e835719f225b217ec03116c630e46ce42579de625e401880470c7a078c30a855b0a7a161c91081dd213a256c4a9818119ca2d8c43782570446087c1608969040e103c07884591d0a0f044b6425786ee0e0c941896d081639fa087c55b259a2ad4023863d0d7e1af435d86151b1a4e7c7a880b7067a53441c18b6112a62bb44b6864d0cba0f043c9870117ea2622053c11b1de601e44bc86150ab612fc01b80a7156a04fc576810f04ae261c2c6838d1c4e4ab49f2889f257e4a0c4ad828b05f90c8e20e80e903062e2212bc4bf023601e42ad80a7156a043c09f8aed1de625e401b86bd0d76185412b828b05460a5c4a9896921fe256c03e818306461914469892d25ae1c0c37e8989069e1db41f78e3b250519165b18d55211202b2191c6bd0d761b0419e83730e060bee941892503e603a4895425782363bcc03c8979097e156c0538ab5027e043c57680370d7a1aec30a950b06b625b40f580db12fa26242da878522d625640d98bbd07d200040ab410f9de625e435e86bb0c2a156c4a68ea11b1a01040de8e5f1b6e053c19e950b12d20a344a940a782363bcc03c8979006e1afc35d86150ab612fc05389870b1a18e4087894d055a095c5768199257a0bec48e89890b3e0c044ac80d719ee256c67287ef19de1cdc1d883c9078a254c4b681e91cb10c06a3e83cb12721fba17dc6bd0c2a1b042ad833d06f64a0c0f9832307fe10348fe898a84af0ab431c858d0d7a1854360855b097e14f42e6924d0f6e1504447895b1b8e24744c58ce508264a0c19e87ed03e64a12087c6390b1a3bcc4bc80370d761854360855b1b1a010441f80b7111e56141f08aed12a6262c4b692bd05420f0438781d1060225a44298f3310da05c423140a79de625e435e86bb06c202944a682ad2a1502961b08ef312f21af435d86150ab63634020950b05160a5415089691892254a03cc11b097e043c12b8031014a01e496689612592125c7b68881014e454c51c889f255a4f941628a2513fe3a8c51040a7a59a2584018813f14663db459487f11aaa24b424b80a70516036417d8a1f03d2198432289ff030654dc6594645834e43fc5f88001172d0bee02e8291144243fc4ff807d030602b206cc37f295d029e9668961027e28cc2428031299652b44ff89dd01de176487f9181144208c403f80af00ae017450f81e90cc23dea03cc0a504ae043c06c811b00f22ad45148abd090a18f4023838f1f761634322891d2946291455b8abf05160b0402e86550b3236bc52f40a584ae043c08d84bf188204fc05282fb05160a8c14b87fd06ce029c7908b04814f16642428031092e07dc41584a51102227c53788610d1e01f40c18b850f9e3c0c812805b01d21db42de85c3014e2a7244fc58d0c721ee48ef486194de43fc50c4367930e0d9c526482b80620e341b9898714de2a7424290ff094a2864abd88808ffb2bf452783678c721ee4190c66121ed0bee05284bf0236310409f810f04ae00c417d8b0515f216341c68e27255a4f943748a99142a2c2417ec0e90306170c20e8b8885f70294620810f04ae00c406c811b097e125c19088892406375c44188d706ce4adc17d82fd090a52c21b3c1cf067a00c4a5680f703ae2094416882b113e1ff443084850b32034c1b394cb0f8a0c6445d86c31889235e018920316521fc46eb81cf1106222419e805d03a244440b881830cae12142cc8b9f1b9a000c003864d0caa22ec85c897d162122ee54393e51409195e4c393e514210c8609f803115da2bf471284850b1a0e347138b430afe05c48b240a5897e046c620813f021e095c0188ba505160a8c14b80a515de2be45288a6b090a07a487f84ab142a3554594807d0306234c3f880ad25ae015c4458b06814b095c5d2829705460a2c190810f097e046c620813f0062480c6aa8b2911a61fc478f80a5069e0d6c7d681eb01b625f42da88bb0cae281c87f8a5c917701f40c180ad25ae015c02d8a5721f627ea32bc657140628fc0d3842d2125195e0f580db12fa43fc2158a0114360f9c8c592d6814b12fc08d810f04ae31041908ba505160a8c14b8f1f006204fc9018d5511a62ca43f88fdb0b3212145b58839125a220444181f704121a64a0a80a505e21b2445d92f50e061f14078876d0ef21b64068913721b613fc0538203183229ca053c42b202e11fc0d989fc814b073c2cc8485092e0a2c01884b903ae209441488d7100223d47d680db12fa02943e780a70dbe372c43340a7890a03dc075818325ae29c452b8a9f08563aca052c0a7014a4b5c32b8dcc9f5b296c52090ff140a01f40c192d7015a3eb45444fdb949a299c87f8a1100fa060c96b80ad15ea3eb602b90ee9e3f00c409f920316521fc46aa892d110207dc24b8aed1c4a293c53484850f9e) (ReplayFast.packedGroup 6 0x1db436483c10e7a2bfa113caf917720a2c14a82a12461043e052811b097e01e428784e1158e2b2429289a1021e28ac9cf8f51067a2f54799410f897e01e428784e1014a2b2429289a100821e4c5658ac702361314263836103ee218412b810f02e206940d88a0b13d61b74568822b14c2089c60a808915a621bc42491b684570b1ca27410f897e01e428784e1023602945648525134201044308257159607dc1b087931e66043c530822b044f2b2c0fb83610d16175c86d82d3148e10fc36c86df0c561da454783ff087211145518a0b044e096460a443f959607dc1b087931b52485c4968bcb002a21244368ba1182a2a8c505843f2235218614a82a114c2291c415c069014d095e25f80790a1e13845658361014a2b2429289a10f262b1c08d84c5098e095c0b881a50362282c4f586dd15a21e6456986db22fa2dcc6d446dd8d8a53ba12bc4bf00f2143c2708acb03ee0d840528ac90a4a26843c9811b1e662984087879904572b4c36d867f242e006c473410f897e01e428784e106c20294564852513421e4c56384c50986131c56885b50d8a46f479680c9124e33bc39e83b1079641e44f540a5823612fc03c850f09c204fc115855b12f22ad4290894d107e261c052810f258d08ae25f811b027e01e4115852104ae1b744cf883f15791b7612b8079045614842c384bf0b9a046c28786dd135626bc24b8639111e49343db8541136626446e3865d123a104c4cd86af067a07fc07486e10cde368a36ec2570456161c25f85cd023601e42878041107e06fc9039221160a182c79987b11432125c7a88a6f0b7628e40fe82950112258c01b8fcb01c21f5a12bc25700f208ac29084bf023604fc36e8ab9133e125c0df932f10563ccc5608fe503ee418c52f46dd84ae08ac03c852102361314263850f097e1b74415899303c618f402381dd132a2184145828f0446265c1c1868f1332436c1e0889890c31b7441580790456148408d850f097e264c0239221132207744ca863d1356125c12b85870b9a13142638861036a263c1e388990c1216ec32e8b610d5e265c337868b03fa103c04489b304ba22ee36d8847917e211a44cc9ab0eda1e943d889b313621b6c362955f0e79218636e882b00f208ac290811b0a1e12fc4c98047244226444d5813f0b0e474480a91931e563a543b687b1136626644cd89b10db6104c1e281ff01d237ba415c257045612fc08d813f037e481c9978f3323261ec47a88a2114764b2451e81fd0cfe1b1424b87458db646d236ec257045601e4290811b0a1e12fc01b83610dba26ac5dc8fe503ee3f3236ec3610456161c25f85cd023601e42878041037e481c99792210c163ccc3b687b10b76019c4b18bc901c203c414582d3177229445848a1514d62c1c54c83c9082607bc36e8dee84af01e41158521097e046c09f8ab524ee269c24b883f037e4cbc4c38f3315ee3d4453386db12c207f414a867f006e0d84670422b897e046c09f80790a1e1384557825713421d14515822b0c7a20ac3c3877b10872b44a318ad2905712fc08d813f00f2143c2708aaf0e8a28ac02381dd148e095c4d08acb158e08ac7ae81b513d60f1c9108a0b00fa0a9c0b8863d0b0e173426484c7105618242dd865d16c21abc530866f03fa2fb2415c7a50f622b4c56884130d8a4b423a2c4bf00f2143c27082571342046c09f8aaf15962b1c2c384c90e8a2b3c31c888f0f6e22642a08ad302e2197461d86af0d1e29823a2c13f155e0ab40178acb03ee30d41b081710352084c505883900fa402a12bc4bf023604fc03c850f09c22abc5658ac70b0e010441f81bf159e3ccc7a88a61145607f414a958f195d046e25f80790a1e138408d855b04ae0f3c28f851d15f5095e25f80790236156c26284c30a1e17342c382570e8a147c2908b03135a28dc24b8041037e481c8028f2b1d2a182cabe876d15762a1454d81ff10563244585482b867e06fc020855b16061b2436f8d13180246d449280c90cde215c08e947301c229b420483288e8b161c25f85cd00f2046c2ad850f09c2131c5658acd1456149c02389a1200a06fc9038aaf1e563a54305957d0eda29e454786f12b061d0c6488ace8e871b245ef8d128de32b2c337867528e62982270c58b091a126c27043cf959a148c5644257897e01e408d855b1ade095c29385211599095e25f80790236156c26484c70a1e095c1e7851f006e2c0c4d68abb008206fc9038f2520223134613814f0eda2a145858a6d1536294c364828d1a1d0f3e6b78acb159a268455781f7008206fc9038f25202231340a787b514f22b3c5308a4715a20d6c1e782991085095e25f80790236156c12b851f006e2c0c4d68041037e1bc45dc8fcb11111bc6020828b052a312c5364257897e35bc03c811b0ab613142638acb159a26841578041037e481c3b68257159e36f43d087ad14f22b4c56883c50ce21b2c39e8cf31a01095e25f92070eda161c03c850f037e55f42e6860b1ade046c2ad80412b1e2b341578acb03ee112410486f30c96095c54786df0e861e6c56986f10ce21604a4a8d0101de006c0108909189e282a3a1c4bf00f2046c2ad8acb0dbe01040fb8acd0412143c56885bb0d8a019ca538d0f1792006c15c949714c1095e2c380f11c5204743df800f001a1d143a1862882372bc4291851f15da35bc56340a7858e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36340cb85990f260d8c4308bff14f20dac10380a716c2015c033865d04b121862618c648de336340cb85990f260d8c565803303ee133c7ba821304221324261828b054221840e78bff148e000453c866121ea379c1fa825993d62b4406688b0807301e425f849b24fa154c015804b280e09643788b9711322be44d592c90a4a3dfc156942511a2450465d801d0071226644c8b978c7614e43c387930ef62bfca318b0091332d9c2678b971466264c2cc8898972f07dc109828f052a0a844cb952b13291bc603c940724ee2bb44d389610a4a3f7a12cd40724f227444c6825f139e3dfc0fb82ad1cc5043e08389c7158e043c4d08193005a0d8c565853d04b21db43c3877b15a22b4c32e868b25161abc145863d14563f7c0fb8fb10426132400e903884b3064c0168363159614f4267828f145618f412c85d585360a9c22eca612542291a12ccacb06c600b40c984cf051e28ac31e81e30a7a117426484c3098a2ffc53c85d525162b4c36d8259172e118c00083b10de243d45234b9783c6088c10e836b03da2a3c5c4c0e71a61175616082cd14c2291c03f86f11e1111760c98363159614f47418e4508c624bc3788705148e1b6c166928b15a50a3e0fb82ad04250966438886d1a862f2c7b78f930e0d043e1b18107159614f4087876d0f0e1dec1158ad115a6298432e928b03fa49c41458a2b0066084c41c8d4304b24ad479e8a790baa27aa12cc1710312184c2d889ea821f0d8c565853d021e096451581e30c7a010c16c80b72516291c56986db0e0a2f2c43686f108c61174147840d14c231b454746f187920f041e38ad114f227ac32e87b10bab16c48184259821e0d8c565853d006607dc267821305160a54150928b14c2291c569809700da1b6c4f593f90e09043e1b18acb0a7a05c40c4817d1e6627ac5058a6100ce02540fe9305017e030c515802b0516485c36c86db0dbe2b4c547868b0ba9041e2c1849b1cd1039603c80e5021e041c378825916062be44e889ab0f220654291958d06c600b415988d1284a32ec7218e4a84b30964246844928120d8c0f18643131a274c4e7852705663dfc3c8893991aa552a12cc4490de609644e98afb135a2d9cabf8599126300b444cc5251ee9096612c85270a4626a212cc791091a0964498889903c6190c49c8b6716e60acc21f89a896e7552c46a8e451dc92d9e0c98197135124e60168017135216640cb85f51ebe3b12498c791131a273c15981991efe30dc7bb88d28de301e493c8af115da269c0cb83630a461e4401682b31c8a46c448790c4821f271c56383cf159a2b240cb83630f221664378410780f212fc246849b008a33645f080510ae6501c0838899021e2c0c57c89d111eb148c46bc599235d2266a03844904be28cc51b9403032e166429186f19ebe419c7ba816791a2005c65e410f99b2011422486f303ee059c08789d315f6065c019957f099e084c1458295054229b4a828a52899f20e441d8d4318fa2f4a087c523021e273a0b3c4490de6059c4e98afb032e00ccabf843f8b323dd20b3c791021e273caa3958d1b1e05c40c289b528be26da083c07924f22bc493b8aed12c24b14a7840e580f212fc0728107138e2b1c56689a106c61e44293802d087d041e25f85cd00f2160c24d853717c200ac0259407020e133c0b38b0313a226ac15887910a4e064c722920d125e203c7cb44cfa80e097c51b89930f22149c21fc2b3032610e6722920d125e203c5e9416783ee059c15682af1359059e10988391076350c4888c7d02ce1db43c887870c2218244e98b0d02e216c479e89f682cf059c4e989ad03262f4a12cc25913a6095e3c8825684b33f7c08789ac84af2634aa489d2820f01e4a03927915e249dc4b089a70326554415887910a4e3792072c5cd19aa02944e38ac715962b343c8810f06c628ac0f180430236041c26484c3098a2ffc53c825915a21b541e68ad30f36095c0b881b9035a27ac50580cd01c60394a428a8f07620edc1b5831105d22a8a12bc0a519aa173430886130ade16c437889eb04ae34021e6c6712096480212cc79119aa1b14498894713d624b403381b9121602fc68085070de1046e154829d148e51dc5304107814a2b2c0878a2b06c61e4408d8ad1044e2b4c3cd825902e206e40d689eb1416033407180e5020e2a3c40794e5121632045304259814a33542e686110c2615bc2d886f113d61a9c12bc0cd0312243c6a18f911e79089e3388ccf2401046e3c8864f0d8a4d04354410f8f220d84019955103ee0abcaa240a58b06123424d8f1c80f312fc03c850f09c20294087855b12f21474576410f814a046c25f80790a1e1384087822704ae148428e8ded156d095e5648aaf159e149465a89a0844f132426382270a4214744d48af915fa010431c83e1016e2a045278257089e28ca12bc03703ee4162113c50f09c22b242928b67099d043e052811b00f212fc08782270a4214745768ab713522be49668041037a3c9472f8a33029e2a0419e8373006e293c36481d103ea2a5a113c50f09c213242638acb15922abc29292cd134228ac02082db037a3c9472f81f721423ccc0a78a79067a019c5308a4703a227ac14683cc821f029408d8079098a131c28784bf021e148428e8aed135201041138a331f6e18f40ee939f1ea2249c527838316c208ac6778a810cba) (ReplayFast.packedGroup 6 0x8d40b881b710c226e4ac685b718023ea446886c913ae2f2c4df83eb24021d443ce89d8846b27440fb8db7029e26f44dd86750532407432995571a02005444a8909120a2cdc4228b47046a096a072c03900f212fc07289c7158e2b345578285067a0d941ae8351145629e454784390eda1e0c3bb8ad115a60fac94c88f3085e4e5423d8479148e19bc4d081af0516194c293955b141510e603c89c7097e2b1c01c8aaf050a0d44547836514562b2c21c850f0a7e140428189a111e6395c5698a0b0ce21564155829f148e2984212820108560a222acce170fea340221cc079138e12fc5638039155e0a141ae8a7906ca28ac19e84391342149c2ac81af0376282c4f580cd00b63afa2acc4bf00f2271c5638039155e2b2c142833d06ca28ac1ae8a79087226842938351151e173430085730ae2181456986710db6156414f917314c11566142833d06ca28ac1ae8a790872268401681e30ab24834407892d1a021bf44878569188e041444cc01d1c9518163d4842f217a11ec1f483eb0b75156656585cd02f6061c5cb8a0b13d62b4c8c080dd07d219c436d90371a021b0c2ac4601959634143088ad30f6a19c436d8ad10c9e1b1434f8559987a1bf221cc1e31596070c16a9509008631549dc8dbf14c2053c02b800900ce186c5058675148e0c5c4f581730ca60a4c1d885a7019a34243504285959617342ac8a2b050a1db43c1877715a22b4c21c850f09fa14fc2808503134223cc0168931151e07fc07386df0c0215cc2b886051c460ffc2198a0b065229840bd918d1a791806498802d174644cc2cb89eb019a016c0c394851d822cec1d88a0b05163b2221cc5cd1f8627ac2d380cd087226840168527172e016c4988d811d82184414f8a0b0ade177453044398b9a3f0c4f581c305aa010c6b58c5521d618446df850b00ae291c2b88a0b0ed2038c0b98429290a0ef455142858ab228ac2e688991342149c49884390a02140c5cf828b05560a7c5238a61084a18043d48433198e0a12300cacb15a61cb43389201125a242c34f864d09a213343278bff15a229e41fa86d50c012e7e280852712622b2c2e6815b079a2b4c4798a8f03fe1b7ca4a87050cea24945309565057a282c142857320d110e62ac8a2b113226842938931005a078c2e6843905160aac14f8a4714c22e7c5d2857320d2282c0718ec10216015c409888b18fa30345684931835e06ec505893113d52e965658d050c222b4c3da867124022b44496864f1e852e7e56585cd02e205ec0c38b97141627ac569906901321b6c90080e101e6109c4928a8f1546215c0ff8417065110e65658559145622644d08527005a0f345698439172f17340b8817b030e341450589eb0ae615c421a8fc31c46142c8ec48999596070c16a8cd52a12010c62a8dbf14c2053c0338a0b0cea291c4f580e302e6194c14980cd1d9a1a822accacb0b9a00cc0fb85590eda1e0c3bb8ad115a622644d082b10a4e084c41c8c471c8a385c0b88187141627ac21a91331f860fc423d85710a023b8c23e4899806608242e68cd52a123f0c530820313d647fc06688391a863cf4084817301ce282c547809523e915660198acb203a2984a8489a10a4e5552072c4bf0b9a01e42c1848d093614dc25791a323860014025861b01ca156419e940906ca0d740878a228ab303942c184bf0a6e126c24684af009600ac05285cd11321db43088171173e2e942ac8a371452264c2938777172e28f22acc583097e14dc24d848d095e00ac05288b10426008c0fb801f02162c0c4d5880f0a4e15625d2c8391076350c63e810d021615a40708e350e052e7e5789277156a269c4b0852703ee38f41588213142220e46238e16913303942c184bf0a6e126c24684af0096000400280a5113228dc51492c91326149c5cb8a3d0ce24804113892d05160aac4858a1f0d3e222c8834b978f52341471e81bb13fe2774498c05b1d81226607284bf093614dc052848d0b0612bc015804b04b2173449884cf116222641098b031356008c2938be709aa2cea458c583097e14dc24d91a30c3212342578001000a173414588b105620a8c55d8a531116094c8a183ed08da16ec30548b18516160c25f85370936468c30c848d095e000400280a50b9a26b44cf88b1054a49fc4ca914308da094a498c0e5097e126c29b80a5091a160c257802b009609642e681710c2224c444c8b0313562ae429387b5160e193c3628c60913307dc44c493182e2160c25f85370936468c30c848d095e0004002828b1162061c15882a313ee2aec60d8a5291630a2c25f85cd0b0614dc30586110936468c30c848d095e000400280a5135a267c15287b5132a306c2dd48998426485c41c883b0db2350c63e85810e0e0384378c5690211096625f8af124ee269c4b0901d0a4e07dc15892ef14ce30fc1098af70c5a20c42ee9565142103962c184bf0a6e126c8d1861b091a12bc02580052386173403c89d304be2714072833d06b626fc087c31707d20fac2dd914308da182a072c0a5131a14dc24d848d0b0612bc025825f056227440fb85270056173410988391076311c48880e50eda38f430889b702e2396a072c2b10a4e274497786a913b21354a818d04807301e425f80e5021e00e44e38ac715920d8c3c98599032e096449889a084b31bc4515863d03c60b64021821d273e)) (q (ReplayFast.packedGroup 6 0x11487584af14a615cc2b8886100f6142c04b876914da0ffc2148c891555218658181f70066175c286869114da0a3410988391a8654c470f8a1684b31db4379878f0eee2bb455b8b010bae096428785010a0614ec746886106a20b7454b486195f212344308a330096190c480876907fe10d4217843314262a5c53480e302f607fc36f8329053e391442f4861805a2be40fb82b1042620e46238e451c2e05c450984351c4615fc3b442598f1e2be43bb8b010f062bfc3b6849b0de60a14519803306ca07dc12c8e8d0a4e0ac410988391076311c4888e1714261774534867500fe526a12cc49b050a28cc1b285d7091a011487584b1095e293c30f85730ae20a9410988391062350c422825910c2043479e80c925a627ca430c5d702e236dc534886100f6142c75a825c90c305c471180bf1426019c0b989f284b32be43378675295614320adc235091a12fc0ad850f0a0213fc281853b04b22bc455d8afb135a16640ca802d0bea234c5b18f7506ca0d4451b8a9b03c6012c321953518be0a2c536807f1c950966246807904b20cf41b2835d06a2218449c8b7303c6012c3218223043e3c3c780828b057a081c5de954b15f226ac5288599032a00b4a914bbd91aa311c5de802d17aa2f7e0ca958c97ab293c6a68a68977b26a4ac6817102fe38344c84b739272123403c8a331326288c5128599005a06540f5906711a6483414582ab053e287c51083e7173e10942158477177a3c3c8fb81c701ba41da49cc48d24ee2bb44d3896114fe2a54016819503c6012c32181df18be0a2c533954b00fe3f72430c33d091a2adc55c8ab52812267c0f1804b0c860654111958d051624e212cc48d097e10e4430825903c6012c3218f0f16e62be44d58195282256325b9cb7302ce06545ea41678b3256347ba89b902cd2f560f1817102fe26448348e2302da26cc2168227040e37025b9c1e3135200b45ea8b730516077c1118a8106e2033c78588ea97ab05c40bd8a1320d2388c5348b01053e089a12cc4bf17aa2be412c89aa97ab2e944d489930b3200cc80e8f75132e05c40bf818b1322263c2138931a0d210c407982050511218624684bf097249dc4578aed134e23140ca955512c2078c025864328223c3ca1d85f3213227c47608a110b9606841139069053e299a21ccab7156a267c12cc599005a24c20adc235097e126c142815b15e22aec51b8afb00660d942cc8259135a149449842598b322c0c0fb83650066011412c8861099e2ffc1098a85051636fc50b80e32a623b2c4098b0f18fa1c1438386df0d8a2a6c5868369271109660b8817f031651820adc4bf09360a1411a848d00f210e40ad802d0a4e096419e836506ba25845198a230b3206540f5906711a6483414582ab053e287c51083e7173e12c45dec0030002321c18b4b9f8c32186c0f242598a4e00b40508259174a2e7c57c4ba58a4e00b4aaa8a33173f1664498c1951ee9056e25f849b050a12340ad833d06ca0d741a889611466264c5118a250b32148c02281eb096212bc30d85730ae2207c6db82c3012e05c40db951b20ce277402b8009119e033418b8b351231207e1018a2106722ea41ff842f13fe28f42acc089103d056e25f849b050a056c4d389ab1352264c2cc8523006607dc80e8f75132e05c40bf818b1322263c2ec85dd20d2026421389b301c203cc4ce86db2402266c4928417079b215c194415b897e126c142848d008a12bc2b985710ada15640ad8af92592166429180331eea05c40bf818b142a517c4fa415b82b6148c519803303ee40745348db7058605c41e68895899e0a94109415b808a056c0b881ab112a28cc4ff89b92b1a038c7624895806607dc80e84cf04260a2c152843f079b29a4a828a4e82b736dc0a782030c0228cc5108a1f0b3219d4149815b079a555c5f28a3d17fe28942178df91445180601981f7203a28fc1528ea48ab312fc93b8961006640745338d671b6e025c50881710a1a038c3488ecb15ed10e655b8ab9156a28a4a0485990a4600ccaaa8f75203a267c0b8818b14be01144f480971a6508d62468079097e49e44e889d3139e27143c78523046a13fc281853b131a10e419e83bf04be078c02586431e1e088c10f8f0105160af44dd954b137a081c02e88d5188e3b84ac689b702e238321dfc33d00f2273c29192790b321e3c158802f069e0d6c8b589c1137e26d40f580dd07d20c3c18b82e90d861b544e185b513ae4c343278ed700e2241c4dd8cef077e1cf221cc5230b321e3c4e8848d04b6097c0f1804b0c863c3c21c817110c226e4ac68c0111aa1b24aa589bf0516077a21cc1e30a4610e4145829f03be26f44df90690d9226dc9c28183125e2354ac644398a461e3c4e883cd2a96276446a8e232b1a060c4db423580f2273c29192790f1e274425f849b091a08d44c6828504be07dc158802f04b645ac688833d069e26d44df89c101ba0fa40f5830f062e0ba430d86d5096216d4000930c850b12340258c2c84b707dc158802f1d4908d603c89cf0a461e3c93c84bf093612340228051096212bc12f86190c3615cc2b8856d046a0cf41a7835b138226fc12d8db70586025c0b881e50a1a56344dd866f11a6194c4858f3a84b7274412f81f7137a080c33a829927fe0ce468089b707fe24140449246846b01e44e7852324f216643c789d1097e) (q (ReplayFast.packedGroup 6 0x4a4419c4b1f8066084c58f95309667025470f48b18a460824458833d069a0d6454e8a87166617d4469890b16ca0a2c152829914aa2e7c5374b658a46368458890eb0d52194c52a4b3382e205fc6db8a191273080c9ff48b18a462c14019901d14de359c6db8a190c5b05c45999530821f12fc5cc8b0503ee2c2c11a8033085223d424d85cd0b06029467488b12386468c4d780050c36149c08782130c5a20e43b68c471c7a24c670b8a18821f0cf41ac810f150d18b62938b0503ee00cc80e8213187e29bc418866f0c5a1434ab28099143123d62468ab5157a2aec2c4894f0c7e2e6401580050096011428785371452267c55b82b1032a16646d08abf0d9e453c3148ac10cd21df4a918a44885308d425f8429098614ec29b8601005a218444c85992362235e2468b0b0bba28da44cc48d130e17744b04861891a2bf42ee8a328c0312344c989af0bbb012c4a744c389362e641428a38885312341af84c30bba16244a7863f173201142878b670c0210a44308bad0f2a2044577486195e220443c68781161a45445874811855a0d7c0199425220a450435bccbb1d0110a6156835f00662bec57c84292aa118064d689a711ae26a22eecaf3161623d457e44c386be00cc052853717322c2c4d78b05051e0abc0c9842990720a266a18c471132353a11ac48d00f212fc4e989d50b12253c31f8b990056000c000804b008a143c28084ff0a6e097c4c689cf046a2714144877d0f1210664ec915113ad0a2603c9279139e166415889d103ee0a2419e8c9d0b6a275c3278ed7121e242448388d5166e33bc10790d102e2063c0c189b5136e45840ab89bf07625432144c9d1203a30fc4de867113b209663d18433239508d64e88bad067a0d4c1a389bf1382039636986ed277d00e603c84bf0072039411a89c7158e2b2c55782590eda0a2456487850ef216645688ad3246e197434585d71456482c1b281f7134223bc292819510c23b0420c8a6114160a2c218901701325362144cacb0a7a5374a4f8a61134207f403f802d11de0a242618a2b06ca10a2261c53d246e0b5c568928b0ede2b4a214c29729210a262e68187172e27ac5698fc30ede2b4212cc259134200b447782891592166429281951eea17d419e836506a2234c5158a8f16c62eac056820100fe2982144c259134200b4565853d29ba1ef453081fd00fe0a24515863d246e0b5c7e98ad125161adc32686610b4a1b14569866f148e1b6c14886fd125a249c5b1884919de392c12e873d02e23f52144cacb06ca0a5c90b82130db6133c5cb8ad284b32b2c6c682db08e65174a4f92a71456282c5648ad30066550a11ac079097e123429c863b093649f408391a30aa60a1401580050ae215b411a825902b60a243b684290f0a1de458489b3147a2c54292836503ee197443091370d5d10a657c8a3316020d940fb86db0ede2bfc32e90f90c520a2c3618b7904250a2625f85390c76126c8d185710ada056c93e802b050a154c083828908522bbc4d592c90b3214940ca83650bea4b5402e805b14a227d421fc2d12a7110a625f81070936154c29c828524fa00ac31d91a30ae215b40ad82890ae610a44c989610a4a06542cc8f750bea0cf41a888d3144a2d8c40f868f2a56143450f807b00ba02b2214c4bf020e126c2a98539050a49f4015863b234615c42b6815b051215cc000800306ca07dc21484c3098a14944d389b317fe1b6c4cc92170e0a0a2c497892721f2350c2da89b12a623ecc4c880cd22c2263a214c1f706ca10a40ca8cff10c20a8c21f8a672a562932214c365134e26cc2cc8f750db605c40bf818b242e26444c7828b20d254e44cb828d13290a2657c89a914662c041b281f70db6485c1518297149e54ac5344259956e2ae455a9409133e28a42cc8525032a07dc4308f7526ea297c3bc8abf0d1e2d945604235897e14e424d863b234615b42b8927d0002000c002802b050a154c083807913a2273c4e2898d04be07dc0ad89d90db608d43bc8079139e149490b916b067a0d3c1ad89b5138226fc1f48317061e1b5417485b5261908d61518297137654ac4de415b8f4e1a2c5b2918e81cb00e403c84bf01ca056c4e38ac715960f3c5668ac9155e1e3c14489a1046a0d941a88a2b151e078c16a804318be298433a825902e2062c5e4806713d508d614489a1046a140c27f85010f1e059c0b8817f0316282c4f58067084e0f34515841585aa010c5e443cd95960824019901d1262298216ec0f304090a263c78acb005a55540ca8a2b2b1a059c469835d06a2483453c8a8f05160aac14f8a4714c208045cf8dd4846b1e3c565823506ca0d445158a8f03c60b540218c5f1b7e2984505867502fe0966ac688d312161a9c34f82930c9e291c8758ad0846b1e3c565816702e205fc6db8a0b012a36fc6b482cf0c0228aa0adc4bf046a056c3b6825915762bec3c28779161a2c3c2eb83cd0a1e1404281853b135a0a241a882dd15350a260168b03091a0a2451b804b0c8624043b483ff086a10bc50b8a9b01c654c40ff86df10210a26581820903ee21845369017086608143b3872905110f362eb8b0309360a1451b803306ca07dc21489ad0a4a21845368691202e10cc2ee8a9b0ece285c07386df0e5254c45558809082a0f32430c03300fe0a5c7ac914088532c0c24d8285146e07dc01985d7091a) (ReplayFast.packedGroup 6 0x242c65d8873079a0cf49cd828b05961aa43298a46879b010c32081e3079a0a2c851898118da29e47c78a8e879b1aa4231864d0ca60ec458b8a468237010c32085cd0b0a14fc08d83cd0e9e218453c88b106aa1ce421448b18b2e169c30581b913d51ce62c2864115961b0c365873915a12186021864103c60e144c0892928791d3e3bf878b1f0910a62c28641159610a4568874b8d9e1ce63d6914f1b921c545698a8f0c5b1b640ff8b888853010c320864f1a560f241e28a4719a229e21e6c171031205f475489ea83cf00e40728acd159e2b2c03c89c7097e07dc0f389a10a4e0ac42148aaf079a2b240ca8b651b420cf41a6835915a22a3c53c86cf0f5e1806376853b83d60fac38b86d10c32037449a43cd959610a455782b10a4e00cc2e685851ff21eec54780e7069a245441c8d43188e042c70b8171030e282c30889eb0a02140c899842716f22b441e6877115a510a6158852703ee064c12cc35f16c9079e01c80e5159a2b3c5638079138e12fc21483cf159216648d78aaf03ce140427f85030a760d341ac8a8f14f2180412c876d0efa362c56942598da607ac56585f511a6242c316828b054a0a645238a6121d601a475e81e50e56193472782590d3d18060b8817f1caa282a29dcacb235e2abc0fb853b0eda1df43c48ad315a22de48758a0b148e0a9458f453b959646bc5578033203a298429d82a5148e07a487580691d7a2b44395864f1c9e2b4c338869f121e350c46a95310bea282c0b883cc8a772b2c0fb8b1f2a26282c4f581ab084e0f320f3c03901ca12fc03c89c7158e2b3c2148ac90b3246bc55782090a760cf41a68359151e29e437681eb0da618040f38da115a21ebc1f593a90e2e1b44174861901ba16dc3a741e785160a9414c8a4714c201a40f3809700060302316cda10d522b4432990eb148d18060b8817f1b6e24e4505453b959646bc55781f7006614ec3b6877d0f122b4c56885d721d6291c32982a5163e084c505883b16f2244433786a28a772b2c8d78aaf006640745308d671b6e18b450544298b9a161429f8429155e130e3dd81c30c2110a6565803306be3dac15788391076350c488810f0eda1e8468082598ce22b4a087c53f0b0a173401991cd0c2227ac0d680cd25d2038c50540e580f212fc246849b01ca444c29c863b24fa041c2a98af313aa26bc57e84c3234600ac29281950b3215c42b6810f157a056c589823504b20d6454384291b761dcca908b1088530a8c14b8a552a5629ba12cc19525aa17d43b98b110cba43e4855828b26322a1a11ac05d00b6295421f89f8821f1494774881081cb123425f8235085223d407284c31132235c287850109fe140c29d85370c0221840ca8599021e16244a7863f000a000c000804b056e17d412c88cf067a33bc64e8a3b0c9e5154155829f143e288475e8a270e56393c51e872329da1ce436186cb07620c5c51142b78efa1e2451e9151147509660ca802d0bea234c46892d5121632ec02e805b09aa54c40858a1f13ba1aa44ff80e10342109c1f6828b20d208c4125410f832a00b42468a3903c6012c3218901021e0cf410f8f010446295414582bd00ba081c6dd876d0efa3014589410f83c60654a0885f50eda1df45898769086a10bc2198a19040e3b0464b942a81cb12fc11a842911ea1234087850f0a0213fc29b88b10e9616244a7863f000a000c0008259056e0cf41a68359193a2e5c2cc8bad153603945424bad80660ac45d6876d0f1233045444bad832a36ec2fa84d518492e5e53f80e515290ade0ca8033172e2bc42cc8bad0bea1db46608a85019e4ad44078b631a160adc14582a3052e294c53690ef1d7a2c3439587731c9e2c3a15bcb0303ee065401991411c2e082c6c0807f142e074402d8a6d14a627dc21882b707da068423e4bad8066234496a8cbb00ba4ad45298a8507021b4c0f34b97972e1df43c48bad161245445834bad856206540fb8b64972f0ac40ca8033172e2bbc2cc91050bea32ec469810b16c600748a04b97856207dc824821284b318fc2468afb04b20cf41a68359152e0394540425995f207dc1588033042620e441d8c471222385c50982590eda2de458086710ee21a8c57f864d12752de621a91ca84b32be461f901d0ce229a412c8b008e9722c425f810f0a6e140c27f850f046a00cc21488f5091a2c2c5828afd056207dc0ca8da116ca2c4419e834d06b22a7454381eb0daa0fac9d4831705d2032400180dd0b6e27e4097874f22d6016c30c876d1d7e3c3c3a58a19225205ba458c4bf021e14dc29d84ff0a02143c11a842911ea12344d689a9135e16244a7863f000a000c0008b7311620cf41a68359133603944cc4b738efa1e244d99151136122c64d389a90b3226ac019901d132e22c4152927f132a16d44d88ebd0c9e26743958e4f136619c4391869f121e241c46a8cef0bea50ec39c81711cf2263a458c9ab03ee00cc58f8c3f132219c421889b309631e8c8e5410f897e08d421488f5093612345cc8af316162c140fb810f15fa148c2cc88b1135e06541588da116222d9419e834d06b22a7454381eb0daa0fac9d4831705d2000c06e84b10b6e18643a74b65806654a410948b197322c140fb82090936123402284b1095e15cc2b888b10efa1e245898b1121d629541528b3314322c7c19e834d06b22a74543842f1816)))) (q (q (ReplayFast.packedGroup 6 0x18b62c286410d9e1eb48a78dc90e2a2bdc3168a948bab12fc0b8818902fa27c4a2f8a1085bf125c28f80350f220d8c43395751fda2f1454a8961053a3554533892d29ca480457b40e5a4f227444e9898d090a125c28f80e5138a0b7c4ea84c3139e16642508d551652234c48485d50516515c12f8299054a26f44dd81e921d601a475e89d70e56193c3c4869f0bd619bc33885bd1c9e27622eac4c3139e274476b873913ae1db43be90eb13b226ec2eb86530d4619bc33a91cb086626f2261c5cd0b0a14fc26142df81ca27144e8851f092e121425088811aaa2ca4469890905be17544e7878f0b3217d40b8873905161d2c12f80431792053c02b89bb1023194c26b474b93a2125c28f8485094235544968037054a424435b47398d523b5c32986b793ae43ac4dd45d5867a27440e19509137a07f433a87d10db61b7c37c89d913821a9c3d4842f051611fa16fc9d1092e147c24284a1165224246aa892d110203944e2920113b20b7c4e7878f270a1c14362862b13ae1a7c875865313750b7e4e884970a7e070ca8489bd03fa19d43e886df138223cc2858d691a76097c0f3c28b1b5503964e8851f092e121407289d505be0cf42ea81e7139e16643ca84a11aaa2ca446989090bea17ac3538ed7030a16f433786710cea275c4db89d9137a1e5c22391ca8bab0a2c157825f083319049cd41e78b0a0cf428f8485079a097c320886122aa26fc4eb85a50d960ed40f343cd8b0a274424b80371fde27643d08cfc85bf274424b80e513aa147c242810f04be010c16f89cf0b321e542508d551652234c48485f51b1e05c40c289b5136e019c5e48841051632044de42df808619040f185850a7e21844df83b505be0a2c15490a328ee26ea1dac77f0f16106216fc2df13ae169436581e685bf14fc2c285cd13a21b3c3d6914f0c2247344ec8171136a19c49e841e78c9e0f1468e86a8821f00dc79840e593a2147c2428bfb0f22128412f8d551652078c496890901ca0cf41a58357138226fc08786a905160a74973811b840226f2087c64d0c9e194c4eb82df137503963c889d10a3e48044b8870513b20a7436f89bd29ca270201cc079097e00e407289c7158e2b3c08d8639021e2b242cc81e7134214941da8aaf0f7223bc1e6833d085228ac2acc2d7098f43dc22ed1e10c423d5a214c33d069a0d6454783bb14f10f363dc81950c724b542fa85ed0b7a0f3414590f915a21dcc56983cf8dd21a2c8c743cd805a360459d80cf01ce29e4547838107771b4c37693aa876b079c4d081950a4a166431c83cd1456078c1da833d06aa0d2453c8a8f0da61bb49c3871715a61db43d585f515a2233c5b48b3510e63ef44f580dd062e0f7c1f98aa3148e101c6cf43b5879a28ac0f389a1032a149401685990c720ed42ea829b054e14042818a61148e198489d876d0bea234465d8d4f2a62039c50590df151d0ed61e68a2b03ce26840ca85250c723a0c1e7876d0f1a1e041dd8ad115a6140427f865d0dd247f43b0913b07fe1ca45238459076a2a8a1e7c1950a4a00b4a1291050d6e392a1e6c1e713420654292802d0c722b2c0fb835f055a20447418e450eda1e343c083bb10722b44569850109fe082c367865d0dd247f43b081cf0d6218a41ff87290016116455183b1076a291c15d914483cf166431c8d8d03ce2abc3dc8ed105b608ac345921b1b7e29845698ad114161dcc20f855883cf36342cc8639032e079c51581e3273e010c16c8981067a0de490d90a314f22a3c56880a7019e0f14073805700ce52144f541e78c7236341dd81e7052a0a8422e43bb8f1a1e0442141e786be2b2c0fb8033032e363431c81e715a219743d586af04561a2c5308ad30822118443788711092350c72191b683cf065c2cc81e7179e118c26388711a56350cab141e787620f2c1e489eb148e019c0f482d321e9043e01c80e5159e046c31c8079138e12fc29e85cd0b0a1edc308810f1342079c5578289a2862474237921a83cf00b429e8585111e2b4c3db86391596079c5158dc9151e0d240ff80e70dc210341948d7f1a9d079e29e86390baa17342c287b70c2205c44478ad3159607dc61d835f14c21a3c8f586af0db21bb432e8a8f15a2039c206877519d5043e01c80e5097e2b3c08d853d0b0a223c56985cd0f6e18243088acb158e01e44e381c3239a08ac0d68aaf0b762984505865d243607f40449271051646dc515884b1a86043a08dc03901ca2b3c5638079138e12fc56681e71456078c320811b155e0e2c8af93b915a22684327852705122b240ca878928aa442414582ab053e2344111821b148e2984429800300023af41008c4315462a3c53c82e50776033c1a186cb06050a2601c80e5159a079c5158acf0c8212fc03c89c7158e046c557838b27722684293802d22be2b4432785a5159617342c28f351ff21eec36c86e90afe2a3c8a18cc10e3e2b4c0ff80e70a0629e436186710ee2033c1a182890206203c404880b1216215c67786a906521cf414583ff076211e2144c0e7159607fc0b8817b141641a40b68a6107fe01fc14f885a82372b3408d89a1005a0a24564859923610a262c2828906aa0d2453c8929151d0a2632085850e9e0acc0c98527005a0f34568864f0d520a2448743cd8b0a19043a58aca82371904566811b079e2b242cc81970f2a42bc46988d116d2) (ReplayFast.packedGroup 6 0x19047b842478e96121401a824715f614740cb878109562c3c6aa85d7101e042c79e953101c2039c4fb8a17153602540cf8df6848f1d2c5818497090a00d429f8247099228dc58580430f0e18b42538b0d1aaa203c0868f3d019e27dc54288ef80ce42da3a5c0350a1a2bec3a5836306be0d545858a37150a1614430474b806a2c0c2868afb092e12140ea84c916151436242851d11dd132624280350b9a161429f8247146e078c320804310c2235c5428a53019e0f042868d5509561324262862d021a4b8440586cb166a2c340a187ad239a27da316c171031205f4a30450d819e1614407810d02e2184430587ad0b2e55a458642478a7e2c0c01a88891fca0a2c14a82a11aaa29b4529880f012e01b469d937b13ed07562538d55101e24b45e9870702e206240cb86c50d9227dc57d8b0d10b62a12005c4bf00f200e407282df090a00d428f874b001607543b687950efe2be458485cd0b0a14fc8e686e90c2227d47fa8171019a0cf46b941d58c2e20bc01c851f090a12fc31692c903c61904021850d067a0d541a482231506075454c82cb057e21845288a6b0b0a194c57c8599032e42bc12388d315521f24174805f245624de06e89f48a1b147c24280350a1a2be42cc8197215e24d646988d11aaa32ec25188f5804a042a286c64103c612142e685850a7e218454180cf11ae294415483c10a3e00d447a84a31aaa2ca4407886f12120434084845b0a1a05c40be80e107fe141c0b68a1491eb12440128109101e32ec485886d0a19235e02182cb1b2a025c851450d8ca60f0435284630cde05f428688b1812a2852316c51f090a00d41af82af129635545948b6b101e242441c86a904262d1c329802303ae10660678108801712fc01c807901ca0b7c3a5851f090a00d424b84ab1aaa2dac40788392aa2002c3b687950efe1e2c20c81e30c82010c316833d06aa088c10f82bf040e1bb470287170da62a02316c641007200d425f862d16022bfc37486cf0e2e0e141bc8a812aa62a5a316c6410b9a161429f91cd0c12372430885bb02e21b3c0858f3d229e039c4aa4419946628f451d85cd0b0a14fc8e686e90d9e18444ee871902e2033449b400b890a147c2558b291212220c59a88f50c5a0cf41aa834900160a2c14e82a908a6113420c8a21143e28cc5118a25012e07a429f86d31a7601b486981ad13ba289c4ff80cd025204e2005c51f090a34647f786a90cde19d4326864f0ca622c400594ce8c5b147c47a848509562ca44848d5511a621bc407862d05160a7415488d703c6190402189812146025c49a8a4f15022f0c0678f36926b14fc69d8d9502e206e479e89de91af288450f8a33012e235a47ac48511df16640cb8f0291af14fc69d806d02e23cf44ee462d8a3e34647f786a90cde19d432684d10c9e194c85788b10016293c3168a68801719042c2853f001629cc8a88a708017010c32081e3057e025c0608d95001624ec52b48b19466288451e8a3b143e17342c287ad202e1ba40f480690572094c7fa83f507211d2e28f8485006a1d2c582879106c64bd44a585610d8a1b246aa8b071506203c469892d17a642bc0b8818915f227d442dc06721051d2e28f8485006a125c2558d5516522dac4078909107255443a587950f221dfc3c58afd14722c4c588853f10b629bc14e88b090b7539442d8349153922c60f18a6f0cea51fc3518a550c9a41ca42dc2bf012e539469d8a9d02e247e23a5c4850a3e12ac59489091aaa24b4469886f101e127c3a5828b053a0aa4458836310b522c651c8a6f14aa010c04b806901822f0c66a817121a22bf242dc94710862f4c361864d02e20624ac48005000e010c7e0474b8a3e34647f786a90cea1934329874b06c60d2451c8b1314de539454e474b9fda28e45378a550c5b025c81a42df807212fc03c80e5006a12e45789277115e269c28f88c505be2ad4316828b0e96216c4c384c328ae2bb44b082a5178a29346aa8b2921d6234c4848af50b3e1e242fa95152059216e5e28d55165224b4484885b0d3e210c33786710cea0d941a88af714ce258454a80970402410a42dc78f0f062bb457a950921d6299c1498a4c90871c14315869e8e97193c3298af50e7343ac526462d8a3e00d4316898709862bb45e28b2916d6242441c8ed715ea457c3d790eb12c2293444489150ca60cf454a86a90d461bb43be866f0cea3fd457b8a670ada405a316c4970a3e2f144408b29121218b419e836506a2258454a81e300860b549738c5f03da299c33a87d10df21a9a316c51f178a220424b80351fda22243c7896115da010c16a853f2a1231ec6df8a6700f628440fe85d581c61f3a16fc03924ee147c01a84bf05be261c2ea828b055e0a74154896114ce29340f186410086025c636939b17862a5419e817101ce36d45e245d5897e00e493b82df130e125c28f80350baa0d7c1aa834912c229fc54a81e30c82010c4308c6d0ae615bc53392c52869175625f803924ee0b7c4c384970a3e00d42ea876d0f2a1dfc3c58aed15ee2bd42e685850a7e1ba436786110e2a06b43208a1112c2038c0fb8f6b1e621f5c418883b099a022442b89110d46299c337862b12a2405c1ff83291529175693b8039006a17545768197218d175625f927700723aac4b0804305be261c28f85850a7e218453f85d50c5a2bd432783c5185d)) (q (ReplayFast.packedGroup 6 0x38c2fa8a1313e62a042ec918103d61b4c1f4903682a300e401a8fe31aaa01b44bf851f090a05c40a88a330b3240b40bf818b0b7a27fc4ee806709fa1ebc8758a1f0ca63be4337867116f228f227eca330b3228ec2da95691daa288a0a8c171007200d47f18b6b10723554407806d0a3e121425f8889203a505414582a5039e059cac48003000213f40a889510e5e1ebc1f88db30e9525462da8ed502ae0fb45278a5714821664ab4415182e205442da90eb149e05fc50044fd82e200d44f989df13c21664816817f1d7a025c2de89db025e3ada0b3c171019a062c0b9810914d2284c07085d920d101b601c851f090a12fc0368b0515f24bd40b386c502fe062c36186c9160e28544fa8a8307e202542ec842703d6037481b406d80f200e424f85950a3e121401a84bf1fc6355440788d300da2bf42cc8f032a6250ec0b88a1913f2025403382471472010c788424780ce00e425f888905160a945e48a55000643ac1f6824680db00d47f18d55125a203c28f848525ea01b4382856909fa13fc36c885b8212204607085808a0b147c24280350b9a14fc0e19509098614143b686110ae6204458287830eee252c5838b091aaa3f0c599880f13ea421c50a48118a7e070c2e69509098614143b6860f0b2e147c24280351fc62ca45b5883910b629bc8ff8a3900863154a3480571021216e01a8fe316d620e46aa880f1652070c2e6853f0eda18442b9860f0b2e542428f84850f061ddc3a5885b02163cf4071893900860b5462a8dbf28b524e651d8fc313b9216e0e1853f10b6010c16a8c55029e36fc02b84d70ca656240b98a0090b714fc2e68a3b147a3f0c59989dd02e627fa3a5c88923fe0a9453890eb147d141628f84850a0a2c1453592f50d8a252c5838b2921d62424528862d8ca60a4c3544505806a3f8c5948b6b121220e40368a6f0cea47fc6808a390526010ca34406d806a3f8c59489091aaa24b440784970a3e12144218fed21224bd4329828b0ad236fc08480e3140243ac50d400b897e01e401c80e505be00d4005899f135626b47f18b6b107255444c9850500da0d8c1aa8349135e266483f899a8a0b147c24289a916ce1664654406d935600d47f18b6b107255444c9806d0f221dfc3c589af136626c42c283f58c824542036c9ab006a3f8c5b588392aa2264c6aa892d101e220c242806d02163cf45e980e701c6263c4d7899b1322068c1fa406d8b9a26ac01a8fe316d620e4aa8899303c635544078883092e12140b8818902fa263c4c8806d135e0fd44cd80e70212032406789990da60e1418b831307be0bba1fac6410b0a1734376837901e63fec38d8b910a0a1b0c4cc8597019e1f12036c9ab1fc63554496851f1fda42449008705053a26c44d986d9132e1e6ca1c400b897e01e401c80e505be00d40058abb1fc6220c59a806d067a18b43b6874b156e55fc3c4877d157e2b0436786e90bae1c5c7fa86410c3e18642b98a29069a0d645468a7710b60fd4486c3f701ba1b421facab70b3216dc4f48751019a0ec41fa814300be291242dc17102fe282404a8df68e9718b43b6833d006a2ae47f18881092e216c55e85851fea1bb44b281ff151918b601a8ab91fc62ca44848d5511a6147c242874b156e1664781902d287605c40bf85bd13d22824033862d14520d3454680f31306297c477c67505323402316c17f141202540b88ab900862104316867514bd1d2e19e80351fc62ca448488810a3e12143a58a2903c6010c42d8abd0b0a19047f5890c90b700d455c8fe31aaa24b44078b6b0a3e125c242909106ba0d4455f8a77151a23bc42d81b9035a27a4aae8a0890b70d7453b893910b627a249cc351151a203c55c85a7019a22b408286f701c2008c07188db141219c404a90cb158123be0b8885b02e217344f48173141202540798fe102da10dc097474b867a147c55c8497006a0d940fb8abd12ca16147fa87ad0f422afc56084c98c9e19c477c406d957600e401a8ab91fc62dac41c8b2912123554407851f097e01b43b684c9156e55fc3c495310efa2afc5048ac10d9e02542ec86e92872297c33a91ff1452190438b83790c5a47e4546462d808605c40c589e900ce2f0c5e48a4505163e62264c76d0b9a14fc3168abd0b0a473426486108c5b1db43c18777157e2b04316810d1e7a033c4f488ef14ed18b629f85cd02e2184430785730b6227a4066817302122824073809521962a32036c039006a2ae47f18d5511a6203c28f8497090a12fc0368ab70b323c0ca98943b02e228244f4809500ce18b45148043108202f452f828b286918b601c803515723f8c6aa88d30a3e12fc0368ab7287627a4033880f2a6228242cc902d0b7a1214781817116d620e4444901d282a0a2c1528a5f039e2f2452280030c5a29dc067810901c2039c4c18a8c8c5b379c1f98669048f16d40ab406d848e2af401a8ab91fc63554407851f090a173429f858500da28a40f1864110c2235c53b8a45019e194c0868ef902e219c430887a1158101b629f803515723f8c6aa880f1112407414582a514be291404b8d3b00da13260b88f3d13d1091e01a8ab91fc62ca44848d55125a147c24b848510863fb484892f50c9a194c1458abf0d92291453b81e900d22c92005c2df097e01e401c80e500161d2c3b68247067a0d8c1af835506922c2c51b8a851536) (q (ReplayFast.packedGroup 6 0x8a40db89dd12fe0542114c76d067a12fc20a89dd1466019c3c4877d09fa2aa451e83f1068611ec2178a248273234c40784490972169c06688ad0df61a240c587890efa17b408280e70046038c2e588c3118a232c471883d102a237c47488650e4a1b3437282f305f21f440a181390cea017c095842104520e72344ca3305aa237209dc80f067a0d941a68359027605c40d581b70d121fac4ed815113c61e2407181eb0da627ec08283eb01920c5a344c8d3101e12e42d380cd115a04140718a130f121df42f686890d9904ee3b6813b0fd61e243be87e5105a1fa4553ca8b14ea2a242178e66905b2a1c4778b108fcb27944f189fb271a27f209dc8d3101e12e42d380cd115a04ec0c585ed0f121df408286cd01c61a2648982479182172a09dc20915fa091c54b8a8114d2080c37683310cea0a649ff8aa70d46284c09484d502e604ea2eac4bf00f200e407282df006a3f8c6aa851f001601840b384850d121f940b881ab036e1754ac389f28bab234c40780cd287617523f2cfe3165224246aa88830a3e121425f882d0fca105451089dd0cea019c68084fd052643ac50f441580860b5420a958900ae019c3298dcf13e52aa64ee8a23147623be36a89548fcb12fc7f1882d1aaa234c28f833d090a0b0c3f288dd0b323c0c0bf88ef12fe27744ff8067086213f43d7847e92ab07ac9de48ef93f228e4472c06708292376519945715f91f966db84ff067a0d741a882470fca5634033817f082a27fc51280f3130520b66aa88d31652147ca1d8a33008610540a780571f6a293a344c0351fc62ca44848d550a3e0cf41b2834d06b223bc34484c90fd72a044f98afd0fd307ac36993bc8993147c24280350b323c0c2cc80351fc63554469851f0bd62ca448488ef06b207dc1b28881092e121425c80fd01fe1f3c0bf88ad01221fa43f588e511961b3426485ca848f2a5c1238a808fcb278c4f282478856091a344c8d3101e0334a1d8a97150229a4215824702e206ac2eac10501c6284a123c097058636dc23b850107ce0f54a2541678072121425f84c3048e059c58582d506ca28da123c4bf0986070c29f8039090a147c1238b0506ca252c9648b29008631540a7805700ce29447da89f4848f00e428f84bf098654240e1853f0b9a121401a84971fc635545948909048e1db430885730ae21a243f2882d038612fca8484c30b9a14fc3b686110ae615c4242851f1fc6355459489090d121f944968881067a0d741a886f9212217543e8893903da52323f2c33d04120d941a68359040627e454e8a8700ce0fa406e833117524a02344c4bf0a7e070c2e6876d0c1e165c308856f0986542409980cd0b7622b487586fb14aa29bc85388dc848f00e401a8fe31652242425f84c32a1214fc12386890fca20b651c89f9008635d23f2c4bf2a12130c7f18b291212091c6aa892d0a3e070c29f85cd06ba0d4484885d512721a7c02182d50ca65622344c039006a3f8c59489091aaa203c44084850b4e03344569559097e54242618247038614fc3448a39143202546b446898072125c25f9509038614fc1ae83510dee175468087d1051607f46df8a028bab12fc338867514e6296c0368a5c848f0d944778a6e80c3002c25f80790072039416f8485006a0184123816715f614742558d55101e17544fb860583163cf22eac4bf0072121401a824702ce2bec581851d095635544079531142e06ac5b58839110616640338415179228dc00181f71112084411c895514a5059e5818497006a14fc0e1950914da07f40b385059102129a123cb0305160b544448a3682cf36fc69d8a1700f61752036c3690c09018600584bf00f200e407282df090a00d425c851f0a0a01b403088b915f223fc3c4877d0f1e2c1c582915f21d64b245288653054a252c5948b6b121220e435191ff0d11018625f80790072039416f800b0a0a01b424280351fc6220c6aa8b6b101e20e40b3810d1e7a03240678563048e25fc03089dd14460e040f586d3207d018628f8889282a1a741528dcd03ae01843a5c7e11059091e03684bf02a2019c0db8415155201b40a881b700ce00e401a8fe31aaa12144448247054a1e3c5924167897e01e401c80e505be00d47f18b6b10722ca44848d55101e002c282806d0eda147c24281710e9625fc0b387e5146627743be953100ce13f451e89ff21d61ba42eb8b792872287c3378a2111bb194c14986a28fcb12fc03c803901ca00d416f800b0a0a3f8c6aa880f16d620e43a5897f02ce1bcc0b888811106125c036851f090a12e40fb888923fe0a2c34d869d054a1f44ac4800300022c942cc877d2a62373403087db0fca237404886e51713039c3e74b2593e6293c4aad0eb12a1059e0c5816723fe28ca3a5c171007200d47f18d551102125c0368485097e1d2c4aa815100ce1054554ca3915471e3c5194955901e169c066818b02ce22b457e81fd0cea1bd43e8474b82e200e401a8fe316d620e46aa880f00da121425f888923fe0a2c15281672b12000c0008151048e25443c7925c82a327cc3c789f880db00e428f8485006a12fc036897f02a24b2457c8599129635545b5880f11a620e4a9885eb0bea47fc50a85bd02e229ac04a82c31b6e10c4834850105bb0b74143415180da00e428f8035097e3f8c6aa880f11a60544086810b1e7a0324067856301c2) (ReplayFast.packedGroup 6 0x17346c682d905a628e450f85850f6e184430491cd02e206b42cb89dd09fa27fa2e9cd8d097e2ae4964863d008602dc52884c513ea017e2d380cd03120f1c02f8bd70a75131603381b92609031601a8d8d092e36944408d55101e24b40628a2903c618f402182d9043a4a2c0f68ac10db61f44382866f261d03166c684c50eda1e1c3bd853b0ba618f402182d9018a4a2c0dc89fc8ba728ec4ee81b90b62184a29dc1891e7913166c68bd30e0a1c1c0b8818902fa1b7c36d85690212038426282d9260a4a2c03389fc898b27fc5128a3d012a432a09cc4bf0b9a018401c80e51b1a04e42628ab9160a16143db84c90c2218248e682d302e206b42cb89f514a2285427ec0cd078e017c0719484898b12fc01c806101ca04e401a8d8d11123f941458d55101e132455e8295098913262e685850f6e486c30491cd0b7513165378f3302e206e4210cf3d13f104e601a8d8d02722ae416f87870ef62c1c584928b084220e46a18b6b1b4a124401285d3246616c44fa42df8c2e20bc01a82df084213146aa880f125a2f4c0b8817d11624baa262c2df090a00d44a58da5098a009c7788bff04220a840eb442185160b1c10981ef14d50b7e01a88391076350c5b58c7d1b4a1c1c01286f0827300d46c6849703ee22247f2828b11023554945880f125a04e43b690db0cde142c3e892eb0db605c40dc8f3d13f904e67cb870502e21b6c7998ac1052a29ca072c03900c200d46c684bf24ee157455a882f01ca2bb428e81970272258431e939f00860b6416f898706f2486c54a8af501ce1e342cf810b073b2cc485742df8a3a49dc25f879324c242bc6c7859f13e22bd4033865d181104e60cb851d006a07dc90188891aaa2dac1508295101e20e45339531021a08447998a1103ae067c06589f081cb00e493b8497006a363425f80e512c2078c02182d905be4a2c5798af70db61dec69b40e5897e173493b8039006a363409c89870c7216143db888f045647343048af701ca299a09cc1f7092e00d45dc8da505160a549458a671efa2bda030cd8d007201e425f927913a227142428061067a4e7c12f9409006e0d4c1a389d5137e270431c86d30dda42ec9c387170e36273c4ec876d0ade15b428e8599205a3c0c2e181710d5626da030c03900f249e424289d11b1a12fc03089cf0a3a166409c825f073a27543c98f610bea363c0b889b500ce4c121cec2d9008618f40f18d8d1302486c85189bf13ae3ccc05386cb0f1a05c40338d7d01a226d209cc5990a3a12144e88d8d006e222414a89bd1e6608ac0b8876d1e05018601c807913a2125c93c84851b1a12fc030825f03c618f402182d9043a4a2c0f689d905be275436d877b02721c1400b928c85bf0b6431e87b7045308ac85141398086078c4e886db0ef6239c382867f124a26f442b8c6d1a922702030c4bf0b9a01e44e892791b1a00e401b806113aa161431c87b7111e182411591cd13b226f4072c5bb0cfe0a543678bd1171d01864e881f7006e2ee47f2828b052a4a2c4de8f7d13b1002e01c8079097e039401a82df090a002c03089ad1fc6147c6aa88d302720e744d485990842264c11489af22be0bcc4d8898f0f1250ea114c78f045110860308039097e01e4072803505be002c4d68139073a26a419e89ab06ca0d341ac84c9135e266c4cc876d0f121bb4369853b13610e7619e89ab1fc63554496851f090a059c4c981e3073a10544d7835d212226644d886d507d6255418b898f019237c220ac167132616143dd8ff90c82266c6608343133108a64d58fe31aaa24b428f835d212208a44cc86d513610e7619e86c305f226bc37d822885f316143dd86410e3d08a60f1833d13563f8c59489091aaa24b428f835d06a242444cc899b13620fac18b800900063dcc62f89950c5a265a0b3c365069a26bc7fc899a827300d47f18d55101e12140b389a90b3254c44c885d90272264c302898f05e626bc746822885e7457c1c589b12ad21fa44cc4167806a26ac7f18d55125a203c44088570a3e12142e681391326059c4c781bb05e626bc9009091045226cc4d8876d22663f0c2b8850111e61da44cd83ff03fe039c64242f38b0a1eec8af86411a8226c466085972ad22662114c03513563f8c6aa892d0a3e125c383886724021b248488fed133626cc4cc89b105160dc49c441679356033479e810902e6039c4c8899b1cae3fe428589af11e648044d94139806a26ac7f18b6b107235544078485093e08240fb888923fe084402a828b054a265c0e789950272263c03883ed24fe094c4d886230b4a55a400980dd133104e60668f3d021205c40b980e120d22642030c00b097e01e401c80e505be121401a8061067a059c09c8b0315f6125c28e85990946355440788d3045228dc16a945727362c2c30d835d150a25544fb80cd28761bec4564229867a0d941a6835916162a6c54286d312aa27dc066818b020a17b407080e30b7a285c04a81ab1c1904e625f80790072039416f800b00c2059c19e84850a3e04e457c813b25920b54a2b939b160a186c3c7835d12962a0c6aa895511a650ec4fa413b8b3222cc489851f067a12141b28359160a252c5418d550da6234c4aa89f5019a50ec45687890d9904e601c851f097e01e407282df001601840b38485006a125c7f18883110235545948b3510c624242ea813b0272))))) (q (q (q (ReplayFast.packedGroup 6 0x274424b84851fde27642eb810f04be03544ea86410dd216143d083b5287252645d940d5890a1e444b840618072002c018852100f212fc93c8af124ee157424b87ff00c208e419e83bb12c2078c8f288811aaa2ca4469890905e603544c3915f0a0d03568f28b290fe23554469880f067a00c4290835d06a229fc54a85a1142217642b78aed0f1e065484c943b015a035400e81048b4300c429080e302f601f40828b8500b603522b7c42d01e606bc23b816907aa0fa409743bb867a0ac41b2834d06b2261c54a8a7f1ff21b4c5768955209908e625f8039001601e493c8af124ee018424b8521047225840f191e51102355459488d312120bcc1dd898722be0e2c283c64115ea086c0f695651422141c5768509832a5162283c5d90f763fe470281af040e15fc83443bb892e479459489091aaa24b4469852107762bb43c781950bea134442143bb892e47946aa892d24022bdc2eb8b290fe2220401885210f520eec14f8a670d2210cc4798769152a1b640ff886708431a6c3e843bb8f52125c01885211c2e3fb45088783035e10d457a847d07de0fc452689f1030e02d2179c28b057a0b245338f9b149908e601c800b15e249dc062c03105622222030c49700622ad403080e506c60d541a4898714fe2a543768b910b0a5104576406183260acc018852105fa2cfca3c405f8efe1e2c57b915115e9002e01c8079097e002c02f898d134e01844cf80c5067a08e44c981e30c7a48dc16b8bab044626c400182f3135e1ee426342f38b4a07b40f1833d1356125c242803506ba0d4436289991336369410088831102265c3e280cd01f6263c3e783e901120c3c4c8832f20a108e619e8365069a0d644d7899b07762662062c00b00be12fc01c8079131a269c030899f090a00d406289a90a3a16647b688831aaa2dac407892d107218144c78239132648dc17989b1135e1b143c28706847326ac4449415051608e4a9c8994818b002c02f84bf007201e44c689a700c2267c4d58497006a14f42e694dd0f7a265c0fe80c5132648dc16b89b122864a9c86d8585136619bc4d786db26f103164d594dd132e07f43de853d092e3f94444888105160a3495390db132a26cc33786610fa238ac36d89ae80c300d403089930c7a031419e836306aa0d244d7899913361b4c37690bb0e2e26a43b6850c818b01844c9863d006a10844d48b670a3a14340628f6d0eda1e043c689af1aaa26cc4d8880f0dd21b3c085871701ce0de44cd442180c2264c31e89ab092e00d429e85cd084226bc2c287b7111e18446e489b302e2266c22ec0e70dc2042c404885703fe3522210c5cd0a7a36946aa880f125a14ec4c78229136219743d885b10c1e40c40b88999019e0432114c6c51e510186242803513560d7c7f288891aaa0a2c150880f132a14ec0f4898f00e243d41fc83f3136226642d2956880bf00e403c84bf1b1a017c16d8473293e51749538061006a08a42428421259228cc4ff8a3d092e14742cc817f0b8636b2210c485006a363416d92a728ba527c210833d06ca0d34283851d0b32142416d8f650c721ee422e450994322c4c0bf85c32049141e57e8a970f7213f637691e0884312146c682db254e5174a4f842115f22854584851d0b3205fc2e185d50bd9108601a82db28ba3634a4f8fe51aaa203c27e8f33045604e40b881b70f72108227ec0351fca2dac41c94151aaa203c4418889090a42cc196851d0b3254c411c8a00865b293c1468a68845300e401a92770aba25845768a1115ee125c3ff851d01c605fc2e18da51aaa203c4699531020a17b41ac85a101a901866c6927913a2097c4e789b713b2121401b851d0b32170c81690250eda05c4a4e405f9b1a00e403c84bf00c200d402f833d273e50240728229145228e41aa832d0657288c16fc6d3217508a6242833d006a36341af834d06b22ae455e8a8d14ee3f9431c86ed0da6355438d90bb0e2e4e1c469856f0ada2adc3b68ac10a3a166478185ef02e21aac50440e5956a0d7c4b0405f80c2363401c8079097e0394242805f05be08a455c8af9259214742cc819703c618f402182d90baa17d43b687930456428c582422985be121401a8d8d065608a455e8a29156e4e7c16c851d0b320e1490d8f6d14ee2afc6aa9568845312146c6832d03c618f416c822915fa13f44c0921b0b4e06247a78a810d962bfa114c2d9008618f40f18d8d0a3a065c286911f0eda08a227ec2d9008618f40f18d8d13e62bf403380a721450cb65198a390a1a18e4a69432b892e0b7c01a849f0de616546d28d55101e04e41958a29156e0b642e9432b9b1a031429d89f31466019c0f1863d273e010c16c821d0182081c2838509065a0cac2c042df890a363416f84fd15722be4582851d0b32065c31c85d5215e1e043c68b0928c62c1a2eac035126913f616f803511123f941458d55101e17541458d8d05420a5427e850d0eda1e04311d13721b513f66c68a4f14d22bf4347863919a50b7e27e8ab915f21e4c16f44fd806a22247f2828b1aaa203c09c84fd0bab2adc2e9d5310c0a28244f48095033e4baa27ec295018a29a209cc92d101e3634799822b02e21db45e940c58f26143202fc0610072039401a8d8d097e04e42e980c500be2af451482d90991017e01c80351b1a12fc27e84c9147218f402184c5016e27e402f8a5489fb) (ReplayFast.packedGroup 6 0x5445808a9715fe0fc4217837108f516865518ba487df00c4290848512963554407892d077e480484880c5087a0fbc2d0828b05561a743da86f106e23e944fe929913bd1bc64f2951914851a7658a89fb02ea2a7c3d4842f037611fa2d0c521006212144a5843d018a355449690912402203c1df83ef092e2ca448487f105e63fb470b81710eda07942d083710d3a0fc423d86ab885a10bc50e469d93b627f42e9ce570a1623ca2d0c5cd13ca2a8450391331f8610d42b9850302d90fbe2e68939147a289428088f2877f039c36f81090ad21c0a126c9e52aa6278a0f2cb1513f6286c21a8175205611ec33783ed29821a8a0bac37106fa2a7caa98a88801f035401c8061090a002c018852100f227444e98497094a220c4408d5511a6079419e800f13aa05d44e7824d0562097c8af89d728b202a4960424d93a2125c2908031094a220419e8175139e2ca44848ed7295a532c4eb89b5136e457c3d786cf07e2068412f895508f626fc2168341138105d64e885850f763fe47fa89c103fe08e2007c1e500720184242807913a2125c00585210062274c2528b291212355449688d301aa12fc84889d7001e273c1df859920ce097c0c789b52a3226ec32982ab17d5003e29089d113a6121424b8031094a3554496909113ae0cf43da800f05160ac4155829f04be26ec4de81e31ee60fbc334824d000211e41368220801f14844e889d3090a125c01884a51aaa24b484889d70f6a0cf459487f11102003c1fb89d902ea26d41f881bb090211ec15e842f086a26f44e08ea3136d0fde33887771765003e4e889d3090a125c2528d55125a42444eb86f3067a2dac24f825f0c960d6c6eb89bf039e1b541f58439062e26d4064800f0b4e22b437d954a83cb00e4030848500f2274424b800b0a4200c44e984a51aaa234c440888301aa12fc0f289d5018a097c0f1864122be0e2c4eb85a50c9e373402b805d00b626ec4da82c907da4624780825303da000c310823905f21c5c4e785b50eda42640b881568473274436c86e90fa219c44ec41e5890a274424b85210062129459489091aaa24b411c89cf0f1e301c9c2884305160aac14f86c30d9219344dd89bd03ca26fa11cc48513a2125c2908031094a3554496920113b242444eb879d16521fc44408857047226d402d910d02ea194c158869d1376097c4339299138105d602d89d1092e00c4290817519b908e62eb879d13a244cc7e185730ae2140428188f30ed238744e083ff136e07fc7cf41758bae016c0ba80af136e01ec03f8e1d137a15fca1c40d580c200e4005852100f212fc06a8239067a0fdc5818ab90566064c1b1835f06aa0d2417e8b0525922a0c54c88d30c821b4c3768b910e2e16143b690d115f10fde19e80d5090a00c429084ab110622046aa8b2916d6203c46987f1121220e421e85a107ee2aec55e89e90ba62adc0ca914d28b2291455f81e900e219a41fc86cf04a610e41458a77167e3bf22e9c4850a42161464d8a2903c619048aa8abf0b4a193cab48dcd14ee017436980dd214a29121fbc33d03260d7c1aa834907ee2c2c4fb8a37150a2a6c32081e30da61bb438d84390e2e1614586876d22122bea1fbc193092e00c4290944705662d0c70b8fef19ba2cfc03f84d5020a1aa435180c90eda1e2c33785d314662bf454089f315fe078c1fb86d08ba717342e9862d0d36161498f469b96262a7480b8a6e8c5b2c4458a8a9f143611148e545d3947a28e44ff8a210dd250e22d0c48509563554496833d06c60d74a048abb13d229dc0f19091157e141e36a8438887b2ca43f88d55101e033402d81872a66041221cc0dd224d08e624280310a4208e45818ab90566064c210c2fd101e353c1ddc01d004a2d047254239890a00c429084ab1aaa2ca440787f104720eec55d8b0b0326353c29d810d003a039c4fb80c9019e392c54d8a85054e07ac369836f214a294a1ddc485006214842558d5511a6203c1e68abd07762adc0ca914d0c0a51641798a4513d22afc14581e900e20fe487443bb8a42121401884ab1aaa203c1e68b6b10722ca44848881092e161464d8a290c820eec14f8a5f08422b0433884391b922a340ff86e10fa110e63b687ad0d3e193c55f44218b9a1ba43d086910e2a472c3b086cf08790eee2c285cd006212ac6aa880f079a125c1798171030e27a41dd8ac10ce22ecc3b687710c1a16c455f43bb806212ac6aa880f05e605c42c285cd16521fc444087a1228e0eec3068a77157e165cab443cd8566064c1794239890a00c429084ab1aaa234c1e6823915763dfc57d4239892e00c429080a1047210e43c78ab6879b121401885210956355440785cd079a2aec0c98d4f0a760bcc07080e701c627dc14d8a9b142e068c4c18a6c879b173424280310a4212ac59487f11aaa24b44078881092e4804848823915822afc3cd83bb053e297c3489017151a07fc43386df08410eee3cd85cd092e00c470b8a0905e605c40c389e90b62183c6a085030ae615c48659439151a297c0ff80e71f910bce0188b3f021508e615994fe81ab1214018852113a2274c4e28497056612947f78b2913b21fc448485d719ca245c4db89cf01aa0cf411c825f05e6275432086e921610bce24289d1094a35544968fef13b21e441a59091176627044eb866f088a1bbc3cd876884730d841e689d481ab)) (q (ReplayFast.packedGroup 6 0x28dc2d08a84827706ec19e836506ba0d4451b8a851536078c4aa80dd07d21b0c30d86d5061e2c342d287c501fe04ec14581e48277385c0598a1700f6395a07cc0a300c200e400780d5090a002c018852102ea03e457c8599027606549648deb03c62944164824b160a457c6198b070b6a000c000864f28b2234c6ce87c9053e016c53589f51d7a0fb4986424b890a14844438bde81f312140188521095610f4197824b0fca00c42908485095610f4125832f16d620e46aa880f04da14240678359146616640ca8deb020a287c07c8b3e8a1314840188485095610f46aa880f16d620e4197824b04da0cf42848881092e1fac554882d0b3206540fb834d0f5e1b3c781956512aa1df450281a1154d09b619e803113ba27e44f981f706b20ac4107819513c62cfc0e783eb020a0324368424b890a0cf429084ab1aaa0cbc2848b1115fe27ec3128599032a078c3208deb1e06295c3b6877d00e20fb4164824b23122c5423c826d296d142646985a52ad214243f54625867a2c4451d89fb06b21fa4544432f890a14842558d55125a234c19e835d21222f7c4f98aff11de2a020bac0a3067a003c06a8061001600e425f8175065e2c147fc8a99069a0d0c9648a830b431b4c17c432f897e00e4005806101aa003c0518175067a1214018852106ca0d741a892c915062a644a581e3165210f43f8890913ea16840dd895501ba0fa4145861b061e079610d832f08ed05d62e6833d090a00c429084ab11063554594843d0fe224240f281750c4a1cbc8af87b513f220b40dd8fc307e20d0c2818481153a395c14589308c4b078c19e871f0c4a169432795691b9a015c02e872505f21b4c3108a4107da0b241294725950e29544aa862103b1189619e8b110c4a0be41a186d315111c7e4fc89fb05f21694ab486d313c505d62e6871f02ea28e439289dc82eb1cbc19e834d06b205d441687258b0a44ca38fc33d0e3e28e44ee8a3b1ff21694ab48a2303d60374621471f8b9a0cf41a682b102ea06ec312864f0d461aa433786710cea1db434d85851ff235048cd8aa08c4b2c447fc8a9e83cb1214018852109562ca43f88d55125a2204422843d16d6125c19e836506ba0d448488aa903ca1ed431281bb07e2120414583f711de2a9a312c1e313ca278c36a83eb06220c5c17480090006279c7b98c5f13be278415581fd0cea01fc78b41e583c627ec54f8a89037625541f486250c360794145829f0436080453841e59c2e552c50d876d2715028e0308039001e0354242800b0062148425f80a309563554594843d101e234c3f889f703ca2bec2cc81952a6248e4085810d142e16f4070801d019e06848c09069015a392c542823100ae017414581eb07d2092c52941e58a4200c424284ab087a27dc6aa880f0b9a06ec0f28b0b0b0a1eec7fc91331a822a6c586859701ce55a40848a8501920e040f58c4283cb14840188485160612ac21e89f7037617345b5883916521fc46aa892d101e22041df8a9b03ca28dc1b8871f161a1ed47e183f10a06120472b828b1c2e285a38fc4850b4a1b14ab492f5150a1db43b783e91e7e2c3a0f2cb03092e07dc928956514da285c07990688147018401c800f090a002c01885210972028c45e88c703ca2be42cc81950baa17d46fe877d07df172c03e95310c8a203a0f2c3ef01462c140308039001e0354242800b006214842c287bb1ff22a6407380c5259219048af838b0e3e330458386c3150616940678f4b021103160738031056207cc4768839249d028e1f780610072003c06a8485001600c429084bf095603146aa843d101e234c05181e50e4a1f968af89f915fa54642cc81951bd62952392c0390016018406a800f018a14840188485095610f46aa880f11a612fc1f780a303ca11ec2cc81952a6204346f594591436032452b89fb034201c44a8447b95fa2bfc1c585a52ad21faa0f2c485006214844ee8a330b3206546f5945905e6287c51d80f9851607a4a9740a3890a00c429084ab165224246aa880f087a220444180c5092e173423d80a322be27e40dd91332a3215cc52a865300ba0aac3518ec10cea0792051c5210062121424b80c50956220c440843d1aaa203c23d81e30b9a028c14582ab053e03e42d2864f2ad23734054810d0216032407080e701c605d40dd81e51ff20e2c6218a7483cb28648348a6e82eb27e47fc89e481f32c444fd817514ae1eec0dd8d6481471214018852109562ca448487f11aaa203c21e88811106125c1798e1702e207942d2864f1b9a1a8c35480a30cde18bc33886750eda1f3c07380f90d3622b42c2864107161b0c38f41e5962205d42c287bb1ff23fd40f28a9f0db219c437dc1ff0fa111ee2e68a3913ba16143dd8ff9037644cc6a08a251476165c0ff80e70c9e373408580a30f9d0fbe0308039001e0354242800b0062148425f894b1aaa2ca45b5843d11a624b43f8890910721bc41f78af913ea11ec96485a105562944a8c8b070f061b1497a45a18376173470b8a150b422c1c89995190ae62944834805d1a9629aa2d0c64f221511ee0188521056247fc70b8d2314d6285404c8e5687df1484242894b1aaa234c49686f1101e00c421e80c5212248041df83ef0b4211ec1558b01152e2bfc94c8a4e8de3065460f447b929635544969201092e203c379803105e63fb460381710eda) (q (ReplayFast.packedGroup 6 0xa4453442f7806214841798e1702e206544f98a97142654e42ec80f313062f52125c485006214842558d55101e10f424b824b05160bdc51989dd032a54e40858a1f003a549217bc485006214842558b6b10723554407843d1102125c25c81f712ae5054ab2826d0b3206548128f75256a1de40eb85cb11822092136c9f32a72293a125c0310a4222241798195146502a601c80a3090a01c4030800f0016148425f853d29ba1ef40548a6b00fe079496492371fa62c1c32686610b4a294402e82911a3d079614b81ef16da252a054c7bd0b9a14f424280310a42125c255888311023554594880f125a1fc41df81e505ae3f4c94590db0c9a1984337850b049602a4085801d00462e143e8805d1e4502a60b880a90c1e165c26b424b8a420bcc70b81710c1e165c6e6805d1486395c50041e58062121429084ab1aaa203c49683bf16d620e459487f1087a22043de94dd0b9a14f40f2928b21b619bc285824b04da277451095390522287a136c49703ee49443e886db14e5092e01885211112385c5128e5713fd0796242803105160b444448a1f12721b8c51040a380e2018401c800f001600c429080a1093e01e425f9277092e00ec4408d5516d6203c469883901462bb40ca92d7021a042c1798af5019200741459237170a43e402a80570c3e43ca051c497006214f4a6e87bd14ce07f403f92512aca1f3c4b08a1101ce0b5c54a90db0a16395a038c061001e00e40058521097e026424280a300e22ae457c81930baa3dfa038c485006214842558d551652203c469892d0fe201c431e81e5048e2adc2cc81951e064dd412541e5806214840c98f7f03ca08a41798bd30a022bfc145876d22b501c624280310a4212ac5b588391aaa234c21e826d145227a455b888912ae50540ca9375051629140e78abf0cc201c47d3426d880a3dfc51940a3807202642428061001e002c0188521097e14f4051863d04da2ae40c9842105930a6c1538a6b25422942136c63d0a7a1214018852109563554594880f125a1fc40f2824725162b0436d87030e0a1b14125c76d2859091e14582c1059a297c6a68a4483cb00c40c982f317a60a2c14d876d0ef6188a051c09900c200e4007800b0a4212fc0518ab92592064c15680d5aa2e203c17940a38a7a1214018852109563554407892d014628a40c982f317a60a2c3bd928b1479028e5b5883900620a3c0fb888924a20a2c52f868f1ded02660308039001e002c0188521097e49dc55a84971fbe00ec0c989611aaa203c6a782f301ce038c145829b152a2844533844101321a3c6354061801e01e425f8061138a028c19e80d513aa18e43dc8559067a05d44df87b904be0d044e086ed1fea47842b982c504064ac20bac7b90c721b4c66085712755035601c800b0a4201e493c8485006203544e784ab110633bc6aa859901460cf403089c5001e12fc379817505e20d6c364825f115a078c31e923705ae0bdc4eb86d704461e1400394870e7905d603c80d5139e028c19e8061138a274493c800f001600e44df81eb02ea275c32e86d516ba10e42db41758a42121401884ab1aaa24b446988830b3212e436292d70f0a3ecc0c78183205a1bf406986db048e1fe206ac0a3067a01e403089c50072274424b9279001e002c01884bf0a7a1734a6e87bd137a07f403f80d513aa18e42c2891d22850356a6e89bd0f7a14f424289d10a4212ac4408b290fe2035412f82d72516436c4ec866f02771b6c3e840d5867a0d6c14b89bf016602bc0b8805d233a26ea051c07900c2271401c9279090a003c00580310a4212fc2558b6b1072028c4ea86390f72035412f80f985ae0e2c26340d593a200c4444895705160c844dd40a38072002c290807924f212144e880310146273c2558b6b107201844e2800f097e03544eb92370cba1ecc12f888912ae0a2c5ec89ba81ab1b143c292f4814701e403089c5007249e424289d1001e002c0188521097e14f42e694dd0f7a26f40fe80a313aa18e42c28611228643e42378c9c814753744de853d13a212ac6aa8b6b125a20e4928825f246e0b5c4eb928b0d8a38e44ec4061807201e493c8485001e002c0188521097e018419e80a3139e16640cc8f030eda1e043c9878d13b227544eb86e90c723bfa051c33d0b9a028c4ea86390f6e42ec70286d30dda26fc19f89c0814714f419e848500621484a03834b06ae12ac0f189c1137e3554594892d014626d428389d113ae1b143c386fd0db21b6c4ec868b0f4a370a051c7f10c7a169c02d947d09ae0a6c3268b611379018601c807924f212144e8800f001600c429084bf00c2275431c80a3139e16640cc84ab1e062ca43b6878d0fe2275c32e90f70516222405a825f227626ea051c00f00f212fc01c800b24f201844ea863913a2125c24280310a4214f42e687b70b0a1844447817113b212944408b6b10ae20e4147825f1b9227040ff840d0dc20ca43e8801d0cde488c5a1406193a200c429084052406097c4408d550c7a2114469892d1efe08a44e789d70a7a19743d88b6121ee1abc4de828b0d1607f403f91b713b1003e01c800b00621484030848501aa003c051833d01f212ac4418d55165210f446987f113ee04ec57d859902ea2c2c3f48a8506b255a451b915f161905d60ca833d06ba4b5c54288ef161904ee19e813b16163fe454d834d0686) (ReplayFast.packedGroup 6 0x1c404c8007067a49dc57684970146261c3dc817514fe4adc1a18961152a02a616b84fc814706542908365007625846aa923711a64b5c57a4007867a148416480a3090a02a40038ab915f22c141aa83490b3218e45418a9912961b4c3768d550e2e234c6d84007890a0b2419e80310a4212ac6aa8b29087a203c07f824703c618f41118001000e0a2416f8ab7157a1664781908b0eda2afc8f0877308750b7e1aa8455054e143419742898fe200c429080b3016a007408280cf05ee0cbc882876d098d091e16484850062148425580ff048e0a245198a2908aa1432144c485059214841af82a3156e2af452285991e0618e43309242848f12140188521095603fc59487f11aaa203c21e900d016602d402b801d020a0324067824714520d24125424786be0c3c6eb40ff96521fc46aa880f0a4200c421e828b016602d400e807f020a032406782de8153121416480310a420d8ca048ab70c7a252c2cc8b291e061fc43b68785048e50b2051c33d156a2bb4072836306aa0d240f1863d130e29fc54a86d30dda1c5c3b687ab15ea167c6e88e5314cd0266030800f0072002c0188521097e14f42e6809929ba0924051848501520a2453740a98072028c242800f01321ef425f94dd0b9a14f4038833d00c2002c018852106ca0d741a880a914d64b245418a9900fe48dc16b8fd30ade2c1c3268661142a1694528817b00ba3482054c06100e20d741b280390146121400780990f7a12fca6e853d067a002c0188521092e12ac4408d55165210f449687f1015203fc145928b21b619bc285832b03c618f410d81ed040e55943e88e570db62872195caa9147a1b143b78fc681ff00c429080b3016a01fc51092a9147d02a600580390a4200c40518061087a3554038835d06ca121400780990f7a12fc2e6853d067a05c407f860f0b2e22b43628939246e0b5c2dd8a8907d21202051c00f097e173429e809904925374038833d00c200e4005852124ee299c5798497007607f41b2835d06a22204ab2896114fe2a5450882d70add026625f85cd001e14f40388061001600e403c8099014602a4242833d00621484255843d07de0a2c1dd832b03c618f41118001079e2af41aa82a705ed0cae19e8a2914720d5419543bb85160d7c15183ba87df1214018852109562ca43f88d55101e10f419e900d016602d402b801d00fe041406480cf05be0eec1af83490496078c17b83cfa17618846f443bb957a48ec52242df84da0d7c1a4824b05820b3451f426d948a0aec52f40a3890a14f419e80310a420d8c1a8940915722a340f1863d092e12ac4408b290fe2091c945821b158207b410086db2912297a04cc33d156a0d8c1aa898705be29fa038c061001e00e40058521097e01c4051809904da12141f78af9160a16640ca86390f7217546fe85f50b7a0eec14590f9160e1dcc1e78b0887771214018852105fa203c1dd810a87df018401c826d090a02640518071001e002c0188521097e12ac6aa8b29087a203c3f883ef0b320654a988f03021604343b6801d019202b4725805700ba08d4145863921f243dc330840593be28040d0895087df1214018852109562dac41c843d1aaa0d9c519888912ae0a2c3fe4367a46e11ea136c099014601c4030800f0072002c29084bf097249dc457898715da231431c819504da0a2c1b390f900ba2bd496a8ec10b3e44246fe87730b9509b63dc80310a42222417e8961101e0b5c1c5810b23c2039c3768a948133028c0388061001e00e400580310a4212fc25c8099090a0b2413685d5117a2ae457c8b05118e16646fe85f50c721db43c0878d0b962c1ca98865d101e43dc1458d9c84db0b2424280310a4212ac6aa8b2916d610f440788d30fe220e4085810d003a039c07180c9019e158c05980ad0516015c02e83210496078c31e832f1bfa16f41f789e914ee09b452243ef85160a6c286876d0f021e3487b91370cba18b2197c9f3150209b45274321851600c41569415061f27a453b8a45039e09b2164c193032a2ada051c07100c2003c01c800b0062148425f853d0b9a028ca6e824915e629bc2428289895601fc11a8b29087a1fc44fc80af05160a44a9c8a5484931ef431c858505121842051c4bf0b9a003c29e807100c200e400580310a4202a40518aef15722c1431c87b70b0a0b2430882fd101e14ec08589f501c6068c50a40a38016003c0308071097e14f42e680a9007200c429080a3090a12ac6aa8b2916d610f440787f11072042c08680e1003a039c07180c9019e02b4059805700ba0a2c124824b03c618f417b87b70b0a37a46e4866114850bde4fc8a8714aa09b61f990f4849300c4124424b947227745128a23143e07ac1b7925484930a3c14b89e9151a282452f81a3130502a60b88193157a1edc66640a38072125c25f800f0a7a01c4030800b00622ad44c381930c721edc2c2888f15ee028c4b08dc9152a07fc073840d0dc20ca442e87d500fe299c34782c121b5028e24b80310a420a3c1568249107101c6030800f0072002c0188521097e12e403880a3090a02a412588bd15f2231c2cc81950baa37f42fa877907dd092e24280310a42125c2558d55165210f4407892d0fe20efc125863d246e0b5c17b830f02162f4c00e876d170a43dc02e866104da4dd452b430f82e206540bd8a97142609b42ec80f31306)))) (q (q (ReplayFast.packedGroup 6 0x2cdc16e91ff12b650e44b442cb8b0a0acc2908193005a1af430a86c10ab6073496386410596492c4c4914f0f5a262c6e4928301ce10345e3832485970acc35f86bb0c2a156c1658959060221bc4358b6319de3a9c26994ec8603078c931846312da0ec4369838527750b2e2d58300839b14845f38e4d09aa541a07fc79125e5028e003855b00f218d404c894d005a18544ba86bd0d7612fc246849b01462bb40e680ff130a444c29c8987050a1e4c96382ad28c907361b1835f113103fe003855b097e01e431a8099129a028c576861512ea1e541598525091a064c01686bf0d7a1aeca328987113216244a7863f000a000c00080ff0d9e453c314898b0cd2254c02e8d711d4e25b45b1886f08c611841d8840d062e05561b7928281ff25d43ca82b30a4a26242da864f0b3e0c04695895907620ee40aa815712e604b40e640a3893612342ad861512ea064c35e86bb0a6e041c7fe8285130a261c96380e50f220acca8f4099800e156c30a897500f218d435f86bb097e026456380a3130e03fc19e8355069203944b6928303c64e7c02186410da621844c086ed18da26142c2828b05961c5c4b4851f15da254c3b686530622262421c86eb12b2262c6c7867918450c462cf94ed061f361c85740ff800e156c25f80790c6a028c4c386bf0d7a1aec30a86c101fe2bb428e830f130a1e545da8235258e26240f180430c820c444a982cb0cd2428c10e8b1718da07b41fc928312b2039c19390d91b1d0c465da92c70086078c30a855b0d761afc3ca82351312492c28e8197006a1af436082a9179a256403383111aaa0cac2518027004a042c4048cbb10ae21b4193846325060f041bc843912d90cae0cb84830996004c85780c911b10c460cb880f10de234c086953108c642bc064895b0762165c0cf8156861f363431c830f0f021e344c5946313110c3e31c8197046a262432e87ab24361abc115828b0cde1a2c4b48869131508d628e8197006a167c85788d311a2233c6aa8cbb19de042c399802529a903fe03c86350ab600d430a84bf0b9a14fc2c280ff130a18e43db84c9111e08ac8e686110c120a2c16c898b12d225640b881ad0b764b1c0f7841112b6197448e80890d5e0b743378d1481ff161429f85cd0d7e1aec30a86c10ab603fc96381e30086190443088d712da254c32982a9078208d416f846310da21ac4298cef06061cd4065898912b21eb48e642df8c2a156c3bf878b258508d60b8818902fa2564a2f895a81ff147c2c280350c2a156c15780ff02e206e40d6895912b608d432684cd0c9e194c925898912a61eb40f4806905be53f43bf92bf273253cc16e42df8c2a156c1d883c3076e1d24129825112da25cc15c83ad12d20c448ff8d0b05b908d6157851f0b0a00d430a855b046a1db43bf898b257e4e6416e8d0b121647fc10986a312d207cc337901725050b7607186bd101e217408180cb12da0dbc941840b249108d6157851f0c2a156ca7e86a907620f2c1e383b7121226244a98973166e19a40f4806923fe0944116896881ff1afc35d86150ab61844305876d0f5a165c67a8988814700d435e86bb0ab60d8c0518aed032e14743c98701125a24bc6aa8d4311aa042c90290ae8147028c4c28d8d06c600d435e86bb0c2a1b042ad85cd01fe4b1c0f1863d273e010c16c84c5043a4a2c4ac81ed131606248bd892f124a350c42b810d20de032c941836b12d903fe1b180352a161c0c14a892d12d235543478da5092251ca051c363006a1af435d86150ab653ec3c8895f258e4bcc496892f053a0aa46aa8d4312d2254c6d28097004a2f0c0b8810a8133156c30a89750d7a1aec246849b014a3364028800b001e2bb496380e5130e26140cb8795055e20dc29185f509a24872038c3810fd101860f89250807341a421882dc801f126c2a9400b891a01144a7400780f212fc01c800b001e0184038833d0132001c07f823505ae028c58287b902ea478454186ed06862a62051c23500e20cf4007863d097e01e401c800b00c2026400382d703c6088c0008003175607b491b80ff014612140188521092e12ac44188811aaa10f4ab283670b320654781876d21ee19343308dcd00ba101211ac0ff014612fc03c80390016003c03080710132001c19e8235160a4b240ba8359150508d6242833d006214842558d55165210f446987f1048e16640ca85f50eda0b7c11a8a390c7205d487c8a232ad2189211ac485006214842558b290fe20b7c21e833d06b208d4151828921ee188433089df12aa2902144c6390c362a1c4aa89f8846b1214018852109562ca43f882df1aaa203c21e900d1bae015c11a81cf0c720a2216fc0310a420a2c16282d1016602d403f8a3e848f0cf43f58359146503fe03080390146121425f80790016003c0388099000e0cf4290836506a203fc57c92c91532065491b82d7175608045838a6b25ae3ea446980cd05fa27d4148953914a103fe030807106a20d741b280390146121425f80790016003c04c8007067a00c42908497095622046aa8b29087a234c3f880ff048e0b7c0f1863d246e2eac11185b503da000c0009565061e4b5c4fd8a1b22c22a22187c9f31426458454042df95524b5c519424785160b5c16880b5143d03fe0b8819502f627cc5198a1315022a5c1f482d7085a11da051c4bf00f200e4005800f00c2) (ReplayFast.packedGroup 6 0x12a426684cb004a1aa434f94ed0516262436a83eb08720c5c4ac80c9287604140518aec8073001c2ad8051158e147c04c80790c6a185425f80e5130e00e43b6809715da1e243be898913164afc8af92c701fe25340ca82b101a903fe8af92c7006a18542ad90eb12a60a9405a8ff50ae62ccc4ad9531163e203c013905e816b0dd41c0928312da039c5964097806a1af430a86c10ab6130c2c28ff9129a4a0c073809722be4b1c0f9832710ba342ca3740978b9a1db44c491430ee214044c592bf231d00e6003855b097e01e431a809900a22b1c0728987006a185405a8aed007225340ca95011312457c96382b1039900e628f80350d7e1aec30a855b12fe4b1c07f828b05320a944b48953012e43ac4c4864f0b3e53b449f89411216350c46a869f2a6217d42f5866f12b605c42de803881ff25fc96386bf0d7618542ad950f2a2626244ac90eb00e2254c4b6865303a21aa441a8b46816b001c2ad84bf00f218d404c8051158e03944c386bf0d7a1aec30a86c109863fe44a6928301ce02d414582b105564b1c4a981e30716457c17c8641186646244c48621000207b43278253064e0ec45f18858816b001c25f855b00f218d404c8051158e03944c384c3129a16142e680350c2a02d48af9133258e25640c381cc816b001c2ad80790c6a026425f8051158e03944c38ff92506039c261894d0f7616142e6851f006a1afc35e86bb0c2a1b044c491430a02140c07f81cd258e0e2c17c93990da618842bf92bf12da040c5b18e171d4e02d44ad805712a606bc83491dc8207203c42e893f02060c94a7680cb083a165c4ac8e2f12b503fe3dd817102f6061c306895b12b2165c5bc842729da262c4b9893d082e4822072c51f006a1af435d86150d82156c381892d125e24946aa890b1a86215c4a584a9099a009c012832702164a0c0b880e50eda1e3c3c1877715da26244c585cd0dde10bc47987650cde140435190bd05161d0423e40e5806a1aec35e8703125e350c28f892d1aaa12a4012810b02e2249442b86c1004e0c9c941894b099613344938cef11aa242c35f86150ab64bcc399869f051626240518aed01ca54c42f5894d12b616f404a8e54814719bc0b886150ab623cc3da898b0cf225a4a84842b129a11f40c383f112b1014603c80070c6a156c25f848d0936014407f8985222614e405140ff800e156c25f80790c6a126c028814b15da0cf430a80ff0eda1df43c7898b130e1ba470040ff800e156c25f80790c6a126c028814b15da0cf4246809902aa261c44c800b173216244a7863f129a13fc28180030002327415880fe82ab148c19e86150ab60d941ae92c712da078c025864303be4ee4145894d005a0654a80916b1312141c4ac414b891a156c29b8ffd01470a144c38365258d014625f849b091a026403c80070c6a1af435d86150ab601444c28107001e444c29c863b24fa2bb44a68987050a468c01592c70ae215b40ad898b0ef2519414b82a312d254ac4a94051813201e400386350ab6185425f8051129a149c051814b15da1e243be878f1312262c4c386cf0b1218fc8a7414b8eda00b424d848d0c2a156c2e685370b063ff41428e3d130e4b1c4ad87770562385c4c587f1166e47fc776896925061a4480b40a3800e12fc2ad80790c6a0264028894d0a4e00b424686bd0d82028c576819501ca261c44c8b990b12253c31f82b109fe140c0028003000203fc3678c9d0c520dd4334928312a6039c0f9805d064e463475340ff832a149c35f86bb0c2a156c4c485b50c9e167c399893f16c6385c753895b00ba016c4a9895907da109c98640e5832a149c35e86bb0c2a156ca3287012a020ac4155892f13124b1c4a988d52a3250ec4ac40a38a4e126c24686bd0d76156c29b8ffd050a261c96386ff0562106a028c49b091a18542ad80a519b201440058aed258e261c019878f12be24b44978d0b1a8647fca9889691ace256a04cc079000e18d42ad86bf0d76185425f897501322534016819301462b1c29080ff15da052c19e836306aa0d24072898712da4a0c0f186410da61bb438b876d02aa26143d589890b3e442446988cf05fa33bc226873682ab18542ad82b32a0245ac4c4843912b1052e2908193005a1afc35e86bb0c2a156c0a58985046a1db43c987810f1a261c4c592bf131218e4925868b23fa175c38b865d0d621d841ff828b0e520bf47418973101e11641d98d4f12da039c0aa4235859614840c982350e0226244c3865d0f561b3c31c90f705160bf474188d308c642bc1d885970ea1052e2908193005a0acc3ca90c881ff001c04c894d0ab6028c563852100f218d430a8975032600b435e86bb0d8212fc2e6814b01fe261429e82dd130e161431c87b7111e1824308898b06220c043ba924b13121c542d886ed12b24a0ca3e80e7081a1fb442b832486230a2c1538de90cc2254a180c6150ab60c044ad81a312b216eca3e86cf16c61c5443786ed08c2103494143019932339216ec7030597064c016892d125e350c6a7801d004a391a0a5c55b0c2a25d41b18355069203944c3896d20fe4a0a07fc94d056617342ad8ac70a4218d435e86bb0c2a03fc4c3858505961db43bf878b05be262c95f924b1312190430f86190c3a4e64963805505ba25642d887510c1a052c0a3801285bb0acc0c9802d0c2a156ca3e87f116c6)) (q (ReplayFast.packedGroup 6 0xd5c5488a7b01e23cac0b88103134600c48f282b31aaa03941fb813f91a6172c2f94103808e3cac0b880db000e25ec25f8c63158614a427488911b3227b42ce906711a6233c6aa8b350942120c2b38b7d17fa015c6f08a4880bb001c25f84e912f6014402d8ad5067a1f644128ad706c20d6c1a78ab114f62a440f580db1e4a25f407889a315ba374c158852f005e2b0c6eb920303ae2ca4328890917d5016e003897b00b628b4023805d156207046138f2b29ce2a4202ec00712f6016c51680470b0e0d2c1ab8a9120e229ea02dc587000e25ec1b0835b069e2ac453d8a910382036c6a34051800e25ec56b84bf09d222440288ac300b62b6402e8ad5020628b49668ab10f2604fc4d180310a5606647b4413f800e25ec9668ab10c7a011c25f84e9112236349cf8f51016e029c1bb83831e66292402b8067152229ec0b881a513da0f0450680d10b3a2efa081c00712f6017456a805b15b22b5c0288ac3097e13a44488497006e07dc08189a30a5636ac901828b055a0a5c1518d551562298c52488d321fe07a4a9c8a0d13da01f40c1859d170a17d402b878511162b72081c007097e13a44bd889115ae01040818ab1037a3c9472f814f14f60dcc52486c9152207440fa41039b1a001c4bd84bf09d222443c980ff04260a541508a631056292207fc83910762dac06acc7d2342129a02ec00712f6016c56c8ad700a22b0c24b84bf09d212ec46185e1027e14f4558805d145a011c0ee863d2442292450680d5134600c4153818100fa03fc54881ff0dbe03a42058da318a233ac3aa85c681ff0604153804703c6161c003897b01e20ddc74a8e85043e06d453d820113da0f0c5318059081e02ac5ce932c81cb00c49018b3d19c90356a68939e80bb001c4bd84bf00b62b6409f8ab10a7a173456b8051158613a44488497006e07dc02e89a3051e0ab441c883110762dac4228c7d094e08a42b28add0e061ec436c862b0db61b7c8e88adf152206a43458a0d202e1da403e929514c50176003897b15ae07dc25f8ad9027e2ac42f0849709d212ec45380a1037e14cc7998dab052a298a02dc00712f62b5c0288ac3097e13a444884970fb223c402d8a2d008e01745589005134600c48f2852d1aaa2ca4496890901aa2b543c793851fda210c36282ab0cb50356023800712f62b5c25f84e9112207046138f2b15223e3453d405d800e25ec02d8a2d008e078c56b8051158612fc2748891092e1e4404c89a300ba2b5429493b102e2064479589ed14f6035c03386c90026120c97a40998f22125c018852d05663fb202ec587097e1734003897b00b628b40238ad700a22b0c2748891092e06fc29f8f2b1d2a55f453d8a910d9207fc36f94e32369016e003897b15ae014456184bf092e07dc02d8ab100f2268c02081bd029e01745248ad5054a550203cc2b10a5a36aa02ec1c1000e25ec56b84bf0082481c792814f184e1db453d8a4915221b7c5bd405b800e25ec56b81f700a22b0c01b84bf0f22553415792170a1e14b429486db0dbe268c56a8adf152206fc2c3957d1c510146003897b15ae12fc7798d6f1f0e318c2708ad915aa268c516850f0f1e096a01cc17f0ef23b2a003c079097e001c2ad86350132014456380350072261402d833d00ba2bb428e80d5130e1ee40ba896d06b20d0c96380a92505035619e86bf0d7618542ad836506a24b1c9418473246e2eac4a68989040206543c2859f12d24b5c03f88d3119e2d8c67780e50159017619e86bf0d7a18542ad85cd29ba1ef404b853d12d2261ca4f836506ba0d444a692c712da4a0c290923705ae3f4c4c492a721b615bc330898b0cde256c4a9876f02f6107c14882fd12921d6a02dc0070072261403c86350ab6014456380350132185425f805b130e18e40518aed0a3a035407f923721f20a2c16d82c505a225341018953032a01747608b3b12b6039c94186ed06ea4ffa07fc7b913121dcc4c592bf0d16175c8c740d58c7218542ad80d5131248dc87c92c705160b6c16282d1129a25a44a9910522d607bc59b895924d601c44b640d58d7e1aec30a855b0b3e03544a681952212233c96a8cef01cb135439940d58c723b4416d868b28ba262c4ad9531166217ba051c5cd0a7a092202dc0350d7a1aec30a855b00b62bb428e80a30eda1de43c2898b13121a2c32e920b129a1c0c0ca892d0c8a3554010803a8147147401a86bd0d7618542ad8701125e249c6a188d519de54c4a1d895b12b210fc4a980a3131248dc963950b05160a8ca2e894c81471afc35d859f0caa1cca02dc0350d7e1af435d86150ab653743de853d12d2527c4a6852100fe016c963923705ae3f4c4c492a70c9a19844c5895305221dbc380892d124e2d8c6778fcf0e65016e14b950a8073001c2ad8051158e026403c8635097e147c01c805b130e025c57680d50f12028a06ac097067a18542ad89892496457c3d792c7069a0d64941860112d9028e35f86bb0c2a156c2cf94ed12822354a1d85f512b20654038894d12da25fc1ac92c6812f0cf47fc9283069a0d0c96385a112d9016e19e851f0c2a156c1b2835d06a24b1c4b6928303c6025c3b6878f0f061ddc576898913161b541f5843911e60c5c9ca89590a1603244a6805b1cae3afc4ad40978a3e00d435f86bd0d7618542ad86fd125a24bc4938d551216350c46a8cef1296) (q (ReplayFast.packedGroup 6 0xa2c1fb406d800e25ec56b84bf001e28b40aa8ac3092e01444e480a506a22a441ae8a7b06c62ac402d81e3008614fca4781c31ad6308402e8a6300da01ec0f68a0d0cea2b7c0eec0e30db621d20aac49b009633a2052c05b000e25ec0078a2d00a2272425f84e9112202940aa8ac303ba2b64239923713462b7411a8ad50a5606549ba4235800e25ec0078a2d097e02940ee8ad9246e2b7416b8ad700a2272402d81551586125c29e91f1254e298c56f81fd0cfe1b6c3b788e683bb001c4bd8ad700a227240078a2d00b605545618497014a12fc274889103ba2b543c78529276205c40ca818b134623944f641dd800e25ec56b80511392003c516805b02aa2b0c24b80a5097e13a444881dd134647946aa880f125a00e490083bf141a2b7c2e98a9083bb001c4bd8ad700a227240078a2d00b605545618497014a12fc02182d50a7e523c62a8d6b1b7e298c033807b141a07f44f680e3039b05cca104155800e25ec25f84e91122126c14280250392143c29b89a315b22b543c78195020f26e466240a580b6001c4bd800f145a01444e48ad7097e13a44488ab1014a2b640aa89a30326041c56a879303922b0c24b80d48393126c29c8284820f001c4bd805113922ac40aa89a30326003c51680a515b218f402d8ad7097e13a444881070a7a2b0c24b80d50f0e1dec56e946315bd03560e4880f1026355406a41c9821a2f4c2b3928c82ab001c4bd800f145a2ac40528ad90c7a016c0f184bf00a2272456b8043004a363416c80b715860874524849703da055456a8197012a2834071942100f64bac06081b580ce072204ac1971b1a001c25f84e912f6224404a92eb0182067c02b89ed019a18142ce83c717ad056e3c9819728010556003897b15ae12fc0078a2d004a2b0c0528ad91b1a028402d84e9112201444e484bb114e1784262853313da04e69018b210a750296003897b001e28b40f184bf09d2224402889c915ae02944d1819305660264561848d09360a14025850f0a6e3914a088f1b15a902963c8800712f62b5c0078a2d097e13a444880511392029456a8197004a2b0c24b852927610296003897b001e28b40218ad700b612fc274889100a22724052853f1586125c081853b13da06e403380bf012a28340be8e6a8207203c4098d5518fa129c2b2894680bb14fc2e681ad012a03cc7f0816d017e10dc033812e80b7001c4bd800f145a01444e484bf006a00b456189a3004b126c66c8284801f001c25f84e912f6224402889c915ae00cc0fb8365001e2ac401289a300b62b6402e8ad502062b0c24b852b240636ac6aa828b0546203c52486052a7227b2081c00712f600944d180511392017456a819500b62b640078ab106ca2b5c0fb8033097e13a4448849b0a7218ec8d185710ada056c56f87790db6133c90b8957052e2924a958a6280bb001c4bd805b15b200944d1800f156201444e4836515ae07dc01984bf09d22244083853d23e22b0c531849700fe494414b92e5107220ec07380e316d631f45488a0d094e174c2b28e3915bd016e003897b004a268c0078ab100a227241b28ad703ee00cc25f84e911220ac410988391076350c46a8c7d077e48045488adf007228342e98ad50a5e1bc201cc0e302f6042a012c00712f6003c5588051139200cc56b84bf004a2b646c682db28ba527c9538a0d15aa2b7c0718038804b001c4bd800f156201444e4836515ae00cc25f84e911221f6441280251586125c02d8ad50f1e550429480ff054a480ca0a8a491aaa075c875892d21da2b7202dc00712f62b5c0128ac3092e003c558805113920d9401984bf09d222442e6853f291e070c53191ff20c220e407f86db0dbe350c5b5876d0f062b7c54884a70c22184c56e88f3085e159c2b985b10a1605b480389ed02e62832012c00712f6003c558805113920d9456b81f7006612fc246849b014a011466c8ad5095e1e3c2b98025242e2c7c36d8a0d16662b7a012ccd9008a12fc003897b05160a641528a6318922922007c00712f601444e4836515ae07dc01984bf09d2224425d88a7001e268c0c9828f1fbe3ec441c84cf004a350c5b587910f2604347ec8530801f001c4bd805113920d9456b81f7006612fc27488910fb2209425d88a70142016c0078533032e1e4c267941504260a840eb916f18b24ad2007c00712f62b5c25f805b15b2003c561849700a227241b281f7006613a44488dab24060a546aa813914c5016e003897b00a227241b28ad703ee00cc25f84e9112255443c882af099e485c0b8819702fa1b6c36f8ad5141a2b7c548809501e6432a028c00712f62b5c028833d00b62b5402e8ad91de62b0c24b8103145a078c96680470c7a4e7c558895d0446268c1ab8a49051614ac018819914f6039466e8f2b141a01640ce89ec8207001c4bd8ad700ba2b647798ac3097e13a4448805100b62b5419e84bb11860d841ad8037156229ec72f81eb01b625f44d18add0a56166c3628785240640b46aa88d3125a17d437e81830db6172a02ec007097e25ec028805b15aa0cf456b878f00ba28b40f1804718c62b0c24b852902062ac480289a300624794440814b14c643fc15e8c5f141a0884548807d01d2053e0f687ce829719d414f8bb28207001c4bd805100b62b5425f805d145a318c561852915ae125c023878f09d20cf425d88c30696) (ReplayFast.packedGroup 6 0x29e2958193006a125c9018d55101e353c1798605003a0a9c0328b84814b001c4bd84bf09d2224456b802513922ac405b8ac300ce268c04a8a2d0326003c56d805d15b218e401a87b70b0a14f44478adf1b922a441a4845c812b064c01a849706be022441c828e80cf001c4bd800f15b62ac402e8ad90c7200944e484bf016e2b0c01a8d8d00ce2b540528a2d03c6010c9cf82d911ae0cf48518a49012a3ccc0da80a6814b001c4bd80251392019c56a819700ba2b646c6800f15b618e405b8ac3006a2b5c24b84bf09d222440fb835f011220e410982a1052a29249438a628113350c5b58fd90219019e003897b00ba2b646c680a1004a272425f84e9016e2b0c56b8497001e2b6c25d88a70bc21edc264853304560a2c16c8a63145a07f41af8daa80bb001c4bd8025139202dc561803515ae125c0078adb049228b4320806715aa161402e89a3056614b48f280a51aaa37244078a9106920f32033c00712f6092451681e3004a272425f84e9112202dc5618035001e2b6c56b81970f2a14a49018d55101e234c857859b0ac6167456e810d13da1b3c19e8355087229ea02ec00712f609245168043001e2b6c32081e3004a272405b8ac3006a2b5c24b84bf09d222442c2853f10c2235c53d8a4906aa033c15483c100ce2a443768b8d18da01740f68a63141a05f407180892841019e050800712f600944e484bf09d202dc561803515ae125c25d87e703fe039c084880f19761f54436807b00ce11646bc840b0121019e003897b02e2062405f806713d90926003897b016e2b0c56b8025139212fc2748891006a125c0078adb03ee0d7caa882af00f220e44188dab1346350c5b588450a5214ec2538ad513da159c2e691cd02121e84070801d01ce038c56f91b71522283444b8a62816f001c4bd80251392003c56d8ad7097e123425a800b1732253c56c89a30a1e012c0c982b3145a07dc12c4025800e25ec0078adb15ae12fc7c48ac3092e0094558838d00b62b540e48a2d03ee02dc56c8175255a32d444f8a7b1522268c14583410a5636aa0e4c38d0b1a22aa05bc00712f612fc0078adb1f122b0c0128ab100b62b542948ad7071a4f945068037240622045948b6b0fe220e405b89a300fa060c9f740b7800e25ec25f800f15b63e24561803715ae07dc0128ab1071a125c2c680a1008204940de8c1700124aac0788bc919ae2a4202dd0ad00064862012c00712f612fc0078adb1f122b0c2c684e91122009456c863900b6268c05b8ad5039228b4023838f294646ec160891d15be298c56e87810b3637420e4c00712f612fc0078adb1f122b0c02d89a3016e2b54295819909d200c456b84970b1a1f6441281f7055a36ac6eb8cdd01ca0cf41a981d7141a33dc02c89ec816f001c4bd84bf001e2b6c7c48ac300b6268c018802515b218e42c68ad70a821edc29e865d0d9e486c48e86af0e2a0a2c19e838f0cde1b645c78a2c80b7001c4bd800f15b6009456c8639097e3e24561858d008220fc6c680b707c22b544478a4914f62b7c3c0805b089e28b202dc3c1000e25ec25f803705421c3c0e8835314c62d1c7998d0b02e24302012c00712f62b5c25f800f15b63e24561849709d212ec461802515aa1e54294805b134600c41598199027f47945d980e51aaa19c409f405b800e25ec25f800f15b63e24561802515aa14a43ca8ad70b1a010402d8a2d03c60e3ca51864127da0a2c15f821f141a298c0f680890cea103c75786a680b7001c4bd84bf001e2b6c7c48ac3004a2b542948ad7092e07dc1578dab068e0d4c548958114f50096003897b097e003c56d8f8915862b5c24b858d004a016c4d182b30a5a02940e48a2d071e19047fa91550dd22b7456f878b0ce22eca0e4c00712f6003c56d84bf1f122b0c56b8497004a016c4d182b30a5a02942c6806d067a0d1c7fa86ed15210296003897b15ae1db43d08bb30ce22b7a036c1f70a5a0acc24b8daa80b7009425f85cd000e25ec0078adb1f122b0c2c68ad7008214fc0df92070c161e843d685bb15be035c033867125b632ac5e08bc9145a2a4419e828b00a31b845c74025800e25ec25f800f15b63e24561802b006e00c451689a303c60e3ca518641037e23eca1e400f800e25ec56b84bf09d2224402889c9001e28b402d80a506c62ac40368ad5004a2b6423981c9246e268c5618add032a14ac2cd8785046b22149014025800e25ec0368ad500a22724052835d14f60d8c558833d00b6003c51684bf09d2224425d88c315ae1e3c0128ac3092e14a490188811aaa234c49681dd13da2554361861b0daa1bf49dc8add0c661b6c4d1859b2aca172c91c41dd831605562ce9066804b001c4bd806d15aa1e3c56b8051139202941a88a9106ba29ec1b18ab100b6003c51681e3097e126c3218285009600942878c5f03be268c531828b032a19d403f8d2e80db001c4bd8051139202941a88a9106ba29ec1b18ab1067a016c0078a2d03c62b5c25f85cd02aa2b0c24b806d15b211cc16b8e110a7a47c44d1856f03da4a9c5318a0d15be01fc33f81dc80db001c4bd8ad7097e003c51681551586125c02889c9014a0d44548835d14f60d8c558833d00b613a444887d90fb601b44d1852d23ca3554594880f0fe208d450680e302f601f470b8105015a0aac0668064846b12fc2e6800712f62b5c2e9856f15be))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1854003848f099613445198ac909a7190c9b844d1800e4c44020806b0c2a152c0df93010b0e31a414584d126623a549b28ac7155e29e45688a8f148e1e44328874289a3001c634828b008201ac2a581bf017e4cd42c3930126221a6425e848f146228ac5148a2327f628ec4ee8f1d1d3a1e441ab83930af615d471687bf098e27fc04f8177057201a4267c651143d132e0039311008201ac05086730932185434c848f098208240fb84c915da2b2455b8a810b164dc42a38e9d0f220abc1b086c90c3e18644b1801309ce27cc06485970b720f0c39784cb08c621bc438886d1216206c4298b1d02862ec432d80630fc223da265c007097a18542c5854700823a744b189f3091615d42bd8ab7262201ac0b881771e3202fc509839300f6024c2638a69160222ec8db44c98412001c988804100d61a6424784bd27f6152c0df93010b0e31a499a833d072602fc36b80f1023a03240068267093a192c71486290f7e138c30942678516001c03593010a96082434c84bd091e4dc478e86190af615d42738e2d0b2e1db43df84c7013e0ae413582670ed61c8426489f113d2278c4fd89df0d8a0f145d88d250e6d132626484cf099a132c49f8943121621cc58e865121022912267caf5157e286c52b8a890d922ec45ca8d5c8993132426684cb127e242c58e8651148a05dc50044cd8d8a1b1c53f44cb8e661cdc32883cb1489132655f817714350cae00384bd12d62b844e58ae30b0e001c25e896b12de2b9c56293310092150c5178ce9266a3a4c74e857b0aea27bc30f861b0992269401782b109962acc7038c1320f62bac5498a7d0eee0caa265c2b1000e12f4017896b15ce205c3c8818d051e51ec6858ae910de38cc2318075078e292a264c007097a25bc4b5933513de161c573869900d64fec0df9301262231a405f833d1dd638b4574828b15660e4c3b687bf098e283c04f8177057201a43288a4a898f024c2228695040605a43b5921f067513161b284c38a5e096a25fc1a108fd12e6922803a896b346448a877d0dc912be70b91db0b9112360c785a30919128601b94cb1dda03aa24dc5110ce61e3c9e4448d8f0a13b2242c07503d20862241c66f230e2762240c0070b2e136c987902c88f71a348f644739db226b222ec35b0e05113e1528a54887b35543c49196887701648884437855e1a9a213c4891a31108601a803704bd107e0358041034a153416380c6883714541568daa882f19444ca4411800e12f451789a5102e07dc156924e80cf0634033440d902e0262202c03501c605ecab2880907df22044648104879f18dc3e8892d110237721ddc03117650ee6407808b01c61f521dbd329121d0eb61b180d4870b1b7c473436786ee0804973432f8316170404580e3025246e2195c6c91a1d0c960c8859d09d90c065908f3c85fb2ce4a1342f98ce62eca16ec36101fe084a165c0471a4d00f6158852d007a02ba142c36302b502de05b8c6527e107c60f89215242e18c407f425991a232ec01a91a90ba9094e46a81dc849314ac010422b899e084a0dace45121d03e601980f882eb0d7c01980e703e63ec207cc2131072350c47a8088814700c40cc87930a56028a05bcc651e05008601b80b70fe202cc010801f1b5502de01b8b29166e3992054c037014f1e4c051cc6525ea12ac2b0888480d316a436e4067878e01647844027806e0abc3ca85291766009c61f405d8a521e3c8164025892e00ec59082f2801f03cc2c0400b837e0afc74a8206800f12fc003897b001e2b6c01289c900ba002c19e806715b21ee40ba8a7b06b20d0c51680a91521019e005805d000e25ec01289c9001e2b6c56b84bf09d222440348a2d12fe457c320806713462b74561802d0a5a480c6aa88d3014e001c4bd85851ff21eec5488cc128d901a6005833d00ba001c4bd80251392003c56d84bf09d212ec4618ad7112200cc1ac834d14f62a4436980711ff21bb49df89ed15aa2b0c066818b0b3a14a49018d55101e234c08285f50bda038c3be85ca80170174003897b001e2b6c25f800b15b218e43dc806901f228b2034c00712f612fc0078adb00162b6425a8ac315ae125c02e80a315aa1ee431c81f700d2268c2958dab05160a8c87b8661149101a6003897b001e2b6c25f800b15b22b5c0fb8025139201740518ad50f72363416d8f65045651743308a63141a29241468b1e80170174003897b004a27240078adb15ae12fc2748891001628b44bf915f13462b740338ac3092e14b48f28d5511a601a4053cad5032a02963c4912e80d3001c4bd8ad7097e003c56d800b145a019c561849700ba25fc4d18025139213a444891e51aaa203c01686410b0a3fe43dd8a911982039c20c8a7a80cf12342ee400b80ba001c4bd80251392003c56d8ad7097e13a4448803303ee002c561849700f2268c2618ad50a52480c6d58d55054a203c524860521d601a44f685b521ae06dc1f6800302ad002e003897b15ae07dc01289c9001e2b6c25f800b1732268c287853705622b540ca8b6480bb001c4bd80251392003c56d8ad7097e13a44488ab1016e2b0c02e8ad90c72019c4d18095145a078c0528ad5014e0cf41aa834914f62a4436986ed0e2e1db43d58add0b3637440da40a7800e12fc274897b11222b5c3ec87db004a272455880b71586019c4d180a5014e2b520dace5314c5) (ReplayFast.packedGroup 6 0x18540278acd14f22b44557932f26c64c141638357078a1e1c5698a47145629840e88902809f001c634828b008201ac2a581bf017e12f477593352602161c988848f1dbe4cc478e804f1d3a2aec5788a85161a27dc51b857b0aea0cf41c986c901a21e1c71687bf098e285c04f8d5d057221b49918a52823b001c25e896b13962b947798ac480d3001c195806904a2095c133811d07a6381c0e084d70ab625e44a6898b266201242a18f190a3619dc3bb92c7184e0cf401782b1099a4a0a26bc3d30382001c7038acb13562c2499880490a863c6428d86770eee28d4613833d005e0ac454c84cd83e630fa1e9c587000e0f4c2ad86bb0d7a25e44a68975266201242a1851b0f22427496393350dfe00bc4ac892d031a2d8ca1343d3800e2b2c55c89ab266201242a187910566020428d8a35266a00bc1b089f500ce0634528942700ea2d8c719886f25c62c1a133c63513a1047612b8007097a06fc775811c84af261c2ad8b0484a32bb42ad8af8823b001c988804100d6152c0df93010b0e09442ad86c10d761af44bc896d12ea262474e8357078a1e4408e86ff01922142128c041000e01ac2a581bf017e4cd4634858726222bbc5658ab9150627d4998804f1d3a0d5c0688a3504ce0e4a034c32b000e18541e98069138e27544e7898d2662160c2a1851b04be07dc01782b104a2271412b876d0eee1e0c4ec8c7713ad095e28d8007097a020433984990c2a1a9c673890f0db6311c27d89d9016616f43d4902084a3185434c825680d319cc30a8007097a01a41288acf15fa26bc99885830092150c67481c1147215d478c81f7056238b419e82e78eda1352128c673000e12f424c86150d32123c12889a91592146c2c5804905ce28cc0f1864307123e8c62e8cc312023c3c111821f149e27cc2ba8ba70516119c15e81ed00b205c423a86951d4e1da43f6813b16010b9e024858b0a362bb433982b105ce0d3c1ad959085cf00bc0fb80490102126430a8ce10fae084c36f80e110722a5c6238373016605c478942518ce6001c24c86150b0e381c0e0825113422b4c28d87770db60b9c515804705963cac74a80e101de29e45478a0b03fe0d14265c41d1b450b9e563861503ee00bc158912084a307040038e070b0e19cc25e84990c2a4cc4024854319d23c647738c270aea0cf4716876d08e211ac97d8251132628f45128a1f0a361b6c0ff82ab19cd094630a825105625132128c1f70ce6185426a89951332266c0e884ea80d318540038069159e2bf455e89af2662160c02485430a3628e499a8e9d005e27e40c694270fe22cdc147833d06a6048406d8a8680d319cc30a8699000e123c0348aed13522b2455b851b00921e4415986a72af2242c0f1864310de317463889f309b2063406d8d5b150101a63398007097a126430a848f0b0e01a40f19331008e317424e8aaf134227ac3c882b30102146c0c686a7121e311c27d94270b7a006467386d90dbe16040788a8e80d319cc30a8007091e01a44c98a291456146c3c882b30092150c74986a7266a187c487890b13ba311c437818d1d4e015c71980131476036c9718357144501a6339861503ee531c0348aaf04a22682034c615298e001c0fb86730092150c99a806913d2263c128c79106c21352034c007009233a42ba85431d3a07dc2c386730c2a01a42d68e330c12443c30580090eda1e6c0b88dd3067a13544c889b30b8a1b6c3af899e846718544d38999132226cc3648c7280d31854a62800700923a4c30f85431d3a07dc3398615091e132c26b801301b601a44cf8a770a3600bc1ad8c3e80d3132c02480071d26187c24786150ce607dc2a18e9d09ae004c06d84cd0c32139c2cb80c9093213041b083cb04a201a461884630466146c437887110da21ac4d389990c6e206c4298cef0dbe3fc4a9e83030e6e018c1cd82e7109a1f6a128c049000e3a4c30f848f0026036c064861919d215d42bd8543266a3a742c38699097a05c40c681771e3238b44cc899107261efc8658445013a05a409784db132a483c116826304a20e8c19d44db8ca22ec49ab8b7489af001c03a800925e2374c0b8833d00d2267c26ac51b005e30fa034c3cb1862146c4d389950ca201a2265c615157e26c428d954887a70cac3398007097a126430a848f00d6132c93c89c713aa273c99885830a864dc478e930104be18642ba89d703ee139c3c186c50b2e16bc4da84d503863b6c71682cf0f5226ec4ec865107a64be47df44d5808a001c035848f26e2187c00985430c32139c2d780df05e218544da80c913aa4c044eb87832662097c0fb927901421a6426089c528120abc1e584d500d2118c328886f10e2342c40d820d1fe2075c3a5806289ab001c25e8615138a01ac247854326e2186427385af136a4cc412f81f70b063c742ba857d0af64c044ea817102ee3ce471689b700f61efc04984c7137a27040fd86df108d132e003806b0ce612f424c861500824c4426581bd1dd62bf45648a810b16151c74e8f1918222e9c850833d152e28cc14582cf03fe1b7c52787d103a220c45a344cb800e4c44020806b0c2a1a6425e848f0996261c5678afd157a2a1c99885830a863c740278e9d1d6206fc9808c69266a15ec2ba833d07262c4414589f91c5a16a41e2878b0d961efc2638a19013e05dc15c8d2b09a3194452a44cb8ce6)) (q (ReplayFast.packedGroup 6 0x121c1b2803300d226ac040851b0562078455c84cf13ea01cc2d781bb2636182c2ba91c2899f061c4068f3c83c30ac428d803306ca1e440c9822b284e008c3f88cbb1a9d01a6003854315de123c035930126e201140348b0682a303dc00384bd091e133c57e81511466078c321804b26e24e8c4808f0f1352143c4bb84dd09be13640f0828b05660aac1118ab7149e0df48138b2283c3078c003848f0c5226a401680810ce612640f0833d06a20d7410f8a97150207b410083090a4a29a419a884b252907860f18007091e18a436180c9135200b4040867301ee06d455b85030eda1ddc3c18b0115fe078406f83f10e9a1ca409881711e1904c600384bd02a604c42ed8e231d760272281d3810d4d054600384bd099e2bf4576867309321a6410481f706ca00cc28189a90102146c15884d525ca55e45b28ce10eda1ddc3c180e101c6039c0b881870db22c0457f8a13152e388c0a8842f07e2176c04e876904d611f2281c69901ee001c247806b26e201142a3861f0c32004c273850305160abc14c82a5018e2adc5348a4f036e2e7c06f45038192001c03584bd00660d940fb82090426338441c86d90db61b7c6a18b01152e0434084817101c2038c05f8a130bb61114263814502d1133e339800709324cc42c18543099e28e40fb80330a46140c19e835f069a2af454e851d135e020428d8525121e1a9c3b68e3d143255943f68e168a4b311c3e580fd016514762c180072662123c25e8f1d038615ec2be85750a39148e003933114720a2c15782b1157a26bc28fc1c31db5140e0039331147200cc0fb85430b0619cc24c8213107220ec6858c47122221bc2818523135d140e00385430b0612f4247806b26024dc478e8b110c3215d427385af13f2140455e81c31db638b4167876d14aa194458e45018f161402267c007266203dc26785031326147ca04835d14461494298c28b0556149e2c88a1e8a4b001c99885830a8614942678993005a146c0409343121e311c0598e17030e27fc70c89dc8a3f001c99885830a86149451884cf132600b40da8a290a3e0a2c1558a1f00ea07a410c92fb14760fb436289dd0e0e061c9fc4525800e1db43bb8783147a31dc51d451f800e4cc42678993036a28a428d9343044e243c51e8e451c42061c4ee41b58a361e441598193036a4d0a281c4cf000e150c2c18673093207dc1b280330a06147c14582b1054a269c4ca807503d208644d887830d8a239c38386db125e350c290451f8b06001c2a184cf0a0600cc1b281f70ce612641098ce1107220ec36d8d43188e244428f85210a47020428d84d509f602cc3b685bd2905148600385430b0626cc71085cf0f52263c9bd86108a3f311c3398499115e269c46280810a3612bc27d450380660d940fb86730932531c67086db0a06267c560851b09aa173c6a88b648a070d94a638503000e00cc109883b18fa20e46a18791045214ec26a89b1131e01cc7194503956a269c3c884d4899f160c003933101ee12f42478f1d0af615f42ba8503099e0cf4a0483510386289428ecedb1c5a0b0c234850d84060ce2267c007266228c4035930114761b143c18543091e4dc430c84e70b5e2774022861f17760324383892d125e242c6a1850b1452070c76d828b059e133c58e450b8a7606247c845038b06001c2478f1d0aea15f42bd93310ce612f424c81f706ca00cc28181c31db638b414582c30f5211c42348ce104061b6c36f83391541140e003803306ca07dc2a1848f00d64dc430c84e70b5e011498084990a060a2c1578edb2a3641b40b8807b1412142607194208a0700cc1b281f7042620ec63e8503156a303c55f45039a1621bc1b2879109fe27c457a85018312420227fc83b18fa20e46a1803306ca14ec11489fa89fb013c00384bd12d62b9c5708007097a25bc4b584c115c62b143ec933110ee28bc24381f706ca00cc27e89a50562084c41c8d430072283c70c916713dd13f60038543097a25ac4b7848f00d64c049b8804515d201a630f86190f061b145dd93fd09cd013e0038069009e099c1e989791dbe26121e9c00716063b7c565404f80d2047400384bd091e185424c804f138e27544e989cf2662160c2a2865f27ee3a3c734825f21fa263401580010af615f42ba81f7136a020471989d707a61ef4811936f191a38f42a789bb02e226dc1458467058a01641018b87067203a44e043d384be18544e29409055a0a3c5ad92e2809f01a408e80070932185419583930b0e013c1e98ac7159a13f470381c1259a3234569900f145615e433e86db15a207dc8b186370d8a1dbc19e8cec89fb001c247865f21fa35dc25e86151342161c55784cd1456078c31e804709d718a426b84e98352138436b85ad0f6239047eb860889c3036c1c1917f0446087c160820689af403c79586d6899b001c30a848f0cbe43f44f5802f055a0d8414788391a16311c43780ab800e0204247818d25c602ac56880570cc50f4e2c38007097a126430a8edf266201242a18ce91d262bc44d68a37266a15d430f861b010207dc4fb83d31576381c0e0907b161e3c647168a850cfa1b6c97c833d0eda1b2467643d3800e00bc30a82ad06c2063414788391a16311c43780ab25c6015c7198b0c8727001c57d8edf15910cae0038acf1dbe2c2a027c00718d20a2c25e81bf1dd601ac980854b2622) (ReplayFast.packedGroup 6 0x2a74290850d191913360038987091e2c2c32f90fd13f203349fb89af030e02045829331147207dc2c18e690aea3a3c01584992842038c0738a19153a133455e81af19191336003848f097a2c2c2c18e8f000a4e742a180011c661b5c178865f09ce165c58886c327ee26bc0408b05266228e40fb90fd13f239a42ba802b0c76130415684cd0416142c3b687750d5e2c4c29bc68d013a080c8fa450b8796019c69581d70cb213f641788f8899b001c25e85430b063a3c0008e331622123c32f90fd13f20f2c9988a3927ee26bc15684e70b2e39a42ba857d130e20e4685881b10de3fc409e8459222a016409383ff0eda29540b792f70a9d02ae003848f09fa2b1c566865f1aee43f44f5850b134200b42668a2b03c63b6431e8629155e1b0c1b1853b101e204c65d8b6318fa21b40558fb90e0d133600384bd091e197c87e89eb1342061c0168081158e0334565849903ee0d94266900728422abc40780e101c6039c6858a0b151e255c10885d1035e10b472b8a47039e05a404e80751d7a04ba285c00709fa2b3432f80f7091e142c515853583c618f4291d327273e0524186c30d0c51142e00384fd158e01ac9808ad10d8a2b3432f848f264a165c05090fd13d62b2c24c84c103ee0d94019850b0a3e2abc3de920b0cde46d436d8ad30d1a2984859828d148d147e29d8c590451142e019836503ee033424c82130a3a20e441d8d430ad631f48038109090e1c0c0b9801d10ee21ec31588c11152172429a84fa89fb001c24784c12662160c2a184fd0a162c0c45e8aef146a26ac32f8e8f21fa21fc1b28033000a00044fa8487273a139c06681872005142e27e8583000e4cc407b848f0a160a2c28f8a371462264c32f8e8f21fa153c290802d000a27743d2940914524e748b38a3d0d86204c36d8c7d22f5147e285828b000e126427e81f706ca00cc28f8521135a0204151829714a629b403a81e91d7a4bec1f689f7025e061ca1080e101c6039c50b8a9b0ba206bc76145218cbe1ef42a7451f86ca001c0fb828b0a86147c1568abb0cbe18ec2a786b30eda1e943378ac10db6239a28fc00700660d940fb8543135a142432f863b0a9e1acc40787a50cde4be44d9450b89fa160c003933101ee142c51b89930cbe39a42bd857d0aea147c19e940906a21ef46468a250a9e143623382c50a19147e00393310a86160c74780011c6628ec247865f21fa27740c3802d14623cf44078cbb16c621b45c192e300b228a48118a1e8a17001c24c84fd03ee0d940198213107220c441d8d0b1a86311c63e886f0a16147428f95650a42459c2918fc51c32285a291c0070a86160c4fb89fd13b606bc80a4521800e150c2c18af114221ef471e451f8a42269a28ec67d1d71142e27e80070a86123c28495650a16147455d865f21fa459c4f4451d800e123c0c982290a762e0ca0e80571c66139c2d789fa8a17160c003848f15e22ad45088e8f1c3200044f8866325c62bd2284c007091e269c4d6899f0cbe14ec87e898e89fb160c0039331091e01ac9fb80451e3a2c0c51b849103ee0d9401984fd04260a2c76d951b20da05c403d8509142d13f6003806b091e150c9b8861909ce16bc99893f7146e0d945789301161a1b142c18f1d0aea20ec27f8c7d15761c1c0e18c9482a301a40278007097a25ac5738ae115ca001c247865f21fa35dc25e896f12d6130456287d913de4cc42c193f71d1e21dc0668a2f134a00ac0028001090e0d940c3939d2006139a034c04f000e13f4034855b12f22bb44c39331258e054414582af05622ad428f894c82a3001c99892c700660d942a185830d7a1aec30a855b02a22534040851b04321fc43fb8bcb12221bfc8ed876d0f06262c63b89888433001c0598e17030e256c70c895882f7146c3c881930dfe2f74a134151800e4cc4963803306ca150c2c186bd0d7618542ad80f7091e01ac9809371008a3c744c4861f0c322eec2bd857d0f06139c37f85af125a2f2c4ac80df1a1621b48ff8eed042614044b4928303da329455a406989fa013c003806915962b2456784990ce605444d080810a3605ec515821906c60d745578a790a160aac52381d980ea19ac0ec450b800e08641ae8a7906a22a3c1b18aaf1596126433981511342020428d817b1456142c48786a70d461db43c1864d15a216b486a450b867a00b40408acb0932311c29284fb1c2e07f42de8a0b14c20af42b74219800e2b2c24c867302a22684040851b02f628ac0f1802d158e06d4557850b05160aac52380750cd6409c10c81d913d62b4453c80cd030e3c2c876450b800e26840168ac7099e27ac03985af03763b5453c86c90a061db43bb87830c262b4c56884dd17460fc42b9857103c31d34394813082f7001c4d0802d15962b1c0fb836505623f7caaa8b6519c2133c9728aaf0eda1ddc3c1817102f61b644f580e115a62b4450580730b5e173c1f89181026105460038acb0ce61264563848f00d6152c9808ad10f060544515804318ae4c9c55780c906c608a4496892f1216350c28589eb0b5e06e427380c70c9a4f2a0a8c007158e01ac9808ad10d8a1e0c2a58acb03ee0d9401991b50e0e1b6c36f892d15a62a3c68591ff2aa208441098a61155e073c14582a521c623cc52382750cd6093a034c4fd009e001c260815104a2095c45e8aef2662160c2a1887f146a))) (q (q (ReplayFast.packedGroup 6 0x2040188515091248445a182ad054e0a6c5188a4d14ce011c63a430b892a19cc289830b138a02644c6430b800e12f424f849d0822480c4408d55125a48041858ac11c522a340ff86df0fa10c2e00384bd240635544969201093e12743c8809910ce0c2a213c0070982228c55a89a710fa1e4415984268823001c25e849f093a0064018899f0f22239c204c6db08071b7c185c9b31c52266a03bc00700d64c0403b826715722c1c98881bf18d21e1c541830b16064cbc2069363058e2c2451a8a51080629aa185c00726222a0c55c806b26022c1c3c38c690a2613248768a35125a0afc4858b1b14d501de003806b26021254185840900ee27144eb89d30f0e08a44968d55081a108412f920303ee13bc16e92f905160a544ec89bd0d1a1552206c0070cbe123c992854b00d649cc301930480ef001c03593010a96125498881bf18d2076414584cd00ee2aec9979305158228a40fb851c80ef001c0359301262207642668c690516152c0209335037e161c24a84e9081a0b6474a82bf161a2a144fb8a9b14da1e1c1e18076881b10440038c6900d64c0451b8a3b081a0b1c3c386db144207f447344e9800e01ac980854b092a07dc16e851d0eda1e1c30885cf162913360038c69037e01042c38495006e006420891b50db61b7c20682d91d2a2a6a208c00718d21a0433e840d05b20afc536440d946e4cbc51e4409800e01ac980854b139a2bc455a8af5262206fc634932f0f0e29fc9829363058e2bdc5188a4d14ce100e01b870e8617001c03593010ce6144c0ba94c50806275c36285030516271415489bb055e4bec12f932700863fa41859358880719cc003806b26024c4463481d90516140a0ecc6c50d922a220bac5130ce6001c24a84c1139a228c55a8587008206fc63484c910fa1e441458a3109121a9c74a8d1912122a5400c86df117d05460ec800680d3013c00384bd12d625bc03489cb006a2b84573849f091e130457187d9092e20940a889a502ea2acc2018ae50cbe43f476c89ef145e01540c381f706ca022407c88390546505452581d71bea0bc406f4403800e12f44b58ae3092e00d429691e51aaa203c4968403067a0d441ae8a9314fa10244f780dd1701102600384bd006a25bc4b580cd030e04140718b3f141e0a2c2e8856e88071a6400384bd12d625bc571920122ce00e41df8aeb13de283c54985cf0f5223cc0dd8e570dde03cc8c08ebb0d2905d600384c1097a25bc446884f12d62b9c5718497006a123c04a88170326103451783ad01122b940f1863d0eda1e1c42a8871125e197c6bb90fd0c523f9c7208ae913de1b0c525828b058216b47c580cd0e060f1c83e8a6514fa1b7c201830282a3001c25e896f098212ec453896b15ce013c571849700d2272c01a8ae1091e0284035930115d21b140a88ae50a66197c87e8bc513de22046aa80cd101e24b40ba8ab318ae070c3de8e7305b628bc03d81f706ca401c38187cf077e05cc36c86db01c22a4c5078aeb085e174473742c99cda05a20bac8170a75054600384bd12de25ac573806b26022ba4362854b15c6125c01a878302a22acc62b8a2f06ca1c1c07f892d125e47fc6aa8d4314ca129c6b38567141e038c0844151800e12f44b7896b15ce01ac9808ae90f061b142a58ae3092e00d42478817128e0eb428f80ff125a249c0b889ef2aa2355467785af145e129c273932726ca157c32680dd14961cf41e08a7c815718f42754069800e12f44b58ae10b0e013c2478069145e078c0238c5d01562b9432f8d771db218f431484d7037e13a2055c047000e12f44b58ae715c6125c2c380ab134a47946aa892d081a2acc70381c115d63cac74a920114fa0d1454940ab800e12f44b7896b008e123c0f18c5d13de161c0359311260206fc6348c5714fa2ba474a828b057e2acc1ab86c907a21e0c5498a6500ef10246534069800e12f44b7896b15ce013c571849715c2161c10481f7006e01a45728d7700ee26940558ab31c0e07043de8e3d15d6403c6468a0f0db62ba42bc807d0d8a1dbc8b186fd06e624b454980e90fa902ae00384bd12de25ac5738ae3092e205c20880ff0eda1e1c3bd8ae918ee2baa03bc007097a25ac570806915ca2b8c0fb84c10976229c24b80a1262231a476e853314fa0a2c55983571b5501a600384bd006e25ac571849700d2269429682b107ee55345758e07156501a600384bd006e25ac4b78ae303ee125c0359301037e31a45748eeb05161e0c16e8ab2809f001c247804f00d2054403b855b0c2a1aec35f8979130a2bb44c393310b06150c32f863b27ee43f496391a31d0e25344ac8365006612440008081030e38cc27389890b2e02ac55a85210f7a408c71e828b058a254c4ad896900b2038c0f78b8681570ab43c383cb16be4b8a03bc15100d2013c003848f01562bf457d8ac90cbe151431d93712746358c4d48a33005600140018001273a139c0ba82c905160a8c65c8a4f00ee16e2164c17506ca001c57c81f701021264576851d0fae084c58080e301ce20e43d38a13152e350c21685db0dde459c3b289f30e7e41d4395417586ca2be40fb808109322bb41648ab728420ab40ba80e30a3a08ac54b8a1316021db43c385db0dde111457f873f0ec902ae0a88069009e001c0558acf16164cc42c18e69147215ec2be8575099a0cf41af834d157a) (ReplayFast.packedGroup 6 0x27443398081268602bc351878300ae19344eb85ad1ee626ec02c8245048626d476a8f631cea26fc36180c9060d132e08d844d000e12f44e8898d006249e424a851509522dac41c84c904be3554496920113b21ea43398d850b7a2ca448487f1010238b4299817105562e144dd80571ee605444eb81d9015513260fb946e889b001c24a8e07038211342648aef13562c0c58492cd201e28d458391ef0d8a1dbc80444c9889a11cc0e08587000e12f4264804705963b646138579135a2a6c71685151c91132622681c1000e381c24a84c909de14544d98993135a1b6c0fb900f11ce1dbc4d844c98b0e001c70381c1089a132423992031aaa24b42658a3701b24c4c64644cb800e11342399203110207047038587092a07dc6d5828b02762c3c4d98d770f7a323486d85bd0cde3612264c49515e2269c5188af7191a020428a81f70cfa1b6c2de92a488e7001c01b803108e6264a226c0071c0e161c24a8513089a26ac58480310cee1ddc5d98d850562171451a8a1501de0b2a226c5130382001c7038587097a125433983fd0822011c1658c271dce03842bc80ef1c5a1db43da844d03b2219c0558a9e889b2bdc54a8a110db607fc2654411892a144c33983fd240635544969201136628f40fb807887fb006401889a713661ddc36d83ce8237001c25e806b2602315c0e18eeb13ae108412f811b067a0d6c1a789bf138205d44e9834b8cbe1ef4185c2db241611fc217903a82eb001c4e884950a2619cc3c18bb305160a942c889ba8237001c25e81c31dd6274462b825f03ee49e4035930113ae1b14210854b092a123c05589d30cbe43f43de82db241619bc8da86d90db61b7c4ec89c10b9e10bc80a868d08fe11f43b28573040642cc1b483fd074a0cea055c5130f0640249014077800e12542478077067a05d418580ab138a2634a0489d306960204018851503c618f432f90fd095227044da8b29031a1fc4059828b0536046c10d40ab8b0e14e40558587000e12f424a849f093a1044226899f1576020428a84a911023554594892d0fe21324266450b82e202ca264c1f7069e2a347148455958204ee33e813a889b161c19e8007097a125424f849d091e0d841ab834b0a1a020428a84a9110633bc264828b054e1154229844d170a015c285865f1aee138433184e7143e28ec5118a250b2e4bec1ee86c50e6e38a451387231479142e51b8a850a162a6a264c007092a14542548b290fe202042c3848f099202cc32f90fd02e206348b180f113c90c2e24a8513061627444e2898d0ce61e4429ec2b307750c2e2c3830b0a732ae41b08357069628d4541850b15310c2e2c38513067a001c25e84950ce60c2c4cf8081006247946c28881165216f43f889090a660a2c158829f1452297c0238221063b07b410087cf0fa20c745464533a6861486059876d20410c2e1b0835706961e441858bb3056614364c989991336142e0239070861700ac018899920e2266a0bac077067a08cca04840d13a205d44e94233800e152c03584bd0b0e01040df93ed195a08ca0bac00700d64c0403b833d0d32144c0ba94c504662714a0489d706ae4c9c7f486c5137e26ec06e82a90ca20f244da93430b523472119c0070a9601ac25e8587008206fc63492ff27f501de24a80770466099c55c89ab0b0e020428a830b0807100c58144eb90de259a201c007091e197c87e89f5031a00c457784a9170a355402b892d0cc608a4583430b8a2a001c25e803115de12543c882b323ca0eec6aa8b290cee24b43f88b090452509c2e78b0702e2553a119c077000e1254247830b046649e44e289d3131a197c87e8081006214544da9203031a35545c2892d00ae08a433189d68467161c20880ab0466267c55d80810a2a480c6aa8b29125a1fc420184cd94520c54270817108130a2c0594403800e12f428a920316d620e44408081092a127c24e848f03ee255c3e78a4501c201d43318abf0d8a124c36c86db1bf62b02119c0ab0822161c0038495091e100c20482330516133432f90fd09c227744c9818d010214545c2920300ae3554331892d09d308a451d44e1800e35dc32f848f03c6011c31e8e410c52088c3d883830dad13361458007097a127c24e8a37135a078c02385151b0a0a9c14d92030b7a294c53688831aaa01d433592fb049e37d45c9892d076208b406480db15562a1436483030e060b9436c8c8f153508ce20880ab0806001c24784c90cbe43f411980810a2a480c6aa8b29125a1fc411480b302e2063480789fa8467001c247865f21fa35dc2c3899303c6011c31e862909ae05c40d484e104661b5c2e787a5116d1326003848f146e26b40f180470102145462e920313ee2ca40c68f408813100c003866f09f213bc31592031aaa2ca449687f104521c0c382941d0d921db4204828b091235dc86d44898516001c4d68b0d150a0a9c5938a528813001c24784091aee43f4357863d13ba264c0c680b2881328dc4d68a85008e35640594403800e12f424a849f093a123c0fb8489083626b420182a1132a01d433189b10d8a10248da4403800e12f40fb8495093e12745c7851d0805106e24a841a891307dc24a866f09de18ac9018dab055a26b46bb94808157161c00384bd091e00ac01b8031135a264c32f8d7721fa078c0554411800e125426088a315e22ad44d3887d1aee)) (q (ReplayFast.packedGroup 6 0x2aec32f90fd081a27a44cf80cd030e020428a803b170a22046aa8059101e29140828fe700461e9422a411b83c6001c55c80350a26480c59487f11212046c4cf8081035a1b5421c89e9030e460c05993c5148906b62898ab9006a480c6aa892d11022ad424a8abf298a1b140a586fd14be18cc36d82012aca068e56091ad1411046e0038ab90ce601ac9808fe9157e531452286510d3d040e027806900ee125408d8aef1572068c4d580810a2a100c01a81030799068e0038aef006a1254247806b26022c1c362814f1606197c87e851f13e9053e2898d57128d046e027800700d201dc01a848f0236053c0d181b5035a199c2138d55101e14248b38451157643f44f444518a2a001c040872f006a12542478193170a00940868057019e198c2444427834606d40d68007006a2f14999850f0a2a159c2af8e330a12267c4d6805700ea01cc405900f132a263c59a81711bc10756003848f08a228da0dac035125a24bc6aa8d43178a145428441ad800e00d424a848f035a145401d8d55101e13a48b3822913d22aec32f90fc835b267c11489b08347001c01a8495091e13045788ab5134e421432f8d772422020428a8fdf00762d0c5188d550516078c31e892d26a239020a7c04f00d2046c03b8007097a00d424a86990a2619cc213920311023554407892d077e48040a786670b5a06b44a387030e0e2a34560899f0db218cc3b685cf0102459c01c87cf13d2282481884450eca1da439482ed01c2068c865869504f60cea0d6c069009e001c24a80350a2619cc21392031aaa24b40a7872f24022ca4484880f110213042b48109003a008c07188930fa2172437a88c305f2210c470865b05520aac4cf414fa98a1c1c3628abf036a26c208dc077000e00d424a848f00d6152c980811b029e4c9c2068abb15e22c3428f86c504521e1c4fb892703aa16bc06e8cef0abe139c542864d1b25053e003806b2602152c01a8495029e05c40dc81ad0486022449784cd101e355499985670aca153c0038bc509e205c401a8495091e132c2ff942109ce038c32f8a16899b13a479e822913d1132e00384bd006a125424f849d178a4ccc27784f10aca46d4a1086d90db6038407185810b9e2872121c007098213348429332829f001c0359301006a123c260814f266642141218a29146e28ec28f865f08a343f44ee4243800e12f424a8035029e2f142789333098242142b385650a9e1504071849f093a152c27782430ada15cc8da86df0db61b642af806b2602123c265892d125e249c6858d43011233bc10984e908a22b04587851f0cbe43f44fe44518ada15cc003854b00d613fc3b6845089ff001c5d7853f0a3e0a544ed89e5112e2782228c007091e1e942fe8abb09ce1144326873c8997001c03593010e0e1db42658007175e01ac980853f045213fc54f8a1b0426225c14a8a708a7f001c03593010a7e2a322a7c0230c663512121d1b50db21b6c36f82430a8348f4084424381c2038c2c082430ba228720a7c00700d64c0425e8035092a127c24e88811aaa2dac407892d1072053c2b985710ada13341df84e90d8a08a43838a8d0eda28a4003806b2602152c0fb821302760a2c69d807b0f9e038c560853f9412225c22282030eca05a429cc33b075f0ebc39544e9800e123ca0e8abf161a14ec87e89fa899b2dac41c8d55125a157455a8a3115ea20bc0fb941504261e1c15094cd0e0d053e6aa892d101e2204003806b2602152c0a783bf099a13a451444cd96d620e46aa892d1102001c03593010a9607dc109813b051634ec03d87cf01c2090c265cac104522c52121c5cf202a16043778a9a829f2bc4518901503ee04ec57b411b800e01ac01a84950d32144ca6292031fda35545948b6b0516203c496890910721c1c421864d02364c9c98180c91e6d046e361849f000e123c3258629039e07aca0a81d9146101de003849500ee046c121833d029e27444c680810062145425488810996274c76c825f03ee0d3c3e7813b138203844ec88f30dde10bc19c868d0405132e08d8243029e001c25e927913a2263401884950a2a12a46aa892d09962ca448487f111062cd444080810ce636142de847b04be078c26685331c5a0a2c155829f02e206bc0dd89bb137a26dc4da80751ee63af497d815113ae270c1d889bf0b5204a4068813c899b274423d825f0ce60cf42b884cd0fa204ec37c89d9048a4d0a266c5710ae627440f681fd03fe26f465189c08997274493c876d0f6a1ea44eb956113b111ee33981f705621f44239c6f92685053e19e8007097a12542c38e070382458c070857901e203bc6468e2d0eda053c2398a9b142e2c0c58781ff0dbe022c1fec67d10e9053e0a789ab1612285433b84ca829f144c19e84950ce60ff423d80471dce133404083bb09520a2c440814f0441143654a834514fd13364cd8345133111ee24a85130ce60ff4226847b147a27fc265c5c51b0911ee289849505620be2226c993069e266a121c11b000e125422689d1131a00c428a84a911022dac41c824313a635dc76c825f03ee018409d89bd08f62762121c11b089a263401884950a2a27442548b6b10722ca448487f11aaa24b44418b93010219cc9008d8513b216f43d484c904be132c2b88245016605c4121424583c6001c155829f137626f403a8f731d7a10cca294243800e) (q (ReplayFast.packedGroup 6 0x6b40dd87d5021207bc4098a6b18fa1a34383876f161106ee0e1800700d64c0425e80e101c6039c50a8a99036b359c71e82030d2e15c416441ad901e24b408487030e0e039c3b786e68257054c081804f00d201dc00384bd006a125409581ad135a2bc428a803b11023554407892d22ce00e41df89f7142e2a6c03985af037617440798e571daa460404e8a850d92033c2a787030e0e04ec36c876d1d762c3a0d6c12b009e040c0348077000e12542608d771db206b44d390851462145401d81e503ee22046aa8a670276203c8f6866f036906b608180071db2197c0958153009e01a403b8035092a06b40ea89930667145401d8b2122cd06b66bb804f00d201dc01a849503ee06b433784ef0c56520425441ad800e12f40fb848f0cbe43f40958103009e01a403b8035092a08ec36d86df035a13c428a899b131e26cc47980cd0d1a150404e80e31cae26420d6c04f000e01a424a8077006a07dc11d86df0db6123c32f90fd025612a46d588811aaa2dac4078839282a06b400e8081021203344c741ad800e197c08187bd1aee0a2c35c861f009e01a403b80f7093e3b6402a848f21fa00d424a88930f9e16f407185c91186209c0d681af0c26139400980df05e2075c151899b046f0da42b741ad9322459c4ed412b809e054c081806900ee001c01a849500d64c0462b81ad025628dc51d865f0f7a39cc16d91cf0d8a075403d866f019a153c11b91b48257013c0348007097a01dc01a810302a606b40e1806b2602152c24a81f703c204ac278823b0db21b6c11b8b0f0b9e1ea48c78e2d0d2a15cc16190e304f60b2436f8a9a85931ea42e7842f0eca1cac6ff833a847746d43e885650a0908de003865f05b61ef48e7806b1ce6123c87e81c32602152c25e86d90db6066c4fe8141019a038c2a0419b8f7a1a3404f843508fa173c80a87650ae60b220a0c007097a066a095c04f00d2001c25e8077006a054c2a5806b2602040c0d681e103ee070c62b80a10892125426084a91b56220c4408d5516d60a2c59a8b9319de04ec3e8880f125a20e469d86d90dbe47ec03d88930f9e16f407080e30b92230c46588e1104e20543ee882306661b14383876d175e4dcc2cb84e30756473c09581d7051a08ec11b873b0e4205040cdca1d1ace1a5a0a0c68d0eca10bc52e412b819e4ad40e8819b0cb2018c1e881410e760c0c1cd812a8757001c25e8b0f1536131c50b43338386001c0359301091e50745868a9f162a286c87e87bd085e05a423e83ab0ec907860fb84950cde13bc31584a91aaa52044968b0d0d8a1c0a0d6c00718ae12542608af1210a28c432f87bd094e07dc905888116d604ec41c8af704261a348598a67051a29320a9c103009e01a403b8007006a125428984a916521fc44848153067a0d941ae81ad117a28d454188c718ae05444d58a5101020aac70b91db095e461450a8b091b0a27d43d4866f205506b6027806900ee054c1ae835106ca001c25e8035092a144c2548b2912121fc434c8103093e19cc0d6833307ae199c2d687b5082e43544cc80811b0a16f42088e331ee629041558e1707ee14cc8c2860703c1105e0038667091e192c8558a2287af00d424a851309522ca4484836506ba06b43398351067a1fc46aa892d11020f5c0f18403010236142de84170d8a1e0c0a586fd05f21a7c36c863305160aac32695650f9e03f45c2805724da109c0a88a430ade2802213ca0514ea08049ff4417800e0204544815114ae0aac05980af230a05c402b919113f5100e4d889990f06054420b869e87af00d424a851309522ca448481ad0ce6355449688811476289451189930d8a1e0c6c286fd05f216f4319828b2aca15bc4ff4333809e00d403484950a2612a459489090fe222bc4d38a3114fe23146c28151095e0aac52641ad8ce6144c003849500d64c0462b8a3b14461e0c17c869f051619442934153809e001c0348077006a125428984a91aaa24b44078103035a2bbc6078b070cce16b49be87b51356459c01c89f5142a01cc0dd83f11c5e1d340a985730ae204b4098872c835b013c003806900ee00d424a851309522dac41c8d55125a203c34c81030ce648040d681b5077e02ac1eb85ad0f6a100c199808122ce00e46c285bd082207840d781bb13b507863da8007097a38b42b9857103c227f45508a1d07e20dc49c541e18f6a001c2d68667084e0fc40f04427800e12f44f289db11e60dc471193ff04f61a52208c05709be4ae45c243338f6a001c25e89b31336173c479842f0dde0dc434a8765057a08043948c0b05da0cca201c077000e00d424a8513095235544078b6b107224b490081ad077e02ac1eb87b50b5a199c34c849f091e104432585cf2156100c8b38039099227744ff8a2500e606ec1f880f323021bbc0984403800e264c4cc81f7282a084c0e881cf132a01d493f43d78d32001c25e89b1162a2a7c8b384c911e628ec34a82bd0d3906d6027803500d222bc4d388c51b0a00e42e441ad800e00d424a851309523554496920116d620e4407806b2602315c0e1811b077e06b4055c6c5015506b651d8b15153e07dc10985cf0f5210bc377828b054a1d9423e8a5707ae1caa08dc55d15ea28c441790ed03ee505410982a503ad040e027806900ee001c01a80f7092a123c081833d06c60d441ae9409156a2ae45468a770236) (ReplayFast.packedGroup 6 0x144c57d8edd020628cc10bc14906fa4e7a081c04f093e01dc0038069097a04e42898afb1dba16544e784f109de2bf457c8aed092a12740fb823b0db21b6c580810302a74b9407080e30b02176c5094139800e01ac03484bd00ee2bf40278af915da12549018d5516d624b441c8139156e08a457f866702a6273c020931115021b2438187070c661db43c88afb0a9a49cc51994151b5607441458a4f239e03047458b2e82a7001c0348077009e2bf45768af9240635544968139156e08a457f8667101e01ac24a848f0a7627cc2d9932515f61e440a783ad0d9205c47698a808273013c00384bd00ee2bf45768af92406355449681391466078c993804305aa054c4e79311037a036406b88eb03cb320c07883671d2a06ee04f8571035b15b48174153800e12f40348077027228cc99380c90086078c0278afd15da2be49018d55125a203c4408495093e127407b83bf0b2a2a5c62f8c21021229a40f680e1003a1a044499265047504e6027806900ee2bf45768af92406220424a81f71b5604ec580810315f602ac152927a8207001c32f87a724161a34859832c80ef01a40278077020600d40d689d482072c1409c8b0b0ce6144c081849524062ca43f881bb157a054c4d782b3284e115c5d94153800e06ec55e8153147204e45858513160a040c19e849500d64c047f48b1114aa1e2c15482f88377001c0a98a3902722c2c2898b05240622043398103067a125462b89af010236142de81bb13aa07040238f548377001c25e8c57135e2c149018b290fe235544078881067a06d40598bb31c2e05c407e876d14321f3c71681ed03fe15c49ff8a9c836b078c0038987053e0aac5378a5500ea409c0a88ebd13f22a1c17680cd030e0d0c0828a9d01c238fa0a9c1391616144c582920302060cf424a81b5135e08cc0a9947513a906d600384bd160a04e458585132406220424a867303ee1f4436c8b290fe2040c24f849d0102361415887cf0b7a02cc07080fd0b02161c4ea4153800e2c140fb8b2912122204339833d00d64c041198b1113aa0d641a68a87153a054c14582cf09a21a8a0a9c1c3000e152c69d807b11261f3c2de80e3046e286209cc0070206054c4d785150102123c32f90fd13f235dc19e8495027228e476c8abd031a18f40f180070cbe12a45c28b2900ae01643f88a5501660b3414d86b3049e086c1388a6e8273001c0818153135e1454040848f0cbe43f44fc8b05092a07dc8f788810f9e04e455e818d055a2cfa09cc007160a07dc0818153135e1454247865f21fa27e44c38495027227541ac834d030e10145438a9d167e079450c4153800e197c19e84bd046610344ea8a39069a0d7c54e8abd0f7a070c1854103820627540a981ad800e12f4247802b006e00c451c89af03c601ac2a59301262206fc6348233017e1b5c15f8217013e18a4271910e82a7001c0a98abd02062754582848f035a2c2c289920316522dac3f888391ed628e40f1804718ba27e40da89af031a509a0dac513000e2c140a98abd0206275424a806b260231a4588828b0f160be20d6c153157a040c4ea8495035a26bc0408515000e123c32f90fd13f206b44d7818d160a12a45948b6b0fe220e4059828f0516138451c41ad800e01ac9809311037e31a4997840d26c62c4454382c7162628e452a8a6f0eea1c3a0a9c007097a2c1408189d502722c2c0e08eeb135e14540188e07162619f42c384951b0a12a42e28b6b143220e407784c9059628e209cc007097a070477589af160a381c589867d0b0e3234095c5bd1b09040e5828035020626bc28a812b157a04e4585920316420f3209cc007130e2c1401a848f0cbe43f409c89f88257040c4d785150102261c01a8b05092a04ac5858673240636144408d5516d616f440788390072132450c8a3902a6008c0fe81ff021229bc54e80cf057a08dc5434153800e12f458288db0f9e1b640738a9d06e2395c9ff8201013904ae0038103135e261c01a8495091e197c87e8ed913f228e40c3830123dd040e0038987006a2c1424a806b0a964c045888103157a04ac58585130f16480c17c8d5505160abc4078a390a764c0c0dc89f88257001c55e806b26022c440508987006a2c1424784c10cbe43f420689f9147203340c4853b03ee022407c880b10720a2c14a82a1166a50545378a551fe2073c907806305e21f7c41481d68207001c03593010a9600d45828495093e123c62b81c3147207dc0818b0b0c96144c6d5828b054a031c52a80050cd64bec31483e70dad040e00384bd160a315c51c81f7038601ac980854b130e123c32f90fd0f7a39cc16d920b13f201ec066854101c2038c0738a19036a2a7203bc069009e001c03b810302a604ac1b281ad16063b6451a41ad867a0d941a881ad06ba001c25e8495037626b451b8a9b150a020428a803b02a2220416481ed03fa18bc1988a6d1b0a08bc21582bd0b7a09fc11b809a859300d4ab287cf142e03f459f81e58ba20a2c11b41bb800e00d424a865f1db207544c98a230102145401d818716522e143f880590166287c1458590835b001c25e8c57038628dc1a58a248257054c081804f00d201dc0038035092a123c0958aef1606197c87e89f5035a0ccc4d541ad800e2bbc247865f21fa27d40668ed9146a1ef46bb88b5123601ac9808e7305b6482c583807b0d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x156c4c386bf0d7a1aec30a86c1092a127c24e8099129a020428a814f156a04e44c282b302f61e4431a86ff125a249c5b1890b10c602cc67280af1636476c0b8818d12b6015c4b4898b12b203bc2e8844702d238a42d780d7233e055c093928312e60ec4200839e827318542ad8007097a127c24e848f0cbe43f44ac818d033618d409c92c703c618f427080470c520a2c16682c109ae02cc4a9896903522d8c1e384eb12b504e635e86bb0c2a156c15680b30fe22cdc5e58eed0dfe4a0c3bd813883371af435d84b8829f145400380810d7a1aec30a855b092a053c4c2819b258e12e431a85871c0e0b2c4c580ef0cee1ddc4ad93cd0dfd066e28a86bd0d7618542ad84b9056218d47038f4d1315053e35e86bb0c2a1b042ad80071aee3b643de92c7097218d42c38e0703822d246468e3d131626242bc895b0ede458c37f837305f5040e0f9832681331af435d86150d82156c003849500d64c044c48099156a1e1c08192c7081a4c9c4c280c9029e1bfc31a892726222e4c4b683c50605040e2ad8615000e01ac98089890f0e1afc35e86bb097a125424f849d29f224b44938d0b121633bc08189850a260abc0a78eed23b618d494181399c52262a081c00700d64c044c4848f0cbe43f499289590b2e0f2c39b40998ab61854003806b260226242a586bf0d7a1aec25e8495091e070c381892d124e355467784a90a26261432f8e730f7a4c9416d920b0b2e01dc23e83b10e6e1dbc4c590150ae2066a03bc27d013e10d434b4061809e001c25e848f00ee2bf4030802b006a00dc01889cf146626a498881e31502317404c833d02050266034800700ee2be40278061006a273c01b8a33006226a40608afb0ce6144c5768afd26222a0436481e30032125404c8ab70f2246d428186df05160a7454b836714d10306003806b264e4e7c16c81132611026600384bd00ee2bb40348afd009e018401889a9006a273c9888a810d92123c01580371466078c62e801915f2125476e82d5037a0e2457d8c830ce646d436c86df152e03c41b38e95035a027a030c00700d201dc57e804f092a123c03080991352020428a80c11466078c09c89cf008e31744f981e5156e0d5c0c68a81170a036ca9d41e5800e01a403b8139139e123c0608a3303c6011c62e89f3009e2bf457c8099135214549018b2912121fc40408061067a127c9668afb0aae07949a180af0f06016457f8153149d07960f18007091e0a2c1558223149e186403a8f7322d904e60348077018228cc0f1804f15fa2be404c89a90a2a480c59487f100c20cf424a836306a20d7455b8a971502054452781391c222bec15583f71c2e2c048d68a12827301a403b8afd00c20d8c55b80c114660d745408151149e0d4454b804f15f202644d4851524062ca43f88881010212540f682010f9e29a407e8f048183013c034807715fa2be404c89a90a2a480c594890911020204030833d092a08240fb836506c20d6c1a7847b02761f3c4e78ab715022a5c57d8b0101c207ac06d87a70dde10bc60c897d066a080c174868d21b90266030833d009e001c03484bd00ee2bf457c848f013228cc0f18043273e2bec289920311022ca448480c1139e4c4462e8a8102070d5c1a28ab7152e0b540de81e4818301a403b8af9067a2bf404c8a33273e2bec339804f0a26010c0f1849506c60d441ae8ab7152e2a046108c5f02a207b45348a4f0fa20a4c2394099800e0d941ad89cf26222a02030c00700d201dc57e804f15f22bb424780c11352020428a920316521fc40308a3303c6040c57d809901562adc57f8139139e011c62e89f302a6293c1558059015d054e00380751ee504e6027800700d212f403b8afd15da03044d48af902062bec3398d850b7a14549018d55125a4804580880f093e127407b8039077e16545098a9701e64692081c007097a01a403b80611466078c0278afd15f203044d4851524062ca43f88d55125a22040408495093e1274247865f0c7a18a436187030db218ac31986df1b0a1f3c54b85bd01c216042ca92cd008e31741bb8ab713e6088c0c6840880c3013c003806900ee2bf45768af9018226a428a920316d620e46aa892d110212540fb84c9249e255c1478061282a04ec57d828b149e2adc53481cf160201d48778ebd0d1a10cc3d38aff0e561b147a48762818301dc034804f000e01ac09c850f0a262bec0a989cf018228cc993939f02264c12060c007097a01dc576806915fa054c4e7931115021b240208103156e013c09c851315f6197c247932509de143c0358af9092a07dc11d86d90db61b7c5808a9701e208dc16e82130f0e20e44198aff16d62e4c2d9933313e6159c1e18bb106060c1c52782e3039e0b4c965824f01822cbc1398334846f0104003865f091e4c9403584bd05160a8484f8b2f149e06c434692fb0b721d1c8e74153800e01a403b804f0272144c57d865f091e03dc0a98535146508be0a4939f0c7a0c320a9c04f093e01dc07b859500d204e427884ef000e12f457e8af915da125424e81f704761b6436d8b0102a6001c034807715fa2be4027849515da04e427781f704761b7c54b86db16021b6410480f702062adc2898afb0cbe123c99284f100d60a2c14a82a114d2293c22181e925f6093c9ad822d15020e5c17680cf066a03842a04103800e01a403b804f0272) (ReplayFast.packedGroup 6 0x264c0008e33136206b44d686731ed60abc3c5883b1a16244443786a10a02193465f898e835b001c25e85430c7e161425b80011c6626c48d185750af600149988993203e26344d3899f091e197c99b87b721fa380c35c939d23d62664716898f07220a2c36180cf078605c40e2853713661a5c3ba82bb08c6265407ad32310d901ce2c2800700d64e842a5930101722abc5688acd00e628ac005c1e30c82010c0bd838f0016528a039c007097a2b2c339878b0932127424781f71ed60abc6708c3f106220ec68586d909e2244443787cf0d4203843268e131c2a139c5698a0b0b5e104c4f583cb08b501460308585092a01444d5899f00e6263407a89ad0a2619cc0d4899303c61904023838f2512455414589b10f162eca0d4c1f7055e36aa07ac007097a01840288073131a26ac24f849d0cbe18e46bb87b70d721abc145866f01ea2e3c4c98111871e4c8207ac7b71b8e266c6bb86391356161436c86e11c0a26cc7098111202901ce00384bd00c201444d3899f1356127c24e84950b0a03dc0d489ad0a26480c6aa8b2916d6203c48488390a7655444c789930b5e190403982f91a7e1db44d98e2f1b9203d47094073800e12f40308051035226b44d5899f134e144c9018b6b107255444c986411aaa203c29d898f0b5e01cc4418b93093e12742c2848f05160aa44ca866b25f60fcc89284e707620f8c4cc86c3133a033c18182e50212266c0708dc90bf23fea0d4c00700c201444d3899f13561614247865f266e18e46bb87b721fa1ae44cc898f05160f0c29d8189101e32ec685886d021e264c7f382c11b9226544cb8d791335043e0fb821280a3001c24a84c100d64c0408780b900a22bbc842927915e22bd455a8c690a2619cc3c5828b1a31014605c810f000e01ac980854b0b0a01444e88b03160e2ae4020931118d24cd454189f501a206a451a81e30c820e3c00541a98d960a2c3c58513092a136c5d98a510cf60ae453540518172043c00384bd092a161402881570a26066c0df8c6905160be43b68e2d0af2173c2c98a3d0efe28a20cdc17b04bd055e2c2800713a628dc1c7804118d2078c320800b8016087a028c0b9021e001c0359301092a07dc02885130272079c63441398a2612544eb89c50f160abc17c4051800e12f40fb854b00d6127c24e849513a601040df8c69017e0a2c03d87d701c24334709837b161e2a6c33e80508173001c2a584bd0cbe02e40df901a821f001c26080f7017205ec09c8aef210a2bc45188ab50a26043a09cc0f702f602e4003806b2602125409c8b03146a2c1c55c85130f160abc5d98dab0cde19ec33b81f314d62c2454c85cf0f42405a09cc0f702f602e409c815682f7001c2a5806b0b0a12f4993804310c2037c2d781b90c164c0c05f85d125f9055e003806b2602152c24a848f145228ec51b878b0a260be425482a91aaa287c407866b0a76139c2d789dc8273001c25e84950b0a07dc0bd81390a2619cc2548dab1102355415787d1101e2a3437080e71582042c2e787a1204104e60fb817b01ee02e424a8abb1536055c09c80e70db213bc278887482f7001c03593010a9612f424f849d092a161424786ed02ae144c2548dab1aaa0a2c15782a50532203c5228a5f0cd607a497d824f09ce08b42d783fb13d20dbc0669399021217dc408415781ee02e400384bd093e127424a8abb027213c40a785410f9e159c282414f81c2038c70a8a168273001c2a5806b092a123c2548dab1aaa0a844078a530a7619ac65f89f68173001c2a58585091e12f432f93370c724a5c3db854921fa1ae480d80df072202e437690be80c3161400384bd1ff2016c3dd8061134a272c9d0905d0a96070c5d78ae51c7a38b42e78007097a25bc5718ac5152627bc5078aeb092e07fc0b986e10ce2022446d40618f76016c7fc8585000e01840a789a1131a26ac4cd854319b612640ff80e71c7a263c09c8990829f1eec02d8ff90b0a001c9d0854b175e2b2c54789c71c7a27ac24c81ff01ce282c09cc08b0399018602d8ff90b0a001c24a8061131a26ac4d3899b03fe039c09c89930c823cd476c86d9135a144c33988ed11b504e6003805b00c226347fc899b01ce26ac24f820900aa02644d6851324064bb46aa82a5101e265408480c91be902663dd805b0b0a001c25e865f0c7235dc2a48e2b0d5e11bc16290150d2d018600384950f76016c7fc858520ba25fc2a581c3175e38f430885770b9e3fd41c0806104ce27044e9825f136e27640fb80e90131018624a806115de2a545788a3114222bdc0fb80e701331b84339808b10e90186030880f1a86355404c8a37146a144c9014099892a01a4277851316062a6c58781f727e901a624a84a880c309340668f3d021205cc0738a06809f013c034849500c2156c5768987013204e44a680810a2a055c018814f1569055e1b08363258e18d402385872139053e19e814f0c6a161c0e0916301e24a0c1a78345258e474c4b6414f8c2a156c003836506ba4b1c4b68ed902a226144a991e505562ca43f880b3015e46140b880572322256209cc33d000e156c4c3823324f20d941b192c718ae2ad204cc0070ab6261c35e8615013200ac01a8037002e00640188635258e25342c39311037e31a42068c571d2a01ac980896d05160afc4c28ab5250626241e289690f22532204cc007097a)) (q (ReplayFast.packedGroup 6 0x12dc7348549000a15f42ba8391273a422c361814e8223001c32f86391aee1edc35c828b02ae123c87e933700a20204088901f1b8e29e44f58aaf151e0f0c0c6820b267e282a105c40b189e48a2088c007097a07dc104865f0c7235dc3db86b905161abc0ab848f21fa4cdc0288081014216142a483910dda1c5436186cf0222082c4e389b513ae39a42ba8e2d038a14dc34b89d905761dd403389ba8417161402880a1000e4cdc3db865f0c7235dc35c81570d5e12f40fb82090a920e4437687150d861b3c08884990102123c0c9942101c2038c0a785750ba23ff4505414f832608241458007091e197c87e8d77014212f43048e2d0b2e071429b8697057609ac134816f024e053c4fd89e313fa277c067877517622e546cd414f832603340308819166a2d8c4358b8300b2295c52c877522290446104828b000e123c32f90fd097a2abc4e28abf14ee27a473483d1019e15d471681c50a6e1a5c12a826d03a234a41054061827a0f1c1e58a5680bf013c0288585000e130424a851500c204440a78aef210a2bc451886730c8212944408233156a0acc02f8d188467190457785851ff23cd454a86d90df5053e0888007097a127c24e80510a2a12540408585091e08cc0a782c9059e28d455c81e30c82011c1c782b318ba0f848aa89f515062c1c0c6925f24c50b3e28a8007097a125404085850ce60b3c0f18641008e0e3c944821f051607b417c876d1b8a1b642bb87d105b338b43f6850a859f001c25e849f093a145424a858514520acc17c876d0f161dfc51d8a3d0b5a1b3c37485cf1c26112c30642c9800e01440408585091e28dc55d81e30c82011c1c78c5d2512087c8aa89f7051607b4586818d01661fb45b187cf10de038488a8e130eea2c3a0a7c2330222014428a84950102053c581826715720acc0c980b30fe232ec594810d0ace128a0a7c2330222014428a84950b0a09f4320814f0ce60b244e283b50a790b263398007097a127c24e80510a2a12542c2848f240636146aa8b290b7a203c48483cd05921db434f864d1eb6449453b8709019e216a165c0e102110b263208007097a014404085851b9238b454681710571053e00384bd093e12740288515092a02044e98abb03260ae454d86ed029e353c163d437101d0ae60ff80e7284109f628a825f145228dc0c98273a84e08de59e9202846704440288515000e12f424a80810b0a016c3dd81e7160628d413386411e6a3304374857715062c2471680cf0cee05c40d7810d142a203c2e2889c83cf1eec02d8ff90a2a001c25e8495010216140af81e30c820e2c79a86d90aee38b40d781e503da07f40ff821b057a29720f2c495035a19cc46d8b6b23c906b628a849513a6101450b415f84be28940ff815e8223001c25e81e515de28d408881ac83cb055c003865f0c7235dc3db86b90516014428a8495010216140f281ad24f22ad451881931b920b040598a9514ce1fb407391b283cb055c31c87b7000e35dc32f86af0cde1ae4145869900a202046e381c103aa28a4512818d01662e2c3f885bd189e49344ff41c1800e12f408841ad82ae001c32f86391aee1edc35c828b091e43f499b80510a2a02042c281ad0382097c4df89b51fce372416083c3031a26ec4e089bd0c9202ca0e0c5150102064c05987f119763cf408680cf13c506b6003848f0cbe43f428a8a2914ee27a44e28fe701a2061c52280591b01055e0038ed90131018600384bd093e127402780510a2a12542c2815700c22c0c15881ad157207044e8807903e62a6437680f106f607362c091630bf64e620e0c193004106b657780510a2a3fe402d8a99018a099a030c007097a127c24e80510a2a1254040858503ee01840d6841b157506b67fc805b0359018628a8081056219cc03041ad83ee274c54d815f81ce338c90141578412001c25e849f093a013c0288515092a02042c2848f0cbe4cdc31c8d770f6e43f404c86b90d5e0a2c3378061117a2bbc55c8a8313ea231c06883c3031a02cc5c587ef16c616f459a886f0c12118c22c85970eae04f40af85c880c312540fb810f171e1f5c41c86d901c2466427d4051800e12f4028802b017e01844d2800b00e600dc5624073800e12f4517406180a200ac05f806100e6268205fc585000e18fc7484073800e12f40288061135600ac2c2848f006a00dc4c6899300b6078c320838f2946267c62e932122aa0a2c4c789ad13620f2c28986730f1630c40b8817721862642030c02b0b0a001c25e806b2742152c980800b093a01845688ac7145600cc4e3805b262206fc634933501722abc53c80bf13d62b3406886cb0f16136c52382b9013e17449f68e5d0e1638b2030c007097a4e8424e800b00d64c042a5801b003200ac01a8037084228d451d805b262231a499a80b91452288c14589dd02ae0f0c28986730f1630c467381770db239744ff4051800e12f40308051134a2acc9d080b915ca2b140058585000e12f40398a2e801716140054073800e12f44b7806b26022ba43c584c10976200c57184970a9607dc7b582af106620c46858b9310de01cc4e58041262206fc99a80bf14fa27bc03d80d107861b2c6ae87cf08b60c0c18f80ea80e70abc00384bd12de2b8c0fb80f90a0205f44f78e31141d01460308585000e123c0288073134226ac4cf901f0c7e4cc42a184b7131a) (q (ReplayFast.packedGroup 6 0x145424f849d092a0d7c202834d14122a342e880f31ff503d602f8585000e12f43dd93990db215dc0f281af1c5901b607a815700da26ac4e88ab900160d7c51a415781ea2ad44d3927900160d7c518406d80da055c0b3c19b1319055e07a806d02220cf402f858506aa0d240ab817b133624a44cc415786920d5400384bd093e127424a833d0b0a123c4c98a37144a288c035854b2602144c90186ed0da628ec6aa8ff50e361e2c407861905f2139c22985af0bee27747fd80cd215104464cf800b145103d619e8585000e12f43dd93990aee38b40e18415131901b619e805f000e01b407a835f131a274c0359301027103d60368007097a07dc19e805f093e127424a8585091e267c55d89c500d6152c2898359069a2f1453b8a8d11021b4c37687190e361db430c934b09ce0a2c2fb86031ff63f4469d406d867a161400384bd0f764e642bb8e2d0386059c4c6405f800e12f4990854880a3013c00384bd00a2017c01580150062006c017802d017e2b1400384bd017e12740288585091e28ac4e3826b1596078c32081c1071e4a2402d8c5d07c22b348aa821f0516053c4f58a790ce6146c568874f079606342d491150d9621bc695889d0ca216f45238ead040e03c47fd405f809e017c00384bd00a21614571806d158a407c31f93310a8612dc8d189cb00e60004248857503ee38cc57480f515ca0ac426488311a1655944378a0f1c3227bc2808ab3035e163a07ac007097a25bc2a1863f0b0a12dc0008e3315d2468c2ba857b000a4cc4039901f00a20284247865f266e1edc87e86b902ae380c9ce91eb14fa38b44f7828b15660e4436180d1038a14dc34b8aeb05761dd452580f5222901b600384bd15c601442c2848f092e0444572852d03aa272c02d8ab300da0acc51781e30c82011c1c78c5d251245544f78ae9031a0f2c3c58c2f0296194453282b5149507560288007097a0444572852d15c616145e28d55101e00e41e68a0f156617440d787bb1c59044600384bd093e12745718051091e197c99b86391aee1edc87e86b902ae1abc53e89ef05162acc33783c3031a04444e58dc703822a4c039810f171e342c36c886f1cba11642058a0e8223001c25e896f02ae2acc028848f0cbe43f44f7818d266e29f406887b715c6025479e8a2f10163f9c99c8b3514962ba402c8ff080bf013c0288585000e123c02f811103aa092c02d901f029e28ac56681e30c82011c1c7851b056631743a7915513d62b440c69115173a509a135c007158e4cc4518424b83aa001c02880810b0a1bcc135814f04da18fc9988543096e468c51a8a3704be000c00084910a360acc0c98e330572509c51d87f716c61e2c488886f0d5244549318651049509b60ea826b029e001c25e80510102127456589c7159a12640c986730a360acc15c942717162a3c3f885bd19763fec070810a84d7001c02880810b0a3fe43dd826b0c7e4cc42a191a319b628d44ee825f144a12440c382b884d71eec7fc8007097a014404085851596271c5158a8f0932190479a82b90aee40820eac007097a0144040858504d6075402d901f15962abc56684991ed619cc28d82c9272e20c2135c0510b0a001c25e8ac715de2bc431f8543234615d416441d5800e0144040858503aa09ac5658b0304ce2ae431f8543096e0ac428d8193000202cc71987f116c62c1c65d886f0072140450a8e1913e909ae0ea8007097a01440408585093207dc136863f0a8612dc8d18005000215f42ba8e3305922aec4e98b0d032650840718a171c3227dc06685a904d60ae454d426b800e38cc25e858500a20b245868abb13ee0f2c15681f70102123c135876d0f4244540338b0f10de21c45298849103619ac8db813d09ce29b40938603088205a2135c6ed000e12f42c2805105922c3455d89f7055a07dc10480a11c0a1c541b786c30c422a1417d8b8300b2294c17e82e104d6405c587877519bd09ae349826504d647d217ec007097a4bec127920f07f60e9c04e83a102dd0bee37683cb0fde2d8c59a8b9310de04f4181911508b2049c171877507fe2c3c19d816f23960b9613d8202859307dc04082b10ce6146c26484d510721db4623850b1c5909b655789c7159a3dac0c9820b8a360bf20eac00700a202042c28ff90f7607541058acb04ce2a642a191a319b6039c0f9849113ea061ca10420b80a23fe40ea87bb000e12f40408585093207dc1058543234638f42ba858f02e209a44e989c1136e0ac407487d684d30ae4a1080e3140d082e4e38acd151e0ac407392e483ab020431f8acb138e2b34547849903ee0ac407387d68223017c027811103aa001c80f81c1145507560ab814f000e123c32f90fd0f6e18e402880810b0a07546cb8dc9159627ac4e38a8f0932063415c41d582ae053c003865f0c7235dc3db86b905161abc24790fd266e1a6425e8051010202842c28a2b03aa152425b8e69072200142ba908b1c5a28ec0e285370d2e28f415d877500ce287a0a7c007155e4cc45144111809e18e43db80071aee197c35781570d72123c87e933700be01440508585097a08240888ac714fe27c455a901f096e39a41e1818d24f21524002857501960e449ce8e2d0d8607146b0853703a21a5c15d8a4c8223082431c87b7000e35dc32f86af02ae1ae499b869900a2161425e848f02222b2c1e982671572) (ReplayFast.packedGroup 6 0x2e602f8007097a156c02d8ab500da03d44b6928303e6407c4bc849d12d618540359301017231a44c4898505161e2c2898c3f165a19dc0708e13131503d600384bd12d618542ad81eb26224cdc1c386d301b625344c283170626020415882ef05d60f7c1ee898912b2254c3c5806680db001c25e901f093a0dec0df405f800e12f44b586150ab6161431a806d258e4cc4320817b12f22534040851500be4a0c07380f5156a064c09c896d029e261416f82b3284e2d8c437926308c626249259012829f001c25e896b01024cc44bc84950c8218542ad848f0cbe35dc3db90fd0d723f9c18889590582254c4b4805903f22e1a09cc641000e12f44b586150ab6123c99b8b911eb6261495f864d05be0acca13867720ad03d600384bd12d64cc44bc84950c821af430a86c10ab616143dd8ed91e8a26142bb92bf1c5a19dc0d7895b0b8a1074904889a80bf001c03692c7266225e425e896b02f6253428a86410c6a156c2c28ff906f21bb455a805f0e362e440c98985249625b4159942701332e74931406d8c6a001c25e896b0d7a1b042ad8099158e154407a894d09220204036928301ce499a036c55b0c2a001c25e8099158e150c31f8585096e000471989890c6a01b455a8551129a064c156896b010203d42ba857b04121aec360811112da04e44c2851b24c62e7410c4139878a1614003848f097a197c3db90fd23d638b44ac81c5019614dc181898b10a61dd45a64111800e0dbc2564099800e12f42ad863500da2ad44b586bd0c2a1b0424a80992506039c0f9832710ba242c3ea84f109f202044a6806b260202e44c489850f1610da04cc007097a25ac24a849f0ab618d40368ab50412185404c896d0222253402a8081055a064c28a80b30fde1fc43fb8b6317262cdc488886f027226149318d3f168647fc81e8989247e262c4b487ad0d46173c3379016827325b431a86bb0c2a156c003848f0cbe43f4591895912a6032c5d84111800e12f42ad806d156a25ac30a8585091e01ac2a59301017226244c2878b078a0abc289811112b216bc0dc84e70c1619342e88c2f02fa256a088c2af0f1606242808cdf019621c40118d4325d102663768007097a25ac35f86bd0c2a156c2c293370da60dbc4c28719055e144c3b687a1131634fc33b8905187e25140f6875b07fe104c19c80f312b501b61048007097a25ac35e86c10ab63fe404c9283130a039c0f9832710ba217c685806d158e154407a894d092202043e5406d897a25ac30a855b092a1f2c8ff807b010225a44a6854b21c501460278585000e12f4028833d033601b401580bf093a04e402d81bf02ce04440e68031151e28ac19f864107c2092a088c14f006204420b3c02b006e563c5574139833601b409c8035006e00c40b3419b800e12f419e819b1396016c559826b203e2a4c24e81be84d7001c25e833f068e29f40f28a2e8337001c25e8585033628bc1358ab306aa0d2453e8929152509ae00384bd033628bc32085851ff21eec5498cc1068629f20cdc007097a0d7c1a68ab31ff22a4a036c33d000e12f4036813900b6407c24e8aaf037e2a3c19f83470496079451541398b0a001c09c819b029e08cc1258355138e4cc412f4233867a001c2568233138e1bb41a48a8e8497001c53c9331144508ce00384ad172228aa0cdc139067a16147fc87bb273215ec07a89c7151e28ac1a18641198229e209cc33d000e04e40cd835306be079e4e384ad137d066e19e8007155e2714256835914ed04e619e85851ff21eec9cc857b01ea271c1a68a8e81eb1614003863f0a86468a036c33d000e12f424f849d00da016c0df80f515322ae419f83471506079451a40f5867a001c25e849f093a01b40df805b01ea04e40cd81cd03ce0cfc1678a9a83cf016c1678a37150a0796320804707c107360e6833f03aa1904005804707c226620eac00713264c4451141cd944a002c4cd419b800e4cdc0e08a23067e289209cc05b145204440e082cf157503d619e8007097a127c24e806d037e03d41a3835302722a5454d8673033506fe2c286ed01e2073209cc007266e1edc6e38a7481eb04e428a8007097a02040fb806d00b6125419e858501ea2aec33982b107761db49cc857712ca0b6207ac05b000e4cdc3db8a771b8e03d209cc06d00b6001c09c8353037e070c339819b14fe4c444d3419b855e144c24a858517661db40cd41c3800e26b49888a84837f001c99b80b9133104e619e8007133e010498881bf14ee23ec07ac341151901b62c280f500da274451a864102722ae41aa8349150624a454c41398b0a3fe43dd8a9919820d0c541406d81ea01b428a833d00be001c24a84c1027242145789279146219cc2528881165208cc3f88ab50326509a09cc0f500da145419e805f092a16140f3827d0c8204e44e989c5076a0acc17c413981ea0cf402f806d03ce09f432085150b0a04e41aa8349032609cc0abca9b12522a1209cc515000e12f40408495157619cc9018d8511022ca42de87f10272148417c41398ce6078c040833d05160a7c10d831d14bd03d607a89d106be0d3455c8ff9153103d60368515000e020419e805f092a13040fb80f5210a2bc493c84a5056222045a180fd0f9d03d60fb806d0a2a0cf402f84950b0a03d40ab89d3138a04e433982b10f5a0eec0cdc77f19f9055e00384bd03ee)))) (q (q (ReplayFast.packedGroup 6 0x2c02036c007097a002c576855b15c209440b38a9703fe053c4d4805f156e00e424c82ad00da05c40c0818d142627cc07780d725e22b2428a8daa82cf001c25e800b15da156c570814f1352020402f8ab7009e00e42c6848f0dda03c41bd8ff522c61db40b8806d1466078c3208047017e3e0c6588c5d0c421b3c00489f30b722bfc27391150a1e497a036c007097a002c576855b15c2053c4d4805f156e00e412882ad00da0e4c28a8020829f002c00384bd15da156c570805f156e00e41288499009e4e840208ac9012e053457d8513035228cc0f18641071e50f4a51414d800e01ac027858d001604e624784bd0cbe18e404cc54d264a4cf42dc86cf24361eac8a79018812f002c0038aed0ab64c44540804f0b1a094437680f106f6016c7fa896322c628cc3b689f327c205c40fb8cdf055e2bea02fc04f0072163400384bd00162bb42ad8ae104a212640e4838d14664f940fb8a130116014402f8a9701d21f2c41c885f0132389c04b409981d2002c576855b009e1b643748329083a2c0202fc007097a002c576855b15c2094402781c9146607dc1c6858d255a1bb457d8ff50ce60ac41734051800e12f40058aed0ab62b84027838d27ca284c0458251039228cc0fb858d09321bcc4d48ded037a2bec8b2867301c215fc07888751fea2a5c37087a3160100e600384bd00162bb42ad8ae104a21264027848f139e0144519864100722adc02f89a916ce020415c8a9706f21bb405f80f515924e8c6cb84ad277e143c57d8a810d9e02cc04c8afe81eb145405987f119762ca4464810c817f013c1bc864103c6002c576855b05160a6c05cc21b040229a202fc00b000e12f4576855b15c200e455b80511466273c1288499009e4e849938ac90192016c54b81ff01ce150408484f1058d016e00384bd00162bb42ad8ae1009e4e8456480430c82078c128849906f21bb4636939f273629a457d828b0d02144c5d9876d0f161c5c3678afe8073013c00384bd00162bb42ad8ae100a228cc4e7825109321bcc1c5897f1352020401c8a9703fe039c15c87cf030e202420c87ea8073001c25e800b15da156c57080511466013c4bf89a900b62bec28d915f15fe0e2c32081e3139e094424c848f0dda00e456485891c1e012c3b68cc3043e30cc7808f0f18be15d40f6828b08d211d4527809d0ca205b43548a132aca241201cc04f0dda001c25e800b15da156c5708051146625fc4d4805b15f6146c12886730716273c9018d851aaa2ca42de880f0fe200e450980f327fe10b4100809d14d205b40b8808680b7001c25e800b15da156c57080511466013c4bf89a901020e2c0f189cf04a2126499b864715024edc0f680cf152e039c2a04051800e12f40058aed0ab62b844e782510932013c0fb8051156e016c4d48b6701020254a108ac901c2038c509806d05722bec54b933700be033c540406d84163daa02fc00b000e12f4576855b15c2013c0888a810dda162431f89a9055a082424784c10d32197c2a28e8f23460014000857521164e742738aff0b721b0c2cb83c50266017c5c1806d149e01943f188f90cb234ac3b687750d722c0415d8445013a080c3b2853902dd01b60e88d171761017e003865f009e1bb4104800b15da156c3f78b63172621bc5d8830308c6116452782e30eda0ffc35c833b0576080a02dc007097a002c576855b15c2094424c804f27422b2402d8afb0a2606a202dc007097a002c576855b15c2094402793a1159201ac0fb84990cbe4cdc31c854d1502033c02d810f01f220e4419817103122dac5c989f3094e15945d88a4f03d20b4c66992fb07c6093c97582750461016e003865f091e4c942a6804f0c7201ac0058aed0ab60a2c14a82a124361acc5348a4f0b723a2c97d814d25d5014600384bd00162bb42ad8ae104a207dc4e7849900a22a5c073805f1352016c0408ac905721f2c0c3883913e601b404bc4c915f501b6005800715da156c0278071150209440fb865f0a8a10fc7158a4f051649a202fc007097a039c0058aed0ab62b8412881f70932013c03593a120ba2b2457d86730a264bb425488ed054a0a6444088db149e29a43e786d90dc207a48758ebd01162c043958a130f4610cc74b4051800e12f40058aed0ab62b8412881f7139e013c376837500a226a402d8ac91c021db43dc8afb0ce60ac426a405b8016001c25e8aed0ab62b844d4825103ee082424c804f093e145402a80791b562bec14582a3266e293ca9c8b2280a3013c1ba86ed000e12f40058aed0ab62b8412881f7093201ac9d0905d15922bec28984a91b56355414582a50532203c5278a6903d23af497d842b07da0f9c4f982ed019a0b2c19a400b809e01442ad800b00be025c31a805b00da2ad4941833f068e25b40f292c6812f002c02f855b0b0a025c55a835f06aa0d24963896d12524a0a005c02b017e25e401b8031258e002c4a6405f800e12f44b586150ab61614247805f00b62ad403680b9258e078c320800b0382011c1c794a3129a261462e821f0516020416f8959040e019c75689528173017c0369283000e12f44b5901f12f2125424e855b00b62ad430a81f301ea25b405c894d0a2a0ab409c89851dde2cb441d80e11222384c69f898a8273001c040848f0cbe18e46bb87b721fa1abc4ac866f031a2e2c05985bd0fda49343e780e912b5) (ReplayFast.packedGroup 6 0xe600384bd091e07dc01c89af131a269424c80511342151431d8d63000a4e7436180770eda1e9c38389b30276249203bc007097a269424c800b03ee197c10486af0d7219bc14582c5236a2c7c10186d927fe2642028c007097a269424c800b134e07dc288803f1b5622046aa828b0276203c4d995310c0a1e9c2178991097e263a01cc0070cbe002c2f084bd091e4c942a6806700722b144b78ae71396125c03b876d0f66035407f85b902fe043c21f8a0f1496359c02840778016001c25e8067158a125c4b7865f091e4c940fb85e12416013c3378171036e08ec07c85b90db643ac5758a4b0d1a01461468a648073019c16d800700d607dc32f800b093200e44ea89c70a22480c6d5888116d604ec41c89d9282a1e9c0e7920b0d1a26f4738828d137500e6033803900a22b1a033c007091e18ec9b840518072001c24c82db0a9a07dc32f805b0d72013c028863b02e206ac95a83b91415016e00384990cbe123c992806b03ee002c2f087b30f4e16e40db8cc9008a2b3c5688ad30d8a19f43a2405185b6001c2a6865f091e4c9400585e10d72013c30d863b036e29e42dc8b7107d644a423c4039893207dc0058511178a22046aa880f2a6200e45798a11027606ac57b87a7009d00e6003800b0a222f145b58839282a35544079531125a220424c865f091e4c940fb85e10c0a00e406792b503a204240b8801d237e013c3d987a70b7210fc52c404f85b6001c975865f097a482c03b847e8073126416d8039150e281409d81ab085a4f1c545403980161444003865f091e4c942cb85e100721db43d987a7205a16e42df8955269e2c4a01cc00709320b6c2a6865f091e4c9400585e124161ae430d828912aa04ec2dc89db028210b4605400b800e12f4247804f00162bb42ad8039067a01440158067139e163402d8a3303c61904a5181c9043e31741f08ab715020cfc54b86ed01e232ac74a8dc904023e0c00486210d9e16e427386ad01761a543e081cb013a176c2228097866a1dac02fd24102dd016e028800700162bb42ad804f006e00bc02f40518072002c576855b009e016c4e78051156e025c54b833f068e2a040f28a32812f001c25e800b15da156c5708097135202040288ab7009e016c4e7858d00720cf41288499091e0c6437680f11fea458c3b68171017228cc0f18641008e528c10f80bf1f0632c462e959104021884367800913e616e40e58a6915fe0f0c2d484e70d02143c3568b8b01661a543e085bd0fde1114677876b0e4254fa05cc00b000e12f4576855b15c2025c4d48051156e00e419e82510932013c1568353150212b499b8ac915f6145417c40978016001c576855b00a22adc02d89cf00724c4404b8a81067e2a5a028c00b15da156c02d89cf00720cf402781c91466014454b956d06822a02028c007097a002c576855b15c2016c4e7804f00720cf49f28a1300a202040e48a330b1a094424c92ad0dda03c457d8ff522ca19cc28d82b10f4605c45c585c51601016e01c833d000e12f40058aed0ab62b841288499009e016c4d480b9156e0d7c1aa834914662a0454b8641095a4cdc36986ed017e2b2457d87170a2a1db417c40b9800e12f40058aed0ab62b8402d89a9010200e419e82510932013c37980b9152e07fc07383430f9e1fac4048187019a041205cc007097a002c576855b15c2013c0a68a3322be2bfc32081e300b626a40408039067a094424c86ed02ce2bec28d80b902e62b240258e0f043e3c043b681ed149e149432894a482e7002c00384bd15da156c570805b13520534519816715f602e428d82510ce6013c8af8aff0102480c59487f1121202cc35181870ca227cc8138a4e8173013c32081e300720cf40058aed0ab60a2c14f80b882cf00e419e804f029f001c25e9337276d053600384bd00162bb42ad8ae100b626a40408039067a094424c804f0de608240fb8359048e2a040c384ad266e2b2457d8515056201b69018b3f19c5016e01c800b15da156c0368ab706be0d24519805b152d01b600384bd00162bb42ad8ae1009e4e845648039067a094424c86f312fe091c344905d019a07dc1ac834d15f62a0454b86730a261b4c376920311023554407806d17661db438c85730ada053408280e3142606ac9ff842d02da080c131847e829b00e400384bd00162bb42ad8ae104a212640b880fd02e61f3c509807b1c1901b602786d3000e002c576855b05160a9414c8a4f278229a201cc007097a002c576855b15c2094424c804f091e00e4015801500ce273c2c6806d135200c40178ac9072628cc31f8ef31cfa240478786730a36078c1c794a303920f8426c8ff51f06458c62e828b156e2a04064876d0d861b3c0b881cb13e62bfc3e08159078644542d48d2b0ea621bc4368651113a214c2e483071186209c0e9406d809e001c25e800b15da156c570803900ce273c2c6802b04a21bcc24793a1262205345648a8115f600dc339851314661a240f18641071e528c10f8ab718ba4fb414582bf13e6284c10383c302ee37243b68c3080cf001c0058aed0ab6013c01a802d00bf2b249d089a88073001c25e800b15da156c57082510932013c247803900be2adc0a789a90102059c0368a3303c61904023838f2946087c62e828b040e09844f982c1056a09940c68afb149e19cc28d806717161db43bf85bd2396)) (q (ReplayFast.packedGroup 6 0x39c0c0805b1416473c0d5866f25d601ec43a414189320b6c00588811aaa1f3409d880f2a6202e4975807b0052039c54a8aa1140e18143d3843513ca013c23e83e9072900e60058007097a123c260831900720da40a08ae304ae22f445a8aef13a226ac541887f123601ac36481451596121c9b8854700ce18642738b030b2e1e3c5ff4145892a00fc6aa892d0e0e1c0c3bc86e6828300e41b4800b000e12f4247814113aa27344e5898d137e1b240a289c726e20114033861f1776274c06f86730a2e1e3c0db81890a05051600384bd139a1b2400589cb0a22480c6aa8b6b125a20e438394150f0a074435b414180720da400585e1000e12f40a08145135e269c4d289ad13323a343398517019e1b242818cc505160a940c58995030e263a0a2c3690016001c25e848f098201ac0a2896f15ce1f645728a7d10ee1e3c0c98487158a2ffc9b885470b2e40ca0a2c00700d607dc1b4800b091e12640b981af159e06049b88547008a286430f861909ce2eec0d580f3085a037c0a2819a835f001c25e849900d6123c0bb93710a8e011430f861909ce2eec06f8145036e3ce4063807b05160b0c23292e5013e03840cdc1690ada15d42454177800e07dc104800b091e192c56685170f1e3a941528a470cd607a4875936c82e7001c24c81f70412002c24f8511007e192c6d58d5516d60a2c407892d107254c405c807702362bcc5858605054a27e40c38a54823750540e7828b041205cc578811b054a1ce20b9c00b0c0a02fc3b6878f0f0a11f44fb83f11619050600384bd03ee00e41b4800b091e197c0a089a5093206044c880f302e626842a2863b1ac600149ce86d70f6632e435782c508de0274711869682e703cc00384bd134a12644d781f70016178424f803f093a1654440813b029a26ca0a0c3690016178400384bd05b6019c2ca814112de2b9c53e8ac5092e059c3b6846b01fe4beca0a81d11495059e00384bd00ce2b1424b896f05b61534035865f03ee002c8e786b90cde187c11d86db15d61a345328e7114960a3407c8dab0bd207c20a0c00b0932059c01f81411aaa2dac5798a87101e20e4302941513f2074421f8a5482cf001c25e849900ce127416d854d0cbe07dc0058ac70302016c50591cf01e6359c34b814d8dde484a0a0c007097a1264033849d05b6153432f81f70016144401f88811aaa2ca409d880f125a54c405c92eb00f61f3c0708141239e1db43d987a70e0e076457b41418cde050444d80ab8dde466201cc00b0bc2001c25e8039015626bc4d5898d134a26b40fb84991d1a19cc28b8c3f0302239c14582a50532264436c8995132e03cc216807503d23af40bb92fa8157002c00384bd029a275413389cd1396274c0fb86730a2e1e3c61f828b054a26ec87592fb13ae0fb47d580ab136a05c40bc8172829b001c035800b097a123c260814d15c6095c45e8aef160621fc28b878f02ce05f6565848726e2151c022861f0c32139c5dd859717fe3dd4541818b126d059e00384bd15de2b8c0058495007e03546aa818b125a27d438386c30d922554541414d800e01ac00584bd091e13040fb81670eda05344b78ae70fb22b9443b817d0327001c25e896f0016125c06a954103160a2c15289ef1496061e1f692fa829b1db400381f7001612640a68187159e2c2c0c086730a2e286461f818d8356062614580c6830f05343b6800703ee002c0c38ac715e2145c752828b054a031c526846d25f5061e0a6849903ee002c0c08173017201440b888130b3a508a0b9c007097a05cc5058f39193e031a0c0c08b01c605fca104173800e12640fb80f3030214740b982c30126031c7118ad2830310b40798007093207dc035828b08ee031c5668673054a0a644738a4714c21b640f48ebd02ef0f9c76340c780d6151c02280c682cf001c25e81f700d6002c24784c102ce25bc57387d915ca21dc3c7817702fb2b1424393710a8e011430f861909ce2eec2cb80c917fe300453e86c501ba2ba44f790eb03162254525417780161e3c00384bd12de125c06a954102e205fc145904f141d059e24c81f70016059c0d5817715e22844339851702f7170404580e3239105de0b381ab036e05c40a68499001605dc58589f9143219cc28b8f3d0b82022c9474177835606dc0b88007097a07dc035800b0bc2123c0bb93710a8e011430f861909ce2eec2dc80c901be401c1f5817b101e0a2c6c8417baa3638ec04f417780162b344f585170f1e16747ba4167829a001c25e849903ee01ac1048167159e2c2c2a380451e7219cc063828b05863384101809f0db24ffa0b3c007097a12640fb800b02ce0a2c161851d163e05cc04f8f39141505ce104820327fe46b436c8a7320c22c3a0b3c007097a07dc035847f085610bc216809f1e72030c5668a6115a6143c3bb82991d49053624c81f70412002c288803f1b5622046aa8b6b0516203c49688392a6250540e78077017211dc23f876d029a2bcc578813b02361e7457b414d8412127c325800b0c0a02fc4fc8b0b07da113a05fc007091e1c1c38286c30d8a159431586290c9a3be4a0e40b982e206ac0288f3d142101de21686ab1432480450b4051836e06ac4ed40398016001c25e848f0cbe00e4571825715de27444d5932500ce2b2c24a803f1aaa203c49695310c0a28544fa81ab0b66013c583876d1819) (q (ReplayFast.packedGroup 6 0x440c27384ed13b216e40b8842f0f4e386a052c007097a272c24c813b0f9e2764070842f0dde1e9c19c833504060ba4162868d1816437202dc007009e12f401c89d5069e27041ad89bf139612640fb833d00161784247806b00b6271c9b8854700ce186430d84e713a625542cb85170f1e16e487583eb13760a949a18d03121e1b6c46a89d920ce10bc3ce917080b7001c02784bd007227541a789c106b626fc4e58499001607dc19e8209093e1444901888102762764217805b13a6192c0ba814513ad016e00585e1000e123c32f932505b61e9c605847f036e16e2027c007097a07dc01c833d0412002c1b28359069a2b9c5438a9d0932013c4d785190102016c567817d228214943f6890f2aca46fc50c8b130d5646b42ed80a504062c2c12a86730d4e1db43c4869b1622099460540a583d6002c2f08007091e197c9ce85450c761b546b1800109ce16e43d383e92291016e00384bd15ce0204005851909322bcc0fb85e1093e00fc202849d0b2a220450c91bf01e60534589404f800e12f41b28359150e07ac5738499069a2a740fb833d0412002c2f0848f00d6013c02d8acf26e2151c30c861b09ce25544fc85b927520ba4556812f065e28640d580f3085a359c0b482030aee0ce202dc007097a0d94573800b1616145c1ac8a8715e6082424f803f0c963554469805b028a02945884145800e123c389405b9aaa234c3e68007097a2b9c0058517150e0cf40b8818b01fa27e40148ed5105a13dc2cb8e76809f001c25e836515ce12640fb833d0016123c32f932505b6019c2cb8acf0a2200fc6aa87cd11a6016c2fa85ed0eda170402781ab1431016e0b880fd25d601ec01440398016001c25e84c10072016c0c48ae304ae22f44e88a990a32020443f819501ce07cc0859421102613cc24a8b690be62b2c243878f028a2c0a02dc0390016001c25e848f09820c640c48ae304ae22f445a8aef13a21464040887f1236065402d8acb090e051458182b1186e45020a2c00b032a001c25e8ae301021464577848f0cbe151431d8d63000a00049ce84e70d86165c7a789f5087e16cc5288b0705461e148ca914080b7125401f814500b635542b48023101e41aa0c4c0390016001c25e81f7031227544e585190336274c158878f1d49066e00384bd0336271c4e580810016146424c81f7091e197c2a2863b1ac60014000939d09ce1b0c0d7851d0426276441c883110761e9c6238c7d0d5e02cc383866f0cc906be00585e105160a8c65c89bb2a7216e20cdc00b000e12f44e58519093207dc0508209093e126c6d5805513a60a2c15189bb2a724bec6158df48313001c25e81f70072002c260818915ce1f6443b819b158a121c0d78ae50f1e13120d7c007097a25bc0058195091e197c2a2863b1ac60014000939d09ce1b0c2cb8f4f13de10fc2d98a4b15d20a8c3c2822a8337001c25e896f00160654295802526ea0a2c1518ae9090a292a0c4c00b0072065400381f7091e14640c48193159e2d940bec00b0bc2001c247828b05620a8c5858a550cbe05f20c9c49903ee016a0c4c00b0a32001c24c819503ee123c5b2828b05620a8c02d80bf15e2294c9ba807521de2c3205fc00b0bc2001c247865f017e2b1c526817d8a8a01d4a9c90ef22d902fe003865f0016123c9ba80bf0a8a18ec6b186b900021db427385971ee902fe0038a47090a2b4202dc0810a3206540508209093e00fc5c28055110235545b580570f9e203c41c8b6f021a073c73d40398016001c25e848f098200e402d8ae304ae22f430b8aef13a226ac54c887f105e01ac07381f3017e2c0c28b878f02fa07cc07384951b5623b407f82a5125e08448a581d6817f002c00384bd15c60b6c0338acb092a00fc0c08881142a1f3c0d5807b25d5016e01c800b000e12f40fb805b13aa272c4c689c109321b7c05f929313a502fe00384bd139612644e6800b03ee153403389c70a2208ec901866f2901016e00384bd03ee00e400585e100b602fc4d789a5133626b424c81738dbe3a349bf40bf800e12f40fb800b017e2b9c5728a930f1e064c36f9217158a1c14145892f018e350ca9880b8817f001c0fb800b093202fc54e818101ce28640d58173159e031c79c828b00f64b920b9c00b000e2c2c28b8af309320824247849f007e4bb43258d5505160a944078a550c0a19ac0f490eb25f627e431483e90dad02fe24c81f7001602fc0b3817315e2046c54a4173800e01ac24793710c32151c2738597093207dc005818102e6145c3c78f751d4a05c40c44173800e123c9b8861f008a2eec0648a9b142e039c0d5854100f63ce20b3c49900162b34547811b8ce61e3c1c240bf893207dc104800b093e144401f864b1b5622046aa8b6b0276203c49688392a6202e4a0a811b039e02fc57b8435142102fe00583bf017e1e3c54d405b800e12f40fb80390016123c02d89af134e26944cd84990dbe039c04889a10a8a18ec6b18005273a1b0c38191b5125a13e43ea4091893207dc01f823b110213e43e7405b800e12f40fb803900161304033805b12de2b9c25d8a9302ce2b143f386df01ce1db43d3849704761c1406a8aeb0cfe24b40bf80910fa9016e03380070a9a07dc005849900b62b3c54e8181007e039c50c88811ace46cc537405b800e126403382db0cbe07dc104800b028200fc5478ac70dbe) (ReplayFast.packedGroup 6 0x2ca40f6862f003e46fc44d85c1291626cc8d6899082eb078c005800713422b3453c8ac700864c9c3c7815101ba317c52389eb14c24d140ee40fd8932002c5e288811aaa2ca409d88d301fa041c3e784f909ee1f4437c85f2820f1264070801d01c6041c33987d124ca226a083cb0f029a285a07ecb291212355446980070932220409d835d001605c407e87cf00f613e427b87d10df217ac2cb80b9133226b44d984030f3a455a05cc0432449029603b802506ba0cf401c800b0bc2001c2478993146228dc511806b0ce6145c3c781eb014a4dc42a380450c32186c2738bbb12aa165c06489dd0b72062c0ee90eb2752234c4678a1f05d2242c59a8a2726861a7c1de823f028502960058007097a28dc28b8a310bc212742ca8a2b082e3a7c51d8d550b36234c02e91030b82016a03bc02506a200e403b899b009e289203bc00b0bc200e40be8595000e12f424e8499004a0d440ba8511178a22043e680770276029404580e3005101de0f681fd0c5e007c05c40258072002c00384bd004a25bc5178077134a06540c48ae50f1e14bc08341898016065400384bd12de123c31e8d97158a125c295803b26ea3554574880f1f1604340678a7c80ef002c00384bd264e03240278ae50f1e01dc54986df01ce316a03bc00b0f1e010c003806b03c612f41b88c5f277229943218619158a477424b852914960a4c7f6404f85aa010c003863d0311009601c800b009e065428c8077017e00940df802303fe18cc0858a9b10261e3c63f41bf83c6001c040800b0a32065424c848f037e059c02586432822358c26c80c90a8204340738813152a2a6c63e86f0837f002c0ca803b110235543e7880f01ce043454a89b91535009601c800b009e065428c8077017e020424c8371028200940f680230c5e042c4078809102635548df808500762b4c8d68a0a8283002c0ca800703c60dc402586431ac6088c26c828b01923c3205fc00b146228dc3c78106804b01dc00384bd009e02040058519032a126401c85e1093a16540a0802500760a2c4408d552aca04ec3e7880f11a624b4355805b01c204341b880bf15ee053450840bf8016065437880d526ea033c3b68b0d150a0fac23c4077809e02040058519032a126401c812b017e06e401d80771aaa008c69a41b985722a3a03bc00b000e123c4408d550f9e203c49680e7021a01dc54a80cf0c7a4dd453a8f8b153d02fe00585e10072013c28c8007097a02040958595093a065424c80bf03da008c317810b101e20244098d55237e021401d8ad300b6282c1b891ac8257001c32f800b032a123c2a2863b2746358c518800109ce165c7ba876d0f0a1ae451d828b0b66133c4ee40bf809e002c01c85e10b2a001c25e849d0102002c28c8195093202bc5158ac706e20b5c0c09375175602fc5058ad1040210b43d98a6108fe0a440d084cf13d502be003865f0102002c28c8499091e00ec440956502761f3c02d80e103c618f431486c309721b64315812b0b01013e01c800b000e02bc0f681fd03fe18bc00f80b9009e29745128a9513362a6c993806b0086145c3c780c921ca33140bf8a06809f00e405781ed000e07f40ff862f003e02e4005848f009e06bc03593710a8e190c30c84e7146228dc51085970a2e1e3c1618f75033705c4063404f807202bc0f68007097a07f40ff862f003e02e400585e1093a16540278a2b29d22682027c499001614445e288811aaa46fc407892d009d02e600585e102fa165405c8a5d144a266c16281e30c7a010c10e40b9800e12f40be849d0932002c0ba8511178a22048df88930b820292057c039015e02e40cd816702e7001c24c800b0bc2123c08d864326e2266c0b989ac823712640058a37023628920cdc0b9015e00e40a0819b035f002c003848f132626b40f183710c86012c28b822327460a2c26e911d2705066e00384bd0932002c247806b26e2151c321861909ce28c451b8597030219cc28b878f1eea27fc473817101e6359c36c86db018e1a5440f8a3d0bb63b8a0a0c007097a126400585e1093a165456686730f1e06044738a0b0db21b6c07985810bb62b4a05cc0af000e12f424c80390016178424f8511178a12742ca88811aaa04ec407892d009e01dc05c9327028102e600580c902120434073818b152a2a6c4f293850d92037453a407794620efc512404f801654c403b805b009e0dc40f18007097a002ca98849900d602e416a8043017a11fc62f807b0eda027c38280f30db218ac9cb8580815f00e400380af02fa28ac10b89a08313077c0a4417d800e123c03385450c764e8c4c94175945626841b8939e815f001c25e84990072002c2f0849f0a222f1424e85951102355409d880f125a54c405280af0283269c1df899a815f001c0058d55101e54c4035854d01724c140a040a580b60dc49cf804f9366013c4c8405b947a27fc027c6ef01e6484a01cc039009e095c1b289d0809f00e419e82090016001c25e81f7009e27544e5835b069e12644df89c100b6263428c8081014a274c33982b10f1e339c9a186d90db6243c4ec8c470f9613ec21780b3015e03842de85c102e2063c02b8339136e388c4da820304f63b542d991d8814b001c25e89cb0102002c28c81eb093227340fb82090bc2123c32f80a5119a22048f789c7273a151431d86d51ac6275c00087850b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e482a868d14d5013e00384bd13a201dc54c835101ce002c5778ae3264e013c0648b030212145c3c7881316d231f40ee89f501ba452c541407783c622f443f8007097a27440058aef15c6123c26080771356065428c8081014a2c0c0da8acb090e0504025864327460d7426c8a83019205147d48b06836b002c3c78007097a2b8c0408519032a2bbc24a80d523ca0d745948a830fe20544a3580b2814b001c25e8ae30102002c28c819506e2078c31e82d71756365c11181ed04022b2c0008a6b1ce21254528829101661fb459f87ce80ef0dc40f18007097a002c571806b0086013c9dc8c5f1606190c30c8a6b23ba145c3c78acb0cf6294424a8c92803f00e40058007097a007c4ea89cb04be126403b898d014a27040ff86df036a274c339878f1a06239c1558345137605444df41b5800e12f44e58077131a02040058519093218f46cb89c7240622048df84830fa1029600384bd003e272c4ea803904be01dc4c68081001614640f18499091e0dc405289d30f1e041c4e3804b0c86317c1118f0f137a02741458bb7268616f42e085bf121e26dc3558c470a1605b2083c007097a272c339800b0a3212646c2814b0b8216fc4de89b7020e2762052c039003e097c1b8800b000e12f44e589d500ee263428c84990bc218f45d58d9703da080424e8595138e26f49018681110236148d987d10b7a38da03bc007097a272c24c89cd0016013c4e986730a2e1e3c03b89c103fe1b7c47383cf067a271c32193b880ef001c25e89cb0016013c4e98517008601ac0f1837118be4ee44de86430c32271c8ee8bb3052626ea00fc0390016001c25e848f003e2b9c5798a390932078c03b89af032a146404080a5153a07fc07387d50fa61f3c40787f11102041405680c90ace015c255801300962b3a052c007097a007c5738077135e02040058519032a00e451c81e30932123c1b880a5161619cc0e681b524062b3c025864318be24047878223013a1a541458b8b0b7a17042df8a1916261aac0b681df88ea1da20dac007097a2b9c040800b0a3206546aa8b29101e1fc40da80b2839b001c25e8ae70ce60dc4040800b0a3206545798141159e03d46c2829f0b8216fc5378a191626041e10091ac814b001c25e8039003e28e41b88ae700ee26bc040800b0a3206540f1849915e6178431e82d71756365c11181ed040212742ca8acf000229bc73884050d02295450c829101e62e2c2de85bf0b021bbc5894077800e12f401c801f1472078c57384990016010c0278b0b0a2e01dc54e81ff01ce029419e93b92916190c1038acf19162f1450c888101161f3a052c007264e032402184bd15ce002c0c08541143201ec9134077800e12f400f8ae7001600e451c804f1616145c02181e3093217841b88c2118be4ee40f68a6f0c86023424e8595159e2f144408b29004b46fc08387ce803f00e40058007097a123c2608025067a0d741a8801f12de1f645178a7d152621dc0f18151149601dc4d28195014a2b9429782ab039a2b14243804b0c864e8c0a284d915d203247d441cd801614bc3c78007097a25bc24b814b07762cfc6ef8a650cde18bc3e782bd0856080403d8286814b001c25e801f004a0cf401c8a2f06a22a4c1ae8a7d02a2292c03b89a50016178431e8bab1b2e08042ca8ac514ca125c295807f014901de0f1800b000e12f4021804f2772317c572864314ca1e3c56286750526125c2948bb2803f00941a8835d0072002c00f81950a32020403b81df03ca2a6c53a878f02a2073452141e586ba0cf40f281e3000e02040058519032a12641ae833d091e012c32193a312023c3c10f822309ba13640f6828b0c521494059890f0fda46fcab286ab066a0c24542878f26850796040800b0a32065405085e10aae07945668a790f1e054452381cd855607320f2c0070102002c28c81950932123c01d8b85110235545948057237e234c3f8890901660a2c0f284ed0be6165c27a84e70c9a199c34f8b0d0b362bc20f2c00b0f1e1e145428b0f27122c320efc0810016146451b8a230f1e07040e6c0b3038b1fd49a141c18a62001a03bc007003e02040058519093200941a880390bc201dc512863d1b2e16540528a8e837f166c5ab4077800e007c040800b0a32065424c802506ba0cf42f0848f00ee078c31e82d71756365c11182010b2a000473880a514f22b1c5308a471f160a4456880b30f0a166c5aa40a583c6001c247865f0c7a18a436184bd1b2e127419e8bab03da002c0ca803b110235543e788d3125a038405285f324ca1bf2052c76d0df23e8482a4077800e197c00f8081001614640ca802506ba00e42f0848f1462288c0f580770a8a18ec9ce8d63028a1b0c0008a3b09ce1e142cd85b90bea10fc46988cf143e2d8c67780ad016608fc11e873c80ef001c25e8081001614640ca80a109321784247849d0b2a28ac02a803b170a22046aa8057237e203c009805b01923c9a00fc02506a20d7419e80390016001c03b801f13362a6c53a8a25152a4c9c28b818901ba2a3c4f28bc51656077200fc077004a0d7419e80a5003e06260f1800b0bc2001c247804b0c86088c9b88d630516269c4cc89ad0a1e1364746934301ba243c129898e803f029403b8025001617842ca801f01fb145c2888acc803f001c25e849d03c612641ae833d001605d45e280fd1102) (ReplayFast.packedGroup 6 0x202468586372366084c10886d90dc2298415281cf15a610c452387a30bb61d948758ebd0e55057e0058ac70c0a04244f580cf00e229e2066c499040a2f1444080cd146e28940af867303fe01ec045808d0fa227fc51086d90dc206ac161843104fe28f43d185db0eca05ae23e816b20520ea409740cd8016001c5e28b6b10723554469880f1102126437984c103ee0334339819b0fa2052c2ae88a5210a2a544178923096a039c1a6828b054a0424a0a8a4d03ae032c07e89f08297002c06a833d069a0d645038a75035601c44f2859d031613b43b6877d0f122a8454f843520a503560058dab0c0a0a2c15280d5049a03f45219553148103f60c3800681ab001c038859113bd03360058af11536039c1a681090c0a033c4fb8071150901460058007097a1bb41ba8051274212b470093bf134a264c4d689990eda189c24c81f70ce6145c1ac8c3f03020a9414c8991132a265c21680f300ea024675e8ec680a30dd4376800b000e12f402889a7134a264c4d689a1093207dc33985171d3e22046aa819b101e234c4c8842d01e64ffc19a820301220d644cc807105d2263c097859d031617d42f6877d0f1216f44d989b102de098c60540918016269c3028dab131e0a2c03881a1012211da028c00b000e12f40528051141e25bc5178ae5158a038c0bf8e9f1aaa203c95a810514fa033403889ee80a3002c07e8007097a1264052849d001601445668a2b141619cc0fb817a80a31264052800b00a22f1451b89ff110202be339819a814b0dd437693ff04060b0c04980d480a3002c2888bc51aaa234c407888100a212641ba86ed06b20294339819b029602bc50893ff27aa03520cdc5c10116224a057c00b0a22001c5e28d55101e234c0288359014a19cc0fb8b29121222041ba86ed091e052c057819b00f6035450286d31c12410438b419b89320dd4376800b237e1f3c44986ab01c216f419c8203029a281450e86d3289105360d58e9882970dd4376800b05160b0c9a482030eda1df47fa86ab028315cc19c40af801602bc03d84f701aa281403889db0b3a062c2f640d586ea1bb40d5842d01e6059423b833507460bb4038812e815f12641ba86ed001646fc3e78893004a1aac07085bd0e220cd423f81ab143a28143b28c0b05d21caa052c6ed0016001c25e8af1150a01c44fb859d031603342f681050b7a17042df80e1142e2c3c35581ab098e05b2028c00b0a22001c24c806b06ea2f146aa8b6b101e20e4a98805115e228c450881f71b5650548ff81ab085a03cc14582a5039e299c23b8a4d1e2a3af4a704051801614445e28d55101e54c424c83750dda181402880a5015e27fc4ee842d01e64ffc038833504060bb40968f14815f001c0058511178a355440795310c0a01445b5883911a62ca4440849900d6123c0fb8dab282a47fc14582a5039e02bc06a807b09ee0074061810909ba033c2b186291c1217ac3678789151103563398909000e12641ba800b091e46fc01286ab08fe1db438694870d3d02be0058511178a35544078b2911020dd430c926d085611fc3b68711004a13dc00e902d0ac60422012c499004a002a052c3750dda28dc50b89f703ee36ac21680f300e20a2c23b833501230f64176404f8016001c25e865f266e41744d389a51332264c24c8359019e07dc0c089910072266c07381090a82203c278808d1aaa265c90182c5134200ee2a28e2a80731ee4003905d0c724cdc32f86ed06ea10b407993ab1c022ea438e83350c4e0154101856d05da0b148c08e2b01be136200fc00b000e12f400f8abd1566271455a8ab9093200e44cf8195012200ec55d957f009e2abc06a80a506a22a32027c007097a078c5598081001614640ca8ab5091e012c32193a309b203240278cc516c60cf47f580b2814b001c25e8ab3157219cc0058519032a126455a814b01aa361452f833d0b8216fc10081a2807702440058007097a007c5598039133e146455c8499138a2af455a85e10c7a365c2ca8aaf00763554407892d014a2a341a883be814b001c25e8ab30102002c0ca85191572126431e8d97155e00ec59487f101660a2c44091bf1582078c247865f0c521b0c24e82090dde029419e821b03da55943e78a0901c2484a052c00b0a32126425c8633015d02460058007097a007c5598039133e14644e28195157a2ae455a848f281228a40fb819316ca4dd4557828b298e0a8c55f941d157629142a2863b00ea4bec27387470d7100e600384bd003e27140058abd15722acc247803903c64c9c03b8aaf0a222f146aa804f1576197c1174077800e123c269404f800e12f4559800b0a2e2ad4469892d03ba27a406e8a7706ba2f6a022c007273e0dac0a44039800e12f400f8ab9156612644e2800b157a2ad4a048a2903ee06045048045155e00e454686df01ce0242022c007097a2ae40fb8abd00d6002c55a8ab3091e019c9b88045157655fc30f80130a2e3a94064828b0336331201cc0f3000e12f455c81f7157a2acc24c89c50016178424e8595155e00fc440813b029a2b0200fc00b000e12f42608039003e2b8c12b88bd15de274451a87e100ee2a640738351009e26ac0ca85190102042c407880910262d8c5b48c7d016602b40528b0303ba0aac03240a583c6001c25e8ae30016123c32f863d0c52365c3618acb259e125458487cf0f4e)) (q (ReplayFast.packedGroup 6 0x19040f1808103462bbc5818b070b361e242fa88d316c602cc043828b1ca229aa0d1c007092a01fc040804f00aa25fc00585e1093e155c295915f091e13040d1908515e22bd425586730f1235545c28ef911a6015c3268ccb09d9068e003849500fe0204005852b009e0e2c32081e303460244155829f170a0a2c02b821b040228fc335926c8347125403f800b0a56013c02a814f142e06b42e0862f1b09053e00384bd01020154376838b001610b49ff82010d2a29b4340814f171616f42df84b1161d053e0038a6d03c60a2c1488c3314a6000433591dc80ff013c1c5897f0c82078c4c6807f029e2684025817b9dea30ca0a7c007097a25fc00589a700fe266c07389ab03fe457c4d8859b134a1264288814f135a3a7c3c4902d110213dc3e7414f800e12f44bf899b01ce002c4d3915f136226941c5864103c6197c99b87b905ae191c3588999040e1a3413c8343019e26cc23f85bf0ee605c4847407f8016001c25e897f134e457c4d8859b1356269424c838b03c61bb402a89ad00fe145c4d0804b1c1e317c3d189971366029604680fa80ff001c25e915f12fe26c40058055135a1e244d289ab0ce6269c2cd84990a223a7c4408d5505f240b40cd88d3051616fc2fa89b30d5605c491a40558716053a027c00b000e12f4027805500fe02940bd82671396097c4e089c713a6126428c808103ee06d433982b1137e3bbc1a08181907230fc62384fb0bce02ca0bdc00b000e12f40ca817b15c628d454c8b030a320204073834d05621fca0bdc00b032a05ec0398a2b144a126404081b5034505ee0058195000e12f40fb817b15262b941a6852f038d05ee0058195093202040c081b502f6002c0408519093207dc0ca82b91536071e1588b64836b001c1c084ac83032a3c1a681b8814b01fc027800b000e12f405282671396097c4e980c585620242052c04f001614ac03f8055030207ac1c08c43019202945778a3515322c0c1a680c4814b002c0ca852b000e12f45e28d55101e04140738b3f144a0294549407f80aa013c050800b000e12f432f93370c721ee40e3807f04ce272c12f89c1137e271c24c851903ee0d042c48545234638ac357857b0afa0b44162866f0d2e38044dd89bd013a11bc9358e231062066c4db407f8c72001c99b84bd00fe2b8c5778a3515322a0c565808101ce0d340f980cf0b1215142a08491234501fe00581950c72001c99b865f097a06d44b78a2f15262b1453e81f701ce16242a292b5234638ac4078491058a1f5403f8a64836b002c0ca8007266e126404081b5000e12f4040800b093206543dc86390cbe02840fb81cd0b1215148d18e2b0d5e15ec2be82c50d2e380404e833d08de388c13441cd885206e20e3c639000e4cdc32f800b097a14ac0c082671396097c4e089bf092e02040fb9203068222046d591bf05160a5c4ec8de3137906060058007097a06540c08ae3146a2a64040849501ce0d340f994208303002c0ca852b000e12f40c0896f145e29f49018b212569060624b800b032a02040c081b5944a068e511818786860ae20c0c00b000e123c0c9817b869a0d6453a4055809e02840058007097a1bb41ba803900aa274c13389cb04be19cc28d82b10932020404889c71c021db43d186a727662762048c0810932146c3398e9f0776361459485e71e81015602780a100720dd40058007097a065402a8b0315c62bbc51a851b056202048a087f119762ca495a8069150612b456540558016013c0ca80a10072001c25e809100aa28bc5728ac503ee14bc158811116ca0d6453e405586ea1bb400584990a32020402a8a31145618fc2c48e01193a1e8c0b5ca3b147a057e2cd80fba45a440a02ac0070102002c28c8499032a0c6437984c103ee015433982b122822e2c3f687ef0fe21fdc2df87cf0fa22cdc48886e504261a9c490891b06b203ec3c485e310fa237c45086cd0297121c3e2405589320dd4376800b15e22b340888e01150a1e8c95a8b0f237e202201cc3750dda1ee401c8e0100a90246005804f032a0dd437680a1000e12f4260849f0a56015401c8bc51aaa2ca440787f1012225bc3ec8a2f15ca4ad441282b114fa375c03881d701ab10ec4f74091801614ac5e28b290fe23554469880f1102125c0ca8081237e02b40598057014a28c451b8a3d0382033404382ab085e27fc5108a1f01e607a404840a58516002c003848f03260ac4151835914a61644542403986ea1bb400585e1000e197c99b87b900724eac7fa86270ae64ac410182c5085638ac23c847f09b2051c0e3404f8016001c25e804f15c62bbc4e88a3513564e8482e8acb1606125428880691aaa203c46980cd142a029454c81f3029503362e080e302fe014608285630bd9013e0058007097a013c4e5825f131a12640fb93a120ba271c4e98511240619cc4408b6b11b6066c11c89b7035602944e082050dc227643d184350bb6472c3b286950586024c0b5827e809f002c00384bd009e0144066896f145e2a4c4d28ae503ee0d349d08ac5092e14a406a9202819b013c028800b093203344d38993135a266c0fb86730a2e039c1a6815f134218fc2c48b73187e32dc14582a50316265407e898e82bf002c28b803f01ab2c8406a40cd8016057c28880cc82bf001c9d0806b0932002c5478acd145607fc073834d0ce60604505815f101e) (q (ReplayFast.packedGroup 6 0x13c4cf8081032a1f543e7880f07dd013e0058007097a007c0018ab30a22009451489c5003a2a340738ab9093201ac02193270192011455d86731d3e22046aa819b2366203c5048a5f29d60412022c007266e0522012c01f0006001c25e801d151a2acc55c8499138a002c1a68025155e4e844cf8081032a0ae2012c01f0006001c25e801d151a27141a680e7157207fc559849900162ad424785112406064c97688ed110235544cf828b10721f3c407806b009e505403d86050216042455d81cf13d205c406782a5018629dc52284dd1bcd007600384bd003e000c4e2800b156a2acc24786ed003a078c3208379004a2abc9d0804b2746383c9df899f0446143c3b686cf0102065414581bf157d009600f801d06f219040f18007097a000c55c89c51566002c012899f008a2aec048828b053e086c1008a5e808b001c25e8ab3133e0204005851106f219043768ab909322ad432f933726722afc2cd80fb15821e7c6e485730ada0114028c2c11bc5011600384bd133e002c55985111572126455a8a5f013a07f42028a09088a0cd402f8764804b002c00384bd003e000c5598511003a0de432086ed15721264022939b15760a2c3398bb30eda1e2438b86cf157d007600384bd003e000c5598ab9093227140058ab514520074557863f274204444cf8a770a3202040ca92b5101e20245b191bf22822b0414594c7052e2aec6ec8a5e803b001c25e801f000628a44e2800b156a2ae4559851124063554594880f0fe200744cf8081032a450495a94c714ee4cdc55d401d800e12f400f8003138a002c55a8ab30a222ae49018d5511a6203c083802509ee00740284025803e001c00184bd145227140058ab51566144455c92031aaa203c08392b514ee0dbc02788d3019a28240798b291102127c24e81f70dda12648df802500fe2b042b6819f088a46b419a820305d2024c7d74107800e12f400f80031452013c55d800b1566271455a85111572480c6aa88d3101e033450480f316d620e45948881093e12740fb8171020e0cf41b791ff14ee297c0678441012604240b6801d0ada0092083c007097a007c001800b138a062c4f481711452013c5598ab50a222ae49018d5511a6203c0668a0901e61bb42f0807f00f6023452f844102ca05b419a812d0ada176c1768ff50f8207ac486407f800e12f400f80031452013c0058ab3138a2ad42888ab924063554469880f019a28240798b291102127c24e81f7093246fc0128ac10ada11149eb91ac809f001c25e801f0006002c55989c5156a144455c92031aaa234c40780cd141207dc24c865f266e18e42a68a7706b24ad46d58171051634ec35c86b301261e7c34b40038016001c25e804f03c619048af838b00fe041c0bd804b0006271c13389cd1396275c29584990102166c07d89d90dd21e8c7fa87170ada18840a789d3048a02420a7c38b05ae4f0c323400383c605ec0258007097a000c5658ac5029e2b1a0bdc38b0c8205ea0a7c499001606540018081030e14641c5915f03c6068c0d681cd03ca17d4896859b029e2b4437487a31c1d07960058195000614640f1838b010212640c381a3035a190446988cd16c646fc059814f05161ba43d1821b1c1e07b45c48a8e839b002c3b6877d0f12053c56886e91c1d06b61c5915f0016001c0388151095a27ac5238ad10b3a0aac02c9316830f190400393371b2e29e45658a8f0686126415c4003801606548af8007097a14ac001896f15c62ba42cd818715ca10f474f41878016001c25e896f22be2ba42cd8a930716078c99b87b90c8e29f482a820706861a3412c8aeb0ee617d2001c00b0a5606548af8495030e000c5778a9916062c1c073859b0f1213b446988d11aaa32eca0d84a28007061c00384950102002c2958195071619040f181a30ce63a7c5c280911b0a220402b828b055616f42e085bf1866086c00181ed040e310c3e7814f01ce1e8c5218a0716f219ac138824e83472a6c0ff80e705721f541a1880f150a04140648c42830f001c24a8081001606541c581e3266e1ee416b864720aa07b4103866f0d1a09e423f818715322a0c07383432841061e00384950102002c29584c1030e421457b93e70955061e24a8081001614ac0ca8405029e16fc44d91c70fa6039c4f281a1140d053e55081871515041e03f804f0716457c4bf81e30016001c25e848f0dda01540a782671396274c4eb8789020e271c0d6804b1c1e05c40c1891f1ef230cc62f89b70aea11a49bb4107820e099a0a7c04f00aa1bb403f838b22be002c00384bd098206540d1814f12de1f645728ac515d221dc2978111277e166c3c48487039a29f20a7c00b032a0154376838b22be001c2608519029e22f45778acb16062c1c43f8111277e166c3c484871506073636180cf1af9053e0058195029e06b624c81c70102002c28c8673035a2e2a0e3c0550dda0e2c4bf800b000e12f42de85c10b7e1aac0e382bd013a1a542588ad3143a383c079847502d9071e02a838b0c82078c00384bd1866086c025820115a61a5425841ad871619040f1828b053e30cc10d804b040229820a7c4990016146402a86ed0716078c566814f0096383c50b8c330eda0a2c5bf41a3801601fc0ca804f00aa457c00384bd0a56068c4b78ae315ca2ba474f859b0879068e03f800b0a56013c02a838b22be) (ReplayFast.packedGroup 6 0x2f2084c007097a020424a81f7001614ac90188810f9e038459487f1237e3b7c24e865f0142123c0f580db021205c40d38b850166026c02b828b05460a5c009926d022e02f43378124821307ac06d897d06fe001c25e9203110207dc24a800b1dce458c000856d020e19bc27a868102120b142408ed5023e026c092c5910505047e218847702d20f54097410980162974538834f0f0a219a083c56d0ae2002c00384bd03361f4436f8aa1140e1e9c73084350ed21a3404e405f803a020424a81f7001614ac90188810f9e038459487f11aaa24b446991bf00be036408381710366069c0598297021213d43158dfd238e158422e89e282131254005852b1b0a066c2de8a1d14061a3480b410786e6458c2b8833704060b1487040d98eda1ecc3d381d927e62a2a02fc007097a0074040849503ee002c295920311021f3c0708d5511a63b7c24e848f03d6036c4be805f02e206cc5c280570026045c05e84f51bfa471c066c59b13f502f624a8d8524ca1f4202fc1eb01b625f41b9801d010212540fb800b0a56480c44087cf01c2355446991bf01ee3b9c08f80010ae2017c2e081831bfa471c2cb859b1ecd017e18c80e1092a002c35580eb0672200c10187dd058a11fc23b876d0f4e0fa49ee818f13f900760058007097a0074027805f15ca25bc5718a2f134a2b1498881bd274229f40638ae7003e1b24145878f1a1e2a4a02fc01d009e002c003805f16062bbc51a89ab1596145c98893a10a8e2a0c12b8ca11ace00943c7927514d5017e00e804f0016001c02f8af1134e2b1c51886730a2e4c440de80bd03ee29fc0638af306b60a2c3c78c3e80bf126400e804f0016017c2c6838d27ca02f44d689a1132219cc28b863f00923de42e0819b16e632748b288cd136205c488040bd871a4f940038499003a013c00593a1008232845158acd1416305c28781f70ce6170404580e12391017e24c801d009e002c2f0805f132626b44d08e8d135e07dc339807f80fe266c226838480ff01242c5800b0a2e0dcc0788f131d0a069c4cc8991004a066c492405f803a013c00f81bd000e4c4425e849900be19cc03f858b27a6151c063833d08e21194650848b1ace0a2c2bd85750d2a1da40578a39153a2c4c0fb86e119c102be00585170f1e4e0c11386c9151501fe5678a2b14f20d6c0bb401f837a001c1b9801f27a6192a02fc1bd003a013c0038b0b146e070c566835b03ee4f4c06383730516343402f404f800e3b7476f89a0803b002c00384bd003a25bc5718a2f134a125c0fb8041262206f476e8a7d15ca3a7c4408d5516d624b441c802515ce305c07080f10f9e2a4c03d8eef0516320a012c35b17b500760058511092a00741c693e5004a28d44d58a150082022c0348c171102038407887cf03e62a62012c01d071a1bcc0038495001614442608025210a3a8432b8af10b82022c25286731b05009600e838d27ca12540058511004a480c4408d5511a6013c4d680af1321013e1c693e50b1a002c0208125182e035c2bf8ff50f5e1e8c03f8673033628744ed804f143501fe00589f7161a2c3c027c59d220500961c693e50b1a002c00386391c4e417448e86e9132226c44d9808b02bd007600384950016144400e825715de28d44d593111dba12a45418b031aaa0d6c364892d2709007600384950016144400e802515e6269c54a86df24063b740ff8b6b15e219cc46d4025803a002c28885e1004a480c6aa892d00be013c74689af13361134433404f800e002c24a851124062204339819b1aaa24b4469806b008206f4066807f009e0b0c05e8093140e28644ff834f183d013e0058007092a144490188810ce601040de80cd237e4c445b58839009e1e3c51c8a8714de2a7414c8eee819b001c24a800b0a2201ec0468c8305160b0c5d9878f14dd01fe0de8041000e01ac00584950a22480c4408673033646fc44985e705f20a2c05e804f0126281c50c89ff069e219a027c1bd0082001c03584bd092a002c28882f9051602f433992031652242434f864d16d620e46aa892d093e192c027809f086a01fc19e80c316320a94a0a81cf24d9030e06c8a3880ff06f400393110082123c5e0847f001a1e749b6405f961628dc0e18a9b06b63e32027c495001614445898a3d161e29cc3c7829905f10096005801d000e1254288865f1dba26bc4c9899b089a07dc90192ed0dbe219c6aa8b6b0516236c3b68785125a19bc27a89b10e06120486a86c91331007624f8007003a269c0de8edd0c96007a00ec00b0a2200749018d5511a600940b881bd036626bc4d68155131d009600580070a2200749018b291212220424f864b01e20dcc24a85e122c615c400f89af132626b40fb8e8d0ce63cec17c813b1632066c326828b054a26cc4cb8991132a388c60c807503d209ba00fc37301e2458c2b88007091e01ac02093111782003419b8203058610ac84f8477066a1374176862907b61b5a00ec00b01e20dcc00384950a223b744d7899303ee480c4408d550276234c4d9842f0f4e1bbc19c8203058a1a3423f901702e206cc2de898f0b3a17b2001c00b000e12f4247801f00062acc4e28ab90932007454681ff01ce009451481e30c82013c55793a100964e8c4cf84d90102065406487d520b5013e00384bd003e000c4e2801d151a039c55c81ff156612640058ab50a22)))) (q (q (ReplayFast.packedGroup 6 0x3fd40838c9d142e05c43b68b0f161a17048df807b8b364fa203cc1f701e200f402f801d001601e45638af10b16012433982b10f1e3a1426a835b14fd01e60058007093207dc00e85190102030c18c803d01ee130403c867305621e3c26a934319ce34444878907120a1bdc62387cb09f6066c05980eb031e179440187fb10f2034c0a5407981e20dcc01e805f003a2b34587858b0092374c21786ef1d0a0324004800d066a0cdc54282e305da080c364835b1d7a294c1518304807b017c00e8007097a00f45718a2f15ca125c0fb8079067a01ec549834f06822b9cab68a7c80f7001c25e8ae3001625bc74f8d5511a6127c24e852b00f603b40b881b315ce419c2ce89ee807b017c00e800b000e1254040803d010628d451b8a250ce63a7c04881ff1b0a220414582ab053e16f42e085bf0f9e287c51089ff01c201d40f48ebd01fa04940d3812f02d1020e01e8495003a017c0418a99160607cc03c833d069e0d0412b956d1505020e01e801d0102002c295805f01b203142c6838d27ca020c083c6e90f463fd206cc00703ee020424a80a10016178424f85570a56123c379849b0c96480c5788a9b11022dac1a786df0f9e20e411d849316de078436181cf0cce18a201ec007097a127c24e805f003a002c24780ed0c9600f451a8a3701220a2c0e082ab143e01d433581e921de4db201ec007097a127c24e80ed003a020424a80a100be002c2f08557091e036412b8b03056247943c78d551652234c3f8890923aa015c01e40d9800e12f424f849d01da017c00e80d9018903b607883730016178400384bd0b1a1bb49f285811fea1e8c2ef40c58016031458540d983ee03c400e8081092a002c295805f0936030c9018af1161e22046aa86ef1832234c10180d902e206cc0d389f7142e17048e340d981e21bbc1b9842f066a306400591630ada036450b85c10306066c2f9866f22310366730827b04c61dac8678477074a1caa02fc01d01ee002c00386991dbe017c1e9811d145612640fb8519010203b45478107065616341c68e2727ca1b643748a0b01b22b4a083c0071dbe2a3c07b8699023a0204005851907a607dc24c8ac7069e1b7c0618ad30f4e0424083837f14f21b240fa91b50e06073c0e8866f0d0224b45238a610faa01d416890ef1d7a0494074872b1416176c3b34109958e002c0b881b3034e27ac50580298b3a170407480290bd9041e0038edf097a002c34c83d301ee047424c81f70a3202040618ad30f4e0d3c0508107141617040c180e90fa61f5c410828b1d9e058a083c7a727b503b600384bd1dbe28ac34c83d303ee03dc08e84990cbe002c956837301e20cac0618ad30f4e10bc3778c19066a080c162868d08f2436c3b18977074a1cac86a82ec818716fc33e86db2549017e00e800b000e12f4295805f0de616341c686391c4e4ab448e93e50db21ba4061896f15c62ba45078aeb0b36170c3b9902c81870074005852b092a02040618a3102d628d2061c49501862bbc32b8a9515ee07dc06cc0e907f9030e24a800b01062a645838a15161207cc2cd80e9220600a65b480288107125400581f7240622048df811f0f9d017e00e800b0a561a6400384bd0982017c57184bb145e2b9c24b88fd03ee480c6aa8b2916d6234c3f88839010601ec549834f0dbe4944433868711b5020e0058007097a25bc2958171036627bc2ce843b0bea292c3c2807505a243bc574407b81e20dcc07b8007097a458c2b8856d010601ec03e8e0d141d020e18c800b0a56001c25e8ae324062ca43f8888103ee130425d8803092e1f3c075818301062e140598a6500ae0a2c151842b14960cd423b81e91d7a382a02fc699003a002c003849500be185c5778a3504ae20bc8f78d5516d624b441c80d901862a641a781f31dda084414582a303ae29448a5807521de1e1458340d9892a002c57791ef16521fc444088b911fe22f43f080810a5605c40d380b327ba285414b87790d0a066a061c0f106e60c6451a849500162bbc00e91ef16521fc444088bd0fc22014040852b01ee458c2b880c3058a10ac651847f03da1db43e793dd030603aa061ca35003a002c5358203052e03b405981831429017e003801d01021254005852b01ee130402f855d210a28c4579880703ee47bc4408d5516d61f3c469883909420a2c1518a4d00ea54e487789f1091a2bd202fc01d01021254005852b00be28e490188811aaa2dac8df892d147a030c3d380d9144a07fc36f87cf11b603a434089ff1442069c21a93d881b31e9c00e800b01e210bc377833904060b14346847f0ed205c40d985bd238e277202fc00b000e12f400e8081092a14ac05081f7240622048df87cf01c2017c58987a701b2081454e80e91432069c71185db086a02740b482c50d1a0a0423e8767074e1cac9ef812e81b3002c24a801d010214ac9018881237e017c58987a703ee1f3c070831906e610bc377833904060954162868d08fe1a6c0b881b30b7a471c4fc405f800e12f400e8081092a07dc005852b240622043e780e116d620e46aa892d237e028402f820502120364083866f0d0218ac08b82c521b6137c0928287013604b40d3833d08fd04b64ab84930d9207648778a40824b10c4219811f954203a450e411794ba296c1a786c90925041e0058007097a1254040852b237e3b7c24e80a1020e) (ReplayFast.packedGroup 6 0x78c02381c9259a0e2462e802912de2b8c5728ae713de1e3c2ce8079134a14bc0c7906711a635549018ac50b16190c7d1801114960a2c02c8dba80f3002c00384bd003a07240148ae7259a2b943c78ae300d64c440de82d500ee00f484f8a7d158a2a4c287834510cd00a6003848f003a011c0f18c5d259a072400580790106045c0148acb15de2c0c12b89f5092a1e3c2ce818f275e4792014c01d00f2045c00380830102002c28c848f008e078c62e92cd039212640148b0b13f22b3c339818f1b0a2e1404885c10b7e015c02c828b14322c4c52a8e610cd6076a014c0070932007403c81170016020c28c848f008e078c62e802901b219cc5638a8f13d607fc36f859d031e1f4408fc8cd20cd045e1c4804703c6162c3218ef50021036600580290f1e19cc00384990106146403c801d0712011c0f18e9f1b0a2ecc44085c10b7e0a2c1558223044218640f687d10dbe2a845038a431cc201d40ed4029800e126404180810016146403c848f003a011c0f18c5d07124b345788a9b13ee07fc36f80291dce2a141a280d3159a190c83240d3831e471c27a823a810701e400e8389259a072402381e30016001c04d82230c86020c5658aef13562a6458182570a22125425493110f1e3554541892d2295020e03c801d008e0e2404d8221040e078c1118643259a072400580070932020c4d78b0b159e322c33985171d3e2864043c19b1101020e00e809b00f20e2496680470106021c046409b800e123c02381e318ba4b340e482d5057a017a046c04703c6001c11182210c8607b44d08a8f262229e41a28166810f002c3c785170ce6001c24c8e9f17662204145819b044207b410387d10dbe266c6458a06810701e400e92cd008e001c0e189ad15e22a6c364834500d606f403b86df18a62b34381850f16ee480a03cc007091e007402381e318ba4b340e4800b18be00f402f851900f22bbc581825713ea29ac3c7859d031e17d45a9808680f3001c25e801d03924b34247804703c6317462f803d00be02040058519013a0e2424c8079161627e4339807d031e2e2c2e085bf143239845894079800e12f424c801d03924b34247804703c6317462f803d00be02040058519013a03c41c480790ce61e3c03e9343121e241462384fb237e066c05985bd0d5605c40c7816d13b501f60f1800705160aac14f8223147e186403a91dc80f3001c24c801d03924b34247804703c6317462f803d00be02040058519071227dc536818f0d0201e4566858b1e0e190c0d38011142e0a2c2e08b8a80f3001c25e801d008e078c62f92cd14da07f40e4848f18ba00f402f800b13ee063c57884990102146404e91c7018617045878e61142d017e00384bd013a002c4d589a7135e26b44c78997093219cc28b878f0b3a02340fe80c3136639844c885c1033652ea01ec04703c6317c0788007091e31741c484bd037a30440dd80b8803b03dc0058007097a123c00e803d00f22b8c08e8a2f158a07dc29782b10b16017c549808315ce0e349f281070c7e283c57584b300fa03a433886e1092221d2041c78f069e3a9202fc03d000e12f403c8ac50092162c5718a2f01ee047400e82b1001614bc0fb896f00be02841b980f11ba6458c74280c901ae05c40d38a7d13de026c507859d00fa02cc3f787f1166a2cdc5e5820f0426009417a81d115ce04f45258107256204a43498203084a2a9203cc05f003a002c28c808100f2020c51a8a37144a126433981ff018a28e41c693e513fe170407491c8818b28d451281ff093228dc005878f0dbe046c68183450382288a041c0790016007428c803d01062bbc1e98acb15320ac42c580c504ae0e349f28107142a045c58440c583e61e3c1a78eed187e20e441d84f511aa31f460e85ea810701e400e80810016146402f849903ee020c06986730562031419e81810991031601e80830212017c005801d0a32001c040807903ee034c1588673091e03149f28107023e012431f8f7912021c7406c9162823f002c28c8ad314162a3c08bc5bf0645031601e80830212017c005801d0a32020403c81f701a60ac43398499159e2a7402480c517d2458c54380e1297d04262c6858b159d034e24c800b16162a6c2c6838d27ca041c50b8b0f0b8203a433e91c8810707dc24c807900be0074005808315e22a54158878f0dbe340a041c1f7093201e400e80810016146401e808305621e3c12d93431a220cf41a7890f14ea2a3c3e580db01c2374a041c00b000e07dc24c8079003a020428c803d00be123c5668a9b0b1601241a786df00522fa454286c903ea46d438181cf09ea24bc62e88d513ee16740c785ec8053002c0b881b3034e27dc0148a1680f30074040800b0a3200f402f837301e201e45188a35146e28ac24c86730b16374c8b180d702e2069c4ee89ff0b3a17040cd8b8b119a0a2c15585f10f12496203cc0f106e60074040800b0a3200f403c8aef07a62b2c158858b1ba6458c06b8171034e27d40598a150b3a1fdc2e08b690be2419c3b68ff704ad01e600e80810016146401e805f00f2034c0418af081a701e424c80f106e60074040800b0a3219cc15880d30b1a1bb48b28ff501b305c43b68d2e81a703c41b9801d0102002c28c803d159e162c8b180c582e2069c5c585c11431020e24c80f106e6002c5858acd0b1a18fc37693e522ca)) (q (ReplayFast.packedGroup 6 0x272c51789a5104a23c40cb835f03ee019c992854d158a165c24b80f901120a2c1508839125e25045258659282a4bec0eb83b122de2b9c31c921b28861ae47a98ae8803b001c32f80030016123c00e8029032e020c043835f03ee016c05e93370c72034c28780d92742358c4cc800500024ad484584e7102626c42cb8b690f1a13b206cc0d30a1e18e400393370016020c001835f032e197c24789a114f24c9495a8597101e204c6858b6901b213b2069c639000e4cdc005808300060d7c0cb865f091e034c4d08a79264a153495a8597101e204c6858b69215e03663b6878d0d722b441458f812115034e00393370016000c0cb865f091e16249d085451d1e26640028001256a422c27388131362165c5b49134817b26bc0338ace810f05f45154083934e019c563405b8f26065c5f78813021a2d445e94029931a019c4e3401d800e197c001800b091e00740148a3104be264c51c8197264a153499b86390b2e288c1aa80cf12664e3c3b6878d0aca1ae451d82d3211616cc50f81cf13ba0f1c6b0402983ee002c28884990006480c6aa8b6b11a620e40418213051600a44d3805b15e5020e005800706be507c4ea40298016144400392031aaa234c4078003051600a499b805b131a26640cb92b480b718e40058511000e197c001848f264a15342cb86b90eda1e7c857902d0b7e2762014c00305420a2c005800713aa26bc52a819706be181403581e9256a0bda00ec007097a127c24e800b0a22126400184490bc21bcca0487930b2a219c90188811aaa24b46d4862b0db6066c00e805b14490076003800b000614449018d55125a36a431987930e0e2dac41c84c1021e0844150801d0aba421493c882f271e0bfc0eb401d8006002c003916f02b608a44df898d13762d2c4eb40038016178400384bd091e000c00e8ab3156a2ae424c8029157a1634041899f0a3202040438a2903c6011c320838f294631741f0821f051627a453b81ed0b3a063c05987ed0fde1fdc8df87cf19de244456080e10dd246ec63c8f831b8a2aec0e586c30d9e1db433986a50bb62afc32883d1148a1cdc15a8721040e1a546d34087800e12f4001801d1566020c4cf8081001614640148abd0b1a2ae42478087157619cc1588091155e55c4024863f016624043f887f7166e244426490450d4d021e00384bd0006007455c81f71566020c4cf8081001614640148abd0b1a126476f849d155e480c44091bf0f9e2b0407086e90f3e16046e385db1f3a2a32041c003000e12f400e8029157a16345598ab90932002c9d08aaf0a22020c51480c1071e2aec9f686731d3e021c50440838016001c25e8003003a00a455e93a1155e2acc288849d0b1a2ae424c81f7240622045b5883900ba2aec339896503361f4450480ef27da16041bd85db151a1b84560405d800e01ac2c6800b0bc2123c25e865f264a153499e93e10b720cf4937908a8053001c25e8003003a2ae455a8ab30016123c014899f0a32020402e81e3008e31744f4859d031e020c55d906711a623445b18d55179602cc05692030516015c55780130b16190c18a81130021020e00384bd00060074014899f0016123c02e804703c631744f4818f1566020428c8ab51572126476f8aaf24062e146aa805700b224b40098a4512ba044c08a831480bb001c25e8003003a2acc014899f0102002c28c86f315721264514805d157655fc339849b05622abc35395711a59017600384bd0006007455c8a2903ee2acc014899f0016146455a84991dbe2abc9018d5516d624b441c805d151a1b7c1a792ed0e06255c06986c9148a01d4190405d800e12f4001801d156a002c55c8a29156600a44cf85191dbe2abc9018d5511a6197c24c808103ee030c560848f00ba020c14582a3052e291452f807503d237d43468c5d01b627a4907859d031e1e646fe85bd202d020e00384bd000600740058ab9156600a44cf851924062ca43f88081091e375c05981cf031e31744f4405d800e12f4001801d157228a40fb8ab3093200a44cf8081156a002c28c8edf155e480c44087cf01c23554496849d00ba0cf41b6811914ee02f4364862b0e0501760038003003a12f40058ab915661264014899f0102146451481f701862b043778ab51dbe2abc90188810f9e03846aa88d300ba2afc3c2859b205a17d42de85c102e2063c50489e9088a46b40b682e523b101760028007097a000c00e8ab903ee2acc24c8029133e020455a800b0a323b7c557920311021f3c0708b6b10722ca43f88d55125a197c0618ac100ba02cc18d818f14ee141c4f4405d80020014377800705160a8c14b8a4514be2c9c1278443045a3b1a014c007097a000c00e8ab500161bcc5598ab909321784247806b00824c4453b86c9005228a40f180c100ee317455d957f155e27a433985171d3e16744408d5500ba066c49685bd0b7e282437e914b158203bc0d2804d0db22a3403cc695088a52a40b44029800e12f4001801d156a4c4453b86c900161bcc5598ab9093207dc1ad8029157655fc339851727064e144738299124a1b7c36d8a5f03362a345608a0901e211040d28e9a8053001c001801d097a4c4453b835b157207dc55a86c9008201ac0058ab30932197c76f854d155e14449018dab11023554145813b125a2cbc56087070d1a1db435a401d8016001c25e848f003a) (q (ReplayFast.packedGroup 6 0x1cc005851900060664072823700b5039600380730102002c28c84991462123c14582b3054e0a6c51b8a1f1442197c31c81e91bc6422c0b540b780160074002802100e6146400181990f2602dc5158ef3146e035615980bf838a509a05bc005003a0084518800b00061e4c0398519033202dc901833d06ae355451188d303d613b4192859b13ba141c51d40218016000c0cc80f7000e12f424782ad03ee02fc0878ae70042047456287950a5e012431f8f0f07c229f41a98cdf1ed627bc41c80d7188e4bc4672819d141d008600384bd000603dc05f810f15ce163426087d9104a0ab400581990a56480c6eb802101ca2ca419e8353141e1fc453e81d7234e0352087c00301ee02fc156800b0332001c247849900b61fc43fb8b6316522cdc488886f23de043c8eb832b159a012473e863f07c213745428353253e073c3148c5d0d9e27dc586878d2229043e00180f7017e001c005849903320ab402d87f1165247bc59b848f0d32197c76f832b217229e41a9828e817f0ab40058199000e12f41b08793051e20e4623805b12de028c261811c80b714646a9401d800a000c0058007003a01cc51889930932016c51c858d274228ac288805d146e1e543399203110235540cd88d3064a4d9a02ec58d000e01ac00585e10271016e0028007003a264c020807303aa28c4001800b091e0d5c3c986c90e0e24b44978d5511aa0c944ee8c5d0c3e4dc451585112405007600280030016001c25e81f7003a26949888a7d06a6016c57393a1158a125c02e8ae50a5206a202ec58d0006001c25e931114fa0d4c035800b0bc2123c32f93250a9a017431c933d1a164f842dc89ef10de0dec367921b229e0f0c0c88a93051635ec575405b8006001c25e89a5262229f41a9804109821f643ed896f03ee03dc005848f22de24b44978d0b1aaa206c7b5821304222b9408e828b0542073c32f9325092e129c02d8a4b00c631742cb856702e24bec48c89ee803b001c0fb80050006002c2608499003a043c28880bf210a269c57984a516522dac484883923ae0174578410f800e07dc001800b021202f43ca86730a2e0abc61f833d06a603fc08789a1095a2662087c00700824e84ac740ff800e26bc9888a86817b0264003832b135a4e8456640998212002c2f08007097a123c32f8edf017a268431c806b013102fe00384bd03ee000c005849f0a22480c24e88831aaa2ca45b58b3511a6242441c91d7017e084c1a981c301f24c4402e8a8681f3001c4d79337133102fe001800b000e123c1458295054202fc4d68b0b14da294c03580410b1a19ac0f4824f25f6317411683b113ee2aac2ce8325032254f42f68781025216f45878a170dd203660778580817f000c15082950516002c00380bf01b2017431c89971bb244c44d940d9800e197c005848f135e29bc992841f0b2e28642e085ec817f002c00381710322016c4c78997132a26bc97d83f90c7226c46ec859b220626ca00ec1f7000a000c00583610f2600744d380bf01062bc43398517285102fe003806b09824214001800b0f260d8424c81f7000a1124247851124c2090c7988dab0cce2bc414593252612165c0b884ec803b000c005879306c207dc07b801d012a20ec7b5821300da05c405381c3135a45bc0d8892f265227da053c00b0f26001c247865f1dbe2684988932514f2165c84b916e812b002c003891118fa475c8b781c31dbe26849888a7880db001c14582af00da26b40638acc80db001c76f89a100b701ac984401d8f260d8424c81f70a2202a490180ff05ba219c0c288811aaa5054150892d22de3cb40eb8561104a40b440084f701d61f3a002c0030016001c25e84c1003a066402d896f0fb2272c517887706be025415681f7090e2b140368ae7000a2b942978b64800b001c2c484bd12de123c32f93370a8a3a3c53e80050002033c95a939d2002139a036c35f0f2608aa02dc00b000600740cc84990102016c036825f1456029c51c8589017e03641aa82331445036651882b9021a28940678111144502fe31f80070102002c28c849900060664407880916c646fca1380b3147a28dc145854502b9029e02d806d1456097c00e80810016146400181990892502409580be80db016c00e8081001614640018199055a02cc3f88b3700da029a069c78d078a118a053c08100060ab40058519033202cc3f88b3703ee084c003833d06be0d4c0f389d480db07dc001801d055a1124a04821280b7001c00e80810016146424c80030332016c0368a3104be28dc0538a39266e18e45118355019e03d4086828b0536202451091bf1bb228f2053c00b000600740cc84492812029a036c2ad03ee01b200ec0030016001c25e801d0f2a034c4b789cb145e26940cb835f03ee0abc07c822b158a4e8457340d3803a000c224800b000e145c02d80d31462097c4c98a2b274228e4a04815a81a7007402d800b0a2e19cc00187950892001c0fb82af187e50241af898d011327549d089c680b7002c28b8673000e1264001879524062ecc6aa828b055e0aa44698a3104be287c857832525f6166c4ee83f914750076001800b000e12f400e89d315ca28dc4d68af1032e0d7c0fb805b16164e84566851101f201a414582a11aaa294c407866b03d2181495a89f71bce2a1200ec0030016001c25e848f0982197c00e896f0fb2) (ReplayFast.packedGroup 6 0x1c24781e30cbe18a43678e090102002c28c84991512166c07d8dd11516014452d40f5800a18f4003848f03c6197c31480b30d9e382403180210102002c28c849900060664a0989bf13ae166c1e280fb1ba22f3c4ec89bd0516378a059c0f500c6275401080810016146424c8003033200140f18b85178a015c6aa8b2911a61fc4857832500b6158c14582a701660d5417b40f580c6001431e800b0042146424c800303320eb4051920306ae35544df88d3028a13b42cd89d680c7001431e8007091e078c32f862900420204005800303321e343c080631c121b3c4eb8a89162a0d5407a828b0536376453840638016000c3c0878d0f261db4002863d000e197c0108081033227545888b13028a2a1c1aa80f5008b0a2c14d86b10d1a29ba010c00503c6000c0058007097a123c010804718ba01144b789a513de030403b859d03222b9456287950a5208d2022c021000e123c00281e3008e317410480030892002c2f084bd0982011407c81151342263c2c58ef30c864e8cab9859d135a24047878cc30a1e137426c87950aea18a406480db0d86266408789af071e528c6e28c790d9e087c14587c1039626c4031833f133608042228695013a04963b58335075e05ba031c3c308c634ac438886d0ca2206c4298143060e018c08cc74b03a504560038499091e078c0238c5d0016030403b9311159a27ac53c87950ce6145c2ce8191021e0424567838f27da282c089c5c103364fa2087c3570d923fca022c007093200840028003001613042888045210a269c03580c115e21e543398d19094a0a744408a6703364d72022c00b0a22001c24c8021091e00140f1804718ba000c022810f135e263ca51859d051602944d6879505f1029602394a3000e126400591bb26720b044d989b1014a265a087c0050182002c28880070932123c0f1804718ba000c2548d5511a6043c3ca82f9064a0a2ca5189f8821f002c58589f70c82019c19240458016144400384990042123c00281e3008e3174001879309523554469892d064a45bc4c7931113c5008600280030016001c25e802112de272c4d28197264e01dc0648ac5092e009c5738641008a2b943ca85292406355440788d3021a42bc1aa859b14fa05145744027832e1e4c1d64021800a078c001800b000e123c01080f9004e043c4c689af1342065c2c4863f00964e8c6cb89010a1e137426c89ad172218a4064879513321b3c1aa89b1021a166c1ce410f800a01dc4e38acf0c820114566800b0a2e19cc0018795000a01dc0039327021e0cf41aa939b14f20a2c06e86a7076e27aa087c00b0a2e000c3ca8197000a001c99380c900ee010c24c81e3021a203c409890b16d22c6c2f98a6109ee31b40dc40f9934e01dc5634027804200140018027017f002c003898d13420d8ca068643016f365c4d64027801600140018007264e01dc06489c7032e0d8c5f78813021900860038499000a000c00584c10a220084013908524f2269c57993270c8201140648af1271e1e543398d19067a0a2c9cd40b3832e4e3c2af893280cf078c0058007091e1db43c6941d0c5231bc58586cf1619009e010800b0a2200140018007091e480c5948909004e019c4c689af06aa03e44cc89ad1eb61e5433980a98c9a1a7a033c33d000e002c2889203165224246aa88d311021264002800300d6010c03387950ce60be458d832503360a2c9cd864114de27e484d8a1880cf0cf49cf8007264e002c2478b0b13a60d545428f5b01ba50744fb878d0649009e0018005001614440109203165224240138d5511a6203c4408067131a0434067856301f224cc3ca89ac80cf001c24c80050006002c0358043264e032408689d5008a274c3ca867316360c940cd89bd136a426c4db40278016001c0b88197030a26344ea89b700d6010c022884113a626f43ca8b1a8043002c28880050006001c9018d55101e234c496802124f2269c0cb836322ba4c9a010c00300161e4c2888005064a45bc142801d800e26344da93ad137d0016001800b000e12f4247800515c62bbc51a801d1356066428c8081055a02cc5b1886f0042099c01383d315961e54024806704ae39f431f84dd07c22a0c1a9926308c62c1c1e086cf26aa2942033c361186d009e0028007097a002c0018ae3146a00744d58199055a146404080b30fe22ca4034402183320ab428c808101661fc459b8cbb06be353c0118212803b001445e887f000e28d457780030016123c260806b003a099c020931115060d4c01083d31596121c2c593a10a8e4dc412b8e9d0c3e1b244b1915913ea03246014021800e12f40028a3500060074133931115060d4c0208aef15c6002c2478511092a008412b805d00d22c0c6aa8b6b0f2a0abc4698839168e0c940e78c5d13e900862548b7722dd007600384bd000a28d45778ae30006002c1af801d15964e8403382571606145c0ad401d800e12f40028aef001628d4001835f032e2b8c2888259003a2c0c3ca93a5004d00760028007097a002c001819715de28d41af8ae30a2202a412b8259092a123c32f93250a9a4cdc31c8597150642bc06792b50eda203c40586b91aaa2e4c16984a326762942002c0030016001400e8199004201cc28c80b714563bcc51b82b30f2a02fa072c46308c20f0c1d983ff13ba467c51340b7800a007401080b71472))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc461859d01222b9406782b30a5e0144320838f2946087c0968235158a240478784b3277e3c4c6e285750d861b3c0e587c115d205643a985cb0be2233c5b48cef10e604ba028c00b000e12f40488ae50a5e25bc24781e3008e31744f7859d03322b9c028810f158a29f4321935f274502460058007097a25bc24781e3008e31744f7859d01ee1a6408e8051294646ec1608aeb14ca1e046e84051800e12f44b7800b102e028c5734045800a002c001802103321464022805115e2033c06a4051800e13040229085004202040058519093200140138047000606640f1848f0cbe3b7c31e8629158e1b0c0288af3294646ec145809115ed01460cc8f2f12562d0a022c0070042020400585190932009c247800503c6011c62e80f70006066405084490bc20114068812900a2042407a8641071e528c1f0821f051607b402d87ed0fde1fdc5b187cf166a33bc4888b6910de03846588c790192072c0ac80eb0d52193431486cf019904be1e5873708be1c841ff876a825b099434a40cd80160c9406685f481d7002c0cc8007098227dc54280630b3a1b2c1e18ff1222a1cf402c833f0cb203ac40088f081eb009c02280510212000c00281e301a204a400384bd0042020400585190932123c0238c5d03320284567832b13f2190c9d18f0f09660acc33994270b3a13642ba939117161fbc06d88710b822cd45438a19078654f422f8463024e0ffc19e816f0022087c131809c80a3000c00281e3008a0344094800b004214640138007091e011c62e80f50c864e8c26e84d90c52036c361805113ee278c1598357270503d6001800503c6011406881290016008428c8027000e123c0238c5d033227ac566832516a6509a068c045000e0084040800b0a321264013848f000a078c0238c5d0006066432f8edf0c7a02cc31489eb0d86014456794a323760a2c569809180b646fc3f6405183320c9446988d116c62f2c02d892b0e0d01160138007091e00140f1804718ba002c0018021033202842f0849f008a155c0678051012227dc58583252946234c1458b6300b5014600580070102146424c819903c6123c0288b852406186402b8d5509ce234c2cb84ec819f078c224800b0f2a1e34abf864100c5011600580210a32009c003848f000a078c0238c5d000606642f0865f0c7a18a402280cf071e528c367821f05160b042dc9315040e015c5a28dc6819f001c0058003000a078c0108027008e18f40228051091e197c3148c5d033227e42ce91c71ba216fc5378b1305821a3411186b107061e6436b40518a3206640519203067a3554594822311a61fc414592d8808b001431e8007091e078c32f8629004e000c005878d0f02011436791bb1629011600580030f021e343c9876d000a18f4003865f004e123c0f1804718ba00840cc89f916222c4c2ce8145150e03441e1804500b61fbc59a814300ae016452a82cd25f6093c35883e50d1a08c2022c00700161e4c3c08b130eda197c02240278016000c0108199000a078c00384bd091e1304028896f0fb2272c43b8027158a121c02586432746365c26c850f09ba04a406486290d8603d46be8ae70b363bea013c007097a01444b7800b1396130425d88c3000600840cc80050a56125c0138ae7019e2b941598795027d033e00384bd12de002c99c933715d229f43c6859b06aa096485740518016000c0108199000a078c003851900a2033c56386431b2e2bc409480d482570d5493140cf80a2001c25e80210102002c28c84990006066400281e30892178424780cf025204ac0968641025e0cf409c89d3138e0acc33994270096240425693bf17161fbc10f8e0f137e1b0c36785bd0b8233bc3e0833f13ae26dc4e0859b078a4f8a09cc0050c82000c0f181290016008428c8199000e123c1aa834902720acca1387f712222da435490af0c9a166c3148e090d9e2a2209ccacd0b12055a097c00500420144067812b025a19040058519000606640f18007091e04bc4e989c70566509c02593a3120216245b184dd172221bc31489bf24c61b3c4eb412f800a190400181e302520084040800b0a3212640cc94250572016ca138a9b05162b341bc956a825b000c00281e30252002c28c8199000e123c56789d51616012c32193a3284e13643fb942516d20d541928a8701ba27e2095c003000a078c02880cf0252002c0108519033204ac1b180d513a504ae001800503c6014406781290016008428c81992802274c61b94268253112400587950f1a55fc566863f00c5033e028800b004214640018199000a078c003848f0cbe18f46cb8629138e1b0c05980f5159e4ce499b8ad114f2166c1aa80cf11b242ba07ac3631eea1c1c2b18f0a8167001c31e8d9700161e4c3c69417159d014600380210102002c28c849900060664002848f0982014484292790956220459491bf0fe22bdc02d942705160a9c14d8af1149a299c32f863d24a6378c3618af306c63cba028c0210006002c028809185660242028c0510042020400585190932000c0cc800503c6274c0138b0b0c82018c3c6859b01f6504c6e88b0f067a0d541a48a6d0dd22a6c0ab844304020502031c007091e507449d8b0c80a3001c01080810016146424c800503c6000c247865f0c7a18a403180b30d9e03d4094835513ae166c07d8dd113b201444de41298c7a) (ReplayFast.packedGroup 6 0xc949b385c1030a17ca037ca350052000c00d8019002a002c46988cd0c6e22740cd86d90b7a03644ff404f8006001c01b804f00de095a027c00b000e000c01b80bd0a2e042404c802b0ce6013c9d08547157a03fcabf8e9d06a60abc4b189f903224f42027c6730016145c00384bd000600dc00d8019002a1274557879523ae0abc48789051a0613ec0cd86d90b7a03645054045808600a4001802b00161784003848f008a28c40ea8a2928061b241ab8707125e249c46a8b93064a277406b8c5d29ae073c30f8a1f26e20f0451583070a22159c97a4045800e4c4403580030016123c01b804515de2a0c55c83d315961e54157854722de24b4497890b11aa4752022c007000600dc988802b001601140278ab5158e2bc453f82af23ae162c2a3890b1d3a21bc4b189f100ff0f0c5a7404f800e002c9888045280a021c001802b009e162c2a38e9d12c601fc036408786b60d8453b407f8ce6002c28b807f0d4e4e0c48786c911aa29dc19289e280ff001c035848f0a8e4dc430c84e70b2e000c015861f17760324005828b055e031c53b817118cd01b600594051576070c4fb932b22dd013e001803700162abc5668a79055e0d4c28b86c9270501160038003006e0064015800b091e3b7c0418aaf14f2029c1a9809502e2064441d806d13d608340e78c5c808700a4001801b0056002c0218045132626ac4d389ad006e145c33989a10b16013c4d7838d0c7e4f947bc8b73193a264478989b10b82066c0b8807a809f01140018993006e26844d58043135a19cc4d3802900360064005878f00fd01160018007008a013c51a8257006e01be9d08aca809f011402180290006006c00c80150056002c0278a371472145c339858d071a305c9f2810701e227fc51e8a250b821b84952404f837a001c25e80030036006400a800b006e02f428b8673009e16fc3be91bf1136241445f86a70dc20a2c063849d159e03b4547404f821206f400384bd009e4e842a393d3018e2c4c650848b0586176c2bd806e809f04245698acf071a041a022c029037a001c988806b0086000c005848f008a2bbc51a8b03150600dc3c78025159624b44978547018e242c46a828b23a9011601480430de6007c001801b0032002c02281d5146e2894339878f0dbe0d144734045837a001c001801b0032002c01b8045158e2bc454a80c70a2e19cc3c786df28e101160de8007262212f4022804f0b16151c9e980c709160cf414582c30af615d4057806f8d2a3b8a027c003006e006453c835b02cd01160038003006e06f400d8019159a070c54d80c70d920d6c36f82c3236a1a0453640438052000c003804f1dba00dc4c94029800600a4017802d04bd00a60488087000610840058029008601bc04480452812028c514940d04bd028e005878f0a2e000c0158007091e00cc4e289c7055e475c9b89383121e187c36488d51776027e4df832501ba26d2044c00700061084044803314564e8451c40898112001a048c003146a00cc4e84087800649e40198a3080df000c4c980331319011600580430ce61e3c28b80070006108400d848f00d601bc02280331456151c9b8861909ce165c83388d3119a242c0cd9343031a27fa022c00b00de010c33985170006006c02281b7035626d44db859d0336047a037c00b000e12f4001801b002a010c28b8019018610840b88045006604040bf818b023628ac51e89ff13ba1aac37780f30a8e176c6b38695219e4762022c00b000e12f4001801b002a010c28b801901861e3c21089c713b2031c79c828b0586340c1018695013e1b6436f85db13823b8c9ff4043800628dc01989d28053000c21080290066021a010c361183d00160f7926a8007002c00384bd091e000c00281e300422b8c5778043008e31744fa859d0322011403780911606033c15990948123002c00384bd091e078c0238c5d13ea0644577859d15c61a641e98dfd064a16fc3c98b092376095a037c007097a008457180450102002c28c80030086123c00281e3008e31744fa81910c2e20bc10488d311a22d8c429805b284e02b414582a71606015c52881d30c7a004c92992fb12ba032406d86c307620cf41838a82808b000c0058021000e12f4021848f000a078c0238c5d13ea2bbc57189ab018201dc58180cf1596145c24a91c50649010e00384bd00422bbc57180050006002c4e88197008a2c0c0678517008626aca1387f7284a2da41b18355215e095c541859b0c8205145834043800e12f40108ae3001601145818517000600140678aef13a2065c0f1848f00ee2b2c24a83ad04ae19040378043057e29ac33d8091215e166c58386671275024600384bd15c6002c28b819715de123c469825912160d543528a830c9a3d6a021c0050042000c00384bd15de27440058197008a2c0c067807715962b8c24a83ad04ae1904021851703c64e6c10e833d06f207b454c80e7196d01be3208007264e01ac0f1828b0552260452880df00a319ac037814726c1011600384bd00422bbc00589d1117a1f8457180050006130431e8d971596144424a80271356011412b933909522c1c6aa878d0b36108a022c0810a22065c3c9836304b25094192805b281602b2013c63d000e123c0f1865f0a45008600281e30006112400585e1000e12f424784c1004202840cc8027008e3174022896f0976)) (q (ReplayFast.packedGroup 6 0x4c3c7802b001a078c01889c70c86123c9d184d90a2e0054099859d031e037c276815111a626ec010cb632305003e00580130a2e00340f180070006006c00b80150056123c00e800f0c864e8c03b84dd09b226ac4c68629019200844d785891eb61b3c5b989991362166c07d89b3004a267c0cb835522ed00961c581068043000c006801d001e01dc4c689ab093e004c34c820900321bcc05f899f004226641ae81af02e50086379800d00ee26ac009869905e20df40c4401da4f200d407c400f801a001c01293270192004c34c8003002e002c010800f138e2b2c5578673032e033c00e8acf008a27ac06e802914f2291c1aa83c105522d62022c641000e4c9c005851703c6123c099832501be234c7ad8981121619346c4401d86c65032007c02500420034003932700d6002c00985170d32000c00d8019002a00ac01a8267138a19cc067800f13aa00744da802913760aa4353890f120a13ec422819b0b7a26dc0cf8841137a07ec12e8ba113820ffc4e180f3222d00a6003932700d6078c028401d8016145c003848f02660c9406f88d31eb6242c054400f80261a640068007097a00940108003006a271406782670ce601ac24e800b0a2e006c00c802b0bc21bcc1e785950db21b7c4e0800f064a0074364916f06ae4e0c49293b1053a066c0b889bd108226da007c01304ce19cc00585170006006c00a88d3119a22740cd800e804b00940014021800e12f424e800b0026145c34c800d03c6000c00c802b0bc24c9c4bf8595004200a44e38acb008a27ac81380dd148e29e41ae86c902ce4e0c62f829314c10116006897f0042004c00384bd093a002c2f0859500522b2c33989c7264e145c34c80030036006409981dd01be234c178863702ea1b7c54740298016004c3c7800700d6145c00681e30006006c00c8015005600d41338673079e1b6436f89c106e2317c9dc89bd0c3247744dd82931bbe066c449800f936e16f400740218006275401a8ace802700340f18209000e12f400180150056002c2f0848f0982008462e801300520284018832b071e528c14580450392190473e891f07c2014c7bc8ef32ae22aec480806309b215d45428c7915e227dc09680cf1b8a1cbc2cd86cb0192072c3e0804f067e2a6c1008445013a025a027c3c31a564454437886d16c6214c6ed830700b2196427e81d2808b00840098003000e00a4018832b07a6002c28c800d03c6123c0158c5d003600545638acd13d64b342ce818f23762abc56980b30b7e4faa014c013004200340018017002a00ac00580bd0a2200a458589ad0b1a0724320838f29462aec03393ed057e285c53680438b82103c6dc40298016008400980bd0a2200340f18007091e000c0158c5d018226ac4d3898f135e16740524013801a078c003848f000600ac0108c5d00161bcc0098ef30c864e8c03b8af113ee137426c89ad0b3a063c31480db0d862a14014957f157613b41ab91228053001c0108ef3001a01dc4d6800b03c6123c001802b18ba27dc0c786432746143c787849f07a6162c00d801507123e8c08b8ba70446294c62f81a7051601645368a1701621a0404287f6802700340f18007091e000c015802118ba0054005801300622b1c56689eb0cbe4b3431e8629155e1b0c3c9832511a623445b18bcb0e0e0cf44ae8223148e0a2c02c8dda802700340f18007091e000c015802118ba002c01489a7135a263c4d0865f259a18f42ce85110c52267c361879303220c947f988d3119e0cf41ab8d55166a25744cc894b132a036c2b383c70026015c0a14029801a078c003848f000600ac0108c5d0036006400580c116062b3457881c313ee1444364806d0712026c01e81bd29162a6c05c82070dbe0d1413b8c8b0e0646d423f8a17125e13d43b681792a5900860068003000e0084018802d13a6271c31e8d968043003400380210c8601dc05b4021801a000c0108027004b263401a89a08043000c4e980351599003600384bd001a000c0398033139600bc4d2931100d600dc08e896f0056002c24784c10fb22b1453e88772742151c9b8848715ce187c30c86c9004a2eec7a384e6801b001c24780290006008401780311456011451c863f096615d401583e114463c3c480800b1de628dc0218a290f2a0accab88a350ce6162c51885190036006400a8d030d4e243c48389051216206c67791bf033621bc51e89ff01ca0cf419f81211fea4efc67b86e5001a1e5c36189dd123628ec2ce83c311c61cdca9e845f07321c9a022c00b000600840178029006228ac7798a37008628a43ca82b32ae228d4339858b1462146400d9343121e242448288d51796066c60f832513fe0cf467b89dc8087000c010802f146a00a40188a2b1de628dc339858b1462002c28c801b0056010c51c838d0c7e4f947bc9163056e32744ff8171147617040cd807a8087000c010802f146a00a40188a2b1de628dc339858b1462002c28c801b00561e3c062837301e204848b180d702e2069c4ee89ff0b3a044a010c029000e000c00c802b0016123c0218045133e264c4d589a7006e26847799573135a145c3398795055e475c487890911aa2cdc5e58021135e18fc1f0899906a630c410683c3039e31744c74045808600a40058007097a01140278a31146a28e4514858d2742017424e8a2b146e1444339879500de) (q (ReplayFast.packedGroup 6 0xf8438d8ff50aea31e410f828b025a29dc36787c103962afc1e880190d52194452282b5013a014c1034019800e12f40098699025a123c001802b001a005c0188aaf0c862404005818f009e145c0f18015121e241c6238cef230654fc5228721056a1dac2228206802300840278003000e005c018800d03c6123c015800f18ba002c00985170982004445e89f5159621fc2ce818f0c864e8c24384dd09b218a406491748023002c010804f0006001c00b8031001a078c247802b001e317400985170022234c49690f113d227ac0cc916f019a190c0a289e28023004c339804f0006005c018800f0016145c006801b0032242c31b93430dbe0a2c1598a8d155e0ddc2c58643002100860018007002e00c400681e3091e00ac0078c5d0016004c28b801b002a0724010825713f22b3c339818f1f46045c52a8f072306069c3f6819b143100860018007002e00c400681e3091e00ac0078c5d0016004c28b8015008627d4565818f21e23e8c469802114a1010e007800d0712000c00384bd002e00c40f1848f0056317400580130a2e1a6400d8019002a030c02188d321e227ac4fe858b0c86045c66189010446087c783842f0aea04b40ef4043802619cc005878f001e00341c48003002e00c428b81e300360064015890b0c6e4d0c36f828b00fa088c62f8643151d005e00681e3000e123c001802b001e3174009800b008a005c45189a713e22ad49888a7f0786010c579858d071e528c9f682bf1422023c5334043800e011400b8ab5001a078c24780030056003c62e89f1134e4c4453f83c3001606440098aef0ce6013c28b801b00320d5c61888e705160a7436f8a6706ce2a5200bc045009e003c00580130a2e00340018017002a00ac02680591356095c55c858d071e528c9f682bf142a010c5354059809a0114027800d03c6001c24780030056003c62e8013001601644c789af133e528c145805e80c7080404e805280bf19cc28b8d07064901660098673009e00340f18007091e000c015800f18ba002c28b8017002a016402f832513f216341c794a327da0afc4ed804313c1017e003806b001e002c0098517001a000c00d802b11a62334485819b0d4e2c6c14594a31432439c5374059801a004c339804f001e002c28b8003003600ac55e858d071e528c9f6828b14121a9c0cd8904809f003c0098699001a002c3ca877d0f1255fc5608abf0b1a0fd2026c045001a078c003848f000600ac0078c5d0026002c3c7804d135627d455c9311064a2a0c4688bcb22dd013600580130f1e011400681e3000e123c001802b001e317428b804d131e267c2ce83250322234c087890b13324d0c06d82a91bea2652026c0130ce6002c3c7800f0a2e0034001801b003201dc02683cf022a2aba026c007001e4c44009867300161e3c00681e3091e000c0158c5d0a2e1b7c02689e913c6279436483570a060a2c14e836713c1013636f86d9009a013c546404d80161674003800f262201ac00986730f1e145c006800300360c940c888d3119a043c485819b163628140268a5a809f003c078800b0b3a001c03584bd0006006c00a80130a2e006406186730de600340f1848f0056317434c85e11582016483388d3119a22740cd85bd141206940274059801e03c4003806b001a078c24780030056317400986990016178425e817102f23a54504856d009f013403c4045801e004c00680070006006c00c800b0392011457789a715e619cc988803d0f1e2a542868384808b003c006809b000600ac1c482210392078c003848f18ba002c00985170036011412b89af13f219cc035803d037a167410380b9108209dc50c847f0b8205e40cd876d27d10116001802b001a078c007838901360884003848f18ba002c00985170f1e01144d589f500d64c9c988803d037a03245418a99040e21043648345142a300c0bc8c64808b002c009878f001a000c01581e3001e0e2404d82230c860724003848f18ba145c34c801b003219cc022805f1342317c1e786df13350116009867300161e3c001802b001a078c007838901360884003848f18ba145c34c801b003200f4103808d19160f3c36f89e5140e17040bc819b119a17ca007c00b0026145c34c800d03c6082400384bd0006006c00a802b0bc2123c260800f014200c401689cd04ce271c33986432746240478784dd09b218a406486c3008a275448f8f5b0d9e15d44df80df13ae04cc2cd8789009e2714028833d067e383c111821f13821f040968201013a014c4db85c10336015e4668d1a80a711140924051878a066415987891a56118c328886f10da2d8c4299431060e0464032404f8026002c0038003001e00b40068031138e190c24781e327461374314804513aa1b3c4eb8789005613647ad80df04ce19cc28b801b002a30cc0bd90270516071c4dd88930ca24ed2022c00d000e000c0078031005a271c321848f03c64e8c26e86290d8600ac26c801304ce19cc4e6800b0a2e1e3c02289c505661a9c9c1890f06ae235404f4045800e12f4001800f005a002c00d801504ce004c28b8019018627643c786f3001a00c44e38643091e078c9d184dd0c521b0c01584d909be25dc7878901014201144da80dd204e1b5c4dd83f10f3a0aac3a68d0327061ca436f833d02620bb44e0822308ce0cd2022c0070006003c01689cd0016) (ReplayFast.packedGroup 6 0x12f4001894d001e4c444b6804112d6002c00689850a2e1af430a86c10ab64b1c009858d182e4e841c680e101e203bc4bc81072506256c24a898b03e60d0419385c1011619dc9514013800e12f400192c70026003c4a681bd262225b4020896b001600344c285170d7a1aec30a86c10ab6261c00f835b25061bfc0f9892d124a242c42b8b19064e25a407482c326d6256a009c00f000600344c286150ab6002c3b6878f0efa1e244c392bf24961634678400f800e12f4001896b001600344c28517129a18542ad8635001e261c9d08979006a004c55a8795032e005496393270192005c4ac80dd005225b44a9835507820aa46b640178c82001c00186350d7e1aec30a855b0016123c09980df1eb6051432689890b460c3c3994015832e1e5401a84950a2e3e5415794188027002c00384bd000618d44a6855b001e261c9d08979006a25ac24a800d130a145c30a897f258e00fc5948b6b121220e40098b1912d20b0c00a895900e203f44b6895306b2074410a40158026001c25e8003129a156c0078987274225e4006898512fe4b1c005863512d6125401f8d5511a600d428b8615031617d42f985a309ea26245d990eb054a254a009c007097a000c4a6855b001e261c9d08979001a26144bf92c7001618d44b58495007e3554469880f11022e6c01a85170c2a1db43be8789257e262c92589890cce3d8c875895912a6062c15280b5020e15cc2b6801312b6170404580e302c217b409a8104802710d4867814d0d29003e00380030c6a00344c2894d0d7a1aec2ad800b0f1e004c963803306ca003c37e8ab5125e065c1578d430216008c90b4013800e12f4001800b001a26143c7896b0a2e1af435d855b003a03e4008c4951a7212a2007c78f097a25ac28b86bd0d7618542ad803306ca1bf4496892f1a1635546a191ff2a6225a44ad82c30356031c0348978801b001c25e8003129a25ac35d855b0016020c2888495001a2ad400780c100ba4b1c4c380371aae3cb2007c007097a000c2ad800d156a002c4b585110cbe123c99285970d7e1aec31a8027006a065c963835f001e261c31c8e0912da00441e2878d227e42ba008c0070006123c704896d0d761854360855b2496262431485b3039e25640658d5e801f1e4c7968bf7215d003600384bd000625ac24a800b0a221af435d855b1dba417431a8027130e00d4963836526d1000e00384bd001e00444d2800b000600c4016811d0a5e1a6400681e3091e00ac4e58c5d12de178426084bb0fb22b144f788c310ee162c32193a319862404787859d031e121c26e84d90aea18a406480db0d8629f40098ae703920e3ca518ff518f21b3c559821f051604b43b681cb0f820f0c0ac875300c6172c54980211a35004e3c78d7c8023003403b8007097a003c4b781e3000600ac005848f15c62b1401a89cb18ba030498889ef15ca29f42ce852900222acc0678191021e17d457388d32946242c14582bf0d4e19d45324011801e001c0068077097a2b145718003006a272c0608ae5001614a49888a7d03c6123c0158c5d13de25bc035801b03920e2401e81bd15ce522c549820710821e3c1a28a0f02f24ec2007c00d03c6000c015800b0bc2001c25e848f00261a6428b800f18ba005c050803100222bbc56389f10ce6162c32193a319862404787818f09ba13642ba862901b629fc00a804f156a0acc1e1801915e60e3ca518ff518f21b3c10f812d03962bd43e085a300c613b454a802196d20cfc9a6401986ae4d4a00ac007091e000c015800d002e00c40088ac70c863c3c007858b0026078c00d800b0392045c5d38af318be069c3c78a67279e2842008c003000e12f400b8031014200340f1848f0056003c62e800b0026145c34c85e10042013c0088109002a063c00c825715722b2c320838f29460f8448f82b312023c3c10f93bf1c02048c0968a830aea1b3c0e583c3160e1f040318a99040e0cfc7568c2f0ca2294200ac00f0006001c25e8017006200440848021014200340f1848f0056317400986990412005400585e1098227a44fc89eb0c820e3ca5183e1123e4e8c4808f0f043e4efc7008123025a278c2ba84d90d861b3c0e580c913f61f042cd805100c60cfc4f24019801e000c00384bd002e00c400881090042013c050800d03c6123c0158c5d0016004c28b8699002a17842ce818f00320acc02186432746330c4808f0f09ba13642ba862901921b0c022838f29463fd463c86cf043e04b40e587c100c6081c1308ead04c605bc09380611032207459a8b63128621ac8c1812f14ad01160058007097a000c00a801b0026145c00b8021009e167400c804d001e00ac00681e30086190c24793a309b2036c01880110212330c2ba8f0f12020acc0c786730142317434c85e1150e0f0c5898045153a0cfc618404586ee3c1c111821f039604b4022404d8b7e46fc02b4045888a0cd43e182ec8087004c00b82b30016063c0078003000e00c400881090042013c050800d03c6123c0158c5d0a2e1a6400a85e10aae2b3c320838f29460f8410f8a79078600241038a8f056a0cfc5238463173a460a004c00b0bc2001c24786ed19561c6c00486210d9e45b200cc00b0b3a003c0018007097a005c01880110212008402780a1001a078c247802b18ba004c28b86990bc22abc55e8643123e2404787838f2946)))) (q (q (ReplayFast.packedGroup 6 0x1fb44a288570ab6003c4c386bf0d7a1854360801112f21624009801525060dd4083898b0b7e19dc3ac401581ce040a009c0030ab6003c4c3863f0b1200144c2861500161db43be8789257e492c38a401185620654179400f800e000c0028985001a1aec30a86c10ab6002c247878f001e18d400992c703c6011c62e8959031e00444bc858b0c864e8c00a84d9156a032406d82b3213a25b41e190b4802300340188010802b00340058007097a000c2ad8615001e18d42478013258e011c0f18c5d12b2063c002898512d6020428c858b0c863e8c08b84b312a63a5462f84912306069c4b487ed12b619ec0cd40118016001c25e8003000a26143c7896b00220032009c007097a000c0078635001600144c2878f12d6003428c86bd0d76156c017801512f2162c02480170dfe004c4968ab516c60664a13401786b60d3c6f94015800e12f40018005130a0034017800b0f1e25ac008c5190d7a1aec0084013856200bc3c785190d7a1aec30a855b0dfe24b45b18d0b1216016c776821323b6060c94181ed1316256c1b991ac801f001c25e8003000a2614005896b001a146435e86bb0ab600b40ca8013156a0d8ca138bdd001d004e00384bd00061aec35e800d001625ac28c8005130a1e3c0ca8013258e00b400a835d12da05444a982ab00b61f1c3f84015800e12f400186bb0d7a0034005896b0a3200144c2878f032a004c963802d010218542ad8701125a24bc5b18d4311aa3914056810d0bea0aac09b8953204e2562009c2b106ca549a002c007097a000c4b5800d0102002c28c86150ab6001476f8979006212540098987002e2ad40cc8015258e011c8dd94a313160a2c16085bf12d21a0c5c54015800e12f4001855b0026261c31c800b000a185400b8ab5257a00340cc933712da3b7c4bc803112d60ab41a9805b0fde2d8c5c9886f002a118c1e2924a802f001c25e80030ab6004c4c3933712da25ac0028edf12f21254006803101021af430a86c1259a0e3495692c727ca4a0c957895b03e603a492d4013801a001c25e8003000a3b7c4bc80310cbe25ac35e86bb0c2a156c005848f00262ad43c98017258e078c023863d18ba18a44ac80190e020cf41ab822312da0b0436a89691312168c6e8401983321464496892f16c6235402d912d0bea0a2c14d898b0b4625a43468e891311005e0cc82ad06c20922009c007097a000c00580051dbe25e44b58495001a00c428c86bd0d7618542ad92cd258e12a46aa892d0e061bf41ad878512da1d744c44005800e197c00584bd000625ac00685190ab6123c31a8195000a2ad400b92c703c618f46cb862900264cdc925896d078a1e341aa80191d06118a00cc007097a000c2ad8005156a002c32f848f002e4b1c31e81e30c52365c009924b0f1a4cdc4b683c5267218d4006819512d6146430a828b054e0a6c4a9896900ea483c97d824f1bc60f8c112898b12e644b420388cf10c64702009c007097a000c24e800b001a18d40ca802d12d614642ad85e1130e16543c983630025005e00384bd0006156c0028ab50016003431a8195005a25ac35e86bb055a0d7c02d87ef0fe22d8c5c98bcb10de003c4c3933712da0054069924a802b001c001933712da18e432f86bb0d82123ca21862912a6073c89e400f8f261c02002c007097a00340018635005a25ac04086bd0d8200140f1863d1b2e25e424a800f266e0e2c02a896d1c224a0c0f680e70686496a007c00b000e12f40018635000a18f46cb849d03c600340ca802d12d6146430a855b0bc2261c2ca800f00260cf41ae83511c2225b494181510402254c4b4829100b62dfc3fb895b16d203cc89685f30156262a009c6bd0d7618542ad8701125e350c46a810b225a17cc07080e7131616f42c086ef2505003e0058007097a000c31e8d9712f225ac24a800d032a00b40408519014218542ad876d0f0a1de482a8989131619bc3468153028a02744b4895312da0a441ae805b17161fc42de85c11976256c085810d086a0384065816d03422562002c00b001a001c25e80030c6a0654016865f12d6020405086bd0d82156c9638005130e4cdc01c896d25060d6407381f3064e21745b187d500b61254145803b12f10016005800d032a001c32f84bd000625ac28c86bd0d76123c1b2800f12f2151431d8d630002139c2cb8005208e13b2002c007097a000c35d86bd12d600340058519001e25e431d854506ca0654016865f0c2a156c3b6878513121ae40a2828b058a0b444b68e4512d2254c41c8004801f0d9424a84b8801b001c00186150ab6002c247894d001a26140079311008225b40098ab50f2a005496381e3264e317406489590786005c4c3858d071e528c32082bf043e081c74a80bb0011005e35e86bb0d820d5c5f94015800e12f4001855b00262ad44a6800f262225b4020800d130a25ac35e86bb0c2a002c24782af002a261c2c693a112f200dc00b895901ae258c65580e1165a4a0a00bc353055e1e5430a855b03220f0c66f934703da07cc0f78677250625a495f898b01e20dec2218338802b0d4c15787950dfe24b45e58d0b10da2d1c0e78c5d00fe2562009c007097a000c4a6800f262225b4020800d130a25ac35e86150ab6002c24781bd0026078c07c897f05aa00f41c480b918ba261c1109283040e024c4ac834512b617045fc4013800e) (ReplayFast.packedGroup 4 0x19dc02d8cfb0eb1004600384bd000600144c2800b12d6003428c86bf0d7618542ad802d032a004c55a8795284e1fbc67780110c9a199c335898912a60f2439a4011800e12f4006802d000600144c2800b12d614640ca855b00262ad4a138b6310de0acc007898700224b1c32081e3091e18a4704924b025625b2009c007097a000c00892c7001600340ca802d0ab6003c4c38005130a25ac28c80a10c2a17848af89890f1200542ab801300b62dfc3fb895b16d244b42f985f5257e262c2de85a30f46009421a89590ae61d948c0872a802b001c25e800300224b1c0f1800b001a0654016855b001e261c002898512d6020428c8615091e012c2c4891f18660094248828b131616fc33b8b8a8027001c001855b001e261c8af81e3000a2614006800b0bc2123c14582ab1866254c000866b204e45b2008c00b001a065400384bd0006156c0078987000a26144b580810a321af430a86c1056245043f687f116c6215c594886f002e25e40098011156a0d7c231801507624a0c08886ed12da0f0c1e0926312b2254c92589890b6619b49df4011800e12f4001800b12d600144c2800d0102146415891410fe22ca400b89790ab6003c4c38011036a0d644b64017892a00fa008c007097a000c4b5800d0102002c28c8005130a0ac48a087f11976)) (q (ReplayFast.packedGroup 3 0x1c25e8003000a26142ad8013156a1e5400681990566003c4c380110c6a16344b5851901421784247802f284e1fdc5b48015067a0d1c1a99585250625b400080490dda1b4c2ab871b0c32332c84a4015800e12f4001855b00262ad40028985001a002c4b58519033200bca138b6310de1fdc5b489110fe22cdc59487950566004431a800f130e18542478463002a25e4024863f07c225b41e183c112b2254c0f48c5c802b00bc28c8495094a2d1c354909504821cc491f4013800e12f4001855b001e261c00886350b1a00144c2800d12d61afc35e8615001607241c692c727ca041c01782b112b6262c2e081830efa) (q (ReplayFast.packedGroup 2 0xc2ad86c10c2a1aec4b5800d014202040028985001e261c00886350b1a004c55a8001258e078c023838f0c823174a5183e1043e25644b6812d0786005419f928301e21bb46e48e95001208047c181cb0aae0274367891f0f8215d402940158f2a0664159846310de21b45b188532862503c18140018016) (ReplayFast.packedGroup 0 0xe12f4247800b0bc2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok71092 : (runProg 6 (evenMask 217) (s71092,get4 s71092 0) p71092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1794 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1803 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.pinC 36 0 (by decide))
  have Z1891 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38] (by decide))
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2088 := (m.upC 40 0 [41, 56] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z4682 := (m.outerC [7, 41, 50] (by decide))
  have Z4767 := (m.outerC [11, 19, 50] (by decide))
  have Z4884 := (m.outerC [11, 38, 50] (by decide))
  have Z4892 := (m.outerC [11, 41, 50] (by decide))
  have Z5023 := (m.outerC [13, 26, 62] (by decide))
  have Z5074 := (m.outerC [13, 38, 50] (by decide))
  have Z5082 := (m.outerC [13, 41, 50] (by decide))
  have Z5253 := (m.outerC [14, 41, 50] (by decide))
  have Z5324 := (m.outerC [19, 25, 38] (by decide))
  have Z5398 := (m.outerC [19, 38, 50] (by decide))
  have Z5406 := (m.outerC [19, 41, 50] (by decide))
  have Z5534 := (m.outerC [21, 38, 50] (by decide))
  have Z5535 := (m.outerC [21, 38, 55] (by decide))
  have Z5542 := (m.outerC [21, 41, 50] (by decide))
  have Z5662 := (m.outerC [22, 41, 50] (by decide))
  have Z5755 := (m.outerC [25, 38, 41] (by decide))
  have Z5767 := (m.outerC [25, 41, 50] (by decide))
  have Z5850 := (m.outerC [26, 38, 50] (by decide))
  have Z5858 := (m.outerC [26, 41, 50] (by decide))
  have Z5936 := (m.outerC [28, 41, 50] (by decide))
  have Z6002 := (m.outerC [31, 41, 50] (by decide))
  have Z6049 := (m.outerC [35, 38, 50] (by decide))
  have Z6057 := (m.outerC [35, 41, 50] (by decide))
  have Z6102 := (m.outerC [37, 41, 50] (by decide))
  have Z6136 := (m.outerC [38, 41, 47] (by decide))
  have Z6138 := (m.outerC [38, 41, 50] (by decide))
  have Z6140 := (m.outerC [38, 41, 59] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6190 := (m.outerC [41, 50, 59] (by decide))
  have Z6191 := (m.outerC [41, 50, 61] (by decide))
  have Z6192 := (m.outerC [41, 50, 62] (by decide))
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
  have Z6314 := (m.outerC [7, 38] (by decide))
  have Z6315 := (m.outerC [7, 41] (by decide))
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
  have Z6335 := (m.outerC [11, 38] (by decide))
  have Z6336 := (m.outerC [11, 41] (by decide))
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
  have Z6351 := (m.outerC [13, 28] (by decide))
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
  have Z6354 := (m.outerC [13, 37] (by decide))
  have Z6355 := (m.outerC [13, 38] (by decide))
  have Z6356 := (m.outerC [13, 41] (by decide))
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
  have Z6374 := (m.outerC [14, 38] (by decide))
  have Z6375 := (m.outerC [14, 41] (by decide))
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
  have Z6392 := (m.outerC [19, 38] (by decide))
  have Z6393 := (m.outerC [19, 41] (by decide))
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
  have Z6409 := (m.outerC [21, 38] (by decide))
  have Z6410 := (m.outerC [21, 41] (by decide))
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
  have Z6425 := (m.outerC [22, 38] (by decide))
  have Z6426 := (m.outerC [22, 41] (by decide))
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
  have Z6440 := (m.outerC [25, 38] (by decide))
  have Z6441 := (m.outerC [25, 41] (by decide))
  have Z6443 := (m.outerC [25, 47] (by decide))
  have Z6445 := (m.outerC [25, 50] (by decide))
  have Z6446 := (m.outerC [25, 55] (by decide))
  have Z6447 := (m.outerC [25, 59] (by decide))
  have Z6448 := (m.outerC [25, 61] (by decide))
  have Z6449 := (m.outerC [25, 62] (by decide))
  have Z6451 := (m.outerC [26, 31] (by decide))
  have Z6452 := (m.outerC [26, 35] (by decide))
  have Z6453 := (m.outerC [26, 37] (by decide))
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6462 := (m.outerC [26, 61] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6467 := (m.outerC [28, 38] (by decide))
  have Z6470 := (m.outerC [28, 47] (by decide))
  have Z6472 := (m.outerC [28, 50] (by decide))
  have Z6473 := (m.outerC [28, 55] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6478 := (m.outerC [31, 37] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6480 := (m.outerC [31, 41] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6484 := (m.outerC [31, 50] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6489 := (m.outerC [35, 37] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6491 := (m.outerC [35, 41] (by decide))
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
  have Z6512 := (m.outerC [38, 47] (by decide))
  have Z6514 := (m.outerC [38, 50] (by decide))
  have Z6515 := (m.outerC [38, 55] (by decide))
  have Z6516 := (m.outerC [38, 59] (by decide))
  have Z6517 := (m.outerC [38, 61] (by decide))
  have Z6518 := (m.outerC [38, 62] (by decide))
  have Z6520 := (m.outerC [41, 47] (by decide))
  have Z6522 := (m.outerC [41, 50] (by decide))
  have Z6523 := (m.outerC [41, 55] (by decide))
  have Z6524 := (m.outerC [41, 59] (by decide))
  have Z6525 := (m.outerC [41, 61] (by decide))
  have Z6526 := (m.outerC [41, 62] (by decide))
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
  intro h3 h5 h9 h44 h45 h52 h53 h69 h73 h81 h107 h109 h115 h117 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u107 (R u105 Z2101 105) 107)
  have u43 := (R u107 Z2170 107)
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s71092 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3422,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z967,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z967,Z967⟩,Z1573,Z2475⟩,⟨⟨(R u3 Z307 3),Z3652,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨Z1196,(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1196,Z1196⟩,Z1677,Z2806⟩,⟨⟨Z582,Z3822,Z582,Z582⟩,⟨Z1329,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1329,Z1329⟩,(R u101 Z2006 101),(R Z3075 u44 44)⟩,⟨⟨Z785,(R Z6140 u106 106),Z785,Z785⟩,Z1452,(R u107 Z2221 107),Z3274⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3463,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1040,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1040,Z1040⟩,Z1597,(R u114 (R u113 Z2553 113) 114)⟩,⟨⟨Z353,Z3684,Z353,Z353⟩,⟨Z1212,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1212,Z1212⟩,(R (R Z1858 u44 44) u52 52),(R Z2862 u52 52)⟩,⟨⟨Z615,Z3855,Z615,Z615⟩,Z1381,Z2043,Z3105⟩,⟨⟨Z806,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z806,Z806⟩,Z1494,Z2344,Z3296⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3528,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1113,(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1113,Z1113⟩,Z1615,(R u114 Z2669 114)⟩,⟨⟨Z402,Z3750,Z402,Z402⟩,⟨Z1234,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1234,Z1234⟩,Z1924,(R u49 (R u41 Z2913 41) 49)⟩,⟨⟨Z696,Z3878,Z696,Z696⟩,Z1415,Z2066,Z3194⟩,⟨⟨Z822,(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z822,Z822⟩,Z1530,Z2391,Z3314⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3585,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1179,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1179,Z1179⟩,Z1650,(R u114 Z2773 114)⟩,⟨⟨Z512,Z3771,Z512,Z512⟩,⟨Z1252,(R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1252,Z1252⟩,(R u101 Z1955 101),Z3017⟩,⟨⟨Z746,(R (R Z5406 u106 106) u115 115),Z746,Z746⟩,Z1431,(R u41 Z2123 41),Z3258⟩,⟨⟨(R u114 Z924 114),(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1552,Z2435,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3432,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z989,(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z989,Z989⟩,Z1577,Z2482⟩,⟨⟨(R u3 Z317 3),Z3658,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1200,(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1200,Z1200⟩,(R (R (R Z1756 u2 2) u33 33) u50 50),(R Z2813 u53 53)⟩,⟨⟨(R Z589 u44 44),Z3828,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1343,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1343,Z1343⟩,(R u101 Z2018 101),Z3079⟩,⟨⟨Z789,(R (R Z6191 u106 106) u115 115),Z789,Z789⟩,Z1456,(R u107 Z2257 107),Z3278⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3491,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z1602,(R u114 Z2574 114)⟩,⟨⟨Z367,Z3691,Z367,Z367⟩,⟨Z1216,(R (R (R (R (R (R (R (R (R (R (R (R Z6472 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1216,Z1216⟩,(R (R Z1862 u44 44) u52 52),(R Z2866 u52 52)⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,Z1385,Z2047,Z3135⟩,⟨⟨Z810,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z810,Z810⟩,Z1501,Z2348,Z3300⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3540,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1121,(R (R (R (R (R (R (R (R (R (R (R Z6408 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1121,Z1121⟩,Z1625,Z2674⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1238,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1238,Z1238⟩,(R u37 Z1928 37),Z2962⟩,⟨⟨Z710,Z3884,Z710,Z710⟩,Z1419,Z2070,Z3206⟩,⟨⟨Z826,(R (R (R (R (R (R (R (R (R (R (R Z6334 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z826,Z826⟩,Z1534,(R (R Z2405 u43 43) u45 45),Z3335⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3614,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1183,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1183,Z1183⟩,Z1660,(R u114 Z2778 114)⟩,⟨⟨(R u3 Z529 3),Z3787,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1281,(R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1281,Z1281⟩,Z1977,(R u107 Z3031 107)⟩,⟨⟨Z773,(R (R Z5662 u106 106) u115 115),Z773,Z773⟩,Z1440,(R u41 Z2127 41),Z3262⟩,⟨⟨(R u114 (R u66 Z928 66) 114),(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 (R u66 Z928 66) 114),(R u114 (R u66 Z928 66) 114)⟩,Z1557,Z2455,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3437,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1013 u52 52),(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1581,Z2486⟩,⟨⟨(R Z324 u5 5),Z3665,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1204,(R (R (R (R (R (R (R (R (R (R (R Z6453 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1204,Z1204⟩,Z1784,Z2833⟩,⟨⟨Z597,Z3832,Z597,Z597⟩,⟨Z1355,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1355,Z1355⟩,Z2035,Z3095⟩,⟨⟨Z793,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z793,Z793⟩,Z1460,Z2267,Z3282⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3508,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z1606,(R u49 Z2589 49)⟩,⟨⟨Z377,Z3703,Z377,Z377⟩,⟨Z1220,(R (R (R (R (R (R (R (R (R (R (R Z6478 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1220,Z1220⟩,Z1886,Z2888⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z3864,(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1407,Z2051,Z3178⟩,⟨⟨Z814,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z814,Z814⟩,Z1519,Z2371,Z3304⟩⟩,⟨⟨⟨Z186,Z3564,Z186,Z186⟩,⟨Z1146,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1146,Z1146⟩,Z1639,Z2749⟩,⟨⟨Z478,Z3760,Z478,Z478⟩,⟨Z1242,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1242,Z1242⟩,(R u37 Z1932 37),Z2985⟩,⟨⟨Z719,(R Z4884 u115 115),Z719,Z719⟩,Z1423,Z2074,Z3210⟩,⟨⟨Z894,(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z894,Z894⟩,Z1538,(R u107 Z2415 107),Z3341⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3618,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1187,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1187,Z1187⟩,Z1669,Z2792⟩,⟨⟨(R u107 Z548 107),Z3810,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1307,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1307,Z1307⟩,(R u37 Z1981 37),(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z777,(R (R Z5858 u106 106) u115 115),Z777,Z777⟩,Z1444,(R u107 (R u105 Z2199 105) 107),Z3266⟩,⟨⟨Z943,(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z943,Z943⟩,Z1561,Z2459,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3455,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1036,(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1036,Z1036⟩,Z1587,(R u114 (R u113 Z2549 113) 114)⟩,⟨⟨Z346,Z3675,Z346,Z346⟩,⟨Z1208,(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1208,Z1208⟩,(R u3 Z1803 3),Z2840⟩,⟨⟨Z611,Z3850,Z611,Z611⟩,Z1360,Z2039,Z3101⟩,⟨⟨Z797,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z797,Z797⟩,Z1482,Z2340,Z3292⟩⟩,⟨⟨⟨Z158,Z3514,Z158,Z158⟩,⟨Z1107,(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1107,Z1107⟩,Z1611,(R u114 Z2665 114)⟩,⟨⟨Z396,Z3710,Z396,Z396⟩,⟨Z1230,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1230,Z1230⟩,(R u37 Z1892 37),Z2892⟩,⟨⟨Z692,Z3874,Z692,Z692⟩,Z1411,Z2062,Z3182⟩,⟨⟨Z818,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z818,Z818⟩,Z1523,(R (R Z2378 u106 106) u109 109),Z3308⟩⟩,⟨⟨⟨Z261,Z3574,Z261,Z261⟩,⟨Z1170,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1170,Z1170⟩,Z1646,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z497,Z3764,Z497,Z497⟩,⟨Z1246,(R (R (R (R (R (R (R (R (R (R (R Z6506 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1246,Z1246⟩,(R u101 Z1951 101),Z2999⟩,⟨⟨Z724,(R (R Z5082 u106 106) u115 115),Z724,Z724⟩,Z1427,Z2082,Z3232⟩,⟨⟨Z920,(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z920,Z920⟩,Z1548,(R u107 Z2426 107),Z3349⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3633,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1192,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1192,Z1192⟩,Z1673,Z2796⟩,⟨⟨Z566,Z3817,Z566,Z566⟩,⟨Z1320,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1320,Z1320⟩,(R u37 Z1993 37),Z3059⟩,⟨⟨Z781,(R (R Z6057 u106 106) u115 115),Z781,Z781⟩,Z1448,(R u107 (R u105 Z2209 105) 107),Z3270⟩,⟨⟨(R u3 Z953 3),(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z953 3),(R u3 Z953 3)⟩,Z1565,Z2469,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3424,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z1574,Z2477⟩,⟨⟨Z308,Z3653,Z308,Z308⟩,⟨Z1197,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1197,Z1197⟩,Z1731,Z2807⟩,⟨⟨Z586,Z3823,Z586,Z586⟩,⟨Z1330,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1330,Z1330⟩,(R u101 Z2007 101),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z786,(R (R Z6179 u106 106) u115 115),Z786,Z786⟩,Z1453,(R u107 Z2254 107),Z3275⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3475,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1041,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1041,Z1041⟩,Z1599,(R u114 (R u113 Z2554 113) 114)⟩,⟨⟨Z355,Z3686,Z355,Z355⟩,⟨Z1213,(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1213,Z1213⟩,(R Z1859 u44 44),(R Z2863 u52 52)⟩,⟨⟨Z616,Z3856,Z616,Z616⟩,Z1382,Z2044,Z3109⟩,⟨⟨Z807,(R (R (R (R (R (R (R (R (R (R (R Z6313 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z807,Z807⟩,Z1498,Z2345,Z3297⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3530,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1114,(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1114,Z1114⟩,Z1616,(R u114 Z2670 114)⟩,⟨⟨Z403,Z3752,Z403,Z403⟩,⟨Z1235,(R (R (R (R (R (R (R (R (R (R (R Z6489 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1235,Z1235⟩,(R u37 Z1925 37),Z2946⟩,⟨⟨Z697,Z3879,Z697,Z697⟩,Z1416,Z2067,Z3196⟩,⟨⟨Z823,(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z823,Z823⟩,Z1531,Z2392,Z3316⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3591,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1180,(R (R (R (R (R (R (R (R (R (R (R Z6424 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1180,Z1180⟩,Z1651,Z2774⟩,⟨⟨(R u3 Z517 3),Z3773,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1254,(R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1254,Z1254⟩,(R u101 Z1958 101),(R Z3020 u43 43)⟩,⟨⟨Z749,(R Z5534 u115 115),Z749,Z749⟩,Z1432,(R u41 Z2124 41),Z3259⟩,⟨⟨(R u114 (R u66 Z925 66) 114),(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 (R u66 Z925 66) 114),(R u114 (R u66 Z925 66) 114)⟩,Z1553,Z2438,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3433,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1010,(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1010,Z1010⟩,Z1578,Z2483⟩,⟨⟨(R u3 Z318 3),Z3660,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1201,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1201,Z1201⟩,(R u66 Z1770 66),Z2821⟩,⟨⟨(R Z590 u44 44),Z3829,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1345,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1345,Z1345⟩,(R u101 Z2019 101),Z3085⟩,⟨⟨Z790,(R (R Z6192 u106 106) u115 115),Z790,Z790⟩,Z1457,(R u107 Z2258 107),Z3279⟩⟩,⟨⟨⟨Z141,Z3493,Z141,Z141⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1603,(R u49 Z2586 49)⟩,⟨⟨Z374,Z3697,Z374,Z374⟩,⟨Z1217,(R (R (R (R (R (R (R (R (R (R (R Z6473 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1217,Z1217⟩,(R (R Z1863 u44 44) u52 52),Z2875⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),Z3861,(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1394,Z2048,(R (R (R Z3156 u109 109) u117 117) u121 121)⟩,⟨⟨Z811,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z811,Z811⟩,Z1502,Z2349,Z3301⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3542,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1142,(R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1142,Z1142⟩,Z1634,(R Z2679 u115 115)⟩,⟨⟨Z471,Z3757,Z471,Z471⟩,⟨Z1239,(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1239,Z1239⟩,(R u37 Z1929 37),Z2965⟩,⟨⟨Z711,(R Z4674 u115 115),Z711,Z711⟩,Z1420,Z2071,Z3207⟩,⟨⟨Z827,(R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z827,Z827⟩,Z1535,(R (R Z2408 u43 43) u45 45),Z3337⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3615,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1184,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1184,Z1184⟩,Z1664,(R u114 Z2779 114)⟩,⟨⟨(R (R Z535 u9 9) u43 43),Z3789,(R (R Z535 u9 9) u43 43),(R (R Z535 u9 9) u43 43)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u37 Z1978 37),Z3032⟩,⟨⟨Z774,(R Z5755 u106 106),Z774,Z774⟩,Z1441,(R Z2143 u44 44),Z3263⟩,⟨⟨(R u114 (R u66 Z929 66) 114),(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 (R u66 Z929 66) 114),(R u114 (R u66 Z929 66) 114)⟩,Z1558,(R Z2456 u44 44),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3439,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1014 u52 52),(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1582,Z2487⟩,⟨⟨Z334,Z3666,Z334,Z334⟩,⟨Z1205,(R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1205,Z1205⟩,Z1790,(R (R Z2834 u115 115) u117 117)⟩,⟨⟨Z603,Z3842,Z603,Z603⟩,⟨Z1357,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1357,Z1357⟩,Z2036,Z3096⟩,⟨⟨Z794,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z794,Z794⟩,Z1461,Z2268,Z3283⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3509,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1095,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1095,Z1095⟩,Z1607,(R u49 Z2590 49)⟩,⟨⟨Z378,Z3704,Z378,Z378⟩,⟨Z1221,(R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1221,Z1221⟩,Z1887,Z2889⟩,⟨⟨Z671,Z3866,Z671,Z671⟩,Z1408,Z2054,Z3179⟩,⟨⟨Z815,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z815,Z815⟩,Z1520,Z2375,Z3305⟩⟩,⟨⟨⟨Z187,Z3566,Z187,Z187⟩,⟨Z1147,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1147,Z1147⟩,Z1642,Z2750⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3761,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1243,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1243,Z1243⟩,(R u37 Z1933 37),(R u114 Z2987 114)⟩,⟨⟨Z721,(R (R Z4892 u106 106) u115 115),Z721,Z721⟩,Z1424,Z2075,Z3211⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1539,Z2416,Z3343⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3619,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1188,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1188,Z1188⟩,Z1670,Z2793⟩,⟨⟨(R u107 Z557 107),Z3811,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1311,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1311,Z1311⟩,(R u37 Z1988 37),Z3052⟩,⟨⟨Z778,(R (R Z5936 u106 106) u115 115),Z778,Z778⟩,Z1445,(R u107 (R u105 Z2200 105) 107),Z3267⟩,⟨⟨(R u3 Z944 3),(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z944 3),(R u3 Z944 3)⟩,Z1562,(R Z2460 u44 44),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3456,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1037,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1037,Z1037⟩,Z1589,(R u114 (R u113 Z2550 113) 114)⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3679,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1209,(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1209,Z1209⟩,(R u107 Z1815 107),Z2849⟩,⟨⟨Z612,Z3852,Z612,Z612⟩,Z1367,Z2040,Z3102⟩,⟨⟨Z801,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z801,Z801⟩,Z1485,Z2341,Z3293⟩⟩,⟨⟨⟨Z159,Z3515,Z159,Z159⟩,⟨Z1108,(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1108,Z1108⟩,Z1612,(R u114 Z2666 114)⟩,⟨⟨Z399,Z3712,Z399,Z399⟩,⟨Z1231,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1231,Z1231⟩,(R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u45 45) u53 53),(R u49 (R u41 Z2901 41) 49)⟩,⟨⟨Z693,Z3875,Z693,Z693⟩,Z1412,Z2063,Z3183⟩,⟨⟨Z819,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z819,Z819⟩,Z1526,(R (R Z2380 u106 106) u109 109),Z3309⟩⟩,⟨⟨⟨Z262,Z3575,Z262,Z262⟩,⟨Z1171,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1171,Z1171⟩,Z1647,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨(R u66 Z499 66),Z3765,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1247,(R (R (R (R (R (R (R (R (R (R (R Z6507 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1247,Z1247⟩,(R u101 Z1952 101),Z3004⟩,⟨⟨Z731,(R (R Z5253 u106 106) u115 115),Z731,Z731⟩,Z1428,(R u41 Z2088 41),Z3233⟩,⟨⟨(R u66 Z921 66),(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z921 66),(R u66 Z921 66)⟩,Z1549,(R u107 Z2427 107),Z3372⟩⟩,⟨⟨⟨Z300,Z3635,Z300,Z300⟩,⟨Z1193,(R (R (R (R (R (R (R (R (R (R (R Z6439 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1193,Z1193⟩,Z1674,Z2797⟩,⟨⟨Z568,Z3818,Z568,Z568⟩,⟨Z1321,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1321,Z1321⟩,Z2002,Z3065⟩,⟨⟨Z782,(R (R Z6102 u106 106) u115 115),Z782,Z782⟩,Z1449,(R u107 (R u105 Z2210 105) 107),Z3271⟩,⟨⟨Z954,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z954,Z954⟩,Z1568,Z2471,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3428,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1575,Z2478⟩,⟨⟨Z309,Z3654,Z309,Z309⟩,⟨Z1198,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1198,Z1198⟩,Z1742,(R Z2809 u53 53)⟩,⟨⟨(R Z587 u44 44),Z3826,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1331,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1331,Z1331⟩,(R u101 Z2014 101),(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z787,(R (R Z6189 u106 106) u115 115),Z787,Z787⟩,Z1454,(R u107 Z2255 107),Z3276⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3488,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1042,(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1042,Z1042⟩,Z1600,(R u114 (R u113 Z2556 113) 114)⟩,⟨⟨Z356,Z3688,Z356,Z356⟩,⟨Z1214,(R (R (R (R (R (R (R (R (R (R (R Z6467 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1214,Z1214⟩,(R Z1860 u52 52),Z2864⟩,⟨⟨Z617,Z3858,Z617,Z617⟩,Z1383,Z2045,(R (R Z3126 u45 45) u53 53)⟩,⟨⟨Z808,(R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z808,Z808⟩,Z1499,Z2346,Z3298⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3536,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1115,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1115,Z1115⟩,Z1617,Z2671⟩,⟨⟨Z404,Z3753,Z404,Z404⟩,⟨Z1236,(R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1236,Z1236⟩,(R u37 Z1926 37),Z2958⟩,⟨⟨Z704,Z3880,Z704,Z704⟩,Z1417,Z2068,Z3198⟩,⟨⟨Z824,(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z824,Z824⟩,Z1532,Z2402,Z3331⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3612,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1181,(R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1181,Z1181⟩,Z1656,Z2776⟩,⟨⟨Z518,Z3774,Z518,Z518⟩,⟨Z1255,(R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1255,Z1255⟩,(R u101 Z1959 101),(R Z3022 u43 43)⟩,⟨⟨Z771,Z5535,Z771,Z771⟩,Z1433,(R u41 Z2125 41),Z3260⟩,⟨⟨(R u66 Z926 66),(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z926 66),(R u66 Z926 66)⟩,Z1554,Z2439,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3434,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1011 u52 52),(R (R (R (R (R (R (R (R (R (R (R Z6373 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z1579,Z2484⟩,⟨⟨(R u3 Z319 3),Z3661,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1202,(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1202,Z1202⟩,(R u114 (R u66 Z1773 66) 114),Z2822⟩,⟨⟨(R Z591 u44 44),Z3830,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1349,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1349,Z1349⟩,Z2028,Z3090⟩,⟨⟨Z791,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z791,Z791⟩,Z1458,(R u107 Z2259 107),Z3280⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3495,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1070,(R (R (R (R (R (R (R (R (R (R (R Z6391 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1070,Z1070⟩,Z1604,(R u49 Z2587 49)⟩,⟨⟨Z375,Z3699,Z375,Z375⟩,⟨Z1218,(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1218,Z1218⟩,Z1884,Z2886⟩,⟨⟨Z647,Z3862,Z647,Z647⟩,Z1395,Z2049,(R (R (R Z3157 u109 109) u117 117) u121 121)⟩,⟨⟨Z812,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z812,Z812⟩,Z1510,Z2369,Z3302⟩⟩,⟨⟨⟨Z184,Z3553,Z184,Z184⟩,⟨Z1143,(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1143,Z1143⟩,Z1636,Z2734⟩,⟨⟨Z472,Z3758,Z472,Z472⟩,⟨Z1240,(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1240,Z1240⟩,(R u37 Z1930 37),(R Z2968 u50 50)⟩,⟨⟨Z713,(R (R Z4682 u106 106) u115 115),Z713,Z713⟩,Z1421,Z2072,Z3208⟩,⟨⟨Z828,(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z828,Z828⟩,Z1536,(R u107 Z2413 107),Z3339⟩⟩,⟨⟨⟨Z287,Z3616,Z287,Z287⟩,⟨Z1185,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1185,Z1185⟩,Z1667,Z2780⟩,⟨⟨Z544,Z3791,Z544,Z544⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u37 Z1979 37),(R u107 Z3035 107)⟩,⟨⟨Z775,(R (R Z5767 u106 106) u115 115),Z775,Z775⟩,Z1442,(R u107 (R u105 Z2197 105) 107),Z3264⟩,⟨⟨Z936,(R (R (R (R (R (R (R (R (R (R (R Z6354 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z936,Z936⟩,Z1559,(R Z2457 u44 44),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3443,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1015 u52 52),(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z1584,(R u49 Z2496 49)⟩,⟨⟨Z335,Z3672,Z335,Z335⟩,⟨Z1206,(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1206,Z1206⟩,(R u3 Z1791 3),(R (R Z2836 u115 115) u117 117)⟩,⟨⟨Z607,Z3843,Z607,Z607⟩,⟨Z1358,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1358,Z1358⟩,Z2037,Z3099⟩,⟨⟨Z795,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z795,Z795⟩,Z1463,(R Z2275 u106 106),Z3284⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3510,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1101,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1101,Z1101⟩,Z1608,(R u49 Z2591 49)⟩,⟨⟨Z379,Z3706,Z379,Z379⟩,⟨Z1228,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1228,Z1228⟩,Z1888,Z2890⟩,⟨⟨Z678,Z3867,Z678,Z678⟩,Z1409,Z2056,Z3180⟩,⟨⟨Z816,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z816,Z816⟩,Z1521,(R (R Z2376 u106 106) u109 109),Z3306⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3569,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1148,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1148,Z1148⟩,Z1643,Z2754⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3762,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1244,(R (R (R (R (R (R (R (R (R (R (R Z6503 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1244,Z1244⟩,(R u37 Z1934 37),(R u114 Z2990 114)⟩,⟨⟨Z722,Z5023,Z722,Z722⟩,Z1425,Z2076,Z3219⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1546,Z2418,Z3345⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3620,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1190,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1190,Z1190⟩,Z1671,Z2794⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3813,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1318,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1318,Z1318⟩,(R u37 Z1991 37),Z3053⟩,⟨⟨Z779,(R (R Z6002 u106 106) u115 115),Z779,Z779⟩,Z1446,(R u107 (R u105 Z2207 105) 107),Z3268⟩,⟨⟨Z945,(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z945,Z945⟩,Z1563,(R Z2461 u44 44),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3458,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1038,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1038,Z1038⟩,Z1591,(R u114 (R u113 Z2551 113) 114)⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3680,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1210,(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1210,Z1210⟩,(R (R (R Z1833 u67 67) u97 97) u115 115),Z2855⟩,⟨⟨Z613,Z3853,Z613,Z613⟩,Z1370,Z2041,Z3103⟩,⟨⟨Z804,(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z804,Z804⟩,Z1488,Z2342,Z3294⟩⟩,⟨⟨⟨Z160,Z3519,Z160,Z160⟩,⟨Z1109,(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1109,Z1109⟩,Z1613,(R u114 Z2667 114)⟩,⟨⟨Z400,Z3713,Z400,Z400⟩,⟨Z1232,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1232,Z1232⟩,(R u101 Z1908 101),(R u49 (R u41 Z2907 41) 49)⟩,⟨⟨Z694,Z3876,Z694,Z694⟩,Z1413,Z2064,Z3184⟩,⟨⟨Z820,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z820,Z820⟩,Z1527,Z2382,Z3310⟩⟩,⟨⟨⟨Z263,Z3577,Z263,Z263⟩,⟨Z1173,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1173,Z1173⟩,Z1648,(R u114 Z2771 114)⟩,⟨⟨(R u66 Z502 66),Z3767,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1248,(R (R (R (R (R (R (R (R (R (R (R Z6508 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1248,Z1248⟩,(R u101 Z1953 101),Z3006⟩,⟨⟨Z733,Z5324,Z733,Z733⟩,Z1429,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45),Z3234⟩,⟨⟨(R u114 Z922 114),(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1550,Z2428,Z3373⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3637,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1194,(R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1194,Z1194⟩,Z1675,Z2804⟩,⟨⟨Z571,Z3820,Z571,Z571⟩,⟨Z1322,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1322,Z1322⟩,(R u101 Z2004 101),(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z783,(R Z6136 u106 106),Z783,Z783⟩,Z1450,(R u107 (R u105 Z2211 105) 107),Z3272⟩,⟨⟨(R u3 Z955 3),(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z955 3),(R u3 Z955 3)⟩,Z1570,Z2473,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3430,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1576,Z2479⟩,⟨⟨Z310,Z3656,Z310,Z310⟩,⟨Z1199,(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1199,Z1199⟩,(R (R (R Z1754 u2 2) u33 33) u50 50),(R Z2811 u53 53)⟩,⟨⟨(R Z588 u44 44),Z3827,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1333,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1333,Z1333⟩,(R u101 Z2016 101),(R (R Z3078 u44 44) u52 52)⟩,⟨⟨Z788,(R (R Z6190 u106 106) u115 115),Z788,Z788⟩,Z1455,(R u107 Z2256 107),Z3277⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3489,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1044,(R (R (R (R (R (R (R (R (R (R (R Z6388 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1044,Z1044⟩,Z1601,(R u114 (R u113 Z2557 113) 114)⟩,⟨⟨Z361,Z3690,Z361,Z361⟩,⟨Z1215,(R (R (R (R (R (R (R (R (R (R (R Z6470 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1215,Z1215⟩,(R (R Z1861 u44 44) u52 52),(R Z2865 u52 52)⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,Z1384,Z2046,(R (R Z3131 u45 45) u53 53)⟩,⟨⟨Z809,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z809,Z809⟩,Z1500,Z2347,Z3299⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3539,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1117,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1117,Z1117⟩,Z1618,Z2672⟩,⟨⟨Z405,Z3755,Z405,Z405⟩,⟨Z1237,(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1237,Z1237⟩,(R u37 Z1927 37),Z2959⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,Z1418,Z2069,Z3200⟩,⟨⟨Z825,(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z825,Z825⟩,Z1533,(R (R Z2403 u43 43) u45 45),Z3333⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3613,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1182,(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1182,Z1182⟩,Z1659,(R u114 Z2777 114)⟩,⟨⟨(R u3 Z520 3),Z3784,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R (R Z1280 u9 9) u17 17),(R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z1280 u9 9) u17 17),(R (R Z1280 u9 9) u17 17)⟩,Z1976,(R Z3025 u43 43)⟩,⟨⟨Z772,(R (R Z5542 u106 106) u115 115),Z772,Z772⟩,Z1436,(R u41 Z2126 41),Z3261⟩,⟨⟨(R u114 Z927 114),(R (R (R (R (R (R (R (R (R (R (R Z6351 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1556,Z2445,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3436,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z1012 u52 52),(R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z1012 u52 52),(R Z1012 u52 52)⟩,Z1580,Z2485⟩,⟨⟨Z320,Z3663,Z320,Z320⟩,⟨Z1203,(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1203,Z1203⟩,(R u114 (R u66 Z1776 66) 114),Z2823⟩,⟨⟨Z594,Z3831,Z594,Z594⟩,⟨Z1354,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1354,Z1354⟩,Z2030,Z3091⟩,⟨⟨Z792,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z792,Z792⟩,Z1459,Z2266,Z3281⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3496,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z1605,(R u49 Z2588 49)⟩,⟨⟨Z376,Z3701,Z376,Z376⟩,⟨Z1219,(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1219,Z1219⟩,Z1885,Z2887⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z3863,(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1397,Z2050,Z3158⟩,⟨⟨Z813,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z813,Z813⟩,Z1511,Z2370,Z3303⟩⟩,⟨⟨⟨Z185,Z3559,Z185,Z185⟩,⟨Z1144,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1144,Z1144⟩,Z1638,Z2748⟩,⟨⟨Z475,Z3759,Z475,Z475⟩,⟨Z1241,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1241,Z1241⟩,(R u37 Z1931 37),(R u114 Z2983 114)⟩,⟨⟨Z718,(R Z4767 u115 115),Z718,Z718⟩,Z1422,Z2073,Z3209⟩,⟨⟨Z883,(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z883,Z883⟩,Z1537,(R u107 Z2414 107),Z3340⟩⟩,⟨⟨⟨Z289,Z3617,Z289,Z289⟩,⟨Z1186,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1186,Z1186⟩,Z1668,Z2787⟩,⟨⟨(R u107 Z545 107),Z3792,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u37 Z1980 37),(R u107 Z3044 107)⟩,⟨⟨Z776,(R Z5850 u115 115),Z776,Z776⟩,Z1443,(R u107 (R u105 Z2198 105) 107),Z3265⟩,⟨⟨(R u3 Z942 3),(R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z942 3),(R u3 Z942 3)⟩,Z1560,(R Z2458 u44 44),Z3393⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3452,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1033,(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1033,Z1033⟩,Z1585,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53)⟩,⟨⟨Z336,Z3674,Z336,Z336⟩,⟨Z1207,(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1207,Z1207⟩,(R u3 Z1794 3),(R (R Z2839 u115 115) u117 117)⟩,⟨⟨Z609,Z3845,Z609,Z609⟩,Z1359,Z2038,Z3100⟩,⟨⟨Z796,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z796,Z796⟩,Z1465,Z2329,Z3291⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3512,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1106,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1106,Z1106⟩,Z1610,(R Z2600 u52 52)⟩,⟨⟨Z387,Z3708,Z387,Z387⟩,⟨Z1229,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1229,Z1229⟩,Z1889,Z2891⟩,⟨⟨Z689,Z3868,Z689,Z689⟩,Z1410,Z2061,Z3181⟩,⟨⟨Z817,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z817,Z817⟩,Z1522,(R (R Z2377 u106 106) u109 109),Z3307⟩⟩,⟨⟨⟨Z247,Z3572,Z247,Z247⟩,⟨Z1169,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1169,Z1169⟩,Z1644,(R (R Z2756 u50 50) u53 53)⟩,⟨⟨(R u66 Z496 66),Z3763,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1245,(R (R (R (R (R (R (R (R (R (R (R (R Z6505 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z1245,Z1245⟩,Z1950,(R (R Z2995 u106 106) u121 121)⟩,⟨⟨Z723,(R Z5074 u115 115),Z723,Z723⟩,Z1426,Z2081,Z3221⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1547,(R u107 Z2425 107),Z3347⟩⟩,⟨⟨⟨Z293,Z3632,Z293,Z293⟩,⟨Z1191,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1191,Z1191⟩,Z1672,Z2795⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,⟨Z1319,(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1319,Z1319⟩,(R u37 Z1992 37),Z3056⟩,⟨⟨Z780,(R Z6049 u115 115),Z780,Z780⟩,Z1447,(R u107 (R u105 Z2208 105) 107),Z3269⟩,⟨⟨(R u3 Z946 3),(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z946 3),(R u3 Z946 3)⟩,Z1564,Z2464,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3460,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1039,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1039,Z1039⟩,Z1592,(R u114 (R u113 Z2552 113) 114)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3683,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1211,(R (R (R (R (R (R (R (R (R (R (R Z6462 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1211,Z1211⟩,Z1837,(R Z2861 u52 52)⟩,⟨⟨Z614,Z3854,Z614,Z614⟩,Z1372,Z2042,Z3104⟩,⟨⟨Z805,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z805,Z805⟩,Z1489,Z2343,Z3295⟩⟩,⟨⟨⟨Z161,Z3525,Z161,Z161⟩,⟨Z1111,(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1111,Z1111⟩,Z1614,(R u114 Z2668 114)⟩,⟨⟨Z401,Z3715,Z401,Z401⟩,⟨Z1233,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1233,Z1233⟩,(R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u109 109) u117 117),(R u49 (R u41 Z2910 41) 49)⟩,⟨⟨Z695,Z3877,Z695,Z695⟩,Z1414,Z2065,Z3190⟩,⟨⟨Z821,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z821,Z821⟩,Z1528,Z2390,Z3312⟩⟩,⟨⟨⟨Z267,Z3578,Z267,Z267⟩,⟨Z1174,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1174,Z1174⟩,Z1649,(R u114 Z2772 114)⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3769,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,⟨Z1249,(R (R (R (R (R (R (R (R (R (R (R Z6509 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1249,Z1249⟩,(R u101 Z1954 101),Z3008⟩,⟨⟨Z740,(R Z5398 u115 115),Z740,Z740⟩,Z1430,(R u41 Z2122 41),Z3236⟩,⟨⟨(R u66 Z923 66),(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u66 Z923 66),(R u66 Z923 66)⟩,Z1551,(R Z2432 u109 109),Z3375⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3639,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1195,(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z1195,Z1195⟩,Z1676,Z2805⟩,⟨⟨Z577,Z3821,Z577,Z577⟩,⟨Z1327,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z1327,Z1327⟩,(R u101 Z2005 101),(R Z3074 u52 52)⟩,⟨⟨Z784,(R (R Z6138 u106 106) u115 115),Z784,Z784⟩,Z1451,(R u107 (R u105 Z2212 105) 107),Z3273⟩,⟨⟨(R u3 Z956 3),(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u17 17) u45 45) u53 53) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u3 Z956 3),(R u3 Z956 3)⟩,Z1572,Z2474,Z3420⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p71092 ok71092)
