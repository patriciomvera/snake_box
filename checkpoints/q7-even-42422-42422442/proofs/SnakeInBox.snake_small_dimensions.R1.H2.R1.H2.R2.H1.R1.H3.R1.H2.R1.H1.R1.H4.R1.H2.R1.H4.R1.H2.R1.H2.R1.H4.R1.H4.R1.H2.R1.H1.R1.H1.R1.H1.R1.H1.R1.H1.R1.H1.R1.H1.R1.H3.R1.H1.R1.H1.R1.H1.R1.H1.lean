import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39029 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 819738698689298456) (lf 286725) (lf 286725)) (lf 91276186993368266130636814) (lf 16174948497) (lf 9482770506746634698944)) (node (node (lf 114909770817677) (lf 1008900880973791266) (lf 114909770817677) (lf 114909770817677)) (lf 12483723443) (lf 9445746397716005191888) (lf 3522863)) (node (node (lf 121506572230805) (lf 139646433083426) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311917) (lf 13577380161132323242032) (lf 3260771)) (node (lf 8265006124671490523280) (lf 11806208975238779502624) (lf 68727329366109) (lf 138546787434500))) (node (node (node (lf 1368215) (lf 810733698323595292) (lf 1368215) (lf 1368215)) (lf 1450033) (lf 1777815) (lf 3293453)) (node (node (lf 29139004465157) (lf 1135002771930857506) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544503578662) (lf 1613989) (lf 3375425)) (node (node (lf 86441664369572614550765582) (lf 1117024657037197346) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557138605) (lf 9445818464107209818288) (lf 3457393)) (node (lf 1368103) (lf 9445602264933595545776) (lf 9445881521099734106334) (lf 123152148201556))) (node (node (node (lf 24740957888517) (lf 819741997224181790) (lf 24740957888517) (lf 24740957888517)) (lf 62125695672337) (lf 1810525) (lf 3424537)) (node (node (lf 12282175639) (lf 100061195714594) (lf 12282175639) (lf 12282175639)) (lf 136901614297257) (lf 136904835670185) (lf 3539273)) (node (lf 53330676293663) (lf 35738356211743) (lf 69827109511271) (lf 3391869)) (node (lf 101716705222823) (lf 180324806475844) (lf 70926889590897) (lf 5637423108))) (node (node (node (lf 11745239183) (lf 900812289282998306) (lf 11745239183) (lf 11745239183)) (lf 97318390276241) (lf 17114603743) (lf 3408169)) (node (node (lf 7969822190145161576584) (lf 1116998268757737506) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911276715) (lf 69826572574823) (lf 3424597)) (node (lf 106113677910169) (lf 140200686117047) (lf 141303956283577) (lf 92365822164996)) (node (lf 33538393350157) (lf 1810629) (lf 141304358969537) (lf 864770297587580944)))) (node (node (node (node (lf 4630618117) (lf 83568118480920) (lf 4630618117) (lf 4630618117)) (lf 91277957943850287122137102) (lf 1080987069898621072) (lf 3391749)) (node (node (lf 7674566190327676371080) (lf 1135001672419213346) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11363716799950764785700) (lf 9445746397715736690848) (lf 3473717)) (node (node (lf 121506840682645) (lf 136347495596066) (lf 121506840682645) (lf 121506840682645)) (lf 68723570810909) (lf 1657395039200706608) (lf 3424615)) (node (lf 417827) (lf 11806492703664705503264) (lf 9445872513900345131196) (lf 9371729701549977747484))) (node (node (node (lf 10268844169) (lf 85767141736476) (lf 10268844169) (lf 10268844169)) (lf 62125695688749) (lf 2023623) (lf 3408145)) (node (node (lf 99516339658901) (lf 900818886352863266) (lf 99516339658901) (lf 99516339658901)) (lf 9076653869361651925142) (lf 7449927719) (lf 3506497)) (node (node (lf 8191210140627843072142) (lf 1144050653250650146) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472877) (lf 68727597867093) (lf 3178869)) (node (lf 56628540203047) (lf 9445602263833815416992) (lf 9408965512754617893054) (lf 83565165608964))) (node (node (node (lf 95118293082253) (lf 86867056017438) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 68725718556701) (lf 3162395)) (node (node (lf 1499287) (lf 1116992771199516706) (lf 1499287) (lf 1499287)) (lf 136902151184565) (lf 200119438671981) (lf 3342667)) (node (lf 35736342732817) (lf 69823350956063) (lf 17114800375) (lf 3359103)) (node (lf 8560118009301034123428) (lf 22012305476) (lf 70926889525313) (lf 136347495186436))) (node (node (node (lf 26940249612303) (lf 92365822165026) (lf 26940249612303) (lf 26940249612303)) (lf 132503030833297) (lf 139653010940062) (lf 3522857)) (node (node (lf 155035032076315) (lf 109956800512034) (lf 155035032076315) (lf 155035032076315)) (lf 35738222026805) (lf 69826572574767) (lf 3244381)) (node (lf 123708011454623) (lf 105015911309487) (lf 9187586568371679461560) (lf 98962892029956)) (node (lf 90671650296583557193433100) (lf 6375989319) (lf 141304224751857) (lf 1008885487810920464)))) (node (node (node (node (lf 9592613182896179609605) (lf 1080947480969101336) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 131403519221903) (lf 6241820693) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 864786790262095906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363716799950764670996) (lf 1941737) (lf 3408183)) (node (node (lf 8117414155484147122316) (lf 1080987063388209186) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187757) (lf 141303419363505) (lf 3178861)) (node (lf 29139809902597) (lf 106115557171377) (lf 115457138711704186634747998) (lf 6715398563727063498796))) (node (node (node (lf 13490135177) (lf 1080949679992356892) (lf 13490135177) (lf 13490135177)) (lf 35737416622097) (lf 15101272265) (lf 3522833)) (node (node (lf 1237015) (lf 98962892029986) (lf 1237015) (lf 1237015)) (lf 106115288719541) (lf 13208400242012120989734) (lf 3260741)) (node (lf 18144022470673) (lf 139100905971869) (lf 1675407239156768820) (lf 3408249)) (node (lf 1384489) (lf 178126521409540) (lf 70927023841377) (lf 94560953057284))) (node (node (node (lf 94568470151309) (lf 1116979577059819550) (lf 94568470151309) (lf 94568470151309)) (lf 132503030849709) (lf 15101304989) (lf 3522845)) (node (node (lf 153933305790484) (lf 102261426962466) (lf 153933305790484) (lf 153933305790484)) (lf 106115288604825) (lf 1974509) (lf 3490127)) (node (lf 53328528744465) (lf 69823216672799) (lf 2039929) (lf 79171682435076)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 70926620958785) (lf 702640708988928016))) (node (node (node (lf 1225005488064806924) (lf 1144006672784883746) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 132504104607889) (lf 70925010313249) (lf 3440941)) (node (node (lf 1286173) (lf 1117002666804314146) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 61029808201775) (lf 3408225)) (node (lf 106113677893777) (lf 140200551833759) (lf 69827377979451) (lf 109958008471556)) (node (lf 90673421238059478307602444) (lf 6375989263) (lf 141304224686273) (lf 1134986279256342544)))) (node (node (node (node (lf 1630345) (lf 711654505313452060) (lf 1630345) (lf 1630345)) (lf 8781442908838841073806) (lf 12544308438262509764628) (lf 3547567)) (node (node (lf 46731190542357) (lf 1008901980485435426) (lf 46731190542357) (lf 46731190542357)) (lf 9002857885867424645268) (lf 2007277) (lf 3359035)) (node (node (lf 34636831121431) (lf 131948912361506) (lf 34636831121431) (lf 34636831121431)) (lf 139100906021045) (lf 141303419117745) (lf 3285391)) (node (lf 11611218085) (lf 141300197695665) (lf 141304358953199) (lf 100062403919926))) (node (node (node (lf 1155085) (lf 756691601501470750) (lf 1155085) (lf 1155085)) (lf 26941055115281) (lf 14564270233) (lf 3293463)) (node (node (lf 100615985504407) (lf 1144013269854748706) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719529) (lf 16712016073) (lf 3408201)) (node (lf 35736342749209) (lf 35738356244527) (lf 16712114357) (lf 3506553)) (node (lf 1333091880732508196) (lf 179227241070663) (lf 70927023808577) (lf 102258473975812))) (node (node (node (lf 43433863553039) (lf 783718697226534946) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783057) (lf 69825498701903) (lf 3490079)) (node (node (lf 6789122479188201341064) (lf 105558753935394) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594008) (lf 2072813) (lf 3277139)) (node (lf 88521357631633) (lf 106115691405471) (lf 206716307161204) (lf 819741997224148996)) (node (lf 11678351531) (lf 1712325) (lf 141304359002337) (lf 783705503086952464))) (node (node (node (lf 97316511015053) (lf 864785690750451746) (lf 97316511015053) (lf 97316511015053)) (lf 1466419) (lf 12987084341976450695200) (lf 3408175)) (node (node (lf 85835946946058649289785356) (lf 6845743138) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977645) (lf 16108085422) (lf 3514795)) (node (lf 123705863905425) (lf 1581121) (lf 17047707834) (lf 6845792260)) (node (lf 8707709976289488486540) (lf 16174948553) (lf 141303956119745) (lf 756688302966587416))))) (node (node (node (node (node (lf 17314365444) (lf 837753097467215896) (lf 17314365444) (lf 17314365444)) (lf 91277957943850287122169894) (lf 132506252353737) (lf 3162371)) (node (node (lf 114909770817673) (lf 94564845453346) (lf 114909770817673) (lf 114909770817673)) (lf 12483739827) (lf 8302034753247350751392) (lf 3375413)) (node (node (lf 121506572230797) (lf 123151745450018) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311901) (lf 1657386792662171696) (lf 3309923)) (node (lf 303139) (lf 11806492703664705601584) (lf 114852675792889672658288700) (lf 139646433280004))) (node (node (node (lf 1630359) (lf 819740897712554012) (lf 1630359) (lf 1630359)) (lf 26941189365801) (lf 1827015) (lf 3326221)) (node (node (lf 46731190509573) (lf 1144009971319816226) (lf 46731190509573) (lf 46731190509573)) (lf 11437512784544503480342) (lf 1099008067021340836) (lf 3408193)) (node (node (lf 7010483411371519295630) (lf 1135039055815114786) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557138589) (lf 9445818464106941382832) (lf 3482023)) (node (lf 30239724216359) (lf 9445602264933595545760) (lf 9445881521099733975230) (lf 131948912361556))) (node (node (node (lf 1206980094371930116) (lf 864777994168975390) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 35737416572945) (lf 68725987057749) (lf 3473689)) (node (node (lf 12282224791) (lf 1008906378532012066) (lf 12282224791) (lf 12282224791)) (lf 136901614297241) (lf 1117024664621220008) (lf 3162443)) (node (lf 18143888220177) (lf 69823350956087) (lf 69827109511223) (lf 3416479)) (node (lf 101716705222821) (lf 180324806475844) (lf 70926889590881) (lf 123151745040388))) (node (node (node (lf 11745353871) (lf 92364211552290) (lf 11745353871) (lf 11745353871)) (lf 132503030833321) (lf 15101321375) (lf 3424553)) (node (node (lf 7969822190145161560200) (lf 1135012667535654946) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7010609527555859234970) (lf 62129856897103) (lf 3473749)) (node (lf 123705863954585) (lf 106115691307167) (lf 9445854497302812360920) (lf 94563234840580)) (node (lf 59927477755949) (lf 1613965) (lf 141304358904033) (lf 900799095143415824)))) (node (node (node (node (lf 2483200005) (lf 83568521134104) (lf 2483200005) (lf 2483200005)) (lf 91277957943849737030778894) (lf 2768980) (lf 3416479)) (node (node (lf 7674638247921714299016) (lf 1144008871808172066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11363716799950764785684) (lf 9445746396616225063072) (lf 3506485)) (node (node (lf 8117288054694580748428) (lf 138546787287074) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570745373) (lf 141303419363561) (lf 3457383)) (node (lf 1351717) (lf 11806492703664571285536) (lf 9445872513899808129212) (lf 85768752709660))) (node (node (node (lf 11342585993) (lf 85767544389660) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 1630359) (lf 3440913)) (node (node (lf 10470228117) (lf 98961281417250) (lf 10470228117) (lf 10470228117)) (lf 9076626847213796245654) (lf 7986798663) (lf 3522881)) (node (node (lf 8191210140077751713934) (lf 1144052852273938466) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472861) (lf 68727597867061) (lf 3309941)) (node (lf 11745435815) (lf 1613893) (lf 2105473) (lf 85764188897284))) (node (node (node (lf 10537279629) (lf 1008893184392314910) (lf 10537279629) (lf 10537279629)) (lf 97318524526761) (lf 1567320846489067548) (lf 3391773)) (node (node (lf 1253401) (lf 1144014369366392866) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 200118633340972) (lf 3359055)) (node (lf 53328528777233) (lf 34638576148527) (lf 140204444672183) (lf 3383707)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 70926889394241) (lf 138546786877444))) (node (node (node (lf 26940249612301) (lf 1080956277062172706) (lf 26940249612301) (lf 26940249612301)) (lf 106114751733905) (lf 1843297) (lf 3244331)) (node (node (lf 102815008792731) (lf 1008916274136809506) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026797) (lf 62129856700463) (lf 3293533)) (node (lf 88521223381137) (lf 105015911243935) (lf 9445854497302006923448) (lf 100062403674116)) (node (lf 90673421238059478307651620) (lf 7449731143) (lf 141304224751841) (lf 79171682582544)))) (node (node (node (node (lf 1171593) (lf 1116976278524936216) (lf 1171593) (lf 1171593)) (lf 131404458746027) (lf 7852433477) (lf 3490053)) (node (node (lf 1220629) (lf 900815587817930786) (lf 1220629) (lf 1220629)) (lf 9002857885867424759972) (lf 2007273) (lf 3424567)) (node (node (lf 8117414157133615890572) (lf 1117015860944044066) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187741) (lf 132507191877809) (lf 3244397)) (node (lf 29140078338053) (lf 106115557171361) (lf 115457138711704186097745982) (lf 95664357359662))) (node (node (node (lf 13490266249) (lf 1116978477548191772) (lf 13490266249) (lf 13490266249)) (lf 62126769446959) (lf 16711950553) (lf 3162391)) (node (node (lf 30238650343447) (lf 1080962874132037666) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974313) (lf 16712081641) (lf 3227975)) (node (lf 35736342749213) (lf 139100905906333) (lf 1675407238955171892) (lf 3424633)) (node (lf 26940786663461) (lf 1646789) (lf 70927023841345) (lf 95660598902788))) (node (node (node (lf 1171471) (lf 1134993975837736990) (lf 1171471) (lf 1171471)) (lf 106114751783081) (lf 139103322218653) (lf 3359007)) (node (node (lf 153933775577110) (lf 1116994970222805026) (lf 153933775577110) (lf 153933775577110)) (lf 136902151184553) (lf 16175177901) (lf 3539279)) (node (lf 53330676293657) (lf 69823216607263) (lf 1693423836756623476) (lf 83569729011716)) (node (lf 32438747504683) (lf 8560262142083443769480) (lf 70926084087873) (lf 711647908243685392))) (node (node (node (lf 10035244966473436872716) (lf 783720896249823266) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 8855301943827497320616) (lf 1585337444088922204) (lf 3457325)) (node (node (lf 33537051025421) (lf 1135017065582231586) (lf 33537051025421) (lf 33537051025421)) (lf 68723570860085) (lf 69826438094895) (lf 3440993)) (node (lf 123705863938193) (lf 140200551768223) (lf 140204713140411) (lf 123151745400836)) (node (lf 6936768500368374268044) (lf 7449731087) (lf 141304224555201) (lf 1143993478645301264)))) (node (node (node (node (lf 1237135) (lf 756690501989842972) (lf 1237135) (lf 1237135)) (lf 8781505959783715651726) (lf 1827033) (lf 3383707)) (node (node (lf 29138736029701) (lf 95664357097506) (lf 29138736029701) (lf 29138736029701)) (lf 1499191) (lf 1941669) (lf 3440955)) (node (node (lf 52229017165847) (lf 136347495743522) (lf 52229017165847) (lf 52229017165847)) (lf 103916399599773) (lf 9445818464107210014928) (lf 3375473)) (node (lf 12148088997) (lf 141300197695649) (lf 141304358887647) (lf 102261427126330))) (node (node (node (lf 15944059559941) (lf 774706000279388190) (lf 15944059559941) (lf 15944059559941)) (lf 62125695672361) (lf 16711884953) (lf 3326231)) (node (node (lf 10671562903) (lf 864791188308672546) (lf 10671562903) (lf 10671562903)) (lf 106115288719513) (lf 16712016041) (lf 3424585)) (node (lf 53328528793625) (lf 35738356244511) (lf 16980549813) (lf 3539321)) (node (lf 162730472685604) (lf 1646791) (lf 70927023743073) (lf 105557411512324))) (node (node (node (lf 43433863667727) (lf 810740295393411106) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607919) (lf 53332689936415) (lf 3227941)) (node (node (lf 7969714099905612644488) (lf 1008911876090232866) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550665770) (lf 16980484269) (lf 3293523)) (node (lf 106113677910173) (lf 140200686117051) (lf 206716776947830) (lf 86868263944196)) (node (lf 12483657899) (lf 1810641) (lf 141304359002305) (lf 810727101253828624))) (node (node (node (lf 97317584773263) (lf 900814488306286626) (lf 97317584773263) (lf 97317584773263)) (lf 32439284441139) (lf 1585337444088922144) (lf 3440943)) (node (node (lf 85837127537679366701088780) (lf 131948912164898) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221977629) (lf 17047609518) (lf 3539297)) (node (lf 123708011454617) (lf 35738221944865) (lf 2072701) (lf 123152148201476)) (node (lf 8707709974640019669132) (lf 14027399313) (lf 141303419248833) (lf 774702701744504856))))) (node (node (node (node (node (lf 1409392645) (lf 864774695634092056) (lf 1409392645) (lf 1409392645)) (lf 91277957880799342247591950) (lf 123709085524113) (lf 3195139)) (node (node (lf 114910844690577) (lf 1080958476085461026) (lf 114910844690577) (lf 114910844690577)) (lf 1482805) (lf 9445746397716005191840) (lf 3391797)) (node (node (lf 88521223348365) (lf 6845792290) (lf 88521223348365) (lf 88521223348365)) (lf 33538661785629) (lf 13577380161132323242032) (lf 3342691)) (node (lf 319523) (lf 11806492703664705601568) (lf 114852675792886373586534460) (lf 783705505234534416))) (node (node (node (lf 1630375) (lf 864776894657347612) (lf 1630375) (lf 1630375)) (lf 35737416622125) (lf 2023647) (lf 3162383)) (node (node (lf 46732801187861) (lf 819754091852234786) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730988573316399126) (lf 7986864231) (lf 3440961)) (node (node (lf 8191075032088930599054) (lf 1144046255204073506) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472885) (lf 9445818463007429755056) (lf 3506545)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 9445881521099197104318) (lf 136347495743572))) (node (node (node (lf 1206988890464952324) (lf 900806791724810270) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 62126769446953) (lf 53332555767837) (lf 3490073)) (node (node (lf 1302679) (lf 100062403674146) (lf 1302679) (lf 1302679)) (lf 106115288703145) (lf 1941613) (lf 3244363)) (node (lf 35736342732825) (lf 35738356146207) (lf 66528440279095) (lf 3441021)) (node (lf 128105521160329) (lf 180324806475844) (lf 70926889590849) (lf 6845382660))) (node (node (node (lf 95668115996815) (lf 92364614205474) (lf 95668115996815) (lf 95668115996815)) (lf 106114751766673) (lf 140202833862815) (lf 3457321)) (node (node (lf 1269787) (lf 1144019866924613666) (lf 1269787) (lf 1269787)) (lf 9224227824150620029098) (lf 62129856897071) (lf 3490133)) (node (lf 106113677910161) (lf 140200686117039) (lf 9445854497302812360888) (lf 94564845453316)) (node (lf 59926672416781) (lf 1810573) (lf 141304358904001) (lf 79170071969808)))) (node (node (node (node (lf 4630683653) (lf 1008889885857431576) (lf 4630683653) (lf 4630683653)) (lf 131403519221927) (lf 6241820741) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 810743593928343586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363716796102272647188) (lf 843811) (lf 3522869)) (node (node (lf 8117414157133615939732) (lf 139646433132578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714830349899919687724) (lf 132507192074449) (lf 3506535)) (node (lf 29140078370853) (lf 141300197744825) (lf 9335178535360133824700) (lf 86868264337438))) (node (node (node (lf 13490069641) (lf 1008892084880687132) (lf 13490069641) (lf 13490069641)) (lf 26941189333009) (lf 2023575) (lf 3457297)) (node (node (lf 12080840853) (lf 98961684070434) (lf 12080840853) (lf 12080840853)) (lf 9076653869361651826838) (lf 7986798631) (lf 3547567)) (node (lf 1318945) (lf 103915996946589) (lf 66528305913909) (lf 3252619)) (node (lf 12282306727) (lf 46734143692805) (lf 70927023841401) (lf 86863700541444))) (node (node (node (lf 11611021453) (lf 86868263976990) (lf 11611021453) (lf 11611021453)) (lf 106114751783085) (lf 1567320846287667228) (lf 3473693)) (node (node (lf 1261025489527685140) (lf 900822184887795746) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280873) (lf 200119438647340) (lf 3440975)) (node (lf 53330676293661) (lf 34638307647519) (lf 16712130743) (lf 3441023)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 70926621089889) (lf 139646432722948))) (node (node (node (lf 10035244966473436872716) (lf 1116985074618007586) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 132504104607913) (lf 53332690051105) (lf 3375405)) (node (node (lf 12483526811) (lf 109958008471586) (lf 12483526811) (lf 12483526811)) (lf 35738222026781) (lf 69826438291535) (lf 3318163)) (node (lf 106113677893785) (lf 140200551866527) (lf 9445854496202495295672) (lf 102261426962436)) (node (lf 90673421184014633310388236) (lf 5302181903) (lf 141304224751809) (lf 1080943082922590224)))) (node (node (node (node (lf 1237129) (lf 1134990677302853656) (lf 1237129) (lf 1237129)) (lf 131403384971407) (lf 5704818709) (lf 3514795)) (node (node (lf 15944596496389) (lf 95662746484770) (lf 15944596496389) (lf 15944596496389)) (lf 9002839869819446395028) (lf 1908933) (lf 3473719)) (node (node (lf 1302559) (lf 1135030259721961506) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 141303419314385) (lf 3309933)) (node (lf 10773132750418941878306) (lf 141300197728441) (lf 115457138711701987074490430) (lf 95664357408814))) (node (node (node (lf 92919001391241) (lf 1134992876326109212) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688721) (lf 15101272217) (lf 3211543)) (node (node (lf 152835740385303) (lf 1116991671687872546) (lf 152835740385303) (lf 152835740385303)) (lf 101717107974297) (lf 16175145161) (lf 3293511)) (node (lf 53328528793629) (lf 1564735) (lf 16980582645) (lf 3449251)) (node (lf 1333091880732508196) (lf 56630151028807) (lf 70927023808625) (lf 98959536439300))) (node (node (node (lf 25840603766799) (lf 1144001175226695710) (lf 25840603766799) (lf 25840603766799)) (lf 97318524493969) (lf 16980353181) (lf 3440927)) (node (node (lf 153933775577108) (lf 900825483422728226) (lf 153933775577108) (lf 153933775577108)) (lf 136902151184537) (lf 16980517101) (lf 3162451)) (node (lf 53330676293649) (lf 106115691405495) (lf 1693423836756623476) (lf 85768752300036)) (node (lf 1342104577746755618) (lf 8560262142083443753096) (lf 141304359002361) (lf 756683904920076304))) (node (node (node (lf 1225005489071464462) (lf 810742494416699426) (lf 1225005489071464462) (lf 1225005489071464462)) (lf 8855301943827497320592) (lf 1585320401457348640) (lf 3522861)) (node (node (lf 51129237069837) (lf 1144024264971190306) (lf 51129237069837) (lf 51129237069837)) (lf 68723570860077) (lf 140203907735727) (lf 3473761)) (node (lf 123708011454621) (lf 9371810785588751548574) (lf 17047716091) (lf 6845743108)) (node (lf 8707709976289488486564) (lf 12322920488879339913230) (lf 141303956250849) (lf 702645107035439128)))) (node (node (node (node (lf 1368207) (lf 774704900767760412) (lf 1368207) (lf 1368207)) (lf 8781505959783715618958) (lf 1777863) (lf 3178765)) (node (node (lf 46730922074117) (lf 1080959575597105186) (lf 46730922074117) (lf 46730922074117)) (lf 65424633258007) (lf 2007237) (lf 3326269)) (node (node (lf 52228882915343) (lf 138546787434530) (lf 52228882915343) (lf 52228882915343)) (lf 139100906021037) (lf 9445818464107210014896) (lf 3408241)) (node (lf 12148121765) (lf 141300197630113) (lf 141304358887615) (lf 136347495743566))) (node (node (node (lf 24740152582149) (lf 783713199668346910) (lf 24740152582149) (lf 24740152582149)) (lf 35737416605713) (lf 136904298930329) (lf 3375385)) (node (node (lf 12282175639) (lf 900819985864507426) (lf 12282175639) (lf 12282175639)) (lf 136902151184567) (lf 15638012073) (lf 3457353)) (node (lf 35736342749201) (lf 69823350956091) (lf 138555110105268) (lf 3187075)) (node (lf 162730942472230) (lf 1646665) (lf 70927023743041) (lf 109955994894340))) (node (node (node (lf 1215997190170869775) (lf 819747494782369826) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 132503030849681) (lf 69825498701855) (lf 3326245)) (node (node (lf 7969822190145161576596) (lf 105559961894946) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550665754) (lf 1941677) (lf 3342675)) (node (lf 123705863954589) (lf 106115691372719) (lf 206716776947828) (lf 1134993975837704196)) (node (lf 12483674283) (lf 1941713) (lf 141304358969585) (lf 819734300642787344))) (node (node (node (lf 114909770817679) (lf 94563234840610) (lf 114909770817679) (lf 114909770817679)) (lf 102816619602099) (lf 1585337444088905760) (lf 3457327)) (node (node (lf 85837127663781805736230924) (lf 136347495546914) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311925) (lf 1974385) (lf 3162467)) (node (lf 123708011454609) (lf 70922862567473) (lf 68727731888189) (lf 131948912361476)) (node (lf 8707709976289488437388) (lf 16175079633) (lf 9482770506747171700960) (lf 783709901133463576))))) (node (node (node (node (node (lf 2483134469) (lf 900803493189926936) (lf 2483134469) (lf 2483134469)) (lf 91277957943850287122169870) (lf 132506252353681) (lf 3227907)) (node (node (lf 6493974569610265067656) (lf 1116987273641295906) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363464594523139899412) (lf 9445746397716005126304) (lf 3424565)) (node (node (lf 103914654638229) (lf 131948912214050) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810925) (lf 1657395039200722992) (lf 3359079)) (node (lf 352291) (lf 96718788228421268288176160) (lf 9445872513900345131228) (lf 79171682942992))) (node (node (node (lf 891803995751956616) (lf 900805692213182492) (lf 891803995751956616) (lf 891803995751956616)) (lf 26941189365777) (lf 1826967) (lf 3375377)) (node (node (lf 46732801122309) (lf 864790088797028386) (lf 46732801122309) (lf 46732801122309)) (lf 7010591510958326464662) (lf 7449927751) (lf 3473729)) (node (node (lf 8191210140627843104918) (lf 1135043453861691426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 2007157) (lf 3539313)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 9445881518900173848766) (lf 79167119032324))) (node (node (node (lf 1206988891270283277) (lf 86866653364254) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 62125695639569) (lf 68725987057693) (lf 3522841)) (node (node (lf 12282224791) (lf 1080963973643681826) (lf 12282224791) (lf 12282224791)) (lf 106115288703129) (lf 68727060930605) (lf 3293515)) (node (lf 53328528777241) (lf 69823350956079) (lf 69826975162423) (lf 3539325)) (node (lf 6789194545579406164104) (lf 22012305478) (lf 70926889525345) (lf 131948911804420))) (node (node (node (lf 1187857) (lf 1008898681950502946) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 17114587295) (lf 3506473)) (node (node (lf 32437673631771) (lf 109956397858850) (lf 32437673631771) (lf 32437673631771)) (lf 1548349) (lf 69826572574799) (lf 3539285)) (node (lf 123705863954577) (lf 140200686117023) (lf 9445854497302812229816) (lf 95664357097476)) (node (lf 59927477723149) (lf 1062970472298741900) (lf 141304358772929) (lf 79170474622992)))) (node (node (node (node (lf 4630814725) (lf 83569729093656) (lf 4630814725) (lf 4630814725)) (lf 105015240155279) (lf 7852499029) (lf 3457285)) (node (node (lf 7674638256168252850312) (lf 819750793317302306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 93091568025196665124454420) (lf 23757373474) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 123152148201506) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187765) (lf 132507192074417) (lf 3539303)) (node (lf 24741763391493) (lf 141300197744817) (lf 9445872510601273245884) (lf 86868264386590))) (node (node (node (lf 11342651529) (lf 85768752349212) (lf 11342651529) (lf 11342651529)) (lf 62125695688745) (lf 1108007568620961942) (lf 3490065)) (node (node (lf 12080873621) (lf 1008905279020367906) (lf 12080873621) (lf 12080873621)) (lf 9076653868811560468630) (lf 6912794663) (lf 3227973)) (node (lf 18144022470681) (lf 139100905971885) (lf 68727329169461) (lf 3375481)) (node (lf 12282355879) (lf 178126521434181) (lf 70927023841393) (lf 92361661366276))) (node (node (node (lf 11611119757) (lf 1080950779503984670) (lf 11611119757) (lf 11611119757)) (lf 97318524526737) (lf 16980386013) (lf 3490077)) (node (node (lf 1261025489527685140) (lf 102260219002914) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280857) (lf 16980517101) (lf 3457359)) (node (lf 35736342700049) (lf 69823216672815) (lf 17114783927) (lf 3506559)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 70926621089857) (lf 684626310479413264))) (node (node (node (lf 1224996691971784716) (lf 1134999473395925026) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 132503030800529) (lf 70925010329633) (lf 3391789)) (node (node (lf 12483543195) (lf 1080973869248479266) (lf 12483543195) (lf 12483543195)) (lf 68723839311931) (lf 69826438291503) (lf 3375457)) (node (lf 123705863938201) (lf 105015642808479) (lf 2056315) (lf 105559961894916)) (node (lf 90673421238057828838834188) (lf 7449862223) (lf 141304224686305) (lf 1116971880478425104)))) (node (node (node (node (lf 1368201) (lf 1143997876691812376) (lf 1368201) (lf 1368201)) (lf 7010555477762724118670) (lf 7852433429) (lf 3522821)) (node (node (lf 29139004497941) (lf 95663149137954) (lf 29139004497941) (lf 29139004497941)) (lf 9002857884217955877012) (lf 1908901) (lf 3506487)) (node (node (lf 18144022421519) (lf 1144037459110920226) (lf 18144022421519) (lf 18144022421519)) (lf 103916399665325) (lf 132506789224625) (lf 3342701)) (node (lf 99517413531813) (lf 106115288670369) (lf 141304358985951) (lf 98962892242996))) (node (node (node (lf 900812294652559497) (lf 1144000075715067932) (lf 900812294652559497) (lf 900812294652559497)) (lf 35737416605737) (lf 16711885001) (lf 3227927)) (node (node (lf 10671562903) (lf 1135006070465789986) (lf 10671562903) (lf 10671562903)) (lf 136901614297269) (lf 16175145129) (lf 3375433)) (node (lf 18144022437905) (lf 35738356244535) (lf 139104933028021) (lf 3473785)) (node (lf 1333091880732508196) (lf 179225630408775) (lf 70927023808609) (lf 100059182284804))) (node (node (node (lf 43432789811215) (lf 774711497837576226) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849705) (lf 1826911) (lf 3473695)) (node (node (lf 119309428072601) (lf 105558351282210) (lf 119309428072601) (lf 119309428072601)) (lf 136901614182553) (lf 16175177901) (lf 3227987)) (node (lf 88521357631641) (lf 106115691405487) (lf 1693423836756623476) (lf 1116978477548142596)) (node (lf 102816082665643) (lf 2703438) (lf 141304359002353) (lf 774698303697993744))) (node (node (node (lf 1225005489071464460) (lf 819749693805658146) (lf 1225005489071464460) (lf 1225005489071464460)) (lf 8855301943827363070096) (lf 12987084341976450695200) (lf 3359023)) (node (node (lf 51129237020685) (lf 123151745400866) (lf 51129237020685) (lf 51129237020685)) (lf 68723570860061) (lf 17047617775) (lf 3490145)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 16913490106) (lf 131948912164868)) (node (lf 8707655931444491223180) (lf 15101206729) (lf 141303956250817) (lf 711652306290196504)))) (node (node (node (node (lf 1630351) (lf 783712100156719132) (lf 1630351) (lf 1630351)) (lf 8781505959233624260750) (lf 2023641) (lf 3244301)) (node (node (lf 46732801155093) (lf 1116988373152940066) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579116744491030) (lf 2007205) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 139646433280034) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021021) (lf 8892402629997261095088) (lf 3441009)) (node (lf 98967590600869) (lf 7121298999747529801888) (lf 140204578824383) (lf 138546787434574))) (node (node (node (lf 24740957921293) (lf 810734797835223070) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446957) (lf 1117015867454455960) (lf 3408153)) (node (node (lf 1253527) (lf 100060793061410) (lf 1253527) (lf 1253527)) (lf 101717107875993) (lf 136905372803241) (lf 3490121)) (node (lf 53328528793617) (lf 35738356211759) (lf 2023543) (lf 3219847)) (node (lf 162730942472228) (lf 180324806475844) (lf 70927023611969) (lf 5234769924))) (node (node (node (lf 10671497359) (lf 864783491727163426) (lf 10671497359) (lf 10671497359)) (lf 106114751766697) (lf 69825364353055) (lf 3375401)) (node (node (lf 7969822186296669536392) (lf 1080969471201902626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178115550791936065562) (lf 1957999) (lf 3391829)) (node (lf 88521357598865) (lf 106115691372703) (lf 141303956299961) (lf 1144001175226662916)) (node (lf 1417261) (lf 1712269) (lf 141304358969569) (lf 837748699420704784))) (node (node (node (lf 114910844559503) (lf 94563637493794) (lf 114910844559503) (lf 114910844559503)) (lf 12215287987) (lf 123710025179345) (lf 3506479)) (node (node (lf 88521223397525) (lf 138546787237922) (lf 88521223397525) (lf 88521223397525)) (lf 35738221912093) (lf 1657395039200723052) (lf 3228003)) (node (lf 8265006124671624773784) (lf 70922862567457) (lf 70926889558125) (lf 136347495743492)) (node (lf 1433647) (lf 15101206673) (lf 9482770506747171569856) (lf 810731499300339736))))))
set_option maxRecDepth 524288 in
private def p39029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24dc1e44b23864a0ea2590c68505212c7e024809092cb25941c54b1d84d6023a58dc2911633269c31f4b1782660bec1c54b158e3e140a4bfc93701a9182e4bf81be8c13182c30480109627006c00a808e962303b4092474996020f1a35ec7230d79042e085810f065a02b230dc61b0e912c3e30c8646961b030c4de4b0b829e034a584c2b501b9191637c8644958f0ff45634b0789120f6c2424b058b7a139c2834b038022261c31f4b0193261af257fc665037d18be2de8349158a0e2230ac04d15ed0b960eb82e48c1b1c7c392860d0c2a198c3178afd837e001c03b4afb837a2994104496592ca190257cc07513f30fcc283468593f21a1257bc061049e022a57ac18d05f20a424e4c9c90cc52bce4e5850695e3012404347438d0a1d0c330464b81fa192c1c24aef8a8a1552576c73b0aa92bae2a281a70aaa2ba64ca81bc8ccb1c8c3324adf95be1a92573c2c3017a038256fc60d15bd2b96511850695c7186c38384b095c3138c5684adf8cc606f256ec5fb091526ae0d3834113552b6e227848a95b30d041c44ad78bd6114c2454ad588aa1632569c62f037e185433347418e861d024e7c9cf0d9526ae4d582a295a312c428389cf0e0d2b3e0de8acd8962197c3a587069597254c03b4ac987ee2b1e228848a958b1654561c9450d412b064b381be957f0d8c10e4abd89a6147a55dc167011d2ae639b8a210a0d2ade05e8a7686ab0d541404ab58096265a559c51f0a4a2ac62f284fa955f013413884010121284e5098468955b013413289969557018412c89e307be023a554c253154f06ac0e74aa58e7615724e9c2d713a52a8e1ec83d0954315242174a9f8a7215b254ec04b01112a6e256855a9533075c54bc04f03f12a564b381b6952711441f34a91809a09840454a8f85f207a2546c26f039d2a2e3068640951317c42924a87869a0802542c97b08f52a0e0d581c68e931d242ca4a8189ae0f9a53fc2d701bd29f62a4856a94f711444e24a79898a0f9a4c1c9830ab929de1ae82ac8cdf19bc0f64a758bda29ce29a856c94e30be45354a6f8b56148a4c2c60d130919be33787430e3929b617f8a6b871625bc0f447338c1a1cca534c5fb0911299e397868f8e961a3a532ca150cbd19de33b874b0cd91cce399855c94c7103423e498f931e01ca52ac25714a9298622784808cb3185432c4a5f8bc613ea52ec1d703e9296e22186df8c161b7c20c4a59811e0f7c0434a5784aa29560d581ca94a713942834a518ab61cee30c873a949f10d40704a4d88a6163a525c2d701c129261a28200948f11842404a458712260c2aa464f8c2a193a521c26f0a4929062ae89fb08f928fe0598545019e156c32286f90e7128f60be8a3b84d6024251cc62f0df21c924fac9f5070928de39a8692946b01cc187c6150c5d0a5614c8295061e0a0a519c9d70e3d28c61028a2f942a189a516c62b0c5a183430887330dea287a515c5d10ab928a625d81d0944f141c512ca210d4d288e37a8a218e461c8250fc5cd143b11f450dc40f0ab9286619381fc942f01840d780268cfb184433e4a158e9619da509c361055928460bb82bb01b1282e0bb8a0a941f05dc4da4a0d8ba20d141c44a0b85760382504c5c1140f14a42ae4a0582ee03624fec9fd08f528062e68a010ab612942558a038a0e272c1df4a018e661cdc30686110e3e1af428384a7077d27fe2ae84190e621d0c36f445d88ba11ea4fec55b13f7275c37949f98e861cc24fbc31103b927d630c86aa8a6f14dc14c49f38a121c9e30c872693e31d2c39749ed93da0f324f7c321053127b624a83d293d717344f4c52d0ab9279e1a085d30711279626a8455138d25861dd896093c7018412c808693c315142ad49df882e15724eec47d13b71aa44ecc6f90ded275e39a8732935f19f44d7838893570e244d5868e92db0b1c071c0e308420362325c96d0c95275617e838293a705e407049d18a0e19dc4e7c74b0e3527360b8802d010d24d649a866493971aec4e4c7350e3d271e19885370b1d27160b983ff0915270e0ae8465090927061fc83b3079d26fe13681ce937b0d7c15649bb85a203824dcc5e708c212124dbc11302160c7c07749b588760b5407049b3870226c631689af8e461a9a329c74b0ca526b621b83ca93571d2c35049a98216044c18980ee8d471a8c4d3c7430d09269625d89a38a7215a24d0c569093e07324cfc1ad0559267603a83f50c4e1d2c365499b80de254c1e3499988f6257403a49978122004c04649958cca264e391873693230914284498f8c5226363a1866e931701dc4c4c0110c52261e3a18608930b1ccc2ad498392ca1cca4c0c3250be216224bfc3c512fb199c35fc6f90d7d251e4a3859492f7186437d497984c6065c0fe49778e4618b24bac64b0e861bc24b9c3f112e300ec037496f8cde25b63a186a292d70c942f8858e92d3025406a49678cc6259639a86a492c700cc1e7496188720f324afc47d12bb18b439186f492b705341c549598bde122a4abc07512ab0f0c4a9c6bb12a31cd4315494f83722536315894b8e6a198a4a4c7430c9525064a0847c8d331d2c34c49478dde25163a587488ce7184433949438e4619324a0c6410e6a1bca49fc3c9127b1bcc49dc7350d7524e606889378d7a24d639186429267086410e835703b524c611f8508925f08cc496c4eb0a0d) (ReplayFast.packedGroup 6 0x1b0662c8c670b8623fa30ccba10b5617c463387750f2e1e7c1d6852d060e0f2414886190d81319e5d08c5918c20eb445f83c918cb2c044f04c6198b21efa35dc6bb07911e7612f819903a10b863bb82e118b220243ce8c6098b7316c27f4c638a6a1592630c8e718a726a43b94c4f98b223f2579c1c7092e073a4d4cba118b21efc3f28941875a02740a88b2e8f3b1e743b948e798b2239a3cec26b14b23164170805f101221f415c82c505a602b43ce804b13520f6c51d479d97422bcc3ba878d0f3a1e2c04a813b0b9a11144a080d495e7316447e85cd18b21efc45f8829108e0254579487d84d6296443e8c5295e7051c51f4a31946201d247bcaf307910b8662782d105c202fc55489b518b223ec3c288f698bf06b460689bd00c91e16110878503a206643b142e185c2088425d88f698bb052c0394c5b8e4a1afc1e448f78ee6316447b88fa85c31ddc62782d1017e038420e84bb01c621f40138497092612440d582e10ec61e143b988f791ee3166000848d0ee923de5d088f911ce1efc47e83ad14011dce3b9800111ed1e1612082290f090b8617080af18af0c9c62ac04f03f90b86190839f03ea0a4c17081dc989f0b446278c528eef1ddc00088fa98a709ac0e78c51803a2962627c2d104d6296443ec01d092e071a3b1c763000221f2626c32103f92d8e516807686ab0ab41aa82aa8d772d8c35d4c4b866a16ac1d2439987fe10d407080db058e02bc02589c507320242624c367024d311e02a8072988b0d741cf4c438bf62fca620c6450e492e5e03a895d08e90c462188b9683e70c440eb81f28e4315043904c3f8a822b3a61ec32704be044c0fe81970159198e61c80710c561cd433186bb037e30ee00783c89873001c00481bf186f25f41e44c3588c603145b44aa785a612ec5534c33801a00145c84af180c20984578495392a601c2618ca330a0130be029807086d70dac139410b8092042a307c7230c1d30b649b83c69857183c0084c299602156a613c03900e5190632087350c5601d2612c4b907a1308e1ff846300be120c1f280889843118c5f34c1f896e066452a4c1d84fa0a5a60dc04b017e036c07082cb015d2b562b98ad4983311845834c1781820afc0704c15809e044a609c093022530462fa8ac6961f066c0574afb868a2bea37dc6fb161e0352607c1ad01920b0460781cf083a01ec6064c0f8a9a268616089a096f70b045bd4c0d835a009a605c4b704ae295424d85249813190c06a4a47889e291a1e9c3bb07a5301e1958c0588aa044a601c4070119300626b89f697ff14d425149c588a227145fec41b090d2fee1b3832b07452fe6353838097ef02ec0b08bd297eb05ec06e8427160d27de0fb89f703f90a5629c829497e712dc2924bf1954a191a5f7c46302d212223a3c6ad0e8d2fb622784d507cd2fae228815d090d2fa629f842e97a305745e84be788a205742414be588c605742424a138a9a10bc4de8a1297c717dc2924be18a922f7e29a856297bb153c5d94b1188c605a45e8812906b22c425edc661037d2f6600381be9703097c5c04bd785aa17dc259856a977f10d40bd89b98bce11845df89b897ab05b405480dc97a7119c5e94ac982ea2b225e9c36702512f4621883f708a2118c2414bcf8866118c2174bcd88c210cc2174bcb896e09b40e44bc986422f1e0ce81fc978b118c0944bc38a72128a5e0c35d04391c8627085b50e42141a5dfc3db09112ef61568217055e0acc5ddc1d705012ee6219856a976310d45d84bb7809611440b98112976b15cc2c44bb388622ec6230842e8d0f1cd43434b9983322e625d7c363073d2eb611a84e90a0d2eae1a18384975317d45d3c4b30a492cd626d8b34974b177427a851c97470b3401581d097430f5c36286d78e5a1b5c2054b9f88ce0dcc0944b9d80ea28bc1044b9b883a009a541c24b15052e6625b826303a12e5e01983f7077627b25cac13700e92e4e01d8b91928601da529ca5311292e3e1768386971b20a447b8b8b888a053423e4b89888a11f2565cacb078d2e1e38d86b70e5e141c25384a5170b0efc2098552948710045214b838a3a0f742914b81832e07225bfc05916fb00f4038494392a60f22316c62d060611244a180fc96f715342b54b798a9a2dde21d856a93630e244d880748d270a8c10486930e6a19ea5bac15716912dce0d5806304392dc64ae80768def1be437b847a96b30a8c2588b590d292dbe1198388939f016411a83f5139e141a5b6c4f704392dae05b8b6986c6018c09449f183521c1e258855b13e21c1a5b3ca670ab52d9653382a096c71cd4379847c96c324dc1e24b5f837a2d764be83c696b717442ad4b598e461c2a5abc4ef0b29264e2e685068e431c844c9855a966f2cdc1fa4b5595e60f1a5a9c05f15392d4605c80d8969f13ec28f4b4d846e2d2e180838a969302a406c46118c221c8428449f5829a0bec4fa4b47939206fa3a6c74d0b2927d623d89f50df52d1619f81a3045606d44b38380968706fc49ac93501a9288e51185048c3318643464b4180be296259fca3309fd2cf601f81e896770a2434285568e831d043784b39828e111c23b4b378d961d2c35b4b35865207f2599c6190d812cc606a895180ee25443204b2f964a03524c3c011130e1ae2596c1a1004d2cae23e897592ea03f2594c6f108f92c9e19f8380964b)) (q (ReplayFast.packedGroup 6 0x32ec67b88e7143a271c11088f90c323344318866900ee001c01e876304c60944431889519ff06940dc4cfd8a6a17a42c3858f0ac60c7c2a48578938f2e8465d8cf711ce0eb462c89c711fa33ec66588d699f7316447c4cf98ae603ba4e3cba119ee239c1d684d118b210ec25983c912761bcc23e8441088a110c41488ff0a6a17a429289c70ada163c1ec82d70666067c2514a1d98c22e8467b88e7075a1dcc05f8c59143a313c21d82d5096617dc06e856d14ea024c2938b29088623fa67bc3bb0062270250ecba1075a0f2449d86bd0de61cdc50e4b4384422e8404e8c5904ce09b43b18863031e2d0a65dcba118b2202404e8cbb11fa33d606a864712f61cec50e4cf3974233c61d68cef813a2cba65dc4b319762e84676c09d19a2191c06a4be389662f8a675c3ad0d7533a637d847a99cf02ec5e94ce38a9213ea670c4bd087233840e84c63883e318a587c03504de10ec16b8b0f03a210b424f8ce299cb066c29d84cf0945338e16b85688e1714d43854ce18942066c057842b01bd337e21b856299bb11f43798a8b13ae277a66dc1991669277e4ef80d499b30ecc1fd896099ab00a40bb8aaa999333546644cd787761c3e1d9802d09721c3a66ac411082a1aea669c19914ad3346599897b14c60f22661c32b19852c3e259826f05ae074458780de999f12dc015826f1486147c045801f00c213ec2cd8599085d1b0613884d1096e00ac521851f0bca13ec360839b155133361dd802d1381290620684131481332e6608c81081e11f2664c0d50c86191c35e873b07920f1c20984ab0ab1331e2a48562998b09c45f14cc388aa163a660c6f50de61af44eb83bf0956156a65fc5d10822105c23e89fb145532f60b082e09977239c4d6c3bb07660fe44d64bc383362f0a65cc94d037932de2b2841f0ad9106620c87390ab132d62188bf4996709c40b8808c8db302646568c9a8ca31b6432880fc9963063c5edc60917b532be0be85f909152d260b58b48995b1b7c31f4cab88aa2a02654c4351841329e026899698ef02fc0bc802901c202fc0bc8029059e31da652c4511501325e0b88c9699471af41e44c2382ce308a650c05f02b2022264fc0bf0052283a64ec33f04012afe0318abe85c300bc1704c9b81320352517ca2f040d32661168074992f012c64ac40104e2265a649c2d30bf215aa648c14f007a08f45984a81809e2a02647c04b190532361ff89c4991713545f94c8980560b824aec95d00dd321e0df855d044216ac1d44c8588760b3c06e4c83880209bc4cb4c8187922c045154c7f888a2ca636f8b289547014c596496d82da25b21e9caa307a531f61f083db12c131ee314807098f317142ae4c77815e036a63ac2cf0876159a639c02b017e05e4638c2cb01c131be2a0855a98db09a42904c6b831e1822634c0bf13a5319e0a780d4985725dc03b44c18066130210cc013002e08625fec23903712fd620184b5079525e605980d0880b10c4202802d07760f323a5c0490e7f0cb40fe473d8b9e157239acbfd09151cb60aa824300ed1c8e02f8bd28e3309140a98b428e1f10dc1e8470d95160352260c43709820f42385c5e90ad91c260bb82e08e0b0cb44bc4703815a0442380c2450dfb069c0de46f981760492376c41f08520f4234fc36108c2153c2d3469d8d3e1a7232ec69f0cb9188e34f86228c771a7c31d46d18dda1b42361c6ed0d85188637686208c731bb431c46b58dda1ad2375c6ed0dd51b8638c86e08d631c6435846dd8e5a1b72001c72d00051abe39686ae8cb71cb432d46378e5a18da359c72d0d65181639f86048db71cf436d46cd8e7a1b32309c73d0c25180e39e86028c931cf432446258e7a1892319c73d0c651ab635686fc8db31ab436c46c78d5a1b1a20cc6f908310fd637c83f48c0f1be430344b18e4612c2365c7230d951bfe3918c2a8dcb1cd437246d38e6a1b4a362c74b0d8912c638584b08dfb1c3c25846e78e1a12c2372c7090961123e382848e8dc71c0c24746e18e02123a36ec6ff091d1b6e37e848e88331b9420c46d98dce106236ac6e308311b4e370841888171b7420546d18db6102a367c6d908151b3636a840a87eb1b441fa46cb8d9e0fd2364c6cd07e91b1e36983f48d8b1b2c1fa43d78d920f5a361c6c707ad185e36283d68c271b0c1eb40118c2e0042303c6130021000e30380028c0b181400146038c06000a5dec24b17790e660bd839894270af450949f18a8a27c25f6c43517e92f362a48bcc941b050450649e78282279a4adc5d112b52f5612181be938b05cc4e249d3806a274a55bc2bb156d07ce12681f297030ff45f64b71858a2e025b5c2c717a92d8e0b08b6a938312d44e049618062258252bc02b14ad269616689a4832b060c0ca4b4f817e1e32581c1d304091efe58180d48f2f0d8c091478d887203823c3cb7108f91e1625e8ba1155231643ce83b30ee61d8c1dd89c1079e0f441fd8439086e20243bb8785189e316430c81510f7e00f45b1461998b21f92215c42108560f42307c0110c1e1cda170c2e111ce1dcc62c86191012134425b826d0f0e290c4d447878bca26a4360c4d108022aac5a74619896e09b416880bf0f3a2bcc55480e303a226d43b181a118a200740d680930316066c0578c4f0c322e0c1d483a709be13ec195833517a61b043c987870f1a089c09f80551739) (q (ReplayFast.packedGroup 6 0x2fc1de83ad07920b8449d88630e3e091c2838a5309c2018c4d4cbd312011e165d08773023a1ddc62c8c610c321acc47e83b7101202fc30987110f0a239c1dd83b3006210e41e884bd10c626a44f94c4f888a00ec3c349f3848e17345208a2d165201dc003803d037e13344f986689353024c05380df058e22aa3c2cba10ee604743bb8c5918c233ec30c86b311fa17341db8809077a0eb41e4893b0d7a1bcc38f873708fa103c676855302da12941708507048e218a359cba10ee604743bb8c59076e202405f8cfb18c210ec16a8be11996239c1d683c912761bcc38f86b308fa11cc096813f08ae0b84423886316d2091c52946b38b5616ec2e3890111fe152429a8566876f31845d0809d0ee633ec30b86370d6604743bb8c591352239c1db83bb0766313c47e85cd0f0a18641fd802d079e0f3425e842110c6285c06a80d1025a04ec55580b5112a13944f84a178c86191c332873b0ab6151425688bf037a285c11788948f0b2e846308c59023a1ddc62788fd013a1dcc0a8878510c6091c06a8a2d00ee32263218aff800e2bfa3c2cba10ee6054408e877718b2318462788fd0b9a33ec4d488e7013a00cc3c282b901aa22fc323873b13c1313e5d089a911ce0ecc1dd8c61013a1dcc67d811d0eee316421b8cd70972130430c83d110c6054400a8017048e284c45f89350df926a65d0877319f604743bb8c6118b20eb41e486bd0e6e313c2e689a9191204b409d8847018a017c5e9855b0a822402644ccc91741313e5d0811d0eee1dcc67d8c61075a0f2435e864312761c7c37983bd013a31646278ccb01aa04b40a8813b0c32211c64480c500be218c5e9890109c216ec2838473045e115c5b4889499971114221882911fe32f626c8c258a6a17b46614be188760eec1d980311849296e1dd83b307f612f44b1432383a2005c0e4411d8ee6318462c811d025a2f844048cf711ce0c8c30c84010052296c46b814d028220a45a9884694b7100464b82711a0e20a402f8135108d0c8e5d083ad19ee02fc09684d1027e052c0aa88471052235c65e83c910c61ae435e86bf0e6e199c52d88fd0646323c47f832b0be211542c785270dbe11c42ae4c8f8886321e29486de8647002c053841711560b1c1918c8694b710ec25982d50bee29d42b680dd11fe149c0498a5a97c331640a88153028e186446b8c971051194629483030ca12c8e0bb82c70be22c8a5a1c6df0d721cc41e284ab0aa52cae0af805f02512876292851f0bae13ea10ac16b156906060b58c8e823b1dcc6308c59023a004c00f89c111ce0854030818119f6225446b8cf310122f845d08c5919e620242008b2b143a320c4cb8863044209a40d2876319a2063c33481b8943b2e841d6816b16851c0e33e86f4830310045d083ad18b2325c13886c110c60f2449d86bd0d7e1bcc3338703112a20a40d28181101205dc0de8aaf04461d8a381cba118b21344200827117c623f464b878b088a028c0c0847d0daa20242e185270a5a05dc3cf88ab192a0f944b5421598c22e8408e801f0026270447383ad003a014c62c8619079224ec315807500de088401e8763042a235c1218863096e06640e54215974231646308619023a014c00f80131382239c1d683c9127618ac037803b105200f43b1803900ea0884268832703f207f424b8199033a218c116889500c608540eb8b830a3e03bc2d583db143a1c0a2cfc4d102da0cac22a8cc30b160e94249859f1705287608e801f00262704473877318c228740b68cec823b1dcc6308c59023a342c684880911ae332c5f0c5ab17c1332e5d08d0b18b233ec46b8ccd11ce0eb46678cca965731645d0804b1656028c4144ccf9742342c62c88d71a12202401480bf199a239c1d6840109a210ec6878b2b01160224667826902d6218c3b18829031e0104668801096572e8462c8039009601344148763088a0bfc5954d0f8876024c05380df059e22aa684cba1199a3422685c40118b2325c1388d07101206044144d07805205dc04741819742028c22284d101aa191c4bd847d0b56149425a88e7075a2c9208ec77318b206042d58d07023a235c5f0c5d10b9616fc62788ff120210ec2598be0823b31845d08d0719ee239c1d68773030216ac62c861907921ae449d89490c561bcc68888fd0b8616dc47f89011a1605840b6884710521114051803b0239342e170886319ce211c685889504b6343a688c43b05aa12cc5eb8a750a9223fc2d88900823b03ec037811d08e9343e27a8365074a086c686c3150652076a685c0551931341e0c0877318c22e8462c88091a0e342667888e699f30f6c1ef858b19f20442651cca30da9341e5d0809d0b56134462c83bb07660fe425a8963079614944318437044223f42e880d50c861994682876304ce235a682c18f037d340e1d68b2e9a030f7c29249c78dfe193407e418189a22e843b98c6118b2271c0c08cf711ce0eb4676816d19f6235c1e4893b0de611f4220844311fe33f4665cccb11f928be1188055068a28bc03a4cfd887612cc67e4ced97420eb462c8b439052111435d418197421dcc6308c59101202745a1818119e6239c1d983f90c32235c06a8c910c8e1d8c4bd8a81088211f25a1cba118b2202404e84d1168633b447383f9096a2f8c29288fd0be223fc65dca411653110c2948b28938f2e843b98c6118b2) (ReplayFast.packedGroup 6 0x2e84404809d0c321b640968cfb061a1ddc03688d704922544664886292a32e84630812d1a0518de0cc832280db2e841868777025a318408e8c5902d205d442388290076345443182470c6e254447383bb086227b40098015002e326c32189770cca01b437e81bf00aa22fc0c7889517ba0d743b1824d16d925461d68b92861b04b45d08c61023a3164186895110c6090c34e8bf511cd1a7604e80d50c86199435e869c92a304741fe84d118c22e8404e8c590622239c1d68d2511fa0354321863f0c8e1af44a4873b078a12ac2ac855b0a4e103c29685290b5622ac47f8d0f089e163c3b182e7066200f407e8828861b04745d08c61025a316446b816902ea211c414803b061a254464d469d875a0f5e66781bc861b318401d8ba118b204741fe88d7163e218c2fd84d107ae1a7404e8221045a08e45d485250a42225447e84b509ea326c47389010c8618fc32383ad0a821bfc4a4873b0ab20644207852901f603f4073830c9a4b2e8425b83fd08662ea42fa82570a3613ec23085490902158c06a84410a4e32b2690c44f0b1d338e2c7832900a11f961fe8b1e8db3186462c88090fca1b640a78d211a4a218a664ccc919e2239c1dd83b31a4e23f42e78ce301a9349e21984b9079533265d0809d023a0fdc6644d259742318404e8d2381aa190c4bb866515f934860a78d1598c22e84681c09d023a0c44664cd0311cd26a626883fd135223f406a86430c8e1af439d83c50956156c2d585c50e6a113c47f4bf5877610c41d98bf4935312dc66446d998c22e8462c8809013a04744d4886319f6235c36c87770c6e345447383bb08620ecc1e589ed0972004c00a88fd1622211c09b80d50c86191c332873b0dfa06f445f84ad17ba156c2da89009a2b2e8436c87770c6e318404e811d18b20eb41e4893b0d7a1c7c3218d1501a918de5d08c610c2e18dc04e811d07ee239c1d683c90d7a1afc32186670dfa03540688d1f826e02d268ec4330bf20af42a68d198ad632d624985668db32e84630811d18b213441fe85fb14021cd4414844107c2113c0a188ff1a3223f429486d9196a239a36cc3ad0db134662fd843317c612cc583825b187a146a65ac3bb196926a66308ba118b2202408e831111ce0eb467d88d713522c7c3bb83c9127618ac38f8d1500ee346401e84dd0ec5345609b8143108e20a423180c517d62da42d585e7112a2eb44804b1f84da34524d4cba1023a0c444738c5918c22fc447e83ad10120ff41ee83c90eee24ec315871f1a3204dc0a188471052118c0628b1f16d21d8c44a803d09ca01c428380530b6a26a268ccba118b2047418888e718c20eb45c98077105200f458f876297e310cc2fc82d309762c1c212856a8fcb186462c88091a321f9412188628fcb08846308ba1013a047462c87e5029e08f4124876311f613741fe8ba917e623f42d585ef11fe03542948bf09a3308846308ba118b2202404e811d1a32218c3f288d70472091c3b188fb09ba0ff42fd8a0117521cd4292882911fa110422784b5028623fc4738c9b0a520eb46564d19844231845d08c591012047418888e7075a1f9446b8d191a2a1ddc12083c90ec61af426e8b1f0c8620a468dc143193534666308ba1023a0c4447383ad04423164404809d07fa0f7c1ee83c90eee1ae412089490ec62c7c0cc8cdb03fa20a447f82e70076050c68bc44901f934562688c429a2713845014d099a120802688c507094a156a151c4ab0545343e268826317e5342e23181249a1329940de4ced92ce0e0a671c6430c8e199439d8cd1953606f255ac1731569333e25783c4999710541e24cc9886617d45d48c53960e146c12b8c3d88c213ea5d1c26d17e52e361648a9e873302fc1cc4b1f88a2013c0ba8c3c873300a41cc4af187660fdc4b04a95805e26ea529c4250acd292e1ff817d1559285e2a08552880b0ecc2024a0f8bf60ff40be873507ca3252500c5fb07fa11440ba873493e7069454a8a0c8f0b05ac58f477383362e8a3a2c6d30e8a161238cc2d717311c2607080df02da02ba380c2d104da0c8a359c43b09662f8c2fb8bd704b6338c28d43cd83221bfa1dbc16b15e10b861d98439097a0f4208ecba118b20edc404811d0eee1dcc67d8c6105c2235c2e986130e220f3430c802919b2239c1d683c912761af435f86f30e6e199c5c6816b0d6623f45008c810ab608fc29484a5099a316a359c0bf08762b9c30888bf0e02218a308c43b14950f365d087770ba6184c3888c5902aa09241e688e707760ecc018843917c20f4447e84bd197e27cc43143cd875a0f24668893b0c621bcc38f807708fa142401e844309990ede5d08cfb18b2318417088d70ee6054c04e811d0eee174c1db861111ce0eec1d98cd707f600b447e83cd079e108425e80d5142e218a308c15319e50ede5d08c5918c20b8446b877302a6027408e87770ba6184c38886190492314c47383bb07660edc43184c111fa324452080d51652190c2668610876f09240a9871901aa001c4a842e1974231641db8809017e33ec08e87770ee63184170802919aa3364507889511ce23f427283ad07921734384893b10c61c7c117850685c32e8462c83b7101202fc67d811d0eee1dcc63086190d6623f42e68785025a04fc0a5884710520b84473803108721e344dd8b6b0576218c45588bf048e14b457542e19742)))) (q (q (ReplayFast.packedGroup 6 0x2d0e19283a2963f069c57146998d321a0a58ec5c30a652bee33286bd037e003c1e24aef98722b2a0cbc2c5032e27ba51aca350ccd0ac614c829705620a0a546c4b715192b760158b1c823b12cc08e4ad3820a0f9a523c3310b1d28a62c78587062a15e2512cb470a0d27161fe8adc9353063c4b2cad300ed24fe619890198722cc247fc3d500320f2a47ec327182923e649e847291cf0ccc2c748d7829e30cc06a8b2f0c86002461548bf84c6307c6878a5f0a3d22ae189832b0aed225626e825f0332315a431c09b01a9211e0d48b9c90530544404c93f08e91e7e0d682b303991e6e20384b704de121c04785e3003a01840e584fb0936147a3c9c2d314511e2e04e8777829e2cba201c4b5080614923b1c433023b17d42b6410b8866291a036cc5900da04740858179101210144738c61025a33ca36cc02b096e0664045801d0395183e0de83cd9392141a139c2711805042e5d086d90eee318408e806d080a239c1d683ff18b2183c46b878b021610d405f802901b6308c0498847079a218c3c98763031e2f6c01c8997011201841394793809a1854044805311f222542728501834a2bea1e6c10b174201b4014811d086a02fc06d809318b2318430788d70db21ddc1ff8c69183631cc47e89971156173c130852d0ec615740c982f91641042e5d08c5918c2183c46b878b0db21ddc08e806d080a239c1d683ff1012140443183cd0866108420d88fd0b9e1e4c09c8145108e20a402f845102520cd408581250ec603ac0c781bf0cce19a44a586bf0e761a941e2855b070612ac175879a821713740268997049e042c1f380eb094207740fd82e7065a0e0c45586a50a5a1cca1e6c793027205141e647938d3a23e2280cba1023a01b4630809d18b2183c46b878b07fe14041f2804b009a1cd441487630b56051417f896501a914065d0806d0056047420288e718c2027462c860f11ae1e2c36c8777075a0ffc4cb808904c2095400f801b00be1d8c42381390a0223f42e780d50c86191c54586bd0e761a941e2855b071212ac1a287928a03211c09c84bb179a23e44238901112a0d142de84e10f3e17ac47f8301098e0e1c51285008f3f13842198b0716f6115c45f85470c5d1e2e36c8777023a01b41ff8221047e265c02687628c1f2e8436c877718c20474036840511ce0eb41ff8c5907322ab44048763013a1e7c3c5886300562fc41358c51147623f4579803907ca0b1439a88ab0b5614b40c9860f0ab91e2e5d0809d075a0ffc0c789a911fa2f6c0df80410cca199c41487370d7e27141e285ab0be61e2a4d4c18f174202741ff8433195e1144414804117b51e7e11d822910c600ac55588948db32e8462c8c61023a01b450788d7080a239c1d686d9101210d405f802901b6024c3cf89a90072013460d87631962218a4d4cba118b2318408e806d141e235c36c88090f3e101447383ad186e2bba3cfc06d0052047421a83ff18b208844cb804d18361d8c11b88628db32e8408e806d080a239c62c8c6107fe134452288fd141e235c47d83ad0db20514414804b138a265c2d5822115de199c33486bf0e760f143c5c55b0aba12ac294879e8db32e8462c8c61023a01b41ff8a0f11ae027420288e7075a1b6406a8643151619943528aef00720f94025804d0dfe1cd43b185ab031e0e2c43182ff13521e2a577cc5918c2047403683ff132e320c13488631a0a1d8a522c4330bea12cc5d486190a36097427d46d997420474036840511ce318404e8c59141e235c1d683ff0442265c01c804d0ec6035411b82250c86218c37f802b096e26a40c58a550f25186623085e309110f5e2a0834914890c3621a82d50bf20f5c244406d823a01b46308c591742186457888e7075a1b64431830d025a05ec0b788d704862c7a253c3031a2d0c365d08c5918c21b64431811d15e2239c1d680bf086a0c343bb82471686235c67d8c3d027a0524423882908c62c1c25388fd15de1c8429489010bb223fa253cba10c261c441d68c530bd622ac47f80a70a5e091c0c881bf0cce198433486bf0c0e269c39383c3007a0a4425382fd190b13342814c538152321261ec24717420eb461c8b909687091c5df8b4311fa0f2447c8901127613842da8b6d8e3e141a5a1c43505aa17e4359cb0707af109468c430d886a0ff435988d7061a04f40a483cd908e3084414430d91f6090c5d083ad11f223fc18688fd0b8a14a42ae87370cca1af41eb430d87fa30442598829061a028c01d8449060614e407e88ab079a193247dc3fd089e17bc39a46b387fa13445d083ad177e28042fd86b30e6a23f4220844f11f220a448088ff014616b42948b428db331845d0811d15e2239c1d68c590db204b40bd816f11ae23ec3bb8249163f2e4c41448fb97423164630811d0db205ec46b816f025a00bc57888e7075a02fc21a84d107fa12dc47d88fd1052028c01d865111fe113c2f784810a36302c61e46518892194247dc2d70bea037c2b68539015d1b665d0802f18c2047457888e7075a02fc21a8c590c22036c54a80e1182e23f416588bf115602bc296845111ae2bbc47d83fd0db2120c09e8463108d2bbe47385cf07922546580855c8db304745d0852d18b20ff436c8ac70b56178c67d88ff12022bbc17e89d70d4a2eaa36cc4b7099e17bc6298bf2861b17d42b18425091101b6630811d18b2) (ReplayFast.packedGroup 6 0x285439383c707d60fb42838d250b56171c2e687670f021dfc55587790a6a330c0968d3e95ef01f41398001091a1dec01c826b010e04b40b281710eb61d5457b87671aaa1dac6abc2b9035a2bca6aac48d030a062400080b3069a1a5e14f86970c8a033c6a9c0990ef1264e03e8273000212343bd80390442021c096816502ee05c43ad87530eaa1b043b38af70f1209cc000848d0ef606140c18c5908b6264c0dd4d5192fa06ea57bc12d091a00040d58af3058a0b4c15c87690efe1dac04b85cd01663164542c0cf08b628f654286468d8308842468185031200040ff8229045e1d943b0819919b61e4c3ab877f0b86111c23e86f3146e27dc24881cb035a1dac059834d053d01f61398001091a1dec01c801300c200743b3801b00f628f403e877d045208bc3b2876103321374579839303f901f651e803904e60004246877b003605c43aa81770ea601f409680610ece019c0c281830d821e2411181bb008a199c30e864519361b3251ec03904e60004246877b003605c43aa81770ea601f4096805f0eb6316422d80610ece014c0c281830c461df43608789036e264e333864513b2035407b84748c4712340008d250cfe276423a84cb888a1de200dc48d0002316403087670036004c0298c950efa13ac3118d2509961a043a98727091a00044da89930efd188e000848d192a1df40308767044208a411789970eca1d841ee819913ed132e246800100be1d6c09d8c59192a1df4030876708b6014c692867f0cf627644a584cb132e0f7423d84750b56171c2e687810efe1de429a844519861d52265c185030609ac69642738072123400083ff099609cc57b805300c231643b386230ede05f451e8c9501221e243be82211a4a353e33d8717929634c2311c48d000201843b383ff0c460884119822b044a1df43b086d90ec9188e246800107fe34ec3ad80610ece0d1452487170cf619f44a586a71a9e265c09681730eaa34c41c486230ec216ac3b28d0f0c261df26a7ca490d021c9c33d894b091a0004030876718b20ffc0c2818300f6353c3be826f1a59353e27585051a8f123400085cf0b921dfc694878095ef1234000803907fe09cc69d875b01160224110812d02fa05cc3b787551a8e1d9457b826104d21d9c3c4877d068a184c3538d4d8cca34c2309c48d00020e04309838905ce0c0c17682fb0efe16ac2de87810eda1da429c8d4d0ebd351e01c827307fe02240b98755000212340be876f011608842658d469a2b34540fb4d4d8ae6136c2c4427380561e24139817302f204b424680011a971d4c3aa8d49891a06140c180010376199c3228c9b0ef1351e38b86229a6b1234000877084e709cc26583ff007212340c38183000234d43b7877d132e08841348d2f0eca19844c681eb05ce0c0417c87810ed217bc227853b099e163a69ac4cb091a00043b780150032060c0c281bb0cd21c9c122848d000234d4284877f0b7a2f343af42738056132c1ff8039091a06140c180010026265c3c48273044209643be8767037219a4393806d09d6140a6a2c6b10d9d34a62278d289a6b09140c281830b9e14244e481b68e2f19c4336894b142a34d2311c18703060bfc0f546138b9e0e22265c4cb007216ce1ff848d00021dbc0be8c95155a1d943c185f3089e1cd2265c3ff0072019c24680010b66011430e86230e2e132c2668613048a08cc3b087671a8700ac69c46138b92184c6a0c3ff091a00043b28d410cf61a044a587271a5e2bdc6a14d4187fe29246a08179005202226a0c48d00021d4c69a86690e4e199c3228a490ef235046a1c92f0ecd35061ff824f011a04b40b98d3f99361d52692c187030a349269ec303071516ce01c81e50b66199433e8d349a77017c0b380889a73018412a808a9a6f061c0c28d329a6b34bc0008c6107fe12340c381851492022404581670eba34c43b082550ece34ce1a2805b040134c60c28183036d34be0c28183005634b60da8788949312340c381850002014c030805f0ece29243ae4789891a00043b04755891a00043aa4757891a00043c045b38d4e07940f383ff000216cc1c183810b5604b439a84511a5610d4583846308c231dc3ae875f026616e43ab45b38d4e07940f385b3025a0e2c2d58167066a1d741a2834906820cec3af8461091a00043ac87670eda168c2d384f50ae61e0a3acc48d0002153c3b545b383ca079c01c85b30f121d643af47898bc617643c1c48d00021e04263877c8eb30cd41ff83490eba017c0448015178916ce35383ff0e6a1144227875907160cd41ff85b300be03145e245b3891a00042d9875f08c21224219877f0b8a1e023aec48d00021d6a2d9c5b306921d723afc48d00021e0a3acc3ff000234ac21a8b0708c6118421380290112036c0708061015e0ad43ac8133068a0d243c447598eb20d0c3af4d2b891a00043a981450ea934a621985eb09152d9e0c281891a06150c5b34c9d830e061464e4d278cce19a44ec873b143d349627582048d0b14b42ae86851a2f060c0c4809f0519345618e81dc9a070d0c2a182a0946301642758185030e28c267dc059030a061c1024cf38b9a11f2667cabf16d2119427b4cc98d7e1b9a61ec5ab0e0d30de200827109a22f8a619c4010d81306e0d381ba961b0ae40d68b0c980710cc6084bf187ee23fa4f7c19d13dd2d1e13684b71705)) (q (ReplayFast.packedGroup 6 0x14c6924d7989d6061c0c181ed0cea1c9c2814d77830e061410083f3040535d6353838a823b10cc08e4d738866177c2b54d7182a611f21e6c3cd00f90f5601683d49adf14ec2514d6d8d7e0f1a6b5c5cd0cb135a62e68a3d947a033a552caa50cd10f5625c83d49acf0fc423a4935830a060c49a81ba96332c6406a4d65867e2f1a5a8c2bf16a1358e693807c94f316ac1d0445d8b7611724d7c67d0415132e030825d011509ce1a289af1a6d03ce15f899e80fb06140c18245036d010e139803900ce1234000877b00fa1dbc079877d0ba6010c53c875302a6132c1198245047e1d9c3b0876500c206ac0158199010e072c24884bb03ee07f43bf81d705ce1db462c80450c3a358423d847d08b61b343ae844502b21d526b0c1ab091a0004379897b13ae1aac2ad83850a7e0cd419d83370eba1dac0618bbc899709cc000848d0ef629e43a9807d0ede010c079877d0072132c3ba8d4582a6174c24680010cb21d840158cb31a8a2bca1eac43707a935162468001005634e46ae8766899709cc000848d0ef629e43a9807d0ede054c02180f30efa174c01c83fb1a6a188c3b0802b18b232cc5798d5d0ece018404384cb07121aa44ec847b08fa116c3ae81590ef2144622287548997000424682730ef6054c3118761005600e40438af30ba60cd410e821709be35143b5833706821db43ae81d702b21d943aa8511099611f26a2c001091a188c6a287609abb3164246800109d62f1c19f876b1a8b0b04159877f1a7f1da4699c6850ef12f1e0c38185178d32ce2468187030a00040d581ad0ece1dac275833f178f26bc1014a79808609cc000848d0ef603cc3be807d0ede00e41d849e38332187e16b8322876300a42e9848d000231641d8808b010e0f74096816b02be1d543ad845b08f61bd44bd867d0d56187c3b386af0716091411f87610eca06640fb81d7070a0cec3b646af891a000417382ff05f61d945e387688c3f061c0c282331a650ec62e9848d030e0614000805300c2017c3b3875b04660d14100814108b61bdc33f40f7833207f2021c48d0002278c3a9802904e61dec03e876f01e61df401c80f7025a05340a0875d00be02241fd8d3504e60004246877b0442174c0338c590086187c35783b10ec209543b3892f0e4a34fc38d43b1800234c433386690d7e2764393850707d60fbc1df8473081a0ec207bc001091a1dd4246800100fa1dbc079877d14f203dc3b04a79844209cc000848d0ef6174c0c28183036e19a433287270d4e1424497838b0ece079c127876493c708841398001091a1dec03e876f01e61df42e9815318c203dc3c48659830a060c0db86670cd22764393847b07de141a07bc273000212343bd82210ba6098412a87650ece13ac288847b07e23494340867d0e4e1a9c07b45118dea25ec51086ab01ef14140f3838a81eb17444ee8a0c81e732cc2008001091a01f43b782730ef600e463084d101ee022c048805300c2017c09687670eb6116c1a285110ea608543aa89e30f1208ac524867f0cfa276432c86a7023e03d4079847912b616ac5d3877e93c712340008401011601843b386d917e61d942d582251a8914462468001080200e465980f7011601843b3807d0ede017c3ad834518c209cc3bd845b012204b40298ccd1a6a13440c3818514f21d8425b8bf30a3e16ac26f847b0e06082a07bc273000212343bd8c61007232cc200807d0ede061c0c28183044209a4137825d0eca1e243b389e309be144428784fb1aba1d4c0a981b50cce197c32289d9142a03545248d37040a02243ae83f102b203dc23a4d5d800231842468d450ba2172c3bf87810a6a331e21d8cc693c71234000825d0ece09bc3c482690eca08846308ccd1a6a134420089e30ea635142d585d10a3612cc3bf4d459a8a19f4353867f13b212340008d5d0112017c3ad81411abf116c23d4d5d891a0004096815f02d61d6c3aa834505fe0e1a6a2ca491a6e02240af875c99670004246807d0ede00ac01680290f1234d453c875281ef03dc3aa4a7984e60004246877b13c7054c311c48d030a060c00081bb0cce191435f808381aa0f2420a877880fb09cc000848d0ef600e40c2818300fa020c3be840104e232cc046808b1a0e1d540968165005600b43a9875b0f1234d4630845b0376199c3228a7919363512041c07d04e60004246877b0c4600ac016801500521e2469a87530106339c03640838106278a673c185030635646734d5b86420e7a6acc48d00021afc4ec83c9078e0fa43bc840d08ea11cc09d85bb0eba2f4c3af4d55830a060c11781b90cce197c69fc6bf142a0f1c1f68d2493c700ac3c4802d1a6a09cc000848d0ef6019c096816502e21d6c3aa8039030a060c0008c5908b6278c11d80450c3e1abc53c8ce78cce06ea53cc0010d7e27641e48475088a0ec24f1c185030606e433386690d7e276439383c9078e11d41d583eb088229e4281499380b63492311c07d04e60004246877b0072264c4f1808b01120964096816502e21d9c3ad875518c2116c02d862295ef0fd433f49e38002123403e803915ee1d4c0bb808704d61e244f18767132609cc3bd8177030a060c0008c6109d606dc32f8669142a1c9c692850700b616ec3ae8ce70ebd2bde4c98273000212343bd818503062bdc3c48c5907ba0fec69a81b70cce197c33486450d7e) (q (ReplayFast.packedGroup 6 0x1d9c62c83530efa34c432f8a151a4a014c4c9875d0cc226342d9877f0a96012c3b780810086061c0c18ca1010e0f74132876503da30943c145b3830a060c0db8001091a0d4c3be876718b213ac2a5804b0cd21c9c28185070b6617343bd4a85883e15922a5c001091a1dbc2a58679131a0204021818703062a3c542826500f21d9400d81ed0b661dea547c54b0cf6252c697808114b209ac6a78788950b000424687670a9619ec51b894b030a060c009805f003a1d6c6968a71891a06140c480011aae2bcc3b582d1069a1d4c059829e8a97000424683530efa02043b3854b0ec200ac1358a591af631623cdc3ed078d152e3aa806d000212341a9877d01021d9c0218187030a060c2758d2500a6152c52c82650eca35e426287830f361dc41fd808907ca06dc3308669131a1c9c0f4850705ce0c142d5876914df14ec2c7479b800212341a9877d1aaa1d9a2a5c48d00021d9c0168d551a690d4e040848d00021d9c0218187030a060c2008c590f361e241a9876f04e2325c55687550eca353c0dc8d770cc20cd44c681e905ce0c2c1d285f10f010d4e246800106a600540098c5901021d9c697865f142a34dc6bb875d066a0d1c09484670ebd0abe2a582ae86a731642008081091a00043b38043030e060c1a98a59011209c4134804b0ede1d943aa893505fe1d740f4866d142a35dc19a833f068e1dac3af80c308ce04a21a9c79b0f12316424680010ece014c02f875b06a609c43b78d4f1a6d0d4e3cd878918b213442008081091a00043b38043030e06144cb804d00961d943aa89350ede353c1a94935830e060c69b82ff0cf226340f4479b98b213442008081091a00043b3802b096e09bc6198c831486147c047876f07ca16ac27d859b00be1e6c3ad877b028209ca3c9c75b0d4305046c34691863e15e2152c7170ce105fe21a80da822b188c69a408181021e240c28183036e123400081150ede05f43bd81650eb602043c4812d0ece061c0c2865f142a05fc3bf82a50efa10041388c5909a2016c1a9cd77040a0d4c26f875f0bca1482152cd6b00d905fe32f8a150cc226342468001022a1dbc0b2875b0ece05fc3be899300d905fe021848d030e060c00084010966331426284d303da1d9208ac12d091a00043b381150eca05fc15283450eba059c0ac877b0eaa1a4433286a70716256c2d587930ba61dfc3be840104d22e9a152c17f025a0e0415286a6862f09f418b829282ff0a943538001091a04543b280810f1204b43b38187030a1a4432f8a150d42080c1c484df0b561e4c0bf877d080231b20bfc12d0712123400085d30ef605cc0bf87548f27123400084d309b61df42e487568d430b9c096848d00021d9c19f834506721dac3ae876d02b2057c3aa875305f60c0c49a87690f02024c0ce853b18391a460408d310f110a960408d4d0f110456096848d00021d9c08a82e705fe0be418082eb0eaa1da43c0876d02e6056429d877b0eb6361c24680010b56174c2df877d0ebe133c5da411581021e240218187030a060c042c1e90ce2252c0da4081891a0004042876f022a1dac04081ad0056123400082e70d2e1d940cc826115e6072c15984910ed207f417d80490ea90206096808100021234042876f022a1dac34882a50efa1d9c1c583810ba60d143bd81670eb91a5e246800105ce0be418082eb0ed21a5c3c04691854a010c24681870306000435386730d2209843b281ed03d2184c3c182e705d61da434bc53b0eda066c159827d05251a46353867d149219cc000848d035a00ac0218af305661da43098a910ec9184e0c38183151d0a960d6802b008612340c38183000212dc1378a8d03960acc24d81990ed22fcc3b285ab14e10456000848d010a1dbc040812d0ece06140c4833f022a05cc0ac816b0ef61d6c3a980b3053e1a3c3508a0d13ce1dfc3be84b304de0a9208ac001091a04543be8755010a1dbc096848d00021d9c19f817f0d4e19f46bb877482ff123400083810c260bfc3b24115891a00043b380850ede0cfc040802b025a06140c484b704de0a9414f81150ef62aec0bc875b01661d4a08ac48d00021d9c042876f067e09bc0968081096e1de43aa8043022a1d740af875301321a442d585cb02fe2fca348c48d00020e245e386a909be193c28f84a702ff133c3c0411588d6000424680850ede1d9c09684b7022a05fc587877f0ba23612152c187030a1a54347867d0d42080c1c484df14dd0216096848d000205dc0b881650ea602143ad40cf8c8a033a042c48d00021d9c015826b1aae1dac1a680b30eaa06140c48696810300ac24680010ece010c0c381850306062420083ff010a02043be877b150a16ac2e985c70b9a16ec3b787810efe1d7c0bb817102ca336c29a879305a612ec3a987550eb61d942b2819b0a7e152c3b4876b060a02cc1a682a503d226343484a8580021234200877d010a00ac0968767150a1dbc6c3875d02be1d4c6c4833f0ed606b46ae8af29b1312340008bc709d61dd26c3c48d000236161398774950b000424683ff0ef60214015812d0ece06140c4817702e205943a987550eb62a140d6876b01660d3414f8001091a1d9c34a867d1aee01b2542c48d00022bcc15c82c50ed61da462c80b3012e2a12381c70308f9360e1b385a69b03106c0944abb80be2aea6bfc179149d35f60258ca09af7) (ReplayFast.packedGroup 6 0x265c69a802b002a0ffc3c480cb99ce1dea00fc12318b2123400081150ed6032c00d8061030a06243b781970ec200ac12a8a59025a07b41ff83df07ba1dec0f7875502b21d6c1a080b308b60a7c00f847a83df006c12a802b03562bcc000848d0ede0184042877d00861abc0f78765033207f452b81f70976075c3bf82d90eda0cbc6b08757088e11f20f7c187030608fc53541ed80360184015825514b204b40008085091a1df40218187030634e4548804b0eca1d5411f8a6c832f048c62c848d000204543b580850efa006c0218187030a060c0c4824506a61dc401683fb076618541ea87650efe01f405286610cbe13143c1898d0d1e07a43098d0305ce0bac17f87690ebe1db43aa853b15a9048e0008085091a1df42d58123032e1dec0f6876f0b7a173c2e4875f0efe042c3c041ed800212340cb877b024605f40f7419780020214246877d0246065c69a85ab0036174c2e685c70ede1dfc3c0825909b214d46618755028e188c3b0802b154d048e2d5801b00c20004042848d0efa0ffc1ed83dd0ef6174c2e685bb0b8e1dbc3bf875f0f0209641b285350b0e163c661857306521d540ed8147042e09cc0d58760822b006c0308001010a12343be8c5903da1e240918115025a0e6c1ff83fb0ef634d409d85d30eba1dbc0618ce687370454096812303da1e2462c801b00c20004042848d0efa06140c181971a6a06ec33380c903de1dec2e98d590edd07be2d58001010a12343be801b1a8e1cd43b783e504b2265a08ac12303da1e241398115032f006c0308001010a12343be802d07660f543bf85cf0b9a1dbc0cb877a824707b43c48c5900020214246877d0036048c3b781ef025a05f4139877b0cb2188c11d87710eca00b430a41ef803601840d78001091a048c3b7825906ba087426f81ed0f123164042877d030a060c555802d002a34d4673877b03760ffc3348aad0e4e1d9411d8506824707b43c48c590196006c0308001010a12343be83530ee200b409183fb025a2a74695412380021234042877d18b207b43c483530ee20ecc01682450036018402181ef0eca048c3aa804b04e602241ea81730efe35ac3bd4353848a01f41e68667054b0fac6b6427387f604520f7c1ed0f120004042848d0efa091462c801b03be093c0268d410ef6351431183fb0ee107b600d81af00020214246877d04aa00ac6ab876f15e60b043bf85cf056634fa0cbc01b04b20ffc0be808e81d314b468b40a5830e060c11f866f1261021604284b70056006c12e840109fa12340c181890002018469c81ab14ae023c579819b09360664096876917e6147c3b285ab073613d43b7875f18b20be4025875501d20d241c286a50d0e0a1c052877881d30be40968043091a061c0c1818900021d740b3815f0ef61d4c22c8097050e1a2434586870ce6193c4ec86a503de03e459c838509920cf4388864901d1048e0c38183046e29b2042c7890036018412e8401091a0004091876f032e1dec0428771005a022c016801b008612340c38183000218541f1804b0eca0f543aa823705fe1dfc0f4896f12b502160428001091a048c3b7801b0802010c0c3818303da1d4c014816b0eaa18543b2823705fe0a940f441ed810a04b4311419780021234042812d02e605e46a5408580021234091876f003609742008043030e06140c18997009601343aa876505fe08dc0424123891a00040918a0f0ef5048e64b8755091a000400d825d080201846838753028e188c666877081031484248852280f3123400087530aba149c3bc80ab0d0a065c3b4401f946e1bca00dc01f0036088424680010ece01e43b780810ec200ac6198a590efa04b40be817702e20594114877b0ea61d543ad8765009a1b02040c001091a01e43b7801b04421d9c111822f0eca1df4269804d080227dc24b8ab2803f006c24680010ece004c00f80790ede02043c48223045e1d943be8aaf138204b40bb8d350c461d4a040c001091a01e43b7805f0eb6316400e801300a6006c1108767030e06146ab8c3314e21dac3be8695069a13ac4d740798036088424680010ece08cc112822b0efa1d943b08401009a1b6200dc0790036000424683530efa02042e9877b07fe351a03cc0790f12006c000848d06a61df43b38185030606dc334872700ff24bc3ba40798056006c040848d00021d9c0218c5900fe01e452c809100be0134025875b0eca24d43aa407998b2006c1a98081091a00043b38043030e060c13087650246017c52480790eb619e449a898d0eaa184c0f681e90ed213143c182e70a7611544db858f015216ac3a9813904e5048e03f8c590056006c000848d01021d9c0218187030602240258755126a0bfc3ae81e90cda28546bb8335067e1dac0d680c3004e108c094407f800212341a9877d0ece3164275802b00360204021818703060ffc3bd85d30a9601fc130876502461d540a68a6c8247123400086a10eba16cc3a98153178e0cfc09180c30ed516ce2468001016e048c6bb8679131a184c3b482cb16e9048e2468001066a0ce409180eb0ed9152e000848d06a61df400d83ff0ef6174c01580810ece296402f87928037020424680010ede152c02585b30ec200ac1358a3b14b20ffc00d877a8b673164000848d06a61df43b38d310cce197c35f8a151a4a0fb42d9802d078e34d22d9c48d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x53c3a981550ef604f43ae81490eaa04b40c281830312024c05487690ef2118c21a84850bd617643bf875f0a5a0a3434486830cca1a3c03e8d030ec21dac065c02f182d014627e801b000212343a8871f0cf619c43b284d918b21b043b3805103861dbc0f7875508aa032c2d5831f0ed214ec198858d05b60bac3b685730ebe13dc273850503ce256c0a786490219256e00d8001091a1d44352862b071201cc19a834300a61dac0d7821c821b04b409e810d01d61d7234bc01b000212343a8812d029e044c324c0a90ea50c7e2d582f905b7006c000848d0ea21a941c5895b03b7053c3a940cb8ce2006c000848d0ea21d940e1876f03de1d5422a80510cf63164360876709b21a6c0c3818913261da417c86490f12032c2c78587063e15bc3b6857903b60b6c34b833706761dac3ae81af00c6085a065c1830312149c14480cb0d11264e29d8a468c93000424681c30ede1d9417c86710036000424687510eca070c3b781ef0eaa1154028867b18b21b043b384d909fa1a94324875f09ee16f41c1833506922dcc3ae4649835619c400d8001091a1d443b281ef0eaa1a94324831f0eda076c34b821700c61d6c09e833b07011a5e00d8001091a1d44352833506e60e0409e875a8c9306ac34d848d030e0624000858f0b16127c249856f0ae6072c3b681db00260b6c19a821688bb16d428342778eb604fc22e41c398b21c7c0e185ab0bb6141c273875e8387014424680010cf6006c3a886710eca3164360876709b2061c0c181c30ef6113c13b8755007e07b40f4876905ce29ba13bc32b02ea162c1d2835706ca15e20e1c48d00021d9400d875104ee1dfc028867b18b21b043b384d90e3e173434b85070eaa139c1958cc30ebe14ec1b287690ef20e94342816d0ea5014624680010cf6006c3a8876518b21b043b384d90e3e06140c181c30ede094c3c4864900a21dec34b875508aa0cac13b877f0a0e139c3af85db0b1e149c55281b684ef17b413b469780360004246875118b21c7c315803f029627e403940518c921234000867b00361d443b28c590d821d9c0e1876f04a61e2426c871f089e17cc28384e700a21d7a324c48d000219ec00d87510eca3164360876703861dbc129878909b216ac13b877f0b9a16d43bd875f089e0146324877107660fdc21883e715920142324cc590036000424687510c5606140c18bfd0cce198435f89a70c921e6c03a464989b21234000847f0eaa330c293853b0ed21de45df8d170ea511fe00d8001091a1d4409881430eba1d4c2328b6284ef136400d8001091a1d44338862b030e060c29a8cc30eaa00fc0f482e70b1e113c3bd814b00ed070e00d8001091a1d443b28c5909fa18ac1bc82770386005400c802f0ea6053c03a83f316da173c2de85d30efe1d7c5e6877a83871234000867b00361d4462c86c10ece1a940e1853b0a6a1da43bf82f90b9e0e2c1c1812d027a05540a783350eba1dec23f8752838719c400d8001091a1d440f7875508aa19ec62c86c10ece136434d81870312070c2d585cf0b7a174c2c3858f0efe1d7c3bd856f05ce0c7c219876d13860b6c19d875a838719c400d8001091a1d440f7875508aa136435281c30c921d4c0a7838b07120b9c34b82eb0b1a1dac3b6896f868615cc3af46498ce2006c000848d0ea207bc3aa895b05ce0be43b480a90c91256e00d8001091a1d44352838b070604b409e8155066a1d743bd847f80c602dc5e241c38036000424687510d4a19c425081c303361da417c861307160e0c01c812d027a05540a7833507ce1d743bd875300c602dc094847f01c124d618381ea9263149c25146c180b23492357c2890e8606d2350c0eb024d1a560a48d3c8cdf061c0c1803f061607a232cc1550715192616582988b6712cc5ff454b830e060c11e830103d1148e0c38183047a0c040f543d58b8214221e6c52b05110ec60dd874305110e6e22c85b108e50d4e1fe8a9285b30c9c089429f88b216dc23d427389a607f20f7c18703060bfc59e41ed830e060c01f830503d104561738c4a814b11140a58cf2810b1704295855c8087103c515401f81660d04090401b810a006c021848d030e060c000877d00c2007c3a9802903da088412c8255049e1dbc3c48765014a1dec1ff81790112012c3aa82ff022a07a2052c001010a12343be801f0ea6006c0f682550f12093c3b282590ede08840218187030a060c2e980a50f0606dc330898d03d2184c17382ff0ed21d54054804b02d630120f6c1ef000212340f6876f003e1d4c014801b00c202143be8a59009a05e41d8877a83df00042468765000212340f6876f010a1df411f801f0ea600a400d80610086061c0c18a59025a05e40b5877b0eaa174c53641ed891a000400f875319aa006a0cbc1ab15e5048e20b8778822b19c44a5807c8197199403e401f803601840008085091a1df462c801f04b2065c3aa80cb07be04545558add162600b400b87891a6a339c3bd8ccf0eb604bc6a44115803e065c3aa812318b2123400081150ed604b40be81650ef61d6c059845b1aa628f2065c01f024631642468001022a1dac065812d02fa05943bd875b0166116c23d86f31516034a065c01b04b231640308001010a12343be8aab132e00ac016801507fe1e240658d34832f006c12c8c5900c20004042848d0efa05c402589cd1556) (ReplayFast.packedGroup 6 0xcde67d8c5885b7000424680510efa09b425b84d3033201f4191877f058a0ae43b4876b05b61d9c4fb82f507be2e8a17ac185031216ac2f885e50eae1d7c295834f0a862d942ab42db80360004246875100a21df425b81990e021d4c26981c50ef6054403e877f04da1bcc15785ab0be211f416d8756855f000424680510efa1bcc28e84f518b20a7c3af41c584da0ff4621405180360004246875100a2092412082470ede1d943b081c500fb12ec03e41c58002123400d875100a209043b282470ec2066411a876704921dbc110862b0efe0abc3bd82f5066e07142d585c10b6a1e043af8b3506520d9401c83a500de05a462c80570eb5071624680010efe066416f8753035607145b88d3e838b1234000877f03320b7c3a98491092607143bc833d0d0a1da219ec321052627bc0fa80ab03ae05d46228282866f1234000819905be1d4c0d581cb15e60b143b48d330926124424680010b5617043c083291a410bd6246800100361d4402882490ede09043b282350ece091c3b084fd09090b7e16883d4855f0004246801b0ea201441238761046a1d9c120876504921dbc11085cd055e04b40a58151027e1d543a9875d064e0b445d742af8002123400d875100a209043b282470ec2066411a876704921dbc11086f308fa110416d878109b60ca40fa81d7055e030a16dc447112a1d5210dc5490b4d01f60cc82d304be0c8a028c0510eae13f400d8001091a1d4438f867b0ce2061c0c18c590d821d9c19b812d05b61dbc16f876904361d943c181eb05ce0bd43b68357067a0e8c164807c867b1234000867b00361d4462c86c10ece0b6c3b7805109fa0cdc16f876904361d943c1871f0b56142210dc4dd049a086c0ce832118a90b7e000848d05b61dbc19b812d0cf6006c3a88c590d821d9c028875709fa1a6c19e876509ba093410d804f064e07e40eb876d05e60b7c3bd8151027e1d4c3ae8b6306c60e941cf82d508ce17f216fc1870312114408780e501de0b7c1b18571074a179c3af421b849a04b400d8001091a1d443aa814b028604c43bd87530eba11fc0318363016e13dc3cb821b03ae03b2242c12d0036000424687510356094c44a87550296050c098877b0ea61d7405b8cce867b1d5c338818703061e0c49a42db891a000419b84fd00a20cf43b2801b0ea205543bd81490eaa1144027848505b61da2242c01b000212343a881490eaa0cb434b42db80021234028801b0ea21d5c2e4867b18b21b043b382fd05b50cde24680010cf6006c3a88c590d821d9c028875709fa0cdc3b785c9067a0bbc3b243d5805e2a0a177c4dd0036000424687510d4a0e2c34a82e705de0bf43aa876d0ed2013c0eb819d03f50cf63ab801b000212343a886710f06148a19dc3b317e10cde000848d00a21d5c3798779066e1dec2e382e8866f316402887570e3e0cec19e85070b5616bc3af8461066d0cf600d8001091a1d4462c862b06710cee02887570036000424687510e3e18ac219877f0b822be219cc3f300e90cde62c801b000212343a8862b160e05a4198c75b063f015c03a42e9888611f214bc47d04ef110c3bc41c38126038a03ec3d50efd0146000848d00fa1dbc00d875104ee1d7c2ed81c300a20ca426d86f30cf631643608767049a0d941d2812d052e1dec157858f08820f9466d81fd19e61e2424b877f05aa15243a985630c4610dc3b842af8de61234000849f0a6a2cd43bc877f009e14446794297825a316419484db0036000424687510c56113c0b4858f0eb6127c02b8c27166909de0e180510002123403e876f0652136c00d87510de609dc3bf85350bda0b542c787530882113c3bd85bb02a211f213bc71f0b6a080628384e700d9070e0288001091a01f43b7832900361d4438f86f3038616ac2f985db0ef61d7c1008277073e09345d6876684ef04b423d845900d9080600d8001091a1d4403e876f038617cc3bd85db0ebe1bcc33d82010ece0d8c13b421f80622d3a0e1c0510002123403e876f0652136c00d87510cf6070c1008767049a0d5c1b285790b16162424f83e51669080619a8187030a0804101805509d21d741b3875e83870144000848d00fa1dbc194801b0ea219ec1d0824d0ece0436360806c8187163c2c685db0af101f602884db0036000424687510d4a01f42d585cf0b7a174c3bf875f0ef60434173832f063a0ccc140876d0eaa05241c0833506760ce419b875d0ece1dac0d780c3055d043629a8d2080fb014400d8001091a1d44352810d00fa070c227844100021234379847d0ef5070e00d8001091a1d440a481550eaa114c3bd410d85ce0ccc1c581490ea901f602884db09fa1a94246800100fa0e2c1c48335021a1d5417d82ed0ed21db429d858d0ae6070a086c33500a2136c2468001043e1db419d82e906720cf419b875d0ed21d9c3af876b0a76264c0868063018616342cb812b01fe04a210fc05109b613f400d8001091a1d4433d821f0ae6162c2c685d50bb2127c3bf877b0ef2358c3b0804f18b207f4360824b0ecd087e19a848d0002070e3af834706860d243b3876b0eba018c0eb81af09ee087a086c05109b60004246819d0a76264c14c82970b1a0434159827d056e1e242bc877f0bb21dec6b18d6b1741043624680010ed625bc141407d80a2006c000848d0ea204b40a48755182a1234000801b0ea2)) (q (ReplayFast.packedGroup 6 0x1443be86f30b5611ec23e84590ebe175c13b8756833f000424680510efa1bcc0cf849507b231643bc83370be217ec2f287570ef61d7c0e2c4430735067e246800100a21df40cf85fb0ef617943af85f10eae1bcc62c82770735067e246800105361dfc0e2878900a21df400d87510cf606140c181e907f234d40cf822104b606e43b386670d7e0f1c62c83eb19f5067e0e2878900021234028877d07f234d40cf801b0ea218ac0c28183054a0abc3b283a704722ff4096866700ea1afc3cd8c58855f0cd40e2878900021234028877d07fa1dec00d87510cf618ac0c28183054a1d9411c8bfd0cce1afc62c83c71aee0fb43b3807506c604fc3ad42a5838a1e241ab8001091a01443be83fd0ef6067c00d8751071a0ea409683df03fa125c1578767045a0cf20f4c48d00020a6c3bf819f038a1e241ab80510efa006c3a88c59066e125c25a8d35054a02040f48239045a1d943b3838d0742084c0fa438d891a06140c1818900020b9c19083290ed21d5c29583b083d3000424680510efa316419b84b51a6a0a9404084df00361d440e28789092e0a6c3bf819f06ae19ec3158185030606e467d86610ece269c0f48765069e00e403b8071025a015c1d383630eb90d3e24681830312000459a81fd0eae0b9c19083cd0ed107a6000848d00a21df462c8337096a34d415280810cf6006c3a884df19f61d9c27a875f033e0d5c338862b03d200e401f83e70eaa11541a7875683d3061c0c1807703d204b417383a8869f3164000848d00a21df437983e706a611041cd877a854b006c000848d0ea231640e2878900a21df433d81850306088412d81b90ece199c1528cfa866f0d5c000848d00a21df400d87510cf6146c1cb852485370d5c000848d00a21df400d87510cf612cc2fb829b0a362f8c26f822104b60cdc3b3429b80021234028877d07fa1dec2fb84b3033e006c3a886f307b6316414d8757069e14e43b4877908860e6c3af85490ad610ec3a9815107210d3e000848d00a21df42fb84b3033e32da14dc001091a01443be85f706ae14d42c783d506521d920cfc1c506ae000424680510efa0a6c1a7877f059212141ed83d9071a1e042d985350b1e0ca40cf448586ae3164000848d00a21df41a7877f09660a6c00d87510cf6146c5f1839789be088412d8cfb0ecd0e3600d8001091a1d440e28357069e1dfc164876905aa1d4c028877d09660a6c1c682670a4a0ff43bd81510ef20e460c18189013e14bc58c828c871b123400087690f12006c3a88765033e24c41c6434f853607143c48001091a01443be801b0ea21bcc0c28183069e1e0426783910376199c35f83970882113c22a83db18b21dec3aa8525029612d423a8d3507d20f1a1cbc39100021234028877d069e1e04267829b072e1d94194858f093e124c68081fc872f31640c181c50f12061414d8001091a01443be834f0f02133c1c881bb0cc2269c3798189072e1d9c1ea8527092614ec28e85250ed21de427a83fd051a1d7c3bd841108b216dc23943d5803600042468751038a1e2411c80510efa133c338896b19861da40f68754872f006c000848d0ea207143c4823918b201443be84cf0c560cf402c8493198601c401f87548723000424680510efa0d3c3c084cf053607143c4801b0ea219ec3388185030606241108391072e099c12d81b50eca1d9c33089a707aa31642c78cfb0a4e124c29d84df0ed2146c0f6828d07be304c3aa43d58036000424687510c56113c22a8c590ef61d5402c803f18b90d3e14d81c50f12000424680510efa006c3a886f30ce20d3c3b482c70ea60f5411082670eca19bc3aa8a010ef21dec2e1815105d10f562468185030600041ea81bb0cd21cec23fca070ef10f56000848d00a21df400d87510cf616b42e1875f0ef60ff404084df09ea31643b3822d19f50d3e14d81c50f12000424680510efa006c3a8862b030a060c0c4852b071a1d942698267037619844d3828905ce0bcc184876d0eaa0d3c0eb8767045a0cf424b81fd007201dc038812d00aa0e941ac875c869f134c54b429b869e0a6a1c6c1850306062411c83070d5d0d3e000848d00a21df42fd877b0bca1d7c2d5801b0ea21bcc163875302a23164172c45908f50a6e000848d00a21df42fd877b0be21d5c1ca838d0b56006c3a8829b0ed60aec3a9815100021234379829685b7018c3ae429b80021234028877d0be21d5c2fb877f0ed214ac2f2875f0aea16ac0c181890536150c17a827f0aae1d9c39889a705120c1c179876505ca1db20e2c001091a01443be8183031209b416d876506ae07143bd834f0b5617c42fb85e50eae1dfc3af83d51aae1dac2a1847f058a1da42958307167511fe246800100a21df41368357038a1dec1a785ab0be21d5c2f2875f0bee1dfc1ea8d570ed612dc191819b0ed22aa417a876687ab006c000848d0ea21bcc017875302a211f423d844308b22e821a7c001091a01443be8357038a1dec16d876504da12dc00d87510de60d3c3b381ab0a3a2e8c27a83db18b21d7c22c83d5179626fc24f802f0ea6054423d85b114521e021eac001091a01443be8357038a1dec13684b705b61d941a7876700361d4416982d10efe1d4c0a882ae86af0004246805109a21df21a7c001091a01443be801b0ea2089c268833d80021234028877d00361d4433d851d09be) (q (ReplayFast.packedGroup 6 0x1d5c14d82130eaa0c0c24680010bc61d7c0c481850bea1dfc0288a371a061dac0ae87650d0e060c2508779054a14a43b0828904c61da415983228537006c000848d0ea212dc19b82430f11084e246800101e617d43bf85e30ebe17bc3ab85ab02ba1d9426983fd00a2275c51b8185031211440278a81094212543bc82a50a52340c3b085570ed6098c29f81ad0192072c28f81f7002613ec1098bbc82bb03cc00d8001091a1d440288a370d0e24ec0c28189047a0cdc14d81ef0eaa13441528c590ec20e6c01c83530ef20eac25083b31a6a05742f185f50ebe1dfc1cb8d030ed21dac0d682b3039a0c8c01782570ea61d9c0a783b082bb006c000848d0ea203cc11e8337053607bc3aa84d1054a1d8422883fd030e2fcc28d873504ae137c096815d0ece28bc3ad439b803600042468751047a0cdc14d81ef0eaa03cc22884d10c26152c3b487810bde264a19bc4b7071a1e2214dc4d10ce61a9c3368a15003600042468751047a03cc1fe8c59054a0cdc3b0839b05362fca1cdc01b000212343a8823d01e616ac2f78b4b0ead0cde00d8001091a1d4407983fd025a052409e814f0eaa1d743a982af88a20cf20cbc257032d03ce000848d0ef6006c3a8877909a231641528761072234d4157833707be0f6c242875307361d9c11880f2873700bc25b80510d0e1234000825703562954579819b03320b5c3b48765072e1dfa079c4b70036000424687510ef20554242875301e619fc2b089d9093e144422c83ef0ebe0e6c16b82bf0efe1dac2e88d64873700bc25b848d00021de41cd83230efe146421d8549033d03ce05f801b000212343a8805901e50abe000848d054a1d841c88d35096e006c3a88c5909a21de424e84a107c20f8c2428753017e00bc52a8767046201642b080f39aee0abc64e83350ebe1dac3ac80f28ac3000424687790cfe19f44ec86a70a2211643af85610b561744663877e8ac3006c000848d0ea2055423e838b08860b9c3c085d70b1d144624680010ef2006c3a8815508ea11ec22184450ba21e043aa8cfd0efd121600d8001091a1d440aa805112762a2c64d80d50eaa027c2328769047a1c143b243b180b20f0403a83eb0c4e285467d4337800212343bd82a50ec20e4469a84b718b213443bc801b0ea20554028868712762a2c19b846501aa1d4c01783b10efe1c645e1876507aa1da2232c411082a0f041f483ed172d0cde000848d054a1d8425b84d10ef20de400d875100a21a1c110823d04622fcc28f87650ece0cdc0cc8c1f09ea128c01785ff0a4e1d4c29d8d170ed10f560c1818905f20a1a1d8cc5909a20144343848d03060624000839b05961da4296828905f60e5c17e87550eca32ac3c0439b8ba212dc00d8001091a1d440aa80510d0e2e643b283970ed2066c52a84a3039a1d9c29d81ad00b21d5c3b584430e0632721cbc183031214b417c8288872312dc1d983f90776258a1c6c71700a10d5e1318636866f006c000848d0ea2088411e876509a60664251856106450a9600d8001091a1d44028894b05490bbe3c482a5848634c20f4c4390ea5067e0288687091a060c0c480010ac6149c29c85350ed21d5c17e828880a3000424680510efa07a43bd819f17ea1dc20cfc001091a01443be81e90ef6067c3b7801b0ea206140c482a50b5617bc2f185f50eae1d7c3bf82ef044208f411882430eca1d9c3b08199183e12dc191802f0ea6053c3bc852907221da4159876b0a86340c533855685df123400080510efa07a43bd82a50bea1dfc2f1875f0b56006c3a88c59033e1dbc33d82af0ece0bbc5b383370ed50cf6231843509050bbe24680010cf6006c3a88c5900a21df40f4877b0bc61d7c15787670bde1d5c2d5819f0ede1a941c582ef06021d9219bc0c9025a04f43ae806306630dbc5e242af89e633ea152c001091a01443be81e90ef60ff462c84d100361d4433d82af06620a943b084b70537095c14d42a5891a00040f4877b055e0a9400d875118b2067c3b7862b1a62199c35f83c707da01d40a784350ea50cc6246800103d21dec15782a508661dfc00d875118b201443be83fd09a2067c3b7867b01022fcc26f878919f634c43b386670cd213d435f873b0ebe0f242dc8330855f000424680510efa07a43bd83fd09a2067c3b7801b0ea208841218bf30ec10a9600d8001091a1d4462c80510efa07a43bd83fd09a2067c3b7867b054a1d9c1578ba901022fcc3bf84f50f1234c43af86670cd216e435f873b07920cc62ae84130ef10abe24680010cf6006c3a8819f0ede31640f4877b00a21df415287670ce218ac128876503de1d54563812d02ba0cc2152cd7719f60d1419a8347067e137c3ae875f08ca1d642d3429b8a361d9c26f8cfa83d3006c000848d0ea231640cf876f02aa1bcc0f4875f04ef16fc17241e9891a000462c82770f0207a400d8751033e1dbc0aa80510efa1344379818303121de414d877f0ba211f42208411088a103c3aa89930ed20a34346873b14550a6e24680010ef2316413b878103d2006c3a8819f0ede0554028877d09a21bcc31584b30a6a331c3a9829b08ea0fc403a822104622e943b3429b891a060c0c4800108821044222840f0b1e03543aa82e70c7e264c4d3829785121da213bc01b000212343a8819f0ede055437985cb052d07a600d8001091a1d440cf876f02aa) (ReplayFast.packedGroup 6 0x25c3be85d30b8e1dbc17a8780861312ec17ac2d314e90b6e29a81e98a9217542b1410f8002123408780e91a6a006c3a88051127607a462c420f8d8213ac4e8407980021234028893b00361d4404b877d01d234d408785cd18b201e40f4c3c707da0fa44cc40798002123404b877d01e61d8400d875100a2275c1248241046a1dbc3b28767112a066416f807883cf13ac4e7410d89b2330a02ac46b01d20004246877900aa1d4c21f8001091a03cc3b080e91a6a006c3a8810f012e1df4028893b1516079c3b7807d0eca090408641e78002123404b877d00361d4412480e91a6a043c028893b1516043662c807f88ca0352032c05708b6266202ac41f083a106c210848d00021de408780f30ec2025c3be801b0ea200bc21d877f0b9a01fc3ad810d059601543b7824900ca1d9c0d58af3004e083c62c899f08b61dac23d89db13cd0196000848d012e1df400d87510ef2108420e841f08761dfc2e6841b00fe03cc3b0810d059601543b782490f25015624680010eb603cc3b0802f021e025c3be801b0ea2061c0c281e70ed601940d58767046a0154543867f0d022764393847b0a0e0fbc036406580021234079876100362bcc013825300c9079e000848d01e61d84017801b035a303453b8064821b0004246805113ae079a03fc001091a025c3be85cd00a2275c086876f00fe079e4f4876880ff000424680970efa006c3a8824901e61d84017810f03360b2c5ba8755088a11f437a8673144207bc3b28a8300fe1d9a086c001091a025c3be85cd01e61d84017810f00361d4402889d705a22d8c3b3823513d21da45ba8755088a11f437a867d0219043e000848d01e61d8404b877d00361d4402889d7025a05540a5813f02a21dbc3aa875d0ea60b4401780b716ea2a543b48779087627ac3bf40e98002123417a84310ef6025c3be84370efe173400d875118b203a43b382350d82043c33f875b13b204fc6af40e985b6000424680f30ec200cc25e81ab039a066c0748768821f316416d8001091a0bd4218877b012e1df421b877f0b9a03cc3b08033097a006c3a88235021e1d940cc879d039a1dbc0aa8cb2821f07a401c8001091a025c3be8c5909d60bd4218877b086e1dfc2e6801b0ea208d436086810e4e1414262867d0d4e1e0c01f81e70eaa043c32c876e821f11540288687091a060c0c4800102b60cac603810f012603ac14380c30a761da20f4cc59003600042468751012e1df411a86c10cfe0c3c02c82f508621dec039815103d10bde09f8c4685b7123400082f5086e1dfc079876101d21da4159876b0ef20eec210819b08621dec00d875105361dbc0aa80970efa09242e68033097a31641d98cb3079e009c1ee84a30a761d5c221847d0dea25ec33e86ab0d82279c16d876681d3123400082f5086e1dfc028868708721de4074875285eb000424680f30ec20bce01984bd07660eec1e841ed8a9226920aec30f00ed03ce000848d012e1df400d8751048e0e3204bc051129606140c18097096e07b204bc001091a03cc3b7815d0efe17dc04b876104da0bbe16982ef0645025e028894b030a060c04b822103690a5e0a88074842715246b9409780021234079876f02ba1dfc2fb821300021234079876f02ba1dfc00d875100a2252c545818503060ff43bd829705aa0af416481b50ea61dac3b4823902a21d9406a80d30126025c05987550eba0f6c0ad88fc852f000424680f30ede05743bf85f7052e126465b429785e6123400082970ed203cc3b7815d0efe17dc0288a370d0e06140c4851d07b2128c29387791a2e1d4c21d856b0a7e10942a4854d0ebe13ec3b58b6305420d443ad42f3891a0004079876f02ba1dfc2fb82ef893e32da14bc001091a03cc3b7815d0efe17dc5c6853915090576028894b030a060c0ae81ed83761e220aec15d00021234079876f00361d44136829b052e0c8c3c0849f0936066c0cc85f10ed21d9428e8c5907b6137c661858f0b0e1d5418a857909ea1d9c1138cfb0cee07b20aec001091a03cc3b7815d0ec209b41528757052f0a6c0288687091a060c0c480010646066c0cc8769052e1d920aec15d07190a962678a8885370144343848d00020b4416287530ed203a43bc415d80021234079876f00361d4402886870306062411084d10a4a17c43ab815d04721d8415282c505350a960288687091a060c0c480010646066c14dc769052f0c1c1e6415d84421344246800102ba1dec29282970ece03cc3b785e50ebe17c43ab85ab00a2275c3b282a505de154c29587690642067414d42ef891a000429f85430ed6032415cc1af14ed0a962d580510d0e12340c1818900020e5414d819d0ed214ac144830905e61d5454c876c8537006c000848d0ea20144343834f03ea0f8c02781d709461d543b685270296111c17b857108fa1d042c142978442000424680f30ede006c3a8822d044e1d843b2819906460ae4162876b05ea1da20aec001091a03cc3b785fb02ba0884109c4d10a490576000848d01e61dbc028894b030a060c3f28d2c81e70004246815d0eca134c14d80f307fa084c2928263054a1e22109c01b000212343a8805112960bbc19b80f30bde1d5c14d82130eaa0c0c24680010bc61d7c0c481850bea1dfc0288a371a061dac0ae876509a61a1c0c1826303320c8c25182b30a4e0a5a19bc0f30bde)))) (q (q (ReplayFast.packedGroup 6 0x226241ec00110b520ee000886e9073000443048378002219a40dc001103520ce0008858904b000441247e180021f82418c00111b520be0008878902f000440b4815800220523fcc0010ff120b6000889e8fdf00043f7482b8002244a413c0011211208e00088e0901f000440748218002226a3f5c0010fd52066000890e902700044764811800224723d5c0010f551ece00087b28f8300043e047a980021ea23dac0010f691ebe00087ae8f9300043e447cb80021f2a3e2c0010f891f0e00087c2901b0004467480b80022342403c00111a5200e00088028fbf00043ef47b980021ee2402c00110991eb600087ac8fef00043fb4801800220e23ffc00110811ff600088548ff7000442547f5800220ea3e9c0010fa51fce000883c8fdb000440c47e7800220fa3f1c00110851f7600088508faf000442447d58002214a3e8c001109d1f3e00089148f9b000449347c78002242a3dec00112451eee00088c88f6f000443647b1800224aa3d3c00111711e5e00088ca8f2700043e64789800224323c1c00112511e06000891e8eff0004472477d8002228a3bdc0010fe51de600089248eeb000440847718002231a3b7c00112411db600089108ed700043e34769800222da3b3c0010ffd1d9600088748ec30004452475f800222b23aec00111691d6e00088b08eb300044594757800221fa3aac00110ad1d4e00087fa8ea300043eb4747800221da3a0c00110e51c5e00087b08e0b000444347038002220a360c00111091abe000882a8d430004410469b800220da34bc00110591a5600087f48d1f0004411468d800220ba342c0010fa11a0e00088328cff0004418467b8002200233bc0010ff919d600088128ce70004406467180022012337c0010f9d19b6000889c8cb30004447464980022242311c0010fd9184e00087dc8bff00043d345a1800221ea2cbc00111dd161600088068b0700044744575800222a22b5c00111e1158600088f48aaf0004413454b800222f22a1c0011089148e00087e28a3300043de45118002224a277c00111a9134e00088ea8937000445744998002245a246c0011101121600088c288ff000448344658002202a21fc00112050f8600088c087ab00043f343cd8002238a1d8c00111b10ea600088a6874700043dd439b8002217a1cbc00111750e5600088de871b00044384353800221921a7c00110b90cde00087d4862b00044344309800221aa17ac00111b90b6600089048537000448d428f80022312144c0011231082e00087b683ab0004104820b044a0752109c4ed08b21b12107c4bf0bba080e2a481ef85ae2dda0f5c34709de08220c4cae30e5e15620c2c3c70d7a24ec39b871f1a21060e054815701b9048e209855c81e70c8413383a8817302e44de40e982da0b6204bc5a10b4e0d6c2bb40838152038a03cc15b0d4101560ab8b5080a314b4515402187820fb403a401b89760c242f68a84800301444eb848d0002025c3be80f30ec200843bf801b05361dbc2e781850aba1d4c16587690a5a1de200dc01b01d234d4246800100a224ec545818901061d4a00dc001091a025c3be80210efe060c2da875f00f201543bd81230ede17cc079876100361d440f581870ea507ae0968143026e1d545fd875c830701e4000848d00aa1dec091876f0be600843bf801b0ea201444eb81890ea6060c0968143026e1d543ae832b07460d7c1b3876b0ebe150c2ad4183891a0004010877f00a206243a989d71516060a0edc44f09b2067e1928a6e8313000424681230ede01543bd80f30ec2061e0bd80bf086a2a52091c001091a025c3be80550ef603cc3b0801b0ea209240c28753005e048c3ad813d030e1d9c0d58af304961d9462c8057017e10d4070816f0eaa00fc4c781ee830f006c000848d0ea2025c3be80210efe173c124820f0ee90616000848d012e1df4010877f0b9e006c3a8805113ae2a2c0a7818393be1de2091c163016e293a03cc7570002123404b877d00421dfc2e0805113ae11fa010c001091a01543bd80f30ec2025c3be84bb086601e43b7812304261d7c08785bd00421d5a087c5eb14e50086000848d00aa1dec07987610976048c109875f012e1df4087876503320c8c125876709d2006c3a880790ede09240c38185068e080c33e86a7086631640108753029e28c2010c02f039a0084070812d02de0e1c18187548247000424680790ede03cc3b080510d0e060c0c482cd0ed2048c3ab82fd051214bc3bc4123891a0004079876105821dac03c876f00aa1dec21984bb00a228dc0c281890bd614d40cf853f05420d0c0f4875e821f000424680790ede01543bd843301e61d8425d80510d0e060c0c4810f0bd614d42b682cd0ed20be4144812307a9043e000848d012e1df400d875100f21dbc12480f30ec21d5c3c183010a4619cc353810f05ae076c1c5410f8002123404b877d0f06006c3a880790ede09243ab85230cea1c9c28280f30ec212ec02a877b04261d7c273877480f3000424680550ef610cc07987610976025c3be801b0ea20144343818703060624169807d0612324c2fc87790ada1d943ab87830a922e3429382410ebe1da42d7830703d60a3c33a84110e8e161202ac001091a03cc3b080970efa006c3a880790efe0154087824904821dbc03e876480ab000424680f30ec201e43bf84bb00aa) (ReplayFast.packedGroup 6 0x6840d385b707c21e242a78ab68def2e842688be3104e0a9429287c70b56179429587890a8211642aa86f70e7122d65d082d907aa13440a88be308ca209c67b8583076a0f1c35b86bd0d7e1cdc33388b506a612dc0178bf305a2147c0cb8ab0916b064442d81bf0376156c03484a9116711bc362428d807a064c14648b189ae315a457c25b10ad07c60c981f0915b0644512488b807a08f403b4861899e17a429247a584de147a0f8c2f903e11e8e1ff85f506b11e5639b86bd07890e1e1128347070e2b0c5ab468b84d22af21b6c36d16550a3614686070d1505fe0bc817e8003278400046ad805602fc1c2466b8b7e05041c4411f8f822e843af811f032219ac16c84650d5a209c21d80bd07c2069c0dd86670d7e1e523d0c4e3048a174c283479588ca336432a85828d5b1f043af811f17420b6433584650f2a0ec466c8583076a02fc014819103aa10fc1ff843502f2036c057804b156a11440448221090601840df8461109619a43c484f1034a150435641d5876a17441e386bd0d7e1cdc33381d48f2b33642c183b50322335442581a50d0335441e3466b8f82047c16c875f01362e843358583076a1a0423f87950762283c64b843f0d5e1e660a3870e8f2b2e843af868108fe10043358583076a026c0c88b5d037e088411b8757009a265c096870f985a0352340cba10cd6160c04d81910d02209c1da83c70d7a1afc321866701a206fc0dd80b1045e09140d081a710960ec41f086c78a9a0af453b46818cd6160c1da8191078e1af435f86430e6e199c431885b037e04b42ad823b048a17343ab83b1087e0ffc556466b83220eec01683fb080a2704387843f08fe209c2e6865710c604b409d81470fae2d4c35746578c86191c332873b03ab216c2ad4121834a048205ec2c3017a00a457381d501bd13ae2d8814106922b14151412189e20d1411586ad0d560e0a08fc75f0242047c1a943858876184453f81d582d602ba08fcba100561d7c23280bf0f2a0ec408f822104de0954130847f10961d5c27582f903aa1f5c0af8611104e0b643d18cd90b060a8628387250d7e19520eacba109d61b3c05f834503aa10fc21a817913a6209c3d18a27070507561a2805b09d6050422d85d3070e1a9c33e86cb041212bc000411f97421e541d886d70cd600ac15081a1035631440d6884b05b204b40b5817902be0f842788cd90d5e10fc3eb83410b06116c02d83b50d961b1c32b8681023e039c0ea42a1974202fc3ca83b100561d7c150816b02f2057c05786af087e1f5c1c28827087629fa1c2c5d108b600ac57982bf07c20d044fa42a197421b5c33586cf017e00ac52c861100a6017c03088270fae212c1a28799057e0f843d087a3070a1a9c35280010cfa28dc2a284f10352075413d82a08f4717442dc85cf087e1e2423f843507fe1862050c2fb01420a421c2c88b070a11fc17d81810d5d1e8609981410d5e10fc1ff82148f3300ac579479580561e3e135817705a21a4e6288af282432e843e0809b02420d4c01583b10f1e296c34982d88d4706b4351478f82a6051409c843f0d5e1f5c1ff8d7c8d27160c06a86430d7a19561da83c686b313441378bf2869b054c2e98ce885470bf42e5838482431f0404d8353005609ac09082a3110a2964096817d04d600ac5d08c331aae0d343eb83e108fe212c21f81ab15e60b4c4308826869b355c3c787a30f321e543d080b30356116c57982d31ad21e92151c12100c2212a090c26b00560484029801d00be30cc6ab8af305a60a8c0e5819917421f5c1f0882705b211fc3ab80b3069a06a42a284f104521a4a151cba1097a1f5c1f0882705b2160c059834d0352151427883b516b104865d0802b110a09ac52c817d025a10fc3eb845b00b6355c16c83e109e206a4059834d0242195c32a86cb146e0a8a03cc35900f122ae17e85c9071522a625583c6914f00a4502443d8bea10f2452c2bb017e0a9c1548017083e1c22451c25315e50a9e15d82a6914310d45f2489f84e2341a44ec22d037910f61fe8163087a122244dc43107ee27b243cc22303a634221b8c0c506e2119c43c888e913306ac030802b004d1a8e25d89a085171a8c14548978c86224e332886c9123054423a488f8a9e0dc4156488d8be2125c292412582be0492445c5cf16dd2226362871a910f10042eb8c8a910b05941358a589107091c37e488186b204a243fc19d094521ee4ae847490f300740944877867e06a41044875944221a2439c3fd14d121c6574855a90df08b402c829690db06940de486b88ce10ba434c22f1259219e23180c5085d219602683ff132d037616a80dc803714d4169801a90c3173451f485f8192303242ec5b518dd216e25681ba825704ac0ad80ec90b3173c2ad45a9805630322bbc4bd006607321b5c129024a023c076835906d51176273845c824f16a409380eb0aed215e2ee84f51705215605f8b4f01b60b1c057485388021482428c17111560e92370c5cd082e10442ae89fb19e5000600086e08db7000436d448f8002123a302c0010c09180e00086028dbb000436e40038002000a371c0010dc5213e000888a909b00044444835800220d240ec0011039207e000881e9097000444b484980022282422c00111191f6600087d88fb700043ed47f180021fc2421c00111e5210600088cc8fd300043f4483f8002)) (q (ReplayFast.packedGroup 6 0x11fc12488bd0b060eec17088b706a606440df86690a271c9c28948bd817e14ac45e85ab0ba622dc21f8423118305bc58348bd9742092416c88bb89c60a820aec4e3076a141c501872500120572295cba10dae1ba421d8435104e10fc29583b505b122de2e785d30b7a209c21f8bcd0f1100063e0811f0ebe008c45b80af017e05b43af8ba107aa11fc0008583077600c417089b506a6209c0c88247037e19a4393845d0f122efc21f85cd0a27141c1aac4e305b100065d083d508fe02fc0b6875f0002209c21d82d5136a2a5400b83530322091c1aa83e1037e197c33487270a26346429f85490f120b6427383b5163d144e2d585e10a0e139c3c4400187aa1b3c05f88b906a600bc1688187152a10fc20e841f0b9a144c35e873700020f840d68a7718bd22e65d08191048e06fc33386690d7e1c9c22e8789177e10fc2e683eb8a0e0fac1e348b7916e2e8435783d508fe05b413f83530322091c0df86670d7e0f1c1f6866281bb10ec06e48b7817e160c3578439006205b406d48b18776226a170c02f05c1229622889c290d7031443547198b9a33a226dc4db0bd6293237bc24911ad0d562a683548d0301641138b7c83e3099c45841058d7a25dc003800f00de0fb41e0402380460fe41fe87c10ebe047c1ea858303e20ec421f8ba102aa13241a984b70d9e144c35e893b0c861cdc315888b020a1d5c4318465021216341f088270ba200022c6c02f0e31144e5d084eb8caa0b62264c191048625940df80090cce1afc187802083e307c43e0811f17420f5401183f90b060ff43af843f08ca054416c8377876a22da177c26d0bee0bba0f8c4c906ee07c400c802508d20d4a264cba100460fe43e085830ebe047c1ea83fd087e0b641da80bf00a6004c00e846906a60644264870905760f840d3868089930ed420d841f078e198c35b822d0426212c3c484f506ca17942d3446984da0b4457943778f82047c5d083d500460fe42c180bf05b20ed40f88353096e00bc38082d110be2aa401381990e120f8442581a10eae10ec02c84f1007a089c41380710a8a2b8c31341f19742008c1fc858305b20ed45ae80230f821d7c08f83d505b206440f881bf0376144c11c822d0342069c3ab884b07c20d7410b8bbb11490b8e0c88243131509fe01782d101c507c60df81bb044208b40d081a710962f041f041d985761bda084c02f035a0afc0e740ff825a121a011c75f0046088408f87c101fe2e841d8826d04b6099c16c83d506a60644425875700b2069401e894f00e103fe16c8023023e1f0407f8353032208845d083d5037e199c1878469020b088403a888b00b21d5c128884a81ff008c11084fd023e1f0412b826301fe04145d0846519ee0f5436b884b0eae160c374805909e200f417c83b500e214ac3138977087e1b1435382af086a115c45d838a820f00cc44d40ff8046098c11084fd023e1f0441380ff08ca041604d83d50dae1d5c0a78713007a064c17c888b0c5225dc4c689a70d4e07c4148838b0afe132207fc4b30046098c12b81d906f202fc21d802f10ce0b5c107861101be09fc0578105021203fc083816f02ae0ddc1718579087e13441f38ba1093a15a42c6878910961f5c29f87c709e611642754867887600bc351c54d0d451d3e2a682bd06a91bfe2598b788def12cc2fb8b78880730ac3534023823e1f042018023076111a60aa82af087d0fd61c586a70d4a25dc3438291000a01da157c12d029e052409e84650d5e0abc3eb436992ee01d2011c0230ebd0a8e15582ad06d20a02011c4d105b20f541fa843f02aa008c2c18cf7076612d41dd846511fe14944b1809b086e16ac1a980d5104e064432b402397420b641da83f5087e055436b86e909a2008c29588270966149428f85ab0bd2177426f84fb0f8e1e2417e84590546119405f86f70aaa0f840d782c3055a10ec217836f08d115565d585470aa91bde29f854d07c22eac2aac34315890a8e04d8ce8804713440aa8ba10dae1ba42958827096614942d585e90bba1f1c3c4845900461a9c35489770d7a276444583c308f21d5c1d58441088e2a04357402385fa10a4011802502aa0a8c1c58bab066a090c1f082ad05820d4a295c1550ba20f1c35e893b0dea1cdc315847b08fa28ac1f8852b00de00ec22643f589a22e845d4882717ea160c1da86f70dfe119443383f5084622ec3a788bd0bde178c3e3878905fa14ac2a0855490cf1bdc21288c10e9f04b40a4848308a21aba1fac0bf085e219c5d888b908ae1f5c3c4874f00ae13b41fa48c19752209c37f84650dee14fc21288bb117a17bc3e382fd0a5615562aa87370e621af44d383c3001e003414848bd97e612241a9816f0322090c357803b12c922ee2d585c50902113c3e348b9817e10bc4338bb108ae1f5c3c488b58a8213b41a485b90b291bfe0a788b68def10d41e384650d7a026c0a78c088d131bfc34482908807100c2688be3104d100e16c86f70bf62e843e0875f023e13443f2808107aa100c1a984df1402160c05786af076a22d42328143116f0f1c35e864310c522d62fd8ba1086a2efc0bd8bed17de21cc3c482bb0fae115c2a083e100ae069c1fa86e68def1f043af811f17420b6421f88b507aa13445f188270dee12d425b858306a60ed45778191078e08b435e86bf1096190c39b866710c6216c0dd84650ab6) (q (ReplayFast.packedGroup 6 0x2ec0c14a73888a00ec22d805710f51d16221874494e3064460d4a6f832600f430448d580762352536c24716a9232625b88c88087055449886f50e6e010a454c3b504860f1c454893b0c5629ae0aa88ce86ab02741d6835493f325ec4fc83c094d300f43c34a6788b602d2527c4b9086e15a2526ca4119820efc5808a1e949317dc259856493071cdc3338982948f0fc423d407f951624ec03f4a3d8e4a1c7c4ec89d7143e1f02454c6f50de61af44eb88a916b528e665a8bb8946f115c3624a33930e0f22518c6bd0da928be01e8227166128a64ec830f119a11e2513c241144b00f45984a05846a27ee02c807491ab116c02b88d493f30fa423d49f5814631fa4f9c2451219279e124815c929b063c445894d17a9279617c88e893c3066c6b749dd82a62cba4edc14f0492274e06a8c410a0d274602b86c8939f0d841d349cd8b9a15724e4c5cd120e271e519855c93870ed43a449bf832214b44b749bd8726163a4dbc44f0be626324d7c17d07fe17cc56d49a1831e08ec0df498d87fe26324cac11b022e1b12042c6430c8e2624510873b031a140c04284cc931f110c2e18cdc931b05f439a48f5860a23d24c4c6430c8e199439d898390b61562471c14711c525c6283823b09991d263a4855892df151460d89950ab125b6025816b022525ae026826101ef137407b495d8076262448a495b829e02744988c0892b301641188074926b28e403a44d7813a054c3d08c4101a912fe26b8263097e0ff42fa85249263090c4bb866517b21cb2496c3fd1a1d24ae04e80d4925317444bd873b0087010c23e49278dc232ea492c0590cc5248e4d3871c924306444b2491f84860e2c353891d92ee199448dc077000e2f5248cc32f0b1d245e1d688ee922b00ec0a48076922705144b449118a0e272437e490f881e0a42486c4e312170eb41da8a0291a701040a288d292132884483c4e30a0d10f6231843c920b104c57a4903847a00f40a7809d166123fe2e5844313ba0e2a47ac041138d23ce02088d291e301043df48ef876a0f12203c435080e05e430c438393060e0a476c23d027a0e02475c52d0aba1cdc39886bd134e0efc20a8af491d3029c0c9852d16421572472c15319e1238e0208447012a25d459c47438e8606fa470c25709f5237e005896489830914257c1a709820f0a102c5bd1a25044627284af040903be089811102b603ba46ecb1b01a9236e227895891b317a44f248d592ba11ea469c09d01aa18fc4a482ff031e03f420687be91a3174c12488cf88f623361f880749197089459348c985a209b40e848ad847201da36cc2630db11bfe12488ac81eb050407a43d78b720f5a1c2c2c30dfd00d601a8384918f0f7467c459f8bb6167a462c5c31651223621d8c7689ab1354446436d845627ca177c4bb05dd02de05b836c8cd70d2433548c3845e33fa186c17b061922f621a8c72911f10d4634486189662182063c0c7111d22e60b48c348b670ffc55a40b9857602e219ec1630679133e26785b2916f12ec5e1486b84be336a3cdc27116451a7e2f3869e8ebf02a44b646e9835e2ada367c541076a30a41e340238356008a358c5410961144e21c803101b513ae1da81a716bd13064be81bc889b053c09e87f686ef00ac0e34355995a035217dc02b1519047e0a3896881830304584409b8bae2ed2011c24b039500063e0800108ca047c1ea875f015a008c23f84eb05f60ec41248ba10dae1ba404d80d50c86191c54589770d7a25ec352807700ea22ac01d800900ae0fc422686af00421f5c448858317a210fa17dc7c10002119408f83d506aa00f43ab803b0d5e001c056802308fe13ac3af88630c86199444a82fb06a50d563e0875f000202b408f83d508ca008c23f84eb1742026c1aa8235109613041bb841b0842218c321897700de015c1f887d719d22da40b4843e86ef008c3e0847f023e0f541238353000211945d0875f015a13ac16c82f306ee160a260c24706a609043ab8ba10ebe01f441388630b9a190c21f89770d7a0c44037879b0b050d5623f875f06aa2e8403b85130c610ebe1dd83b309810d5623f8ba106aa2e8403b86310e4e18ac49d86cf0d62026c16c886b131619541d7486b8dae1c4c0c981910eae0d4c03e88270b823212275cba1025a05440a78143026e10fc1d886af0fae114461a88fd17a2212c3ab8583046a016401e80710c5624ec27546998e1a18aa201c54910d50bee12381be85bb064c17882870d320b7216fc05712e10006011847f00021f0408f83d5007602fc07880af0ebe0bec20183b105be22dc1a981911172209c06e812d12c922de16f87c10ebe000407880af023e0f5417d83b1174202fc017827f05a2061c09681610e1210fc3eb843b00ca173441342df8f82047c3af800101e202bc17d83d5076208d4120824710961d5c1a9819905bd215607686f888071f0408f875f000203c405782fb10aa100c110824706a600bc1d8858305a2338242ac0f1025a0ec42c184390a5700c442a4403880618ac4a587c1023e1d7c00080f1015e0bec05f83b10b0610e4018870905a20d4c264c191037d100e00087c1007601da17dc2fb017e0f5401d81490492100c2c1807712ee1a9c5d084c90a560d4c0178a7f104e173c1c54403849202fc1dd88b708060e2a000c0230f821d7c08f8001017e2e841d886af07aa) (ReplayFast.packedGroup 6 0x245c5808bba81d704b46668a5f09a613bc47d8139028a210c2a185570a52171423180c500be342c2d9812901d60884134833510821684175838294bf100409689170d721af435f87370cce297c41b8831028a1a5c025899704420974436883e94bf100447d8a5f0e6a16ac2f18b650ab9297e1d68401013a11041f286df132e14a4110825d107621b44244a31813a28c40968a5f0fd203545fa86430a461af448b4a5f813a333450784d312ff25fc48b4a31813a297c3f483fd17ea17ec47d87350a461fc422083ad122e14a45184a5f813a10046668a0f192a2ab42698837007212341d68917130f063c4c3437d86fa1f02521c26d058a0c8a4a8ca571486297c3d2437d86fa1dac3e487c50f522e0403689510bfe0e4428c83b5158632e41d14ac382a2134425b83b5078e048c4c786bd0b561f2c3218ba301aa0f6404f8ce50f69254626884b7199a30cc5218519074616ac1da815314822b0c1df840f12a12e065c0806d126e13443e183a317ea053c28c83b5078e048c35e85ab0b8a190c3e58c9b01aa113c3d5809f13261ed25c0c937096e13443e185ff0746290c1fe802b04de16ac2f785e30f4a2aec2d987cb0f2613ec3d687ab0892132c09c834901320c0c01c864a926f1f943e1437d86fa1f0244dc02d11350df63e4893706fa1ea45fd83a286fb1f1403687a90c0a18d43e183a30ed61ebc5fa8519076a0df42ff8243029e2de61e38c7709d61af402b80b50c862c2a1becbf50a320ed45bc81230f2a16ac2e286670e7232343e587ab01322ed4321863f0d7a252447783ab081a104c5c08559007212b407e837d03792de65fa8519025a051447d87ab0f9616cc2e2822104ba2fa43d949378f8a1ea462f893700d928d60d28a34926f1dac3d784d1199e17fc0a8898f0f9617c45bc8c130f26336c1ed83f9033e14643da83b5126e0f1a609c4590b6e304a5bcc22104b61ecc02c81a516f1336e2f882a5010212d427a85190f660ed43ca86671139333e64b8ccd0f5614640a383b5185a326a62fcc610f861dac5fa8a01141e14643d585ff076a317a665c4e315ca2e2a662c2d3193932fe5c586a0824f13e45a981268c6718cc3884cbb8a3a13d44164cb982a617440914cb5878e32ce5808050995b116c23a48ff85fa23fa655cbf70f0532762a485e11a31324e09f8804991714b44e14c85888a11d2641c5dd09f524de49b8b3886270c4c1404c7f84521d4a63cc0c70a8531de03a862b151624ec06a841507911d0e0c6874315e931ce16b88e098df0e342de839a98db05e45224c698486255a62fc3c7126e346a62ec5450ee12eb60c48ae308262eb262cc7bd0a52156262bc7e117761fc25e1c4ed1785312e2a28ae2987f13b461f4c47889e067a4e3c9c70a0d31162e481451a79310e5dd88349247131c57a8923132131061e186b709c6091c3628a0308de255a536c4e30b9a29b261ac5c308f930a6120884c970b091428344b189622b8c39b86b71709309e2a28706983f13d40404c1d926e326a60ac4e316a9044650a8110982715042ad87390c8a276406a841108ed30360aa8a4100e63304315847d13ae286a4c2c4ad13092a164ef8a4115092fa60d2886d10e212ac5f449678712259c37e4c05860223fa5b8cb7103792ffe57c829693bf290435d4593928a164a3cac6450d7e332c06a41238f2a190c32386bd02451e5606a89df082a1e525fdc5d117e3054c5624bed926e2ed2272c4e5046a2d525f4c6670cd21afc091c73b02460f1244ec1a511392f2e11783c9178f25f443644db8666136a561c5d115852f16115886c942f14a42d68a16949317dc2598539171a107c5244bc38a822b8a5e0c4e10b6a2d525dec5290b8615725ddc52918f12ed60a28c9a976310cc2fc84bb0ad92ebe0a38c9a975b1adc1e243a184420cd417383a097570b6c4214ba78b76171c1c682db10752e863bd82db0fe12e5e2dd85c716fb205c16d8814946b08b451a4b7999720a5a5bbca0710852dce33386690c8a1cec06a80d3082e02c45f4855888a7114c4c94b718cce19a4322873b13bd2dbe2708ab910b92db62e586ba96cf055c3fd4b658ab614a42a087b08e671ccc3794b5f8a821dfa5aec2b50a952d662968559095a06f25a9c5db1b052d460988800969f1514576c52d0ab1129629681bd0c1e19a42528aec96970144346875b0596020a59ec2cb057e1d8259dc30b01f92ce604f80d4965721c4252860e830b173c0c24b298b6e156a593c45708e52c8e3f082330fb12c6e124839a946b28d40de438786020e1a58cc24509dd2c4e11d848c961f1bd423a4b098b860f3257cc1530c5618c4545897b01aa10446b84ae989b213443de4add866620ba386c70d082210344ee470d88fa1aec37984150e192b562e885cd07292b3641b85d107352b1665f8cf4958733046b84abd8a5a06444c4435588820d5255bc5af0b292ad60b78c109203053c4804ab38dfa069c2a38acc954f090c48ec14f01aa24743214aa58866113c2f58481084a2ee254cc45f00ae1b12470c4bb08660ff42fa84d11472146c5f9854911c12a5e2d5855c91e305144784a9380762a4602b899a951f14b4050c19101412a3625083e69513062c3044a878a521b524aec0a312b926c602b83411361020e0b58082926b241c02c8934950b103c64041838e4a276418788ce8177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec1d983fb005a0f3c24b84910926322c31f8abd0eb2333c64787bd064a31ac60987790bb6330c2c480ab10e131ae09d814718d5333e00784131311322e04e80d5023e04ec635c67f1afa1f425afc289122e0bac35e812d02761cdc3e880c500be2f4c561877893070a2420289b707fe05f42cb87bd155a245c29486c10d7a1afc0c78982965315042db8552958715045944a3581360df24e0c3cd0f62212411585b917d11cce3248913103d0e3e2948bbb16be156204dc06d013619d43db838f10561ccc3f789c112b6208a4e0c6750f6e0e3c41587330fde054404e84d1138215ac1fc84b501aa0544321864712ee25ec437882d04b614942d585e505ca1e0a4e0c6750e9725043f74733871e20ac04e829b199a15ac1d683b5078e1af4321873313ba208a399cccd0ad60eb404e8c970d0611140a38809019a116c22c80b10fba1e0c391c1650e450e3e04e829b17ea15ac1d683b5078a1af435f86430cce0e3c3f78bff105a1ccc63388228e672fd42b5829b076a280445c86830fba00ec0a18a90871f0a6c507882312261a0c2d9822104ba21b4416409b80da026c3a58ac30ff20e3c33880438ba2010a1c7cac30ff21344635858507760ecc1fc84b513820f2c00a801308360e3c407873304b6099c33b875300b200f451a47338a4a0a942d585e5102a205c294873305c90e3e268812d027e0e3c3fb4c6b901e1fe403383bd076a245c01b86b70d7a1bd45ff867718d632e434a880f122e1afc33383b515de08e43a981f10316067442d8c8b0ecd32e601d84451ace266a635c12d027e03e43fb4bff8d7e199c49d862b00b206945b2c22d03722bf6003807081f303144078b6900c6108c233802701f2205a561c4d1013a0544561831501aa190c32389770d7a25ec562881307f212d456682f50ba2090c5238bfe959b2b34292822104ce01dc01e8702959b16ac2f282e50f012b161d683c89587054423584d116ca33c456183f9096a2bf41cd8acd15892d96268815105d6027406a86430c8e25dc4bd8b6507f212d457e8c5f0a4a16ac2f282e50719317e110826700ee2e0601e875495fb054404e80d50c8619944bb8cf50b562bf42924b6582a2027406a864712f6190c4bb8839157a263c67a8575108616ac29d819f198611042ab897392e6224254bc3f100dd1d2e04d806d0e9619cc3fc880f17ea16141da89170d7a1afc59987370cce07d4338824317762bbc40a812d11f507d61d683fd101e13442fd8a0101561a54051803b0022062c0c8818f0ece1d4c13383210a4a07d424982b103ae227433b474b813602743a5831510322fd440983ad07922a9c35e82f50c86280468d868c8e97027404d806d0e96281c52e8aa7106e2fd441c4a5d90622fd42774a07922e0bac35e812d029e050c39b8831104a0ff447d8451079a1cd42948a968e97026c04e84d100da1d2c5b28a5d07f212d45fa883701aa190c32389770cca1cec5038afd84422bf2503c525054a16ac50387ce94bb027426884d31072297c1fe85fb1402035401d80ab0c862af44bb857500ee088411c822d0a4a1684288849709260c8452e82b096cb13440968143026e297c1dd83b307f212d44e08bf50796005400987fb08360e3e5e9812916d213ec28f838f0a35297e2698a010aad1d2e04e8067077a245c01b86b70d7a1afc321866705d6050c3a588371402206a3a5c137028604b41da889d01a202c40738a010ff620fc0318b6917a6108c24c802701f306845e140e78d2e1fb445c881e8137134403680e701f21fe4407866f199a161448b86bd0dea1cdc04d867103aa01442e8818b031e1d9c5c587530d2a09a43a5409b80da203c48b86bd0dea1ae41d6840109a2325c13880ab0d2a028c2228c8f19462054293852d0be213543b38325033e0ac41f2809b192a205c096829e81f301b407380f90fd6333440983ad07922fec35e82f50c86325c08f868c81f301b407380f914be33c45618ccd17f61f82561cbfb09dd297e0968153028e0e6c3f088250802333402584ef132e245c110825d0d7e1924333886c81f3027403680e709a203e46788a5f066e148c06a8c1307f212d4321877b0cca1794292822104ce06fc0c7875094bf0274268806d0802333464b8271146220e4055844501aa304c3238abd0ac225ec2ba85e508fa14942e184970926210c4c0832510e315cc15840f980da039c268812d0276051c07c8a31066e1f4c29180c507760ecc1fc84b513820f2c009841b17a62da43bd87d909f615042db81a50a3e08844384a31999a325c2ab40f9828e04b404e84d100da0eb448b86b91666323c07583370d0a1fc422a85f1132602b43ed8c07032200e400840eb8802325c64a8aad103600e4635881c81cf134407586730ff2203c3378bf5141e161433883ad11de1ae435e8949134e1cdc5dd8815089e17bc47d8c8d025a059c34a87f701462a3c3b3853b0b1e0b9c18c832f10061d4c073804101f103ae04e80eb10321fac5fa8813075a2cbc50782f5025a04e40a288fb100a1a344088463018a017c2d985290b8a04a41108269066a1c0c4bfc301070503ae51880eb05d625fc2918bf50fd125fe04e84d1199a134c41c84ef01aa191c55e873b0aea2eec421844f0bde14ec646858f0aae0cbc46985a085d702744bf40eb946204b407587e90fc22fd447d85230fe2) (ReplayFast.packedGroup 6 0x268c3e6498f8ffa1ec45b18443164d148626885e50a42149427a898e96bf04fc268806d044201a4292851f0426179426f877d0ffa2d1e364845716c508b603683ad07921af4096809b017e08b4565c7e10736208c09f8ac397fe1f8c32480630a172e7c517877e845b01b41d683c90d7e199c35e86f5076a04b404d822d0a160cdc3f789830be202044c4877b145f11644d145f184b6099c3ec87510a1f06940c781b88a17125c03683ad079224ec31586bd025a026c05f813f0296142c3db8801103607c43aa803d00e2014c1f88bd313460e32285c49300da0eb41e486bf0cce1af437a84d117fe17c4287850b143628bc528c459038a268c3418a4999861f324d1c7370dea2ca42db89a2946b1c140f88682945f125c682889694371afc33386bd0e6e13d441687f316b20d9c42282c7074d17c603683ad07922ffc35f8667127618ac35e87370dea14844e7825b010216ac2f88a0708b2071423987cd081e2ca2503c25b092e225c3fe818f157e06840dc49cf8e6e1bd4416877d0b6e2ca422c89a3881e11ca290c4d10bca148412d898f84ce1d2e3f9874117ee00f4617422d892e1adc03683b5045a0cdc09f814b00d2200440d821303e20e343aa8bf7044e018c419422d8442125c35e87370dea1afc35b806d076a04b4268822d0fde260c290874b1313137c27a87d9034a1b9c2a286130576273a4c1c06d0bca17c43bd81c50fe108b611084d100da08e4116814b00d2084c44b85e50a4213d44b9c74103e2207a44bc69b03e2213a2b8c89719350b762d0827b0ae20b724b4c43b058615344d180bc90ff14e443f496582a2055433848df829e090c34e488785922922437c6b910c7029c5374777807a22b23a5cac30ef51b361d6818b0016128c2938ca28caf14b4640463b8fde0554411453383261da21fcc16d0d41041606a81230c8e12ac52840958a8a15043cb401180da0e4400886750b0a0eb404a866f07921ae40828671075a0f2449d862b0d7a1cdc5dd881507f219cc25ac1550817174454243f98bde23ec496812d11161d4a082c4b7020a029c3b3819b148504163f2867304da12dc6478815054a0f641ef8ce510d61d9c5378752812b30cc33881050d7a1cdc04a41058caa203a04ac40106b216ac137880f1776156c40a8541110e205a008c39100da027404a80110ad6208c1d681050eee1fba082c40104de134425b89dd105625442d9818b03321a0c4788704802302741c8801107f2204c3f582f5075a053c64880d50e06190c13181050f7e00e401d80f70d1a0b9c199832d10221d6c29488dc87f30e4404e83f90a4613bc0a780d50c86191c4bb873b111616842058bfb09a5102e49685ab0bde2dda1fcc91705d61af439b83f9081623940a887e08817281c3f443f985d604b423588fb140e315a008c09d04de10041ac85ab0022204c17a83ad07f220640a98ce9118a116440888870f010fe6200826f09a212dc4a885b30316066434688f10e0500461fc840106b216ac13784b70022134c5f884ee802300ac04e83ad122e0bac599812d18a2265c0e58039031600421fcc40106b216ac26884b70f4a09bc015846b12a2178c0cd819909f60184047812d05d6297408fc57513ca168204ac06d0fca30cc04a856b0e9620aa04ac7e504da027425b80951032204c3f583ad02a2231440882a507b20f7c672886b0eb61c0c4318a6f0c7d025604a87e5013a134417580d509a6148c323897b0e76047c5a38ba307be0fe450d8cdc87f3170c2db88430ac221ac27a85a1145e144208fc5ab0bca0b942b0409584da027426884b7025a02540a881470a461a141d689170d72323c3f885f1054a11541ef8993015a301a04ac7e5013a12dc26987e9075a245c0a186b90d2e2254246803d14de182424d818b148500361be8871104e11941a9847f05b201b404a83b1001a10fc0a9811f0b0633341ea8aa70486001446f411f82a60ed40ea800b0e1d003616c8bf50b060ed400683d5154e053c1218005159500365fa858305b2000414286cd0e520fe448986af023e0354049800d176e23bc64685b305ce1af42d582211ae90fe632186bd11de003c4c486570b8a14ca08fc2d917ea160c1da83fd027205143eb86af08c62fac2d985e3044209743c48c3f034a212a04ac40b0c7601b416c800112d210fc04a83d502a225cc2c183f9096a21bc08f80d50d5e0014005896504721d5c0ce81f090df054403684d10c86191c4bb897b10de212c12d85250b561794172878892e705441da83c70e1e1af435f80050016190c333899b1836034c3ccc0570169025603682d9199a325c2c186af076a02543cc496980da0b645fa8a0f1402160c1ea86af076a050c616896890e328d41be806d05120c243b78775013a21c41ca8bfb154e1db4311840507fe165c1da891705d61af409c81450e6e1f4433f8bbb08c62fac2d987bd0b561764110855b0ef212b461f48718eea027414488710c46260c3b6815119ea263c06a85ab15d21ef43218647157a25dc4bd87590a76067c661844112e619fa4c1c09d0512260c2cb83bb116210c400a801306762c4424887d1026e03543238abd0e761d645af87790a82156c2d585ad188e1ef25afc3f7086211842f38bb3090214fc2278c5893070a2448b82eb026e2ffc3e888b90cd921c63ba809d0512260c3b68b5f0b2e)) (q (ReplayFast.packedGroup 6 0xd6e3fb8b390fcd030e47e8c0701850a7e3d38b39102d0a0633b8b39108903ee11683ad0bee01b4259843b05aa03ec64e856d14ea05b429382810d1a1e0440885b113e90a061da8ac50d7a1bd465c8835038a1a6a116c887025a054407d8767158a1fe435f86670d72029c1d6806b8322182403581be81f70eb42fb8887096602fc21d80dd05aa024c057856d14ea149c24f81f101861ae456240c38dbe110c4268a6f0ed10016036809b017e33dc0028523107215ac27780c3045a158414f82810aae111401d80a300de18a4318894912f603ec23a80e508ae116c2a1816118910a060368cf7018608b42b081ff0b3e0a0442185110886170c4af80e8853f014c02b8bf70a850a060368cf7045a15842f284f51706125c2cf81f10502210c2d087390886170c11c8a28850333dc2cf8bbd108508b6036881309a21164276829f0b6e150437986ef13ae251459485910a4e14b4294856f0aea260442141ff80da204c110825b04ce14442d081a501d2063c4a740c3902602fc09f814b0a86155c061856117ee119c1b38013003a01e43af82810aea0a9c296854b032225ba061c13f0a8602e40a585571026116427689a312ee199435883ed01862d9428840c3902602fc5b1841b084a2dac374857514e2152a05cc8130342069c0d2854b0a2202e42128b62800b026c03681ff07b60f7c1168005066e1f843f587ef158a0ed435c86bd0d7e269c37a8a2f0cce260c24a835a800b01b41d684d1000a0bd41cd8823076a0f245ff86bd1276192437a8737145e18ac65c877f0eee209427a882f04a2030c0fe8497033a14741d485ab13d1030e199832d079a0ea405388c4800b01b404d80c3062a0a6c56286bd12761bd4315829f0eee1e04381826701d2135400240e980b23262061c06d075a026c1da83c90d7a24ec37a862b01861edc62f829f19720e3440d859f1076110c61a40c380da0eb41e4893b0c561af437a83b509a22ffc65c87770a1a00144e780c30f061a0c51a82e5038a127c2d58a4881871af437a86b909a201b414f88970d36213c24f832701d207e404981d7191e030c3d8450d84b6099c3a040058bca1af437a86b9134e0eb4268850d12e6001424b8cba8a1b1794036816d02c2207c40e87ed09ea116c5c18475092e110c59a8834800b17944d384d112e6125c28b851d000a13d4647881f0b3e2122116c1ff07be0f6c1d6809b0a1a1fac18a82f502962b1434686b90d7e199c116870303e203a40c580930c1201ac61c450d825a07fc1ef806d075a026c1da83c90d721af435f89a70dea199c28683370fc21fbc4c18a2f06b71dec290806d13122e0c24b8933066a0d941b3835b0fb230043e987df034a1d4402d887892670e9c1d282c705ce17c43ed450d80da0eb41e486bd025a026c05f813f0a1a0e6c56188228e9719243bf851580c62e7a286c14b027e01b41d683c912761af435c83b5013614343db8801103628bc1c68bf700a6004c031875f106620f427880a70a5a1b2423686de8a1b04fc03683ad079224ec31586bd17fe1434110825b04ce1d2c4e7450d8a1a01b41d683c917fe052c09f86bf0cce1af439b86b70d720ed409683df07b60f6428a8933037e062c0c78a3509a2128c44b8527165124ce26885e51436147228ac14b025a01b4034806b0472084c28b8a810d36213c0c585148a2f269c26885e50a3a25cc27a818b103e1d0428ac609012603a2286c06d075a0f245ff814b027e1afc33386bd0dea1adc1da812d09a2125c24985170a2a143449989cf150229445034a81829601b403482390426225a499c6bf0cce24ec31586b9134e02fc4b981df031e00f411c8bfd00e20684029893317a61fca4b9ca3512e60d941d383a5058e0b9c2f8876503e21a822f8c0a703220a96296829083ff01b426881ff054a1fac18a82f5158a1af449d86bf0dea18ac3338acd045a125c38181f10d1a135601d8cb907da01ba152c1ff00da0eb404d83b507921af435f86f50cce0a9419b87e10fde260c14f877b092a14844c48080892b05b40b086850fa6111465642a580da0eb41e4893b0c561af437a83b5054a0e6c4118bff1972192441284d50be212544c7822104a201dc01e882e931f01b426885250a3e16ac27a82e50efd17c626883e7150200e4456882e89ab110422a8b0908f90a9603683ad079224ec31586bd0dea0ed404d84d50f6e317c1528cb9092e206c0f88755007a01bc029805707e220044d18bf70719135603683ad079224ec31586bd0dea0ed45ff8cb909aa0a94110825b04ce01dc01e8740854b01b426882a50a4a16ac2f2847d05ca110c3d844d5927618ac35e86f500da134424b849509aa01dc03a803907e20f9c220847489ab01b41108239146a25cc26a829f112d13562f28c1e83ff0eb40ff87eb062a0bd414d814b158a1a3435c86bf0cce08b438181f104ce067426a875b1022029c647422d831e08e40df41ff825a01b41d6809b017e0f2435e822d15960eb41e486bf0cce1af437a84d103fe0cdc4c185250a4308842f841ff80da0eb41e4893b0c561af435b83b5013604fc4c787b703fe1484517838c8a43134403685e50a42149402c8267170201c20ffc4d104422d7c292851f03fe2ac24c7c13f00da0eb41e4893b0c561af437a86b7076a13445ff8b5f0a42273c12d82a50a4a16ac4c78459038a) (q (ReplayFast.packedGroup 6 0x30c52e83ad05ea20c4002809b104605e421a8081160223ba061c06b000a33340368c97186e283c34b809b1032134c41b80a302ee00a41da83ad155e32541e2848d0072261a035c005199a1004268806d00d60bd41cd84ef076a0f1c35e86bf0dea199c06184b3022a218429283cd0bba07143bf411585ea088412e82690c92143c41740eb81b6038416780ae818701b40028ccd00d613bc17a83b5078e1af435b83ad0136208c517877f01d6030c41284451012115c22d87e300be057c05b8854818705ac06140eb817e04b40618825026a1f8c02f8467024a02dc07640c3805201b466684ef05ea0ed420082150096097465080890c921f8c02984f108b61b12035cccd080201b461b82710136341c66a81770052014c02f8aaf192a00e40358a311072204c28885430b42111405184f1034a116c09a818f044606e4333865f0c9e276450a80fd08ee0454104406b880230dc04d82711a0e017c64b806d075a01ac3468805088a116c09a880880d701b42008c37013609c4683805f00a633541da806b10662004278845b166e0f1a035c3ad186e026c0bb8c95007200a455783c90d721afc333806b014618240c781910e0a1d94647879b109901ae61b809b005205dc5578cd5192e03ac40f881d0016069411181b8800b1344002806b066e1f843f587e914020ff45fa85fb0d0a148c0618433175206cc5f782210cde1f4c0f8c12f0d39030e0368bf50a460eb4500868501461fac04d87ef086a05ec47788fb138a1ae43f88441190d01ae00284d100da01ac17a839b106229741da83fd075a0f0c5ff86b91276192431580c308662ea4128882f031e00f44568609025a028c6088824818701b417a83ad076a0f0c49d862b0d7a1cdc04d8823086a0204096816f02c6209416f87e281030ff417a88fb0c320f3450b877e80d7134404080fb110e030c03584d31072204c52f85750b0a0ff468e8ba9028600ec0c8854b044201dc0d3894e80d7020406184d1075a01ac3fc883714020ff45d4881b0442050c5c9406b89a201ac4078819013a28041fe8ba90d1a08840a181d980762cc2035c06d075a221c26883b507861af449d8bff0c8618ac03587770a1a2f8c1fe86731672126a035c3ad00da0ed41e186bf0cce2ffc59986b70d72221c09681d900d628040fa814303e101ae339849b013a01aa0ecc4b3115e20fc219846110e5030e07d81b3103220dc06184d283670ff418640c38876076416a8c9d17ae14fc21283ad018601b42fb84b309a20ed41e186b712762ffc31587770a1a2f8c5c183fd09be2c7c24240c380da04b41408873076a126424283c309da069c6644081813633dc061856b09a620e44098a5f177e0ff42fd843502f621cc47d803b0ac22fbc22b8425108615042a185ad02620202072c1a706a21b943a6408180da015c67b88130ac213b403781ff0c4e02044a284fb0b2a1ba41a8854a8187026c03683ad04b6030c18a87b7106e245c50083fd0bf605ec47d87350d7a206c41d844101c9030e1d680c30536206450083fd0bf605ec47d8735158a1a3440884410d7a03960518a86818701b41d683b507861ae435b893b17fe269c31587770a1a039406181f10076028c03780770c12015c0d9819103f20a7c116817b02c21fea14fc75d17861e9a061c06d076a0eb41e186b717fe1ae44d380e5177e030c34b816100762a443fd40e582da030c072425b81360a0412d883714020ff42fd843510362fbc5a84281903228041fe85fb086a1a345f781311009096e096806d075a0ed41e186b90d6e2ffc4d380c301ca07c4098803b014618240c781910a1a07e4116849b108a22e43f3422d858e0c84079839f0bf620fc1b187fa83f312343fa88b90e8107c634d80e709da2a62072c0bf00da28044158499107e2f0c12d81a1034e121415d86e906ba0a9c20f839f16d60c4a061c5e5177e20ac41f825b06ca0e941d382e7058e17c424d4005800a03ec06183370a461f843f583ad110e0f243ed86bf0322199c60d861301921d3c0d081ba8187001407d84b309a201b406182f509de0e6c1da83ad07821af449d8bff0dea18ac32480e519721ddc412882f04a2263c5d283db0efe071417283cd0b5603a629a88e681cb01b4268812d02a204fc0a586710fc6209405f8063173e1dfc0e283cd0bd214d422a858f0d22161a061c06d01f612cc26888870bee030c41c8575014e064407281f10b0a0354321864712ee25ec074851104b62e942b08459038a224442184450a6a330c2ab41f180da221c2ba88130bee12cc21d81d905aa2f5c64e856d14ea152c29f85610a4e210c0d3845909da110c2d884790dea1bcc37786650d0e25140da829107421652072c0fb025a054409f814b01ca161207dc4b3135903962fb8887096602fc67b843b03b20b5406e89b50aea150c2ab8bd7193a15b453a854b0126004c2128561093e210c03c86f9025207c442080e5066a0b72061c22d01f6030c077ccf10ff1030e44380ad075a01b425984d101861d6c40780a703222ce43df86430c8e00e401e803b12ee25ec381868d01d22b34133832703f220841ed81d701dd030e44380ad075a01b425984d1076a2b145ff86b90d6e1af449d86430dea18ac65c87770a1a2f8c1ed83df05022e9414f8459042611d402b8411081e0d6c061869516721a82061c15b0185) (ReplayFast.packedGroup 6 0x4cc3ee420d80c209740474125844208dc1158997011e01340308740823b01ac04d8029199a1004002806d0096085465084cb01120884029811d0a8614442788500823b01ac200809b042a09a411080290096132c05080bf000a0de403683b50176101c21a88fb01b6024c05480ed0e0a1f343ae852f0e8503b657d89c10e6e0e3a05dc83f10da25f448b40a180d6026c0148ccd08020014050829b10261744542814d028202de3468d7d1009028604d806b199a0014268806d0176028405b856b0aae17445c589290de619a44eb8b5b177612b42a08843037a1584110822b0bae214c27a8510816f02fc1d683b508160f0434186bd088a1bd423a827708ae116c3c187dd016e017c0768124814302ec035809b00523334200800500da05ac02582150142132c044826908b6014c08e856b0a2216840c7836c823b0eb41da840b078220b435b84f10d8902ee035809b00523334200800500da04b40a6814101421a0c2ab87ed03aa017c0c78089009a2072050c06b013600a46668401000a012c10a8ca1099608843ee85430fe617445f4406b800a1344036806b017603ec0508337107220dc1d683fd1752088408e87f9029e0f245c8893b007a18ac3aa807504a20164419411d89a201ac050883707fa02ec5d4822108660cdc07d8839075a001455a82231726206a050c0bb01f601ac002806d014200dc08e87eb1026203c12183ad013a053c06a8643004325dc010411d81f6134408e85230cde1fa41fe84330bea2ea4110869d025a05145638684823b03ec25984d100da090c08e820d04b60ff421985f51752146c10885850aae027401d8915120618a42d0894904a2129c5d584fa8423083412183ad076a0f0c49d862b122a1a7434a420d8292053c34a411d848603ec25984d1023a096c1fe84330bea2ea4228851b09021184211842709f60844106802684b7134c34e8672823b04b40a78c030ce5028605d80fb00d6001421d80a10fd6204c40c83ad156a1a340a4803b01460b8c3ad8539059e0472050c0bb087603ec259806b000a1344036825b0a461fa41da83fd156a17d45d48685070a146c110861309be069c56781bd0a7e19845dc8563134e0b3c29380a10fb5096e21d80fb0966090c12d84d307fa2ad408a85570076245405186290c5625244a584a70182210c2ba82cf1549096e12180bf00da0eb41da83c312761afc3158667122a03041408c6900ae096c21d8ab516ce08b2140c12d027a08b412dc697087a1fb2116c43b1822314c24d40c18486132205dc06b000a01b404d8cf701761fac18a829b102620641218ac50cc61af402b8737100a2eec0b188fb102102ee04d8cf700d6001403680bb0f6e0cdc41c8837075a0ff448b86b71276251431582230182206c01d80a300de194402b883b1002058c47d40c1886a0ff4036816f158e114430c85ab067a120c1c6880108ae0302111c149027a206c65488008177026c67b806b000a134405d85230ad6134c12183fd022a25342d082230aae00ec48a80a30c5225244d384a7151e210c2ba844f0bde14ec48c4223886a0ff467b816f08a223ec30c833d108615840fac5430a520f5a08ac149027a155c65485428177026c035800500da0eb405d87ef0fd223bc1fe84350d6e1af44a2873717761fc422785ef067a12043e9845708c222d43bd40c189da15041a48594817701b41da83ad04860f0c49d86bf0c56199c48d813d025a01b412183b5075a0f0c49d862b122a1afc33386bd0e6e030405d81bf0322126c3f380ef87fa32a2060c6970d0623ec62140bb827a04b403683b5075a0f0c35f866717fe090c05481bf09d6063c0c580bb07fa10d422880c1067a1ffa05dc4d1107e1234128804f0e7d01ae002806d00d603ec07787eb062a204c1218155075a04543ad80bb101e027403f80d50c56190c010c6bd0041045607d8813075a055412184d1014e0644171895d11fe00f434688110e0617a429a845511cd02ee21d806d096614e4167870b0ada20442d5844300ca1e1c402803b01761a32077c06b01f600140778523107204544ad8584822b10ec0aa806d048603ec25981f50aea14e416781150ada155c2d58c4e83eb0554036824301f612cc49888ff0dea210c13b85e90a6a331c2b04115887614e4167856d017616ac032854281df01ac259800500da0eb41e486bd0dea045419b815503fe20ec2f4853504ee0e3466380ee822b0eb403683c90d7a190c1da811503660204495866e836705540a9866e822b0eb41e486bf0cce1ae44d384b3017e10ec08a81b303ea0b3c0ff870b0fe107fe2218b6c83eb1f6c0c881bf183606ec115861303421f64161854d054506ce03683b5010104560968155029a1a1408a8c530fb504560538191037e306c0dd837b0c26068414382c30a9a09e4155406b800a026c67b806b0a4615ac061c043107101ae002806b0fd612d414d406b80da0eb41e4893b0c561af439b86f5076a0014268806b0f6e0cdc2e8805102aa222c65c88cf107a1d5440d8221065a067462a406b80da0eb41e486bd076a01ac20587ef0103090c577406b8e6e01b41da837909a205540a6863b0d0a32d45158a2f0fb614a43bd87f10bae11544c9400589a20014200806b01860e6c4188a5d075a02042fa8ba9191a09a408a8825105e199c051818f0082181a040c06d00d6)))) (q (q (ReplayFast.packedGroup 6 0x14442ba8709007a01642788227014e14b420d81d105ee01cc2a1812d17ee22042b088410b6e078617888e883a3189c314862b142a269c4eb82090522157419a82e714f1026e002806d0502026c110822281370a0404d806d000a00bc25b8109014207840e1c3ad07921ae40e182d105961f840e7c82f10c60ea20e1c3ad07921adc1da81d1039e062c0d0825103861fbc309822d0fb1070e1e486b9007a2e44304812d03850a061d68005005e12dc0d5819714aa11a416581990fc220bc1d4886f1589078600284b70212026c036802f014201ac16883ad07921ae435b83ad03a2073c0c5819b034209440f080930146029c07183f9075107864d38609007a07843f782a50fb509461da87050e821d1c116c4f1189502861ef83d9096e13440cc8b9901ee07dc25182cb03ba0c7429e409b80da001404d80a104ae088e13682630c921f844178059158a00f44a940a1800a00bc25b84d102122fcc28f85ab0142085626f85ab00da0ed400284b7032e073c27d81a10bca208c1cb81258a8a12c204dc005005e12dc268822102122fcc28f85ab013602861688823072e3194562409b800a065c5cc84fb0bca01ae3f08649044e20ba002c4d100d61004666809b0966028441c8005106e10cc2fa8ba9148a31b428d825d025a1fe427d854908c2158c240852706a900160358ccd014220e41d6809b000a04943fc81b5813a2772092cccd00da20e418a83b5096610044b4834f024a088412e883309e208540af880108b6016c0da4215862a13c4014843b017e03ac0258ca101122004029845b036b2bdc0fa412580da12cc4b4834f062a100426882150a3e149440d84df0b5617745c5838d0dde11642a383430c35028604d806b0802001426880a1024a203c0da8819175229140b98269025a1a344798702836b01ac666806d024a204c050880f000a02741d6809b09661004268815301aa190c31f86470d7a269c4bd83c104ee0fa43c08ce908ea17742e5840f088a1494408868d04d223643818af50eb50496050809b00d63334200800509a204940da84d30b0a2ea4522817304d204b42ab88f30b4106d609280a1013612cc0358ccd0802134403683ad076a06d4111812d04b610cc2fa8ba902e6146c12e826909f615242308563090214e4220869d0ece1a543a980a7032223d2111c1b5075a026c035840109a22914076848d031e182a0dac3ad0142026c0358401000a134411082371752123433980ed013a04b45b080d4824b028404d806b199a100400281250b0a02740a980d50c86191c332897b0266088412e82690a22143c2d04133896613444308525108616ac17441258142026c035800500da0eb41da83c10d7a1afc37a866711ca04945e28676824b12cc20084d100da09745d28861102e071440a40ed880209a465340a1813612cc0358ccd08020014268806d005225a463680a11026206414783ad01da04b40af816b100a1a3422d8341088a028c23a86f312f61b4c3558527024a0e2433585ab198e1e02092c23704561c0c30a882081db01ac050809b096625a414784d1080231b440c8029087602fc00280eb18a6083402582150eb62084650826903222014381814105f22d12050c4d100d6100404d8c6d199a0284269806d000a01ac20080a10422026c2598969075a0ed40768179095e1212076c06d000a01ac20080a10422026c2598969005210ec05f84d1148a03ac116820d090a012c0c8883f034e32840da84f10ff6197c50a81f48143026c259806b12d200a46668401000a02842a581a701da04b40af816b0a86155c1a0812515be04ca0fac05b10ed04ce20084d107120e042d582ff0a4a09a42d04125846e08ac08ec5a10c2a1442076c06d096625a4666854b034e00a421d80bf080203ac6298125041a012c10a85750a223284044826909e20cfc2a180530b4208240a082f90cfa2fe2050c09b096601ac4b480290802001403683ad076a0f1435e86bf0dea199c050812d03fe09dc05d81bf09d621b40c786590c2a1d1a05dc4b309a2088411588610a3e212427a87b0814301b41da83ad078a1afc333809b096601ac4b48029087602fc200800501d60494106821504d206fc275886d031e1e4204dc06b199a1004002806d013600a405083150f6e20e41d680bb106e05e4203843511f608341c68c23107620cc2dc8541068e20045dd845f0e5e25145ab40bb80da0c546668839076a00a420085d1077e1af435386f51716206c0b5804b042a083465082211066283440040a180d6026c01480bf199a1004002806d0142084405d829b102620641d68179080e10d447d820d0f02308c06d8811104216e41a38805012614a45dd84f308be27fc1c1872f0afa164a05dc00500d6100404d80a1042200a46668133017615ac2698179080e10d447d8561184607d442140bb823a01b4002806b0802026c050821100520eb4076817901761a5c30a84cb0146123401c8cb081db01b41da800500d6100404d80a1042200a41bc820d0176101c21a88fb184603b43ee882d0f06069402d886d14ca07aa108c029046e08ac0928179107e1854246411d813601ac0b5811c82670284035809b00523334002812d023a08442698557086a04cc6118542842301ac200809b005204b4106806d000a049408e80a106f20ed405d8407086a23ec61180ed0d06) (ReplayFast.packedGroup 6 0x1f6c0c984fb11e2118434284510901045600280a1002201ac0128115101e206404e8c91097e1c0a08ac00500da0284008811505820b341d6806b004a12dc26881330ce61d9c33d83fd097e17d45d480a70ea6146c110825714de137c33b867900b221da099c3ad0f1504561d6800501420044035802511c204a4339848d029e08f40e840a180d6009400283910142148c269811518e615aa08ac005072200bc1fe80ef0b4208f408a8133057e0b2c2a58575014e14b40c982f907ea0a442d5868718161a944658510826701b40028391005e0ff407785a1047a10d440980bf096e065c07080df0a2205bc0b1805909e2155c057854305fe066c1a281cd0342082433e86a711d90286012800501421fa40998c730fdd04ce0508005005e00943f483fd01de1d443f5806b02660afc16586130fb61514053852d03260be4590855882670284002802f004a1fa41fe80ef0ea210d41d680bf00d6134407080df025a05bc0498685015e010432887f1024b113c2f7853b0902161c2c78461063215e2050c025000a028440c8c7301420014017802510320ff40778703007a0eb4035829b024a0b2c3ad80a70a5a064c0e1412580d601b40508005005e009440c83fd01de1c0c11e8435017e065c0708125104205bc0b189770d1a201435382ff068a23b2077c4b709a222fa050c06d000a00bc05f806b004a028416b88670b1a18444708197025a20fc242822300b213c419f8846814301b41da8005005e01ac01284b702660afc16580a101de06ac52a818b0279070e17c8688827b0eb405f83c90d721af449d87370c5604f411e803d11161824038812d0126014c5cd80da827b1c143a38b4f0ec903be03683b5075a0f04036806b004a0ed40998005057e028411186b7127618ac48a80d7007a222c038813d00b21fcc41f80ef103d028603683b5000a00bc25b84d10332098c0e58a5503420284687851f0b56137c27d85e31056309c242413380da0eb4002802f017e01ac0128129032e088c4aa8125922a026c01e888b00e204b402c80e1086a20fa04dc48d103a10d40b780e080d70094002813303860eb4035801105de20c433888e1097e02741e482cd105e1ae453783a880d700940e18133024a026c03541c3800a0e4452e87e509a504ce01280050fc21f943f44125800a0bd43f288188137001417782d711c220c2035c3ad004a0014036809b11de01ac35c82d10596073a071c00510461f94415406b804a026c071812d000a00bc0cb806d075a12dc1e4893b0c5601ac3f2826d1aae123441f82270385038e1d68005005e02fc07080e3086a024c1e48831091a1ae4464803d1511026e03683b5000a00bc25b819904c61c040e58a55021220c441181a10c920e5c49684f10a8a30f2012c00507220094008809b036604942918585013a04cc0a0cc910b4104ce04e806d000a0e4425b819904c604a416680d50aea191c4bd813304ee0f642b084cf10ae210c288823111fd0496012809b03660eb40928cef101d0496012809b03660494678866e824b01b4012809b0366001400884b709a22b1435e86f504ee049412b8ba519e2205a092c06d004a026c0d98ac5127618ac445800500220494094822313f61d02094c4b706ad04961608cf10cf619dc19f81a900b213c41188b9c81370014012801105de0e4433884ef12821f82035c7e10c92016403a82210c6e01aa012c005072200bc04d80250fd6204c0aa83ad1286001403684b711161c0c0cc8a5512b2208208fc62b0c6224ec4fc4025813600140178391096e01b4012852302aa047c2b5820f08760b5c433858d0ac21c2c0cb854b0b4216fc22c854710860e1c288411f800a00bc1c884b700da17440928511032e29541658199023d04962e8815500b213c411880750c4e18c450a897b10ee09dc23d854b0ac2116c0d682bf18f1009604d8005005e02fc25b806d004a083c21d82d710ce1634308870b032e04b411181250fb21d44309877b0fe216fc22c8547070d04961d68b9103fe00f442640258136001401784b700da04a4012819714aa0b2c0cc81f7028204920fbc7ef0ea21f6c2e889e482830eb411e87050cae1d92094c06d076a0eb404d8005005e02fc25b822104c604943f785d1077e1af435386f50e6e2e2c02886850fb6066c1658b75039a1f4c0d6814115b2184a092c3ad02aa2b145c886bd127600f437a862b0e0a1744467402580da0ed404d8005096e04240fb8025024a1fbc30987d90ba215140d484f10e0d04961d68155158a2e4435b803d01af09443a081a90e8d00960fb8005096e042403683b5013600bc05f84d103322e6405081cb17e6147c50e81a1003a00942d584df09f6166c2cc859d085e035c094822d0fde0494309422d875a055403281ff0fa907de04d81f70447088c3a882310e81088e11e82250fb107de002802f096e0eb404d84d103322e6405082cb17e6287429e85ab09460f8c07b81f703ba0c6c1118445029a1aea111c6850462207a04dc005005e0e4425b806d01361fac17a881305a223243ce8aa9075a066c38188210eb600f402c8227014e29bc63d409b800a00bc05f839101360bbc16b858d0c2213bc3f0882f032e01ac09683ad03a300f45c8409b800a00bc05f8391096e01b404d85230ad613bc13682d1119211a43ce8aa90316066c0d0801d0b42)) (q (ReplayFast.packedGroup 6 0x18d43e280410f52053c02287af04ae1ecc02c8c76808b053c1da8b78808301b400284d100221f0c1fe8025175208842fa87c5070a082c2758c730f5d00fe268806d000a00443e183fd004a2ea411087c50fca347407187ae804b001400887c307fa13f41be87c9004a17fc0148a0f02f2101c1d180ed041a23ec3c987170f661f2c2dc8347044a14a44bf402580da00143e287c909fa0df400887c307fa0ed401287af096e00bc49b80ef07461c5c11e803f057e0b2c10587b50a8a14b417c85590e6e1cc433e86bd134e0efc20a8291031629543d9805909e221da01fc06d000a0ff401780ef0e2e08f421a80bf01c2065c096816f02c61ecc3d587ad00b20bfc01f8345136601ca012c06d000a1f143e480110f8613f41be843507fa0ed426883c70d7a24ec35f87370cce00941d1824317762d643e581250f69009621a83fd00da00143e28bbf02f617ec5f788730f261eb422b84ed13a10046268806d000a1f1427e801106fa1ea425980250bfe100461b83a302a601043d7835904de1e9401580a10b5617743b984df09f61c5c3c987b5041a0be422c8c0f0aaa082a020c06d000a00443d484fd06fa00942ff8c370746054c20084b30f8a0ed426887950e1a199c2d585bf0b96149405d825d10da1eca012c00500221ea427e837d02a201043d782ef07460094166870d0f6a172c04f87cb13ba0eac20984cf0316066446e82f90e2d0096036800509fa00441be80410f5e0bbc1d187a902a212cc0948717047a01fc3868c050de616ac3e58c6300490106036800500221ea40a884fd06fa181431a87c5076a0f1c35e893b0d7e190c315866716721ed444383a304862c2c37e879900e9004603680050f8a0ed400887af01be1f24022804108020d640c083a30b561eac222814d13bd037e03680050f8a0bbc107843b05ae219c1d18793004a082c2df845909da0d0c2a38946808b01b400285ff00221ebc3e283b500820e8c0aa85d1008a0b2c52087b519660efa022c06d000a1f141da80110f5e01041d185d10bfe055401780bf0252065c38b82230f6601646068929007e1aac3d5838b141a0be43d68b750f69010601784b700da00143e2826d05a21c042348d571552066c0d0820b0f661ed42a284f10a5a0622008c06d000a1f141da80110bfe00a402083a3008a037c3e484b312d20b3c10587b5034e03d438b8237031a06dc33386610d7e269c1df8415120903d6259840109a209a430a868b1906149206fc04500da00143e283b5002217fc02083a3005210042e880f50e2e23ac3da82b50416069c2a2870716b613c41f787390f662764106812d08f5011603680050f8a0ed400885ff00820e8c01480bf0c06187408487c9096610ec012870b01c2037c378897b0f9604b40b5809312921aac2e587ab094e2d34022410980da00143e283b5002217fc02083a3005202fc2e880f50e2e23ac3da8b490f562e2c0a68a41198103d60148401000a09a407687850c2a057c3d587b30f5a111411580f48083100403680050f8a325c66a889f0f561ecc029805f088a13c43d6845b026a1b2c587401180da00143e283b5078e1af437a80110f9210ec01282d505860e8c105824309d50096259800500da1c2c3e581c50f26177453e401180da00143e283b5078e1afc33384b5074600943da82c700da00143e283b5078e1afc33384b5074600943da86bd145e1e4c2f286b7142a004438b82390082038e275820a808302fc3e283610a9e0aa437482ad04fa1ecc0d087b900b213c458140258f8a14b44e1889d0a7e15143d986e904150046133806d000a1f141da80f306420674096816104e61eb401c8a90800b01b42688005096e0e44012840118660d6413787a5005616ac26f80a1008200443d188610bba13ec6a18a57041a00e4025818b025a303c07184ef0b0a155c2d084d31086158417f845911c5038e1d680e3021219ca071c3ad00d6038c4078109813a1efa071ccf10cf61d4c40a8817060211642aa406b99e219c2020c005004a028420083590b5600ac6198391017e060403585a109de155c05182ff0082038c26988bd015e05fa071c445029a25d45c5406b800a12dc012826f017e022c0c080a108020d642d5802b186601ac08a82cb015e038c0bf848d021220aa071c005096e0094619826f08020d642d580a1017e022c03581150596060441280e3105e0ea418288e8822b02fc045802b1afe0c8c418848d1056066c084c9e50935022e3b9803480d70eb401280050302028420083590b5601ac04582cb02121d6c346829b0a5a05344fa4109875a042408a8683088a053405182ff171601044ba4115875a27946608cbe821320743828cc117150286200804d0db1022e03583ad000a12dc012826f0212060420083590b5600ac268806d05f604a4191819703420074628819b143a022c096803901421d6c346829b1022029c32840a1875a028408a813d105a1d743e6822511fd04f646289e50ed104561d684110d750286128881d0dde2e2a035c3ad000a12dc012826f0212060401584d108021e941ac8c3305ea20941cb8823042a111405185450596106429683a8804b00141c8802500d6028400881150a46134c2c284bf013a050208ac005014200440358025096e13441d681150cde1fa404e83fd11c212fc21985f517520b343a8851b04ae) (q (ReplayFast.packedGroup 6 0xb422d8aab08f619dc43a86f4841f0014062805f17a607fc2c28c130ac107fe06283bb07f600b455689ed0836083a0e8c5cd0311060e077866e830301b4084800d09c604b40c087b707361fe42e6815102760cdc40080c500be2f4c1c6845913461af451086550a0e20e4110802d14b106060968109001a01b400281810cea208c03f814702761a0c3ee804b018a017c5e9878309ee16ec0c188bb042a15aa0c1c05f044208bc52c81d1105906060968109001a01b40c181810ce2051c09d88250fc6012c02f81ff09de08561fd802d194107fe06283ad158a2f2c35e850b0c9107de5cf877e830304b40068005030207fc1dd83b307f600b455689ed079e108420d8491041e07dc2e6804b01220f9c110844108aa241c392871f13b2275c239845b14121f52107c05f0112012c1b541ff8b9a04b400285850276150c062805f17a613dc2b08b6f044208bc52c851103a3005c55f4181801a173409684e3000a0ef41d681810986316c0308aab04b2131400a8017038607440fbc1f7027604d434a41f78fee051c3f641d1958a1af439b86bf0cce1734025899707b2156c4e6885b081e1b320e1cabf17a613da0c1c109001a01b405d85cd025a138c23581830cde051c09d86850fa6070c0e7c9070c1e261438f41c3818a0014110823b045e1d443ec84dd009e0c9c0fe806306c606745e983a5015a301c2fe41838b9a04b409f824702a21fdc48380c50e4a1c7c510830f1296049433b806316d22f4c22b89a3102d0496123805915fa230a084c06d000a0424144831505ea0a6c2e681830fd60494123813d07e60fbc4cc4183800a0a2466c8cd51026208456289cb10d104960968005051217343f58073048e0494392871f0d7e275c56289eb10261d6c163821e824b0014144886908ba20843c0806317ed04260368005024a04243db839b061217340c18cd9107206261da8a4c83070cdc00283090b9a138c0a08839030605b40b0881b11aa20020c1c439039e14aa0a0c337000a0c24271846b077a0eb40ae86bb0812316c11082410882110c22284c50eaa20ec40d804f151a2cd2084c00502121dbc41184e302821fbc66c8cd50ad620b41da83c7045e2d5435f85c70cce1f3446184d90316063c382804d04ca27da0a0c0050ede138c05f81410ad60eec21c8c7d00620f4c2498491027a16ac2e387cd1986067c2c7852b07261c220a0c0050ede0eb41da81c31882045602b87dc8213042408a8189022a17340848cd9005213bc0c683ad0d7604a60b58445104904560848cd9005202fc00283950b2e33541d683b5158a13e433686bd0d7e13c40d28a2f0dce1de429f85450ee2284450583610126106c46281288213042427185cd027a1f8427185cd027a045429183bb08720ecc01883d312c2125c24883df028205b4342844508fa1bd43798a2113ae141c4f5822104761f6c62687508283138c2e6813d022a148c21c80bf0a26087c29580a905761f6c6938a710c2504f612381830a0d04561da8ac5027a29b435e86f50929042600283950c4604242cb811502da058433f8a730fa1045621c80bf000a144c10f852b01520452084c0bf000a0ed456286bd12762ffc37a8a2f0c5619b465c87790eee19fc1b286c102da0c9c1268109074a1f442d58d5e824b01b4002812d024a1edc1cd83090b9a138c0a0802919b220e41da83c712761c7c283822114b2014c02f86c908b620020a0c0050612138c2e68337027e052c400881b039e050441c41cf800a0c2405f83bb08720ecc01883d316d6258424b8491107a0f7c29689c70442090450c87548283001418484e3076a0f1c5aa84e5127601a45a38832824b049427181411046073c3f78cd919aa15ac41683b5078e08bc5aa893b0b7611bc3c186c900a6016c5fb87dc839f138c096813f0296091c3ee8683038615ac1dd84390062087c1e982bb092612443dd81a70c1e16ac2e38a488387091c1d683b5121a31042dd80531955050609685cd028200a466c8189031b13bc4868221045e29640308648831333642e68cd50302144411781a510d2129438f85751296230c0c5818f0b42013426e8265189906062e684e3075a2b144868c5b0d7a088411d822f098a1cdc3a089eb009a21140ce89f6828305042e684e3025a02fc3f0814b048e2094283890d0e3e13bc4eb851313d602a41d44141825a04f40a08523043e0aec1638613137e1f6a0a0c5cd09c6091c283871f13ae2a6c595413d8b9a0ed4562890d14da1af4110823b045e1cdc51787510fb227ac3bd87db06ca0b1c6ad4125817e00141ca876f024a188c66a802919b213e4336859709e206941d683b5158a1ae435b8ae3178614fc2a287790ee20d845088a0b0126106c64781298b4e176c3de4125825a02fc002813f02961f4433f81090b2e10e410f8b6b022b0aec3ac89bf0ee104260028ac50d7a2ffc517866d0a2a1de207ac5cd01df027467a40df848e2cc205dc9650fc102862c281510a4501fe33a81510fdd01ce64987ea8083084c3778276804b066c1658322802300ec222887a800b001427e802506fa004407d8518807f055449440258022001467b8518802300143e284d100221f0c1fe80250bea2ea4110803f0bfe1e8c6368a45191a09743d787a9025a1eac2b887b2807f01b4002803f0746134400887c307fa00945d482210c0a) (ReplayFast.packedGroup 6 0x1cdc42e41e380da0e645df8af10302074441c8561048e1c820e8c06d0caa1af435f87370cce074442e838d0f62091c26c844f0be62d640cf87a683a324ec38f86bd0e6e14a42e089070aa6091c2a0838c8303001418486230ef2165c27683b5158a1adc5ff866d11722a643e840f5800a1db441b80f50fd2336466a84d3107e2b141178bc681eb01b407a84d3043e0aec1638485137e126a07ac0050eda091c1da8ac5121a2f0435e86bf17fe16ac2e084990e6e199c41f87cf06ca2d6424d82c7168503be059893880ff0cdc3fc8137100101ce002876d15e221c200ec329064e20d2008c011003a0a6c17a8073000a0a2403f8813097a296c1dd83b305c200cc3f58963101e0f7c1ee809d0312289c381407f800a0a242e6807f0fd600ac3c780ef101d01fe0028289075a01b42e683c9023e1af437a80a5119e1a3412088950e0501ce0968073005609ac52c8c5100be2bcc40282d10276203a039c12d0fd601cc0a58151018a1a344078a95112a00bc104827f0836107c381875f1026024c03c8b0d0eb60eb4405828f0a5a09ec146401d802201b400e882300fe03d433a818114b633c42b5418180da03d433a809d00fe00143b787ef030215ac25e83bb076600cc4b183df07ba062451387048313066412f802313ed0606002876f075a0ed432a86bd0dea32e434188950e0a03e601e8241172103d603f80050ede00bc1688209042a15ac4168655127618ac50280f90fdd01fe09680f50cea01fc09d802b04d62d043ee40f5825a00143b784e3005e0b4410482150ad620b41da86550d6e24ec38f80f510fa1fba07ac23500b222cc283401d802201b407a801d030219c404e800515aa33d20c0c005072a2b5407a8209031213ba00ec06d003a060452d802b04d6355c0e885cd03c60274678854b147e150c02f888483c717340c4858483a300143ba8cf10b2d0606036822309c617340c084bd07760ecc019896308560f7c1ee81d1124e1fc44f0886b0fb61d4429688e9139a27240f18b3e83a3088c2e6806d003a060c07786770356094c0e580270332014c5168753048201d20c0c2230b9a01b400e81d10301089610e854f09ed088e036801d000a1dd4311809d19e2165c25e83bb0766258c1ef83dd01aa33d4321863f0c8e170c4bb897b0f7a21ac4f086c10eb200f4537806f081a359a00ec02f05a2007407cc26b02ee1a4a00ec02f05a2085410480f90b9a007429181830a2108560d588a2830708d449a401d8b9a0b44017865503061af449d840f0dea1cdc38f855308f6241c2a2845b0442355c57980950ffe00745fb40f9841200bc00286230b2e0eb41da8ac50d721af437a8cb90cfe22540b6875f0d8209fc3ac809314dd03d6002812d01ea0e5456a80f90ce2054409d87e10fc6296c015805f09de296411088ba81f3001407a839509c62b5409680bf005e082427783b50caa03e435b893b0fc21c7c483822114b2014c02f86c508b61f8a104c3bb05c103e609f87e3000a0e54271812d076a19545aa86b709ca01a4109874a81eb04b407a80f914b600ac1358aab14b2355c02f811109c617340f0813b0a861ffc3f983b513e1078633d86770b0a15140d483b509610446002877502761f4207cc0f5025a042406281d909c617340f080f9097a0ecc17986ed08362c345b481110cde184c3ec81470a8a06a44f886850ab60fb444a80790e6e1d443ef867d04520d2c10441118b9a138c0a581510d2a19ec33b889500f2151411a81a900b21d4c401890715a2074c088871a81f307840ec85cd09c60424062812d01420ed432a8b550d6e1af41108a2f1aae03e43bd861313e2119c5b487d881f30ed42e6812d02a2139407c867683c30424062812d0066004c0508bd30caa1af4517881702a21dea0ecc0050eea054431140f5825a00bc168887d005e04b405f89bb083a03d427185cd03b20ed432a81830d6e1af449d840f08da1cdc38f85530d8a241c2a2805300d2217c30941d981ea1734017812d017e26ec20d82d10f1a148c09f814b0a86155c44a875f00f216842ba81e11081060e2e684e305a200bc1da86550d7a24ec37a871f08e6241c22d82211aae2bcc0d0801d0962151404a8bf70ffd03d6017812d017e26ec20f827f01260b443c680050b2e188c1d68ac5027e03d435e87d1081e11c439b8b0d18ba154a0c0c0ef0b090426084866f02761f4a084c13f02a21fda07ac005017e04b43c68597027e052c56287d10cfe1ae45ba86df0a5a1d62008c00500da04240068011062a1b7417a829b101e1c4c2e6809d01de04b40a8813b0fd62014062805f03fe2f4c4098781075a2b142738c5b0d7224ec647871f12e10046084800d030200443db80f50ff100460c0806d021200340c186751046027400887ef03b205c40b286830fba1114107c45b0df611d20ecc0110fde027406a8cf10c8615ac33283fb005a2ab45558705105a063c4614011813a138c123813d0b5616ec2e387830f9a00443ee820f02b60764341401189b2015c22d8297002218ac3418a8b19862ce429d875c841f0014062836708ce2f4c5b4805309f220b45a985a5034a153c2b98b9d0f760d2c403418389c6173409e818301de19c4107817103a2161434a83fb005a111423e86f5144221a42838677047618543a9420f8b9a138c09e818303a2083c07785850fee))))) (q (q (q (ReplayFast.packedGroup 6 0x1b40028395076a24345e085ab18321dfa00ec01d0136037c1888079012a035c04e81270232148c015826b07fe26dc55d8d571086150c2a585c1147d06060158214824f026c06f80d7013a0c4404a81270302289c59885a1007622542ab418180da02741888241046a168428888951172155c2a1803b00ae1a6403741278136037c08cc0d705d601b206bc311012a01b42c283b50caa24ec31580d7024e05f433740d780da0c442c283ad140a19dc45c87f700ae255c4cd824100761d4c44a8694812b01b4002877505d6165a03cc01d0136037c08c812d062201e409380950a4600ac13583ff0b662aec2ab812f0a8502560968119024e01b427183b50caa24ec38f80d711762f0428185ab0b82131404a826b07fe265c1f2898c812b04b408c812700da138c3f8844f033e1cd405683df180e0254342812f0fa5035e03686550d7a1cdc35b83ad013a04b4110818100560ffc4db8997155631446ab8af3155a00e406b82c514662824299418180da195435e86430d6e0ed404e84e3025a06043e9899501a10606110806d09c6118c45c87d904521d440cc84dd13ee0f7c1f28735090616ac20f89f1161a184a093c06d09c60c44337802b04d626dc5558d57102a17040f0407980da026c06f811909c60c440028127026e050c07381810a86155c06284631172225403c84f90a2216844208059007a074c03886270c622854393820708ba0d2c2b0869f0a95060604d80df0232049c09b814301ce01b4271812d076a195449d871f11762f0428185ab0b82131404a87ed0ffa1f54228899306561cd405688c6812b01b41da800508c622e458384f9083e2c346c180950efa1e5c0d48bac81cf090411a81f9112a039a093c311023201b4271812d0b0a0eb41da86550d7224ec38f812716aa140c2d585c1098a205410b844f014e29bc39a875307be21aa093c241046a1d4c33b889511721a5409887f682330c4403680050eea165c1d683b5078a24ec31581190c4600ac13583ff0b662aec33f812f0fa10466002806d026e050c3e8867f1172225433686810d81037e04d80050eda19cc04e80df09a612f452d83bb076600cc17987e912c61bb4215841b07be0f740c4848d144e0904096813702861c843fd869709322da41b3812681bf026c339806d01be0baa07ac1ad04a6085453b835d0026089206fc06d013619cc32a86bd0c86027409680df0fd200ac1358a591aae017c24289790ff5037e096806d013619cc002876d0caa24ec31583b5026e050c3fd8697018a2254246803d048201c45e0805317a6126204dc06d000a02fc0c3802f05a208243b6878f042a134c3f4883f076a195402c823509ca24ec2e0862b0f9e01c401c803b007a21ac04d401d823203d4006818100da07441dd889b086222c419d8013002a125c2488b1101be0cdc3fc8801013a015c06a8a270c86191c3aa89770e7601d40378a09044200e401d801d03f9037e218833b09220eec44d80df0cde24ac3238abd0e761f6c42e8a090ef61fc42f38c4681bf22c400a8013162210c41fb83bb00da091c39081ff0bce11845ee8481089e087c04e8b7317b2037a10fc8150cf614a42e08aea83ff205c3fe892b00ae19020e8c06d03a20ffc0be89b7155a138c11641d183a220e417587f883a3074433782eb0a45074612381d10b0a078e04e892b1912037a0e8c247075a0ed432a893f12ae2ffc02b867711721fda0c0c0f5106e19cc49586430c8e2af4332873b0936217450484990f9e13642ed853b064a330c2c480ab0ae60ac40c5819d162606fa07ac0f507322efc578806d0302087c03681d10ac220e42da82470306241c288872511720c3c08dc31f0a8503d605f806d000a1db441b80f509c605dc0b687e90d2e091c01d80770c621c9c28385030b56170426287cf0236134c1dd8439006231f41e9819f092626f4384411b875a2e4208cc1e3001a07fc111806d09c604b408d83bb113610c4458866f1372004c00a809d0ef62c442a085b510ba1f4c39c872f08be19144a285950232034208dc22300da138c096811b07fe26dc556822d845a20e441d8755075a17042638c5a845b138c1138655108616842e08a09098e08ec61842278d7a1afc39b866714122684426411b89c619bc19b8523013a0eb41da865517961af449d87d90c8622e406887d30236045c36442238446019c09684311162004c00a8b1100fe091c4dc8721102e04dc3fe422380da019c271812d000a00dc11188390b0a091c09b854308c622e427c8511034a183c2d585b50b822c1c2b08843083e2d4a111c067025a00140e885e708c22c1c20e8421083e088c03f88b906ce13e42d3422380da195435f8667048e06f45518662842f1d9c623881483ff078c0968005106e19cc10b84d307760ecc11187e9005a07fc1fd8aab0ff60f3c41f812f092208bc0d28697037a012c33483e70e76115450487ce8447085c269812d048e04dc0a187fb0d2e088c3908498844703141d9806d09c600145e9836708ce004c03184f9107e069430785ab0b82169c3e786ed09b2124c6614217813a04b403683ad0caa2f2c35e883f0c861cdc068885d141202c424c87cf0bb60d9411187e900c22aac12c8017074a343410b4223825a091c09b86630ff6014c5e941e3825a03d45788bbf073201b40c081e3043f1dec29186550d7a) (ReplayFast.packedGroup 6 0x6440d38b5d0ae9045642e8a090ac2210c2ec8ada820b1af435f87370cce334204dc245047e08cc19b875510660ffc014861480e7138c2e7824901ce242c41c4043806211ac0368011000a21c41848073017e10d42cb89170d7a1afc39b866717761ef422780430c460ffc0bc8211091606f42d58a9a80870ed40028243113a13ac331866d15de1dc40298057025a0cc43e84031802200c408a806d0086138c2e78119013604143f48a5b1176134a082c06d09c6173c28387250e3e1afc4ec89d70caa035c2c28a5b0cdd035e0a98a1e813701b402184e3022a04642e78221047e08cc04d80d70fd2134c339848d107e00ac04e804d00c20414096808681af01b402184e3022a046411f82330136074406b409b94b612f4019875101361f620e8c06d046608fc11085cf11ca0ed433787530cee00ac0268061010e049e0968a4c8233173c12485070e4a19144ec830f14d619cc04e8c66822b01b402184e30b9e082401780c3022a141c392871f0d7e27644eb865501be148c269854b1716014415f8557010615d208ac5cf018600bc11f8233022a134c246883f0caa066435e8a830e6e0afc06f8484822b08cc11f802f0b9e045439b87390d7a276432a8b8b0a46168428883b70aad04561198221005e037c02880fd167a2bca07ec1ad0356196207bc7510d0a1f6c027832d01ed030e27182490a0e1c9435f89d9061e092432a8a6b09a5010e002876d00862fec3ba404386f2001456a806d017e08240178597076a0f1c35e86f50e6e2e2c028867f0eb202a416580d916ea04b46af87d080630044021803100da138c06180e7848a173c55c80e6818720dc5fd87f8806301b401885cf018601b427185cf0a0e1c9438f86bf13ae1954073833719b220e2073c5cf15360072061c221048a08fc1198837066e1d544198cd9005201340308839010e0eb4096816b0d76111440d4043802201b40188379000a1db443883090c462b5466c8597075a0ed40ea8cc1190232d40c78b8b0a521d64360867f0f7a115419980a912d900c602185cf09c60924483871f1296275c018855b0aba12b420b81bd13b61fe2018c0430492173c483871f13ae037c0618031017e0eec4a58725061e03f402980270342039c00e834e81fb01c403a800702aa2f5441b40e78492173c4838725061e06840d7801d106620dc0aa8a048187010c12485cf120e1c9435f89170186134a021c0050eda010c18440df8a8a216206bc4d317f6161204dc199004501e62c2889b0cdd00762e78b2a8023004400e829b05ea01e4002828910320c4440983ad07921af439b809b0fd626dc5048810813720641888813075a061c40783c9127618ac35e8643013a035440c8187101e0014144806d026e050c402868d01ce22e444a882116fe1c0a03cc01d05ea0a6c00880050512206418a80790fd60ffc0be8405136e2ab44098227158901e6002801d0512004440c86dd05ea091c03c880f013a185c04d892b19122cc204dc0050512091c09b8143100a1a3445c8bd1104224944094079800a007414482470536004440c82f515e2204c562893b0e3e2efc036845d0f010076008801d104620ac03680790f6e0c440c3856b0cea0eb41da809d07861ae435e893b1292190c315809b0fde00ac13583ff02fa26dc51d85b315762ab43e680390d061f743828449061604bc07e409b9056061c33a809d01aa20ac0c3867500da00143b7813702861f7434180e7117222544168b7f0e0901e6002876f00da138c03c87ef080a0ffc0be80d680f3026c002876f00da138c033824700f215ac1dd83b308620fdc458833b00260054249849116221f7402b80750c5618c44a587271106141c3dd85ab17ba2b243c185af0f9a113c67183e680f301e433a80050ede091c04d869c80f305ec03c409b800a1dbc03684e3025a026c3f7840507fe035e4db856b155a1f341d683c90e0a131c49d823b1629026e096806d00f219d409b81430fba1a0c45c8bd1105a15ac5ff8ac480f300143b7824700da138c57884350ad60eb41da890d078616ac35b8b0708ae118c08a86c4803b0044036801d106201e418884ef0caa1af439b80d701be1f8408c81790135037e41880df02330bac33840df8caa1af439b83b50136058c0b787e31526209206bc06d00f20c442778005072a195435e8737025a026c33880df0fc200ac1ff8113044222ec2d585c101ae1cd2089c3ff0b662aec412812f0fc5037e03c831109de01b400283950caa1af439b812d013619c404e893b0e3e1ae41d684e3026e050c3f1882508a2037c45d85030b5617042628735079a0f7c22983a9015a29bc56e811281bf03140028395046a19240318b9f10ba1dfa04dc0bf005e10d406580e1072e0b2c2a28aed075101e6036839b0136037c3f0840509de195435e8643125619c421a8179012a01e206fc39b013600141ca824701be13bc57881e30ce1037e0028395048e01b404d83ad076a243449f8b9312ae16ac338882500ae114445087e2813700141ca806d025a025404d87e1080a0ffc2778079121a106c2d585c1090e035e22783cc8137026c2778af10ce204dc0a187e317a2209204dc12d012a00141ca806d0caa01e448686bd0d7e10d42d585c10e6e199c33883cd16b2050c26c844f0752264c4124095800a0e54110824704761f84432882e80f3)) (q (ReplayFast.packedGroup 6 0xc42e68c6109c60544038851907760ecc25e8033079e0f7c1ee8a3d0312141c120871680e3054401885cd149900fe01687af00621734630820905a200bc28c878f042a0ed42ff87b303ce08d422d84590f5a1e4c0b08371041615140d48ae0805b00c42e68c6100e21ea401f85ff014612ac1f483b50ab6146439b8739005a28844ec886908f602963d9812d1555028e018803f0bfe02dc2e684e3014614641dd83fb005a27b4210841b083e029401340b780621734030805f0f661eb4434813b14790296018800503421c1c2a085450f26082c0d783610f6613e42d3822f0bb6271c29487ca814700c401f85ff0b9a22ec1e38a4d045e1af4096813b0f6628bc3d680610f2601ee0628bd2807f17340a8803e80e300c42e68c6109c602fc03885ff02ee335466c80290f66146411781a510d20ed45c384b117861c9438f85450f261afc4ec89d704160efc4f582bb142210343da8371015211f43d681350f5501c605f80310b9a091c48387250e3e27644eb80a513d61eac3da816d0152144c28c83b514d900fe3708cf4806300143b540118062010c14d8011007e0c5403d88190622204c1d68071101e027437b8b2f0fd604e40a283ff005602da038c03f062a01ec40c83111026010c1d6806d0dc61bac2e780bf086a00bc03887eb02f222f4611817f182e1d6c4028093015e0a3c296834101e216cc4ff822108960bf41c1407180860eb436e87130b9e09241e486bd12761cdc315871f0a12141c1f98071007a026e50484cc80f700fc18a806d0086173c03d881314b60eec17087eb0366203c124809d0e322be4466407b875a01ec0da880e80f700fc18a804300da0eb403d87eb0056173c04d80a30d7a28841f540a38086173c37a873717162d2a04dc03f062a010c03683ad00f61fac01585cf044208fc1198703104201340308087025a2a1203dc5cf0492055408f83c9127a29aa01fc6dd0e26010c01f881900f6204c5788405101e1fac04e8aa680f709142e78ac50d7a24ec35f87370e3e199c5048991037e063c266403f808601b403d8813007e1fac66c8bfb101d00fe12285cf007e055409e8631067101ee2e783ad0792320435e893b081e1bd438f847307de2e12021c005051100c6008800500da00c43b780430f6e01ec41583110ad6026c3f783ff014616ac2de85c9191a1e0c3e6868308c2113c24084350caa19d435e86431225028e051803100861edc03680050ede01ec4158311117615aa051c03100861edc04d87ef005601ec41583ff000a1dbc008823f04661c1430a882c813701b400280310ede010c3db807b10560c442b583b5075a138c0088249040a280c1e187830b56172435c893b0f9a18ac26c844f122a1a0c4c9875d014e29bc3828199009e0ccc2c581fd03f615cc12581dc80f700c402187b7000a1dbc03680110ba601ec3f78a5b005615ac45d8655044208fc11986bd0e0a20b437a804d00c22e2c0438683025a05ac678867480f701b400280310ede00442e980430f6e09240aa89e70ad60eec1708675013a035457c864700f325ec535407393b20c3c53540438062010c41580050ede004412280730ad62bc420286750fde027448e40738062010c41580050ede0044122806d0caa243435e893b0d7e16ac2de85c90c8618ac33387830f9a118422780730fde0ffc64684870d0604b40bc80a301aa19d2039c4d90062010c41580050ede004412280c1122a1d74229868280870014018876f00da138c00883790ba627cc2b584d70cea33643f7863b027900c603680110062010c18880730b9e138c03c809b0b0a02744ed852307fe00ac065807b12121cda03dc02b07fe0c4406f873d10ba28242a5852d0ac2210c0d680c90aea118422785d90566121c2408af3083a01ec2d440cb847e08cc08e409b80f201b403984e30b9e06c432a88bb0d7a24ec1108249047e08cc32187370e3e13fc2ae8a09082e14b426687130e2a196c310819501360ffc06540f78ea6185433b40cb875a28cc01c80471a86244c33b409b8cde244c07b4079805e02fc03985cf062201b403c809b0a4605fc45e80af0aea16cc4f282610b41026e01785cf0caa22ec35e822104661cdc06f80fd15e60afc165855d0a5a1d8203cc43509c6173c124850711761c9438f830f13ae037c2a580cb025a058c08d4073862201b4002859700e61dd4175814f0272051431187d10cfe0ffc015804b1a7501ce18880050b2e01b405f802f00e6188c0bf88bd0eb202bc64685b30b5609844f286c080e700bc21a80bf076a00141e386bd0e6e01cc070812d02c605bc3e88a930cfd01ce00282bf05961dc45a78758808700c400880430b9e01b4039809b022a22ec07f83bb1162101403c8013002a0cdc09187370e72199432281bd0dfa24ac0d28613025a04e43ec83310fa5048e06f885d0c262f743bd40ff80da173c039809b022a22ec2c288390a460ffc07f87370e72199432281bf037a244c0c781a50aae1684288824f0b6503fe03688bb10ba28242ad8561108612b4230844f0bb203fc5b841158b9e01b41108245066e1fe420285b31072206c1da81450245026e27185cf0492271c20b89db01ce1fe2039c5cf00da02fc21a8af100e6026c45d88390a460ffc014817f02f235fc08a87370cca06f40d381a50a96144415a8061153a02ba08cc1bf037a) (q (ReplayFast.packedGroup 6 0x86c15681af09f1013e0028011193e1dd4036812d0222051c062805f0cfe2f4c3bc81c515d230943de403f80da004401f808100a21fa419b866f09ae1f8402785ab0b76171c3bd87f109b214d46618685028e33c429184b9086e07a2027c06d0cde1fa426b87e1013a138c0088005009e148c25c83bb086e0ecc1e883cb0026005400b83dd1426184c0d3860f044208bc11d87d90ea221fc3ed81910376199c322897901aa1f4c09681c2809f01b433784d70fc2027427183ad076a03641e48c5b044208bc11d86bf098a1f643a886670e1e19bc002812d028e042434280c500c60c9c02781c303fa06840c581ba80a3020401f806d00a220dc3fc8115013a032c1cd85d313ce037441c40cb807e020402887f9106e045400880cb107212e421b8ba7013a037637d801109720eec21b83b307a2005403682e508f60e3422b8aa0819701b400883b502822b142d585c70d7a20ec37a84d90a6a32e4661881a80a301b42718011048e014406580dd0256134c41884b9086e053c3068507160a172424c82db0f9d04ae03684e30022256c0a884ef027a12e421b85ab0176171c2a48bdf0799037603684e30ce619c405181550279032e028824700da0eb448680a3013a032c46f8830814719cc2e9867080a3091c03684e300220144051809d01ba134c25c83bb086e0ecc1e883cb002a005c1ef8a13090a069c441860f0cce16ac3228b8d015a0354008812d026e050c3fd86970806301c24c85af0f9d037604e824702a2348a051c06d09c60044339858509720eec21b83b307a2005400b8a130cf6069c5cb860e80a3091c0368011075a0ed448683c30d7e2ffc33380a3013a220c065883f090a0af402840cb876a0f0c35f86671106138c123893b0e3e140c31586bd0c8631042e3815100ae03343bb80b50c661332051c5ab076a00443398677188216ec2e3805300ae205c40a87f70a920dcc23385a3018a2da42b9812a810300fc002876d0612188c0ec87750102256c1ca408180220014678859709720eec21b83b307960f741e88017002a02745098771034e03543218665002200140de81bb04720644360887f0eb101460648050807f028c040803f00222f8403687e90a460cdc3f085d313e5028e0088be1010201b4271803f0196134c051883909de174c09e40cb80da0eb41da83c30d6e1af449d86bf0dea18ac33380cb106e0e6c0aa88d08197004421d806d048e24342d580b90196078205cc01105860b3c0cf81be810300fc036801117c200143b683090c46165c1ca83b502aa020201fc01117c2077403684e308760b5464e80b90fd2148c3bd83ad0b76116462d803f098a110c22287f1184a1a1205cc01117c2077403684e308760b5464e80bf03c6134c41c8561048e16ec09e8507025a04fc0a5871f01ba150c2ab894b015202e42ba81910371078e00881dd00da138c21d82d5193a0eb41da83c30d6e24ec38f81e1106e0e342dd8213028201a428341e180da0ed42718011048e24342d58d190a7e153457181a7090a16ec3cb41dd802210ec16a8c9d00da2f84002876d0612188c2cb8779075a0ed41e486b70d7a2ffc10986f50cda015c0e287d10f7a2d8c29a85ed14a5074e58c883883a302fc07341cf8bf200b20d9c249048220ba0cfc1910dfa1d820c4c2c9171a125c14a416d905e16f44274161879a16f43d8412789de16f42b041238ef616bc3f8411f8ce2092433740b7816e161208ec39b02a61fe208dcc7f0ced025e2a485e1012d045619b81510ff1022e25d808a81ff004419b87510976278a07ec0111072148c03e82410b41039e017861081b30eb447b40d78b56032e2a48d18817716ec2e9877e816f054c27740a5836602ea051c4ef02aa148a04fc69d0cdd021600882bd037a01560d3867a80a3153415c403f91f20f22019c221002212ec0028231047a19b436081ab0332072c01981330b2d00b625d82d30ada127c191401180221f1400887c9002200c401685cf00da138c01f87c300a21ebc1888519076a2d540188249047e08cc2ff87170f6600ac1ff861480a30074018403f806201b427185cf007e1ebc04285070e4a1c7c4ec89d71716014406b80df0f561ed43d4820b015202fc01782cb01b20154096809b9abe1eb2042c06d006200fc3d785cf0442092411f82330bfe1c5c3d98a5b005601340308519010e0ed4093403f89c6039a00ec24501ce12a400e402d802200c41d1802d0f8600fc3d781870f5202142ff826b07fe26dc01585b315761f2c6ab87ab0f5a17041058099025e28fa042cc61005a1f0c01f87af062214641da81870f52181431a8031078e1af432180850b5617043e584d9089e067c3da852d013e1d2406880d50a8a347a042c3b500620f1c49d871f0d7a1cdc301871109c6241c27f8241013500fe01687c318c200c401f85ff07fe05f44db8aad0f961c5c2e0823b00e100fe01f87a9005a1f0c30187110062318427182470e421e4c2f380710b821f2c26c844f033e1ed4056852d010a2ce468d812d0f561cd41ef8c0680e3138c0e7403f805a1f0c630803107322efc57885ff0f26146412383b5178100b663080310b9a00b43d7803f0f5201c425583e9076a146452d85ff02a227f2038c02d0f5e00c42e68c6109c601c42ff8a5b04d600ac28c8d57041627c40528a4c80e300fc3d4802d0f5e) (ReplayFast.packedGroup 6 0x7443848025073a2e3201fc017002204b401f81d1014900fe0968011002e0ebc01f80a10022005c096803f003600d41d680410b8e11c423787f110522052020c06d076a0eb401a83bf12761c7c0088017025a00fc03e82d309c612ec45d84ff04420c8c0c58041013a054451981e50ea1010633782410ea500fe05f802f136900d60088017075e00143b68597075a019c1ca8035036a1dd201ac00500ce0e54028803f00220ebc2cb806d076a02fc21d803501ce022c0f6815f04aa1de43e8866d00b60102033c051007e00ac0028011075e165c1d684bb05a6006c03e878f04d6013c3de86c10eea0c8c3b98171088602740c5875911ea19fa028c03f00560044002812d009e0e540a9814d0eea19fc05f8c530069013e169887c807f001400883af0b2e01b425d8623007e2b1435e86f5009e16ac028839504ee1de42a481ef00bb04cc3ba4051800a00441d785970c462b1449d862b0d7a1bd401f806d003601f43de86c1088600f454b8474809f2b1449d862b0d7a1bd40368011000a33ac23d82e50882110c22283f10ef22ba43de867f00de175429a858f007a0ccc360403f802204b40e881d8802f01b4008803f19ae013c2718017106e20e41d683b5077e1af449d86f50e3e01441cd85d311762e2c27f892f044208fc40d84c510661d54030805d08fa0b942208443071a20ec2ea80e880bb04b408e802914b101460088cd710720eb403683b5077e1af437a805d0b5616ec2e3838d1076042426c853510020144661845b190a206a02ec01119ae20e41d6806d076a0efc35e86f509c6316c262805108f60b9422d838d02122002028c011193e1fe4036812d028e04ec40d8801018a017c5e9838d038a309441d4017809e004401f8cd700da005c02884d310620eb41da824513e6130410285ab0b92121424c87cf019214d402e80a304b604e40968bcb0ff620fc02f8b9e80bb153421d8c750179014600b804f002200fc66b806d00a2027426b84ef0caa1af432180d50022335c03684d709de0eb4033812d02761f8c062805f00ba02ec5cf8bcb0c9101763f180c500da195449d871f0d7a1bd435b83b5075a138c06c8c5b10d208ec324805d03ed01460278017002200fc66b807b00a216ac05180bb0ba610ec2a484ef1a320eb416182cf01020f22028c06d0022335c028858509de074c21d80290f421c9438f89d91296032c57386fd0a95032e0088cd700da05ac0af85570a86111422d847880a301b41d689f30d7619c4094805080f7005c0278011007e335c036812d00f6028c2e980bf087600a406d84ef0caa2b9c07580a901031afc1cb83a90cce29c203dc12d0022335c0368051048a1e844f9814d0e3e16142ab894b017e10ec0148c5315ce15d42a58191034e06da028c01119ae01b433880290319005e0278011007e335c64f807b09a619cc1d6809d07921af432180d5007e004464f804f19ae01ec33984d300da0eb41e486bd0c860ed4271812d002e16ac02884990b5e1f3c26c853519861a5c09787fb018a017c0408ab3090a0af42a6835f1b023462040c03f009e004466b807b193e19cc09680170b56134c1d683c90d7a190c02884990b5e1f3c29a84d919861a5c09787fb00be03140028221045e296406e883e80a3004464f8673013a001408487fb12f2121415e80c900a1005e01f8011193e013c66b807b0ce6134c03683ad079224ec38f86bd0c86027400288bb10d2088441f80611556005400b81c30ff625e4363848480f7004466b806d0102027403d810d019616ac2dd85c70ac2210c26c85351986155c2228109041e150a028c05108363272065c10d00f6020404e806d09c6274c008809d00da335c065854308b633a2065c1650195043603d808100da138c0088cd7025a051c09d85570a86031402f8bd30ac216ec06585070e4a27640e28cbd1085032e02f80c50022335c0028221045e296406e851080f7020467881110b8e16ec2d58081075a0f2435c809d028e11c436f852700f61a6c08687b080f701b427183b501020eb41e486b7022211bc3628053013a1ae423886df0a4e04ec0a3812d0b8e16ac35f866712761c7c0658503098a01ec3f68cc30fa9032e110822f0476032a088c08100da0eb41e4893b0e3e138c06c8c5b10d2088411d8cf1075a0f2435f86670d7a1bd435b806d076a019c002812d028e04ec065805d0efa1ff40308aab018a037600b81c280bb071410984cd00ba189438840cb8022178406e83a7074a0af416480cb0d1e29c435040cb802217842a480cb064e119c3fa40dd86ce0d943f9408180da004464f84e319ae16141d683b507921adc04085ab0b76171c40b881509b214d46618695088a0374404845b0fee0426062872281bb04b423781350d8a1fdc029807a8103004464f8cd70b0a01b41d683c912761c7c35e86f509c6036462d88690442131433b808105ca1aec23d8817088a115c2a485e106ca1a54065c8510b4502060308011193e01b4002812d1556005400b81c30fee116c09a84730d2a110c6128814809f004401f8cd700da00143b683090b2e0eb41e486bf0cce013c1ca88e50eea02fc21d802900c619fc0758445029a057c404845b0fa1018e0148011087602fc002816b18a62b9c3ac8a710ee1013e002801119ae165c1d683c90d7a1bd464f804f19e21dd2028c54d06c2)))) (q (q (ReplayFast.packedGroup 6 0x323402584830b56022422b850700a6222201fc06d006e0eb41da80170022009c11085b3111a0f0c35e8643005a00fc3fc839b176a206a01fc06d075a0ed41e186bd0c86005c00882210b6622341228671012a027409680d4806f00b400b802707fe0044219800506120e5401b803f0eea1a7409c81450fa2308433f403f802e0ffc0088433000a02fc014888d02f205fc6118ae7191a018c0548ad70fa21dc42d586650eb21ef41a086a713a900de00b83ff00da0ed41d6846b000a088410885b30eea19fc5f683c4805b005c01383ff00da0ed41d68011086626bc2fc817d195e2fbc01a8b0708820f9422b8997044200b42718a0307861adc35e893b0d7e1b14321871f0cce140c027809d01aa034436a81170afe1f52016c017004e05f41ff8011086632bc1f28997044217e45f78c8d193e001418487750cfe07c43e8402780da0ed41d683bd005a138c1e186b712761afc3158667004e014450185ab00b600dc01f8067013e0cda033c5ab0022005c219806d00ee01d4003803b00ae06fc40d8801114a31ba02acd19006a14fc2a68549025a2b8c637869d00a9016e036802d09c60ed41d6802700a2280c2d583c30d7e199c49d862b0d6e004400b843300b602e419b839b18de245423088c11035016e2d5805100da138c00880170866346401a853f0a9a15240b78ae318de069c3098397122a1a3a028c051066e09143f04051848e2c6a01ac4330d65009e03683bd075a00b41da83c30d7e199c35e86430d6e138c0088017086617e40138a3905aa00dc01a803f1256013e00882d5010a1fe201fc011002e10cc036812d160e115c2318423084e1b1403f8053165a06f201ac011002e17e4219802714720b5403683ad005a0ed41e186bd0c861adc2718035013a0354068812d160e115c23186c500d2045c3e94027802e00442fc8d1d00da0ef41d6802d076a0f0c35e86430d6e138c219853f084a10a42168ae3160e0684096817b006e009c029803f12ae0cdc0d38612807f24ac01ac7f9048e19ba016c06d076a0eb4008801708660014184862307861adc49d86bf17fe199c336802d072a090c06084eb0eb21dc415b80c90a9a06bc51c82ad0bbe0dbc3bc87d109da117c4e8402d802e00440028d1d0ee2069c01682c9037606443ac402d802e00442fc843300da001468c8c9d0a7e1de42768ae2802f01b4008801709760ebc01a84e3005a134c1d683b5007e1fa401580510b5601bc339809d07921ae435b86bd1276269c321871f009e20c42e485bd0f9e126429a8081012e07a424682cd0582107421080d501a2126c242889906fe064c41f828703520a74571404f80220b4c03e804f042a12342818229107d0146016803f0fd201b401a8011002e0ebc2698051106222ec00884bb046608fc41f8cd30919014600b802d007e1fa4015803500220ebc269806d05a601f410a848d107e08a445d403f80da00d40088017075e00b426983b5075a138c25d83c312761c7c01f8a030a0616ac0278831040a12642a481ef026619ca027c011003601f43e784c7091900fe00882410492123403e8830805b00d40088017075e00fc028804f0b5616ec2e385d3005a13ba027c017007e0144027803500220ebc25d805b0b0a027403384ef00d60b342ba807b11fe210c04085a103260be41c586a90d4a2764343890f08f9020626c8199009a25ac1308a571a2901ee00884bb046608fc2888cd30b4101ae0088017075e014403384ef00da00d401f805b0b0a013c27184bb00d601ec2d08081108614d404b856115ca09da04bc5490baa1592040c443098e288c6b8407b83320984191406b802212ec110823f064606642d0406780a2004400b83af00da00d401f804f0056138c169801b00fa085442185a10a22110c2638229144611f202dc04f005600441d784bb00da02fc21d82d7193e0744356808b09de057c065819b03da088412a85430dea07342b0851100b619f40d081ea809f00ac00883af025a074402780b680a300fc01a8011002e014403385ab0b76171c2e9806f00d600b60158011000a0b4c00d826b042a00b43d884f90836025a037c4bb08760b5c54f86ac80cf014401a83ad00da0ed41df86bd0dea005c01f8011097622ec23e847b05ca0884221844508b61dcc356806719e219c43fb88170d2a08cc062805f02b22e7c33b40678056004400d804f02e220d2028c035075a01b41da83bf0d6e005c01f802b09c6004425d812d03a2013c02885ab0b8e174c23780a301760f34362813b0a9214d402987e30ac6159452c80c5083a070401340518022005c01f802b025a013c0e88035075a01b41da83bf0d7a1bd449d84e3097622ec1108a5918a2014c030805f03961b240cc845b08da046c6b887e2807f004400b83af007e148c01a805109de174c061806c807f014401f803500ce01bc2e9806a80df019c036803500a200fc45d8cf1023d019e03683b5075a00d41df893b0e3e1af437a8051007e00140088017075e102425d80bf08760b5c0178a7f03a2019c2d582030175019e03684e3117613fc23e8221098a1104191802509422b4c0574051807e00d40088017075e06c400d807d00a2148c07e88430b42171c2218a6880a30eb402885c70fe203e4426405180da0ed41d683bf0d7a1bd445d847d088630a43f8404185a612ec05f843b005e) (q (ReplayFast.packedGroup 6 0x4c00c84ef000a165c124806d004e12ec05f82d7005e29fc0e8810f012604b40b781631086155c2a1803b094e015c1b4864c8033004400b8433005a004c01384bb030e0b4c00d807d0bf22e342c28bb1006a210c2d08575013a149c0968193060e2372009c0270022005c219806d075a004c00c802b1846013c019804b013a22ec1e485ab0d7a323432180d5176a04e43f6404b802210cc01586a3111e0ffc25d867b0fee01442e485bd009501461a084e30056141c38d8a21142a1a9c0fa83890cee04b40308255011d00ce00880170866009c00c802b0d4600cc611888f075a19c43f18397013a03bc1e4404f8022005c2198027003200ac0198c23111e0eb400287750fa20e5404e8139165d00ce13581ce8033004c03683b5075a004401384bb002e10cc00c84e3006600dc60a82050b92012c0998ba080972df40084037897610cc05f82d7005e29fc0e8816f015e14e40cd89a50ada073429f85ab03422b42019c06d0032004c1da83ad004e004400b8433006630541e186bd0c8600dc2d5809d00961f8406a812d026e2c1c23187e28097004400b8433004e006403683b5002630542d583ad078624ec31582d3003633140e780350246094c0968175140a2e4c40f4037802219c400d8cc5102a16bc40b403380da004c1da83ad004e005c008818703a21f84096816312ae015c3f14019802600143118019072a017400880270976005c2198005017e0b5c0178a7f03a2043c049812d02de1ef433f8023922a00ec3164019802600440138017000a061c169807d0bf21dd401a86c1013a04b45124013875a00440138017086608840e7801307fe223c01585b30032008c119823f01ee0f2435e86430e662ed430a881c804700440138221002600ac00b85b3111e10cc0e783ad0ce2044c4128c1d0791006600880270442004c00b85b3111e10cc0e783ad000a0e543ba867f164a244a009c011002e009c2198221039e12ec0028033006e177c27b8019049208fc59180130ea100660028011002e177c27b8027086608840e784bb0fc208d40d98649002706640d5832300460b042af8013002a006410c8bcf043a075c1ba403780da00cc2718011002e009c2198221039e0ed41d684bb03622dec01b8249047e2c8c309875101fe066433780230786027400a80190d6e1af45e689450c861dec06a85bd0a8e0d0c096859508ae2c1a01bc06d0066138c0088017004e10cc11081cf076a0eb425d87e103660f0c0cc86b70d7a0c8c32182cd05ae0ea408f80a701aa04b40348a37160d00ce0088017004e10cc11081cf097600141ca8623047a1b0401981990c3e1dd2013c011002e10cc0168005004e165c41c8037009613bc02780510b0a027402d85ab0bd6177c421856100aa04b40b981670aae150c622844906060d243538aff0c9501560318017009e0ffc0138011086600b402a848308a2155a031c011002e10cc016802700b6177c2b085ab009613bc41c80510b0a00dc002859700da138c22b84630a8604e41a4862f071212b456f405b802e013c1ff8011086600b4013804b09de00142cb805b024e17242308a611085016e0138011002e10cc016804f191a155c02a81670a86012c27780510b0a051441c803700b628e40318575056e152c1a0896680c706445608b1680b7009c0088017086600b4027805502ce150c02584ef00a216140a28037107214fc2a6854b016626aa02ac04f0022005c219802d004e012c277883900a21614002859711a6168402683ff006e34a44cb8843049e311428888930d4d014600b804f07fe0044219802d004e012c2778037107202fc014888d02f2036c6118ae7191a02a456b85430a9616ac2ba8843034e0d0417e8ced0379013e0088017086600b4013804b09de00dc002859700da138c41c8523009e16140a789030c1a168428384dd0b5617244218535089e136c2c78557065e00ec4908574809f009c0028011002e10cc016859700da148c02584ef006e138c41c804f02de155c48a862b0c62252c3938119160a141c06b8560809f02fc01380050022005c219802d0b2e01b4291804b09de00dc2718839009e16ac28386ff0e4a15d41878c53122a155a027c027000a004400b8433005a165c036804b09de138c41c8035160e0b3c2308575024e1bfa025c0370022005c219802d004e00142cb806d09c620e468e85f90a96012c37e83ff135e05f432f8bef108626e458389450a86158422b83510a8e2ada025c011002e10cc01680271a3a152c41c803f0b0a00dc37e86670c8a012c096816901a602cc2a1404b8022005c219802d004e00142cb80371a3a152c41c806d007e161437e8667061e148c2fc84e313722c1c2b084631566150c1f68b94807f17e416a817b006900de0138011002e10cc0168839000a165c0e982470476148c52585a0805b12e419d40278022005c219806d075a0ed401383ff005a00dc271803f00962d541e185ab0d7a3234321804f00a21fe41cd89131035014603683ad076a0f0c35f866709c62d54008801708660ffc025886d037a06fc0d3818f03220144096869d0cf60adc3b340518b56005c1ff8011086634a42458b0707ca11844cb816d02c2093c2e48648809f01b401b83ad076a004400b8433004e0ffc271803f00960f0c35b8b550b5600b402a404b80da00a4446817908a2) (ReplayFast.packedGroup 6 0x141c3d5872502ae276404d4013800a004402083a3017e00c41108249011617fa003c007002e004c0028031048a004400186050c6a007c3e184330c2e00b428c83b5008a22ec1e385ff0b561af453d8643176a1eaa00fc0050006001c00b8013006209142e980210c2d004e0028031000e005c12280110f5231845f08519076a30540028c6100222f8428c843b0062001c00b82450b5617242de87cb0f2614d42a485670586038a003c017000e004c00280310022318400f87c308663474016820b0a3213ac1108247047608bc2ff87170f660ffc0be804d00c2023200fc0050c0a18d463080310022007c01085ab0b76171c3c987cb0a92136429a8cc30f56051c04c84450046146425c8cde80470ed41e386bd0d7e190c37a8667019a11d437e8a668043001401884e3002222ec28385190e4a335c4ec830f0bfe0a5c0a88a46803f00140188c6109c60044123823b0bfe1c5c66b84dd0a320ed41e386bd1276190c37a871f003e16ac2e387cb0a6a330c5d787aa803f001463080310c061c4427f84cd038a110c3c9847d021204ec3d640198592327200bc0050f5d001e0038013000a004401f87a8800f001400980070f51004e00283a2800f004421d82d5193a001401887c30f26327c6308be109c216ec2ff8519048e0a82002c007002200144098cd70fd6010c00b82f5086e12e436e8013101e006419d88188033053c04e82490ba6035457c864700f2185a00bc007002200144098017075e0c5200bc00700220014409843709720cec0038011000a204c66b87eb0026203c40c8151008602741238437077612e436e861707660f2c1ed83dd144e2cc406a87030076190c43f868d12ee02b414b88fd00ae056c4024013800e00440028be1102500161d680070086004437186b500260bd400b8315003200ac002880f013a008440c84330d460a3c01180d50c8618f435e865307820ee41f683e91846007c402402387fe00442198007025a04e40a288050d1a0314231805f1942342c08184828043054c1a680d50c861af41e083e90771001600c8007002e0c5400986db0e520eb40088551000a10ec44781d10d5a01bc0f68819025a05ac14285ab0c021a342bd853113e90066003804300260bd436e83ad0fd6092400c880f013a053c06a86430042185a00cc00700260bd402187eb04921b8c00b8315075a004405f843b005e29fc0e8812d00320a14057816f02ae206440285d300ca1b0a00cc011000e0c540e8812d017e00bc21d8a7f01260b5c17a80430fd6092425d848f0cba00143ad819b004a02a40e6868d035600ec13a898b03be065200bc007002e1fac02183ad00260bd400c880f013a277440c83ff048a1b8c31c83c918721ae435e86bf0c12190c333818f01aa244c06881bd0e0604b409c868d016a068c0248821049e265a00cc007002e1fac021801305ea09143718621075a004405f843b0052006440c83ff111a05e40bf8ad701e2314c04988110eb617240c8852f17b6248c0234019800e005c3f58029002210ec05f804300260bd412283ad0ba60f2435e86bf0dea199c0df81910eb60b3c04180e1025a2e243464017800e010c00982f5048a005c407809d1201005e05f80070086004c17a8245075a00441e48c3912761afc315866700ee06fc096814903221a34629875a80270eb400380430022004c64f880f013a005c18a84bb05a6006c03e826b064620443818773093e131c3ad8bb10a5e0c1c40c85c70e89005e00380110026327c407809d075a006400b881907fe05f455683c91872261c38140178032001c0088013193e203c04e86e30c720eb41e48c390d721af435f86090c86199c0c780d501a206f4381813b04ca005c05a81a31041006600380430026088411d822f0e06208400b8a4b1031005e0098061000e004464f880f013a0eb400283c90d7a190c5d780d501a21a34096813b0162012440280dd010d004e1d68007008600443f58013062a12ec00d807d00822044381880f007a0904263809d002e206421985f9039e33145c682530f021d6c41085af14de13a438e8504802f171c22181510f0d004e00387eb00860eb400882470026005c68e85f90032203c04e83c90cc630e435e805317b62cc43218191025a04dc0a180d10eb6201434680b10312342c0808be4803300fc0084017800e1fac0098043048e0eb40088819079224ec35f871f0cce005c3c08c9d059206fc0c8875a802f001c02185bb0401004e00383ad002210cc21d83c91032203c35e809d02a23022003c011000a005c219802d004e004c2cb801909de00d4003888f005601ec2c28c230d4602742a1854b027202cc1a08389019e1aa2003c0350022005c219802d0026006427780050b2e01b429182490066161404e814f0096152c4d88543000e210c22785eb17ca155c60489771229001e00b8013002210cc016806d0a46006427780050b2e092401a80330b0a053c025854b1362150c231809d004e008c2ab8be707b20f7445b8575115614bc17e83f50d4e001c615404b8026004400b8433005a00cc2c2801909de053c04e80050b2e092401a8027097606b406482c10a9a267c155810f134a15a419a8279108615d4293838905fa0a2a01ac011002e10cc0168013003213bc0028597004e12ec2d581270b9215245ef88428067004400b8433005a))) (q (ReplayFast.packedGroup 6 0x1b41888583002600442e786f713ce11940968435005e02fc6384013800600241888583000e00040cd82c5030e003c45d822104820c8c3ab8493112a02ac4f7400b8006209c00380050b9a002c232815100da060c42580130022092448380730e49004e00481ab00da001c2e680030002066c27e82c5042a15dc00a858301ea195463283e08017001c2e68003000200240cd802f059601b410485831176088411a81c70356212a004c00305b20024003800306a601b400583d507fe10142c180130022005c2d585cf0b7a1724413878902161f1a00bc2451175004e001800b07aa10142c183ff00da001c0be800f155a1d5c11d88ba8017000c03680070002091c00585ab001e00442e785bd0b92209c3c487c70a7210cc23084d9089e2c1c229858f025a1abc197803b13521d5a007c5ab000e000c00081db0f8e17042d788270f1210cc00c400b800e091c00184e30a0e1c9438f830f12960494425800b002200744138433005a003645d85828017000c00088b90fae015c03a8137026211943578435017e2daa004c00305b20014003800306a60034413806d001211940058011048a1e842e98153117618342c18cd707a9002e0018009000e138c00085390592002c0078583117616ac2e38cb70f8e125c2488cc3064a02ac29b400f800e000c00084370972005c5c683e10b562442005c00700060884123823b045e002c1ea4009800e138c0018001087602fc5f082cf0b060ed40098011048a1e842e98a030e4a1c7c5108009001e0c3c4a586a703721cb40d081a707aa0f84014854d15ce020c15582ad025a1abc13e8335171e2032009c00300020b3c05f843b000e327c64e8b6b07aa1e2435782470b76052c0ae400b80161d5c0018001064206744f78293015605c4024839f03e60d74141400d800a001c00180010b9a01b4038801d0442091c11d83b107aa1d5c02684dd1791001e001800d08fe001c00d801305b1006e25b8003000214e416687628027000c000800d033611fc25b800707fa004c1ea84d112a1004e006800308fe12dc000819b14860044413800707fa004c232806d09a20e442c188d704422fcc2d585e30d9e1e22009c00d000611fc00084b70336290c0088007086a00bc05f82cb004a1e7c0cb81cd01c201b411083e110960684096833f00b213c45ce400d80060b64001847f000e0ff40008353001a12cc29c84330bea15b42b182b70a9201b41f0878909a203ec2768ba90b0608841da8ab2801b000c1a9847f000e0ff4006882719ee10d40368583076a004c008801b07aa101c0bc80290f1203b446d8c23041a15042dc87570f8e1f5c42583010241006e0098011000611fc00383fd00020abc4a687570036127429d87c70b8a247c1818ca50d5d006e0018013002211fc00383fd055e25343ab84d10002006c48f85ab0b8a1f1c22789188037000c0008013002211fc00383fd055e25343ab819d048633dc2c183b505ce006c3c48c3f034e0f8415a83170532203405482ed0d5d006e0038435000611fc1fe85e308c21864240816f089e1abc18187c68027000c23f8cf70b060ed4003843507fa00045df8a0f140217ec0bd82c70f120f543578bef091203cc27687d708ae1d5c02b813104722672003c00308fe001c16c80050006000425b819b148600440098539059a0c8c110825704de0f540aa8cb70bba01b4425878901f6016427884590b060ed44ce4013896e000c000819b1486004441385d100da0e442c183b5078e1af4353873716b614fc2a085450f120f840d680c90566267c3cf81c905f6031c19a802f04420f5422683888017000c425400780060b64001847f00020d4c00384b3110e004c1ea8cd700da10fc1d88583076a006c23281530e1e0f1c00586bd0d7e1bd43338277037606fc3c481a50442215c425401b8006335c2c183b5000214e4259843b017e0b3c4b4802901c215b42b483e102be16ac2ee853f0fae1e2422d84ed01c9004e0018001110e004c232843f076203ec0a98243127e160a00bc003000214e42a682b7149d004e0018001110e14e42598cf708760b3c2b4853f0a9a1524036858307620f843c483b50486069c2768ace800f000c1a9847f001a209c67b8007080200a40368583087e0ed41e386b91292004c1d885d103aa04140c7822b0eae185442540138052000c20080bf0002227c13882c702ee1e6c3af805f0122229c07687c70d5e1f5c01c80930eae111c09a8b3a800f000c67b83d5000e01b42c1843f0ba222a2003c00307aa33dc000828500da0ec42c1843f0da20ed41e3872b0d7a2ffc37a87371096004c1f08545000e2c742ac4013817e000c00086e9083e153c5b587890d5e16dc0a582e48023000c1d84007834e15142ad87370cca1af461d81ba800b10fc001c0050f8a004c00880070976001401880030c2e0ebc2718519076a005c1d1801f00361f0c2198c15000a00c400885c90b7a1f2c16d87928037174c0a985070e4a1afc4ec8a63077d005e0028011075e1464018801b00fa005c3e58717098e140c6b68724803f004425d800500620924119823f0bfe1ecc6698716802f0014008807d0e2e0b4c0188241045217fc0c087b28027001c002803100221ea4001861717c2138c28c83b50026005c01b87c2802f001c00980050062138c00880410746074409685d31996) (q (ReplayFast.packedGroup 3 0x14e465b85ab000e001403683af0b060574096815103a21192005c00305b2000c4138009000e0004005802b0026001445e88b108ca01b42c183b5078e1af4321800f0022061448982210b661aba007c0030012004c002802b1162160c03683b5000e138c135800f0029004e004802b000e000c2e6806d09c61b5c52d87130b060ed432a88bb0d7a24ec11086f50e6e1c7c27f801308ca0054008823f0e7a35c42c084cc802b00240018001058a08546ab884b13e20f82009c00700da000c0048a5b0b06195435e87370b9a22ec110802b0002066c165878f06ee00440d680df07c1002e00188270012001c00083d50016) (ReplayFast.packedGroup 2 0x2000c3e0400180060b6400180010012066c00584bb059a001466b8323044214e465b85ab001a001a002c00305b2000c004800b097600040cd82cd0646088429c8cb70b56001c0028433134a10a4083800d801a01b2002c00307aa002400584bb0002066c16683230442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39029 : (runProg 6 (evenMask 217) (s39029,get4 s39029 0) p39029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit001247.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1790 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1806 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1907 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.missC 0 (by decide))
  have Z3894 := (m.missC 1 (by decide))
  have Z3995 := (m.outerC [1, 7, 50] (by decide))
  have Z4016 := (m.outerC [1, 11, 50] (by decide))
  have Z4036 := (m.outerC [1, 13, 50] (by decide))
  have Z4038 := (m.outerC [1, 13, 59] (by decide))
  have Z4045 := (m.outerC [1, 14, 26] (by decide))
  have Z4055 := (m.outerC [1, 14, 50] (by decide))
  have Z4058 := (m.outerC [1, 14, 61] (by decide))
  have Z4059 := (m.outerC [1, 14, 62] (by decide))
  have Z4073 := (m.outerC [1, 19, 50] (by decide))
  have Z4085 := (m.outerC [1, 21, 38] (by decide))
  have Z4090 := (m.outerC [1, 21, 50] (by decide))
  have Z4106 := (m.outerC [1, 22, 50] (by decide))
  have Z4121 := (m.outerC [1, 25, 50] (by decide))
  have Z4135 := (m.outerC [1, 26, 50] (by decide))
  have Z4148 := (m.outerC [1, 28, 50] (by decide))
  have Z4160 := (m.outerC [1, 31, 50] (by decide))
  have Z4171 := (m.outerC [1, 35, 50] (by decide))
  have Z4188 := (m.outerC [1, 38, 47] (by decide))
  have Z4190 := (m.outerC [1, 38, 50] (by decide))
  have Z4191 := (m.outerC [1, 38, 55] (by decide))
  have Z4198 := (m.outerC [1, 41, 50] (by decide))
  have Z4211 := (m.outerC [1, 47, 50] (by decide))
  have Z4221 := (m.outerC [1, 50, 55] (by decide))
  have Z4222 := (m.outerC [1, 50, 59] (by decide))
  have Z4223 := (m.outerC [1, 50, 61] (by decide))
  have Z4224 := (m.outerC [1, 50, 62] (by decide))
  have Z4585 := (m.outerC [7, 22, 38] (by decide))
  have Z4674 := (m.outerC [7, 38, 50] (by decide))
  have Z4994 := (m.outerC [13, 22, 62] (by decide))
  have Z5074 := (m.outerC [13, 38, 50] (by decide))
  have Z5245 := (m.outerC [14, 38, 50] (by decide))
  have Z5253 := (m.outerC [14, 41, 50] (by decide))
  have Z5440 := (m.outerC [21, 22, 26] (by decide))
  have Z5654 := (m.outerC [22, 38, 50] (by decide))
  have Z5662 := (m.outerC [22, 41, 50] (by decide))
  have Z5759 := (m.outerC [25, 38, 50] (by decide))
  have Z5858 := (m.outerC [26, 41, 50] (by decide))
  have Z5928 := (m.outerC [28, 38, 50] (by decide))
  have Z6162 := (m.outerC [38, 50, 59] (by decide))
  have Z6163 := (m.outerC [38, 50, 61] (by decide))
  have Z6179 := (m.outerC [41, 47, 50] (by decide))
  have Z6189 := (m.outerC [41, 50, 55] (by decide))
  have Z6190 := (m.outerC [41, 50, 59] (by decide))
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
  have Z6270 := (m.outerC [1, 41] (by decide))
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
  have Z6352 := (m.outerC [13, 31] (by decide))
  have Z6353 := (m.outerC [13, 35] (by decide))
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
  have Z6389 := (m.outerC [19, 31] (by decide))
  have Z6390 := (m.outerC [19, 35] (by decide))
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
  have Z6454 := (m.outerC [26, 38] (by decide))
  have Z6455 := (m.outerC [26, 41] (by decide))
  have Z6457 := (m.outerC [26, 47] (by decide))
  have Z6459 := (m.outerC [26, 50] (by decide))
  have Z6460 := (m.outerC [26, 55] (by decide))
  have Z6461 := (m.outerC [26, 59] (by decide))
  have Z6463 := (m.outerC [26, 62] (by decide))
  have Z6465 := (m.outerC [28, 35] (by decide))
  have Z6468 := (m.outerC [28, 41] (by decide))
  have Z6472 := (m.outerC [28, 50] (by decide))
  have Z6474 := (m.outerC [28, 59] (by decide))
  have Z6477 := (m.outerC [31, 35] (by decide))
  have Z6479 := (m.outerC [31, 38] (by decide))
  have Z6480 := (m.outerC [31, 41] (by decide))
  have Z6482 := (m.outerC [31, 47] (by decide))
  have Z6484 := (m.outerC [31, 50] (by decide))
  have Z6485 := (m.outerC [31, 55] (by decide))
  have Z6486 := (m.outerC [31, 59] (by decide))
  have Z6487 := (m.outerC [31, 61] (by decide))
  have Z6488 := (m.outerC [31, 62] (by decide))
  have Z6490 := (m.outerC [35, 38] (by decide))
  have Z6491 := (m.outerC [35, 41] (by decide))
  have Z6493 := (m.outerC [35, 47] (by decide))
  have Z6495 := (m.outerC [35, 50] (by decide))
  have Z6496 := (m.outerC [35, 55] (by decide))
  have Z6497 := (m.outerC [35, 59] (by decide))
  have Z6498 := (m.outerC [35, 61] (by decide))
  have Z6499 := (m.outerC [35, 62] (by decide))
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
  intro h3 h4 h5 h9 h28 h40 h44 h45 h52 h53 h57 h67 h69 h73 h81 h103 h106 h109 h115 h117 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u37 := Z1890
  have u101 := Z1891
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u33 := Z3893
  have u97 := Z3894
  have u102 := (R (R (R (R u101 (R (R Z1923 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1924 102)
  have u107 := (R (R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u106 106) u109 109) u121 121)
  have u43 := (R u107 Z2170 107)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s39029 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R (R (R (R (R (R (R (R Z6330 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1169,(R u102 Z2072 102),Z3314⟩,⟨⟨Z394,(R (R (R (R (R (R (R (R (R (R (R Z6412 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z394,Z394⟩,(R (R (R Z1305 u73 73) u81 81) u121 121),Z2482,Z3543⟩,⟨⟨Z704,(R (R (R (R (R (R (R (R (R (R (R (R Z6518 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z704,Z704⟩,Z1534,(R Z2862 u52 52),Z3771⟩,⟨Z829,(R Z1646 u28 28),Z3175,(R (R Z4223 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6349 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1201,(R u107 (R u105 Z2200 105) 107),Z3378⟩,⟨⟨Z476,(R (R (R (R (R (R (R (R (R (R (R Z6433 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z476,Z476⟩,(R Z1382 u28 28),(R u114 (R u113 Z2558 113) 114),Z3614⟩,⟨⟨Z749,(R (R (R (R (R (R (R (R (R (R (R Z6549 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z749,Z749⟩,Z1556,Z2890,Z3829⟩,⟨Z936,Z1673,Z3258,(R (R Z6179 u106 106) u115 115)⟩⟩,⟨⟨⟨Z264,(R (R (R (R (R (R (R (R (R (R (R Z6369 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z264,Z264⟩,Z1217,Z2329,Z3434⟩,⟨⟨(R u107 Z548 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6455 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1448,Z2674,Z3660⟩,⟨Z787,Z1578,Z3004,Z3874⟩,⟨Z1020,(R (R (R Z1859 u4 4) u40 40) u44 44),Z3275,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6270 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R (R (R (R (R (R (R (R (R (R Z6390 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1239,(R u107 Z2414 107),Z3509⟩,⟨⟨Z616,(R (R (R (R (R (R (R (R (R (R (R Z6486 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z616,Z616⟩,Z1503,Z2792,Z3710⟩,⟨Z809,Z1605,Z3091,(R (R Z4073 u66 66) u115 115)⟩,⟨Z1109,(R u102 (R u101 Z1955 101) 102),Z3297,(R (R (R (R (R (R (R (R (R (R (R Z6311 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6335 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1173,(R Z2081 u103 103),Z3330⟩,⟨⟨Z401,(R (R (R (R (R (R (R (R (R (R (R Z6417 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z401,Z401⟩,(R Z1329 u28 28),Z2486,Z3568⟩,⟨⟨Z710,(R (R (R (R (R (R (R (R (R (R (R (R Z6524 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z710,Z710⟩,Z1538,(R (R Z2866 u40 40) u52 52),Z3787⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z1650 u28 28),Z3206,Z4994⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6355 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1205,(R u107 (R u105 Z2210 105) 107),Z3393⟩,⟨⟨Z497,(R (R (R (R (R (R (R (R (R (R (R Z6438 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z497,Z497⟩,Z1409,(R u49 Z2588 49),Z3618⟩,⟨⟨Z775,(R (R (R (R (R (R (R (R (R (R (R Z6553 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z775,Z775⟩,Z1560,Z2958,Z3842⟩,⟨Z954,Z1677,Z3263,(R (R (R (R (R (R (R (R (R (R (R (R Z6257 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z287,(R (R (R (R (R (R (R (R (R (R (R (R Z6375 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z287,Z287⟩,Z1221,Z2348,Z3441⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R (R (R (R (R (R (R (R (R (R (R Z6461 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 (R u67 Z558 67) 107),(R u107 (R u67 Z558 67) 107)⟩,Z1452,(R (R (R Z2755 u38 38) u50 50) u53 53),Z3670⟩,⟨Z791,Z1582,(R u107 Z3031 107),Z3880⟩,⟨Z1037,(R (R (R (R Z1863 u4 4) u40 40) u44 44) u52 52),Z3279,(R (R (R (R (R (R (R (R (R (R (R (R Z6276 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z361,(R (R (R (R (R (R (R (R (R (R (R (R Z6397 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z361,Z361⟩,Z1243,(R (R Z2432 u103 103) u109 109),Z3515⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R (R (R (R (R (R (R (R (R (R Z6491 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z644 u5 5) u9 9) u45 45),(R (R (R Z644 u5 5) u9 9) u45 45)⟩,Z1520,Z2796,Z3745⟩,⟨Z813,Z1609,Z3102,(R (R Z4121 u66 66) u115 115)⟩,⟨Z1116,(R u37 Z1988 37),Z3301,(R (R (R (R (R (R (R (R (R (R (R Z6317 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),(R (R (R (R (R (R (R (R (R (R (R Z6341 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z61 u4 4),(R Z61 u4 4)⟩,Z1184,(R u41 Z2124 41),Z3335⟩,⟨⟨Z405,(R (R (R (R (R (R (R (R (R (R (R Z6422 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z405,Z405⟩,(R Z1333 u28 28),(R u114 (R u113 Z2549 113) 114),Z3574⟩,⟨⟨Z722,(R (R (R (R (R (R (R (R (R (R (R Z6536 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z722,Z722⟩,Z1547,Z2875,Z3810⟩,⟨Z897,Z1662,Z3232,Z5440⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R (R (R (R (R (R (R (R (R (R Z6361 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z176 67),(R u67 Z176 67)⟩,Z1209,(R u107 Z2254 107),Z3399⟩,⟨⟨Z512,(R (R (R (R (R (R (R (R (R (R (R (R Z6445 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z512,Z512⟩,Z1440,(R Z2600 u52 52),Z3637⟩,⟨Z779,Z1564,(R (R Z2968 u50 50) u57 57),Z3859⟩,⟨Z989,(R (R (R Z1756 u33 33) u38 38) u50 50),Z3267,(R (R (R (R (R (R (R (R (R (R (R (R Z6261 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R (R (R (R (R (R (R (R (R Z6381 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1231,(R u102 Z2370 102),Z3458⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R (R Z6472 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z589 u4 4) u28 28) u44 44),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,Z1456,(R u114 (R u102 Z2772 102) 114),Z3686⟩,⟨Z795,Z1591,Z3052,(R (R Z3995 u66 66) u115 115)⟩,⟨Z1041,Z1887,Z3283,(R (R (R (R (R (R (R (R (R (R (R Z6303 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z376 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6401 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,Z1247,Z2451,Z3530⟩,⟨⟨Z671,(R (R (R (R (R (R (R (R (R (R (R Z6497 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z671,Z671⟩,Z1524,Z2806,Z3759⟩,⟨Z817,Z1617,Z3109,(R (R Z4171 u66 66) u115 115)⟩,⟨Z1121,(R u37 Z1992 37),Z3305,(R (R (R (R (R (R (R (R (R (R (R Z6322 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6345 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1197,(R Z2143 u44 44),Z3339⟩,⟨⟨Z472,(R (R (R (R (R (R (R (R (R (R (R Z6428 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z472,Z472⟩,Z1359,(R u114 (R u113 Z2553 113) 114),Z3589⟩,⟨⟨Z730,(R (R (R (R (R (R (R (R (R (R (R (R Z6545 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z730,Z730⟩,Z1552,Z2886,Z3823⟩,⟨(R u114 Z922 114),Z1669,Z3242,(R (R Z5858 u106 106) u115 115)⟩⟩,⟨⟨⟨Z247,(R (R (R (R (R (R (R (R (R (R (R Z6365 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z247,Z247⟩,Z1213,(R u107 Z2258 107),Z3428⟩,⟨⟨Z544,(R (R (R (R (R (R (R (R (R (R (R Z6449 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z544,Z544⟩,Z1444,(R u114 Z2668 114),Z3653⟩,⟨Z783,Z1574,(R u114 Z2987 114),Z3863⟩,⟨(R (R Z1012 u4 4) u52 52),(R (R (R Z1810 u3 3) u33 33) u43 43),Z3271,(R (R (R (R (R (R (R (R (R (R (R (R Z6265 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z310,(R (R (R (R (R (R (R (R (R (R (R Z6385 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z310,Z310⟩,Z1235,Z2390,Z3465⟩,⟨⟨Z612,(R (R (R (R (R (R (R (R (R (R (R (R Z6480 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z612,Z612⟩,Z1462,(R u114 (R u102 Z2777 102) 114),Z3703⟩,⟨Z805,Z1601,(R (R (R Z3076 u28 28) u44 44) u52 52),(R Z4045 u66 66)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u102 (R u101 Z1951 101) 102),Z3293,(R (R (R (R (R (R (R (R (R (R (R Z6307 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z382,(R (R (R (R (R (R (R (R (R (R (R Z6406 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z382,Z382⟩,Z1254,(R Z2459 u40 40),Z3538⟩,⟨⟨Z692,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6514 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u115 115) u117 117) u121 121),Z692,Z692⟩,Z1530,(R (R (R Z2836 u103 103) u115 115) u117 117),Z3763⟩,⟨Z821,Z1625,(R (R (R Z3157 u109 109) u117 117) u121 121),(R (R (R Z4198 u66 66) u106 106) u115 115)⟩,⟨Z1145,(R u102 Z2068 102),Z3309,(R (R (R (R (R (R (R (R (R (R (R Z6326 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R (R (R (R (R (R Z6331 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,Z1170,Z2073,Z3317⟩,⟨⟨Z397,(R (R (R (R (R (R (R (R (R (R (R (R Z6414 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z397,Z397⟩,(R (R (R Z1306 u73 73) u81 81) u121 121),Z2483,Z3563⟩,⟨⟨Z706,(R (R (R (R (R (R (R (R (R (R (R (R Z6520 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z706,Z706⟩,Z1535,(R (R Z2863 u40 40) u52 52),Z3773⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z1647 u28 28),Z3181,(R (R Z4224 u66 66) u115 115)⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6350 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1202,(R u107 (R u105 Z2207 105) 107),Z3380⟩,⟨⟨Z477,(R (R (R (R (R (R (R (R (R (R (R Z6434 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z477,Z477⟩,(R Z1385 u28 28),(R u114 Z2574 114),Z3615⟩,⟨⟨Z771,(R (R (R (R (R (R (R (R (R (R (R Z6550 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z771,Z771⟩,Z1557,Z2891,Z3830⟩,⟨Z941,Z1674,Z3260,(R (R Z6189 u106 106) u115 115)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R (R (R (R (R (R (R (R (R (R Z6371 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z1218,Z2341,Z3436⟩,⟨⟨(R u67 Z555 67),(R (R (R (R (R (R (R (R (R (R (R Z6457 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z555 67),(R u67 Z555 67)⟩,Z1449,(R Z2679 u115 115),Z3661⟩,⟨Z788,Z1579,Z3006,Z3875⟩,⟨Z1026,(R (R (R Z1860 u4 4) u40 40) u52 52),Z3276,(R (R (R (R (R (R (R (R (R (R (R (R Z6272 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6392 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R u67 Z343 67),(R u67 Z343 67)⟩,Z1240,(R u107 Z2415 107),Z3510⟩,⟨⟨Z617,(R (R (R (R (R (R (R (R (R (R (R Z6487 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z617,Z617⟩,Z1513,Z2793,Z3712⟩,⟨Z810,Z1606,Z3099,(R (R Z4085 u66 66) u103 103)⟩,⟨Z1110,(R u102 (R u101 Z1957 101) 102),Z3298,(R (R (R (R (R (R (R (R (R (R (R Z6312 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6336 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1174,(R (R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u43 43) u45 45) u57 57),Z3331⟩,⟨⟨Z402,(R (R (R (R (R (R (R (R (R (R (R Z6418 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z402,Z402⟩,(R Z1330 u28 28),Z2487,Z3569⟩,⟨⟨Z719,(R (R (R (R (R (R (R (R (R (R (R (R Z6525 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z719,Z719⟩,Z1539,Z2871,Z3789⟩,⟨Z883,(R Z1651 u28 28),Z3208,(R (R Z5074 u103 103) u115 115)⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6356 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1206,(R u107 (R u105 Z2211 105) 107),Z3394⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6440 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R (R (R Z507 u66 66) u73 73) u106 106),(R (R (R Z507 u66 66) u73 73) u106 106)⟩,Z1410,(R u49 Z2589 49),Z3619⟩,⟨⟨Z776,(R (R (R (R (R (R (R (R (R (R (R Z6554 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z776,Z776⟩,Z1561,Z2959,Z3848⟩,⟨(R u67 Z968 67),Z1731,Z3264,(R (R (R (R (R (R (R (R (R (R (R (R Z6258 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R (R (R (R (R (R (R (R (R Z6377 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1228,(R (R Z2353 u38 38) u45 45),Z3452⟩,⟨⟨Z565,(R (R (R (R (R (R (R (R (R (R (R Z6463 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z565,Z565⟩,Z1453,(R (R (R Z2757 u38 38) u50 50) u53 53),Z3680⟩,⟨Z792,Z1583,Z3032,Z3881⟩,⟨Z1038,Z1884,Z3280,(R (R (R (R (R (R (R (R (R (R (R (R Z6277 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z367,(R (R (R (R (R (R (R (R (R (R (R Z6398 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z367,Z367⟩,Z1244,Z2435,Z3521⟩,⟨⟨Z647,(R (R (R (R (R (R (R (R (R (R (R Z6493 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z647,Z647⟩,Z1521,Z2797,Z3747⟩,⟨Z814,Z1612,Z3103,(R (R Z4135 u66 66) u115 115)⟩,⟨Z1117,(R u37 Z1989 37),Z3302,(R (R (R (R (R (R (R (R (R (R (R (R Z6319 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6342 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1189,(R u41 Z2125 41),Z3336⟩,⟨⟨Z459,(R (R (R (R (R (R (R (R (R (R (R Z6423 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z459,Z459⟩,Z1355,(R u114 (R u113 Z2550 113) 114),Z3575⟩,⟨⟨Z723,(R (R (R (R (R (R (R (R (R (R (R Z6537 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z723,Z723⟩,Z1548,Z2876,Z3813⟩,⟨Z900,Z1663,Z3235,(R (R Z5654 u103 103) u115 115)⟩⟩,⟨⟨⟨(R u67 Z177 67),(R (R (R (R (R (R (R (R (R (R (R Z6362 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z177 67),(R u67 Z177 67)⟩,Z1210,(R u107 Z2255 107),Z3422⟩,⟨⟨Z518,(R (R (R (R (R (R (R (R (R (R (R Z6446 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z518,Z518⟩,Z1441,(R u114 Z2665 114),Z3645⟩,⟨Z780,Z1565,(R (R Z2971 u50 50) u57 57),Z3860⟩,⟨Z990,(R u114 (R u102 Z1769 102) 114),Z3268,(R (R (R (R (R (R (R (R (R (R (R (R Z6262 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z300,(R (R (R (R (R (R (R (R (R (R (R Z6382 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z300,Z300⟩,Z1232,Z2371,Z3460⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6474 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z590 u4 4) u28 28) u44 44),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,Z1457,(R u114 Z2773 114),Z3688⟩,⟨Z796,Z1592,(R (R Z3073 u44 44) u52 52),(R (R Z4016 u66 66) u115 115)⟩,⟨Z1044,Z1888,Z3284,(R (R (R (R (R (R (R (R (R (R (R Z6304 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z377 u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6402 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z377 u40 40),(R Z377 u40 40)⟩,Z1249,(R (R Z2456 u40 40) u44 44),Z3531⟩,⟨⟨Z679,(R (R (R (R (R (R (R (R (R (R (R Z6498 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z679,Z679⟩,Z1526,Z2807,Z3760⟩,⟨Z818,Z1618,Z3135,(R (R Z4188 u66 66) u103 103)⟩,⟨Z1142,(R u37 Z1993 37),Z3306,(R (R (R (R (R (R (R (R (R (R (R Z6323 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6346 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1198,(R u107 (R u105 Z2197 105) 107),Z3341⟩,⟨⟨Z473,(R (R (R (R (R (R (R (R (R (R (R (R Z6430 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z473,Z473⟩,Z1360,(R u114 (R u113 Z2555 113) 114),Z3593⟩,⟨⟨Z731,(R (R (R (R (R (R (R (R (R (R (R (R Z6546 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z731,Z731⟩,Z1553,Z2887,Z3826⟩,⟨(R u114 Z924 114),Z1670,Z3245,(R (R Z5928 u103 103) u115 115)⟩⟩,⟨⟨⟨Z258,(R (R (R (R (R (R (R (R (R (R (R Z6366 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z258,Z258⟩,Z1214,(R u107 Z2259 107),Z3430⟩,⟨⟨(R u107 Z545 107),(R (R (R (R (R (R (R (R (R (R (R Z6451 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1445,(R u114 Z2669 114),Z3654⟩,⟨Z784,Z1575,(R u114 Z2990 114),Z3864⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),(R u107 (R u67 Z1819 67) 107),Z3272,(R (R (R (R (R (R (R (R (R (R (R (R Z6266 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z320,(R (R (R (R (R (R (R (R (R (R (R Z6386 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z320,Z320⟩,Z1236,Z2391,Z3491⟩,⟨⟨Z613,(R (R (R (R (R (R (R (R (R (R (R Z6482 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z613,Z613⟩,Z1488,(R u114 Z2778 114),Z3704⟩,⟨Z806,Z1602,(R (R (R Z3077 u28 28) u44 44) u52 52),(R (R Z4055 u66 66) u115 115)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u102 (R u101 Z1952 101) 102),Z3294,(R (R (R (R (R (R (R (R (R (R (R Z6308 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z387,(R (R (R (R (R (R (R (R (R (R (R Z6407 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z387,Z387⟩,Z1255,(R (R Z2460 u40 40) u44 44),Z3539⟩,⟨⟨Z693,(R (R (R (R (R (R (R (R (R (R (R (R Z6515 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z693,Z693⟩,Z1531,(R (R (R Z2839 u103 103) u115 115) u117 117),Z3764⟩,⟨Z822,Z1639,Z3158,(R (R Z4211 u66 66) u115 115)⟩,⟨Z1146,(R u102 Z2069 102),Z3310,(R (R (R (R (R (R (R (R (R (R (R Z6327 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R (R (R (R (R (R (R (R Z6332 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1171,Z2074,Z3319⟩,⟨⟨Z399,(R (R (R (R (R (R (R (R (R (R (R Z6415 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z399,Z399⟩,Z1307,Z2484,Z3564⟩,⟨⟨Z708,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6522 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u115 115) u117 117) u121 121),Z708,Z708⟩,Z1536,(R Z2864 u40 40),Z3774⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z1648 u28 28),Z3184,(R Z4585 u103 103)⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6352 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1203,(R u107 (R u105 Z2208 105) 107),Z3382⟩,⟨⟨Z478,(R (R (R (R (R (R (R (R (R (R (R Z6435 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z478,Z478⟩,Z1386,(R u49 Z2586 49),Z3616⟩,⟨⟨Z772,(R (R (R (R (R (R (R (R (R (R (R Z6551 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z772,Z772⟩,Z1558,Z2892,Z3831⟩,⟨Z943,Z1675,Z3261,(R (R Z6190 u106 106) u115 115)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R (R (R (R (R (R (R (R (R (R Z6372 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1219,Z2342,Z3437⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6459 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u107 (R u67 Z556 67) 107),(R u107 (R u67 Z556 67) 107)⟩,Z1450,Z2734,Z3665⟩,⟨Z789,Z1580,Z3008,Z3876⟩,⟨Z1035,(R (R (R Z1861 u4 4) u44 44) u52 52),Z3277,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6274 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u103 103),(R (R (R (R (R (R (R (R (R (R (R (R Z6393 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,Z1241,Z2418,Z3512⟩,⟨⟨Z618,(R (R (R (R (R (R (R (R (R (R (R Z6488 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z618,Z618⟩,Z1514,Z2794,Z3713⟩,⟨Z811,Z1607,Z3100,(R (R Z4090 u66 66) u115 115)⟩,⟨Z1111,(R u102 (R u101 Z1959 101) 102),Z3299,(R (R (R (R (R (R (R (R (R (R (R (R Z6314 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R (R (R (R (R (R (R (R Z6338 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1181,(R u41 Z2122 41),Z3333⟩,⟨⟨Z403,(R (R (R (R (R (R (R (R (R (R (R Z6419 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z403,Z403⟩,(R Z1331 u28 28),(R u49 Z2498 49),Z3570⟩,⟨⟨Z720,(R (R (R (R (R (R (R (R (R (R (R (R Z6526 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z720,Z720⟩,Z1541,Z2872,Z3791⟩,⟨Z894,Z1658,Z3209,(R (R Z5245 u103 103) u115 115)⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R (R (R (R (R (R (R (R (R (R Z6358 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1207,(R u107 (R u105 Z2212 105) 107),Z3395⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R (R Z6441 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,Z1411,(R u49 Z2590 49),Z3620⟩,⟨Z777,Z1562,Z2962,Z3854⟩,⟨(R u67 Z970 67),Z1746,Z3265,(R (R (R (R (R (R (R (R (R (R (R (R Z6259 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R (R (R (R (R (R (R (R (R (R (R Z6379 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1229,(R (R Z2354 u38 38) u45 45),Z3455⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6465 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,Z1454,(R (R (R Z2759 u38 38) u50 50) u53 53),Z3683⟩,⟨Z793,Z1589,(R u107 Z3035 107),Z3883⟩,⟨Z1039,Z1885,Z3281,(R (R (R (R (R (R (R (R (R (R (R (R Z6278 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R Z374 u4 4),(R (R (R (R (R (R (R (R (R (R (R Z6399 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z374 u4 4),(R Z374 u4 4)⟩,Z1245,Z2439,Z3527⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R (R Z6495 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R (R (R Z669 u69 69) u73 73) u109 109),(R (R (R Z669 u69 69) u73 73) u109 109)⟩,Z1522,Z2804,Z3756⟩,⟨Z815,Z1614,Z3104,(R (R Z4148 u66 66) u115 115)⟩,⟨Z1118,(R u37 Z1990 37),Z3303,(R (R (R (R (R (R (R (R (R (R (R Z6320 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6343 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1190,(R u41 Z2126 41),Z3337⟩,⟨⟨Z470,(R (R (R (R (R (R (R (R (R (R (R (R Z6425 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z470,Z470⟩,Z1357,(R u114 (R u113 Z2551 113) 114),Z3577⟩,⟨⟨Z724,(R (R (R (R (R (R (R (R (R (R (R Z6538 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z724,Z724⟩,Z1549,Z2883,Z3816⟩,⟨(R Z905 u50 50),Z1664,Z3236,(R (R Z5662 u106 106) u115 115)⟩⟩,⟨⟨⟨Z184,(R (R (R (R (R (R (R (R (R (R (R Z6363 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z184,Z184⟩,Z1211,(R u107 Z2256 107),Z3424⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R (R (R (R (R (R (R (R Z6447 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,Z1442,(R u114 Z2666 114),Z3649⟩,⟨Z781,Z1572,(R u114 Z2983 114),Z3861⟩,⟨(R (R Z1010 u4 4) u28 28),Z1790,Z3269,(R (R (R (R (R (R (R (R (R (R (R (R Z6263 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z308,(R (R (R (R (R (R (R (R (R (R (R Z6383 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z308,Z308⟩,Z1233,(R u102 Z2375 102),Z3463⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R Z6477 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z591 u4 4) u28 28) u44 44),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,Z1458,(R u102 Z2774 102),Z3697⟩,⟨Z797,Z1599,(R (R Z3074 u28 28) u52 52),(R (R Z4036 u66 66) u115 115)⟩,⟨(R (R Z1067 u5 5) u53 53),Z1889,Z3291,(R (R (R (R (R (R (R (R (R (R (R Z6305 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6403 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,Z1251,(R (R Z2457 u40 40) u44 44),Z3534⟩,⟨⟨Z680,(R (R (R (R (R (R (R (R (R (R (R Z6499 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z680,Z680⟩,Z1528,Z2822,Z3761⟩,⟨Z819,Z1621,(R (R (R Z3152 u109 109) u117 117) u121 121),(R (R (R Z4190 u66 66) u103 103) u115 115)⟩,⟨Z1143,(R Z2002 u40 40),Z3307,(R (R (R (R (R (R (R (R (R (R (R Z6324 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6347 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1199,(R u107 (R u105 Z2198 105) 107),Z3372⟩,⟨⟨Z474,(R (R (R (R (R (R (R (R (R (R (R Z6431 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z474,Z474⟩,Z1376,(R u114 (R u113 Z2556 113) 114),Z3604⟩,⟨⟨Z739,(R (R (R (R (R (R (R (R (R (R (R (R Z6547 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z739,Z739⟩,Z1554,Z2888,Z3827⟩,⟨(R u114 Z927 114),Z1671,Z3246,(R (R Z6162 u103 103) u115 115)⟩⟩,⟨⟨⟨Z259,(R (R (R (R (R (R (R (R (R (R (R Z6367 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z259,Z259⟩,Z1215,Z2268,Z3432⟩,⟨⟨(R u67 Z546 67),(R (R (R (R (R (R (R (R (R (R (R Z6452 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1446,(R u114 Z2670 114),Z3656⟩,⟨Z785,Z1576,(R (R Z2995 u106 106) u121 121),Z3866⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),Z1837,Z3273,(R (R (R (R (R (R (R (R (R (R (R (R Z6267 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R (R (R (R (R (R (R (R (R Z6387 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z1237,Z2392,Z3496⟩,⟨⟨Z614,(R (R (R (R (R (R (R (R (R (R (R (R Z6484 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z614,Z614⟩,Z1489,(R u114 (R u102 Z2779 102) 114),Z3706⟩,⟨Z807,Z1603,(R (R (R Z3078 u28 28) u44 44) u52 52),(R Z4058 u66 66)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u102 (R u101 Z1953 101) 102),Z3295,(R (R (R (R (R (R (R (R (R (R (R Z6309 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z388,(R (R (R (R (R (R (R (R (R (R (R (R Z6409 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z388,Z388⟩,Z1281,(R (R Z2461 u40 40) u44 44),Z3540⟩,⟨⟨Z697,(R (R (R (R (R (R (R (R (R (R (R (R Z6516 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z697,Z697⟩,Z1532,Z2840,Z3765⟩,⟨Z823,Z1640,Z3168,(R (R Z4221 u66 66) u115 115)⟩,⟨Z1147,(R u102 Z2070 102),Z3311,(R (R (R (R (R (R (R (R (R (R (R Z6328 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R (R (R (R (R (R (R (R Z6333 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1172,Z2076,Z3321⟩,⟨⟨Z400,(R (R (R (R (R (R (R (R (R (R (R Z6416 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z400,Z400⟩,(R Z1328 u28 28),Z2485,Z3566⟩,⟨⟨Z709,(R (R (R (R (R (R (R (R (R (R (R (R Z6523 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z709,Z709⟩,Z1537,(R (R Z2865 u40 40) u52 52),Z3784⟩,⟨(R u49 (R u1 Z849 1) 49),Z1649,Z3205,(R (R Z4674 u103 103) u115 115)⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R (R (R (R (R (R (R (R (R (R Z6353 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1204,(R u107 (R u105 Z2209 105) 107),Z3392⟩,⟨⟨Z479,(R (R (R (R (R (R (R (R (R (R (R Z6437 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z479,Z479⟩,Z1407,(R u49 Z2587 49),Z3617⟩,⟨⟨Z773,(R (R (R (R (R (R (R (R (R (R (R Z6552 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z773,Z773⟩,Z1559,Z2946,Z3832⟩,⟨Z945,Z1676,Z3262,(R (R (R (R (R (R (R (R (R (R (R (R Z6256 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R (R (R (R (R (R (R (R (R (R (R Z6374 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,Z1220,Z2345,Z3439⟩,⟨⟨(R u107 Z557 107),(R (R (R (R (R (R (R (R (R (R (R Z6460 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1451,Z2749,Z3668⟩,⟨Z790,Z1581,Z3017,Z3879⟩,⟨Z1036,(R (R (R (R Z1862 u4 4) u40 40) u44 44) u52 52),Z3278,(R (R (R (R (R (R (R (R (R (R (R (R Z6275 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z353,(R (R (R (R (R (R (R (R (R (R (R Z6395 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z353,Z353⟩,Z1242,(R u107 Z2427 107),Z3514⟩,⟨⟨Z621,(R (R (R (R (R (R (R (R (R (R (R (R Z6490 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z621,Z621⟩,Z1519,Z2795,Z3715⟩,⟨Z812,Z1608,Z3101,(R (R Z4106 u66 66) u115 115)⟩,⟨Z1115,(R u102 Z1976 102),Z3300,(R (R (R (R (R (R (R (R (R (R (R (R Z6315 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R (R (R (R (R (R (R (R (R Z6340 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R u41 Z2123 41),Z3334⟩,⟨⟨Z404,(R (R (R (R (R (R (R (R (R (R (R Z6420 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z404,Z404⟩,Z1332,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u53 53) u57 57),Z3572⟩,⟨⟨Z721,(R (R (R (R (R (R (R (R (R (R (R (R Z6535 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z721,Z721⟩,Z1546,Z2873,Z3792⟩,⟨Z895,Z1660,Z3210,(R (R Z5253 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R (R (R (R (R (R (R (R (R (R (R Z6360 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),(R u67 Z175 67),(R u67 Z175 67)⟩,Z1208,(R u107 Z2221 107),Z3397⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R (R (R (R (R (R (R (R (R Z6443 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,Z1412,(R u49 Z2591 49),Z3635⟩,⟨Z778,Z1563,Z2965,Z3858⟩,⟨(R u67 Z979 67),(R (R (R Z1752 u33 33) u38 38) u50 50),Z3266,(R (R (R (R (R (R (R (R (R (R (R (R Z6260 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R (R (R (R (R (R (R (R (R Z6380 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1230,(R u102 Z2369 102),Z3456⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R (R (R (R (R (R (R (R (R (R Z6468 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1455,(R u114 Z2771 114),Z3684⟩,⟨Z794,Z1590,(R u107 Z3044 107),Z3885⟩,⟨Z1040,Z1886,Z3282,(R (R (R (R (R (R (R (R (R (R (R Z6302 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6400 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,Z1246,Z2445,Z3528⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R (R (R (R (R (R (R (R (R Z6496 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z1523,Z2805,Z3758⟩,⟨Z816,Z1615,Z3105,(R (R Z4160 u66 66) u115 115)⟩,⟨Z1120,(R u37 Z1991 37),Z3304,(R (R (R (R (R (R (R (R (R (R (R Z6321 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6344 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1195,(R u41 Z2127 41),Z3338⟩,⟨⟨Z471,(R (R (R (R (R (R (R (R (R (R (R (R Z6426 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z471,Z471⟩,Z1358,(R u114 (R u113 Z2552 113) 114),Z3578⟩,⟨⟨Z729,(R (R (R (R (R (R (R (R (R (R (R Z6539 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z729,Z729⟩,Z1550,Z2885,Z3817⟩,⟨Z920,Z1668,Z3240,(R (R Z5759 u103 103) u115 115)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R (R (R (R (R (R (R (R (R Z6364 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1212,(R u107 Z2257 107),Z3425⟩,⟨⟨(R u67 Z543 67),(R (R (R (R (R (R (R (R (R (R (R Z6448 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1443,(R u114 Z2667 114),Z3652⟩,⟨Z782,Z1573,Z2985,Z3862⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R Z1806 u3 3) u33 33) u43 43),Z3270,(R (R (R (R (R (R (R (R (R (R (R (R Z6264 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z309,(R (R (R (R (R (R (R (R (R (R (R Z6384 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z309,Z309⟩,Z1234,Z2382,Z3464⟩,⟨⟨Z610,(R (R (R (R (R (R (R (R (R (R (R (R Z6479 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z610,Z610⟩,Z1459,(R u102 Z2776 102),Z3701⟩,⟨Z804,Z1600,(R (R Z3075 u28 28) u44 44),(R Z4038 u66 66)⟩,⟨Z1070,(R (R (R (R u37 (R (R Z1907 u5 5) u33 33) 37) u38 38) u45 45) u53 53),Z3292,(R (R (R (R (R (R (R (R (R (R (R Z6306 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u40 40),(R (R (R (R (R (R (R (R (R (R (R Z6404 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,Z1253,(R Z2458 u44 44),Z3536⟩,⟨⟨Z689,(R (R (R (R (R (R (R (R (R (R (R (R Z6512 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z689,Z689⟩,Z1529,(R (R (R Z2834 u103 103) u115 115) u117 117),Z3762⟩,⟨Z820,Z1623,(R (R (R Z3156 u109 109) u117 117) u121 121),(R (R Z4191 u66 66) u103 103)⟩,⟨Z1144,(R u102 Z2067 102),Z3308,(R (R (R (R (R (R (R (R (R (R (R Z6325 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R (R (R (R (R (R (R (R (R (R Z6348 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1200,(R u107 (R u105 Z2199 105) 107),Z3375⟩,⟨⟨Z475,(R (R (R (R (R (R (R (R (R (R (R Z6432 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z475,Z475⟩,(R Z1381 u28 28),(R u114 (R u113 Z2557 113) 114),Z3613⟩,⟨⟨Z748,(R (R (R (R (R (R (R (R (R (R (R (R Z6548 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u115 115) u117 117) u121 121),Z748,Z748⟩,Z1555,Z2889,Z3828⟩,⟨(R (R Z930 u66 66) u81 81),Z1672,Z3252,(R (R Z6163 u103 103) u115 115)⟩⟩,⟨⟨⟨Z261,(R (R (R (R (R (R (R (R (R (R (R Z6368 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z261,Z261⟩,Z1216,(R Z2275 u106 106),Z3433⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R (R (R (R (R (R (R (R (R (R (R (R Z6454 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),(R u107 (R u67 Z547 67) 107),(R u107 (R u67 Z547 67) 107)⟩,Z1447,Z2672,Z3658⟩,⟨Z786,Z1577,Z2999,Z3868⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),(R (R (R Z1858 u40 40) u44 44) u52 52),Z3274,(R (R (R (R (R (R (R (R (R (R (R (R (R Z6269 u5 5) u9 9) u45 45) u53 53) u57 57) u66 66) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R (R (R (R (R (R (R (R (R (R (R Z6389 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1238,Z2402,Z3508⟩,⟨⟨Z615,(R (R (R (R (R (R (R (R (R (R (R Z6485 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121),Z615,Z615⟩,Z1491,Z2787,Z3708⟩,⟨Z808,Z1604,Z3085,(R Z4059 u66 66)⟩,⟨Z1095,(R u102 (R u101 Z1954 101) 102),Z3296,(R (R (R (R (R (R (R (R (R (R (R Z6310 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩,⟨⟨⟨Z389,(R (R (R (R (R (R (R (R (R (R (R (R Z6410 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u106 106) u109 109) u117 117) u121 121),Z389,Z389⟩,(R (R (R Z1304 u73 73) u81 81) u121 121),Z2466,Z3542⟩,⟨⟨Z698,(R (R (R (R (R (R (R (R (R (R (R (R Z6517 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u103 103) u109 109) u117 117) u121 121),Z698,Z698⟩,Z1533,(R (R Z2861 u40 40) u52 52),Z3769⟩,⟨Z826,Z1641,Z3169,(R (R Z4222 u66 66) u115 115)⟩,⟨Z1148,(R u102 Z2071 102),Z3313,(R (R (R (R (R (R (R (R (R (R (R Z6329 u5 5) u9 9) u45 45) u53 53) u57 57) u69 69) u73 73) u81 81) u109 109) u117 117) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39029 ok39029)
